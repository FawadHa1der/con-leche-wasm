import ConAguaWasm.Compiler.Driver
import ConAguaWasm.Compiler.Wf

/-!
# Bounded Static WebAssembly Call Depth Proof (`ConAguaWasm.Compiler.CallDepthProof`)

Proves that every exported function in `compileCheckerModule` (and therefore in the
committed `checker.wasm` binary) has statically bounded WebAssembly host call-stack
depth `≤ maxDirectRank + 4` (= 17 nested calls, i.e. at most 18 host stack frames
including the entry frame), across **both** direct `.call` and indirect `.call_indirect`
instructions over all functions populated into `table 0` by `mod.elems`.

In particular, **zero WebAssembly call-stack recursion is statically possible** regardless
of proof size or nesting depth: all recursive L functions execute iteratively via
`fnTrampoline` and the 16 GiB `memory64` activation stack (`memStack`).
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-! ## Static call-graph depth over both `.call` and `.call_indirect` -/

/-- `instrAllCallTargets mod P i` holds iff every `.call` and `.call_indirect` inside `i`
    (recursively through `block`/`loop`/`if_`) can only invoke functions satisfying `P`.
    Since our module never mutates tables (`table.set`/`table.grow` are absent),
    `mod.elems` exhaustively enumerates every possible runtime target of `call_indirect`. -/
def instrAllCallTargets (mod : Module) (P : Nat → Prop) : Instr → Prop
  | .block _ body => ∀ i ∈ body, instrAllCallTargets mod P i
  | .loop _ body => ∀ i ∈ body, instrAllCallTargets mod P i
  | .if_ _ t e => (∀ i ∈ t, instrAllCallTargets mod P i) ∧ (∀ i ∈ e, instrAllCallTargets mod P i)
  | .call fnIdx => P fnIdx
  | .call_indirect _ tableIdx =>
    tableIdx < mod.tables.length ∧
    ∀ seg ∈ mod.elems, seg.tableIdx = tableIdx → ∀ fnIdx ∈ seg.funcs, P fnIdx
  | _ => True
termination_by i => sizeOf i
decreasing_by
  all_goals
    rename_i x hx
    have := List.sizeOf_lt_of_mem hx
    simp_wf
    omega

theorem instrAllCallTargets_mono {mod : Module} {P Q : Nat → Prop} (hPQ : ∀ n, P n → Q n) :
    ∀ {i : Instr}, instrAllCallTargets mod P i → instrAllCallTargets mod Q i := by
  intro i
  match i with
  | .block _ body =>
    intro h
    simp only [instrAllCallTargets] at h ⊢
    intro x hx
    exact instrAllCallTargets_mono hPQ (h x hx)
  | .loop _ body =>
    intro h
    simp only [instrAllCallTargets] at h ⊢
    intro x hx
    exact instrAllCallTargets_mono hPQ (h x hx)
  | .if_ _ t e =>
    intro h
    simp only [instrAllCallTargets] at h ⊢
    exact ⟨fun x hx => instrAllCallTargets_mono hPQ (h.1 x hx),
           fun x hx => instrAllCallTargets_mono hPQ (h.2 x hx)⟩
  | .call fnIdx =>
    intro h
    simp only [instrAllCallTargets] at h ⊢
    exact hPQ fnIdx h
  | .call_indirect _ tableIdx =>
    intro h
    simp only [instrAllCallTargets] at h ⊢
    exact ⟨h.1, fun seg hseg hti fnIdx hfn => hPQ fnIdx (h.2 seg hseg hti fnIdx hfn)⟩
  | .nop | .unreachable | .br _ | .br_if _ | .ret | .drop
  | .local_get _ | .local_set _ | .local_tee _ | .global_get _ | .global_set _
  | .i64_load _ | .i32_load8_u _ | .i64_load8_u _ | .i64_load32_u _
  | .i64_store _ | .i32_store8 _ | .i64_store8 _ | .i64_store32 _
  | .memory_size _ | .memory_grow _ | .i32_const _ | .i64_const _
  | .i32_eqz | .i32_eq | .i32_ne | .i32_lt_u | .i32_gt_u | .i32_le_u | .i32_ge_u
  | .i32_add | .i32_sub | .i32_mul | .i32_and | .i32_or | .i32_shl | .i32_shr_u
  | .i64_eqz | .i64_eq | .i64_ne | .i64_lt_s | .i64_lt_u | .i64_gt_s | .i64_gt_u
  | .i64_le_s | .i64_le_u | .i64_ge_s | .i64_ge_u
  | .i64_add | .i64_sub | .i64_mul | .i64_and | .i64_or | .i64_xor
  | .i64_shl | .i64_shr_u | .i32_wrap_i64 | .i64_extend_i32_u =>
    intro _; simp [instrAllCallTargets]
termination_by i => sizeOf i
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem (by assumption)
    simp_wf
    omega

/-- `HasMaxCallDepth mod bound fnIdx` states that function `fnIdx` exists in `mod` and
    every static call chain starting from `fnIdx` — following both `.call` and
    `.call_indirect` over all element-segment entries — has call depth at most `bound`. -/
def HasMaxCallDepth (mod : Module) : Nat → Nat → Prop
  | 0, fnIdx =>
    ∃ fn, mod.funcs[fnIdx]? = some fn ∧ ∀ i ∈ fn.body, instrAllCallTargets mod (fun _ => False) i
  | bound + 1, fnIdx =>
    ∃ fn, mod.funcs[fnIdx]? = some fn ∧ ∀ i ∈ fn.body, instrAllCallTargets mod (HasMaxCallDepth mod bound) i

theorem HasMaxCallDepth.mono {mod : Module} :
    ∀ {b1 b2 fnIdx}, b1 ≤ b2 → HasMaxCallDepth mod b1 fnIdx → HasMaxCallDepth mod b2 fnIdx
  | 0, 0, _, _, h => h
  | 0, _ + 1, _, _, ⟨fn, hget, hbody⟩ =>
    ⟨fn, hget, fun i hi => instrAllCallTargets_mono (fun _ hf => nomatch hf) (hbody i hi)⟩
  | _ + 1, 0, _, hle, _ => absurd hle (by omega)
  | b1 + 1, b2 + 1, _, hle, ⟨fn, hget, hbody⟩ =>
    ⟨fn, hget, fun i hi =>
      instrAllCallTargets_mono (fun _ hc => HasMaxCallDepth.mono (by omega) hc) (hbody i hi)⟩

/-! ## Compositional combinators & tactic for concrete instruction lists -/

private theorem allCallTargets_nil {mod : Module} {P : Nat → Prop} :
    ∀ i ∈ ([] : List Instr), instrAllCallTargets mod P i := fun _ h => nomatch h

private theorem allCallTargets_cons {mod : Module} {P : Nat → Prop} {x : Instr} {xs : List Instr}
    (hx : instrAllCallTargets mod P x) (hxs : ∀ i ∈ xs, instrAllCallTargets mod P i) :
    ∀ i ∈ x :: xs, instrAllCallTargets mod P i := fun i hi => by
  rcases List.mem_cons.mp hi with rfl | h
  · exact hx
  · exact hxs i h

private theorem allCallTargets_append {mod : Module} {P : Nat → Prop} {xs ys : List Instr}
    (hx : ∀ i ∈ xs, instrAllCallTargets mod P i) (hy : ∀ i ∈ ys, instrAllCallTargets mod P i) :
    ∀ i ∈ xs ++ ys, instrAllCallTargets mod P i := fun i hi => by
  rcases List.mem_append.mp hi with h | h
  · exact hx i h
  · exact hy i h

private theorem allCallTargets_flatMap {α : Type} {mod : Module} {P : Nat → Prop}
    {xs : List α} {f : α → List Instr}
    (hf : ∀ x ∈ xs, ∀ i ∈ f x, instrAllCallTargets mod P i) :
    ∀ i ∈ xs.flatMap f, instrAllCallTargets mod P i := fun i hi => by
  obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.mp hi
  exact hf x hx i hfx

private theorem allCallTargets_block {mod : Module} {P : Nat → Prop} {bt : BlockType} {body : List Instr}
    (h : ∀ i ∈ body, instrAllCallTargets mod P i) :
    instrAllCallTargets mod P (.block bt body) := by
  simpa [instrAllCallTargets] using h

private theorem allCallTargets_loop {mod : Module} {P : Nat → Prop} {bt : BlockType} {body : List Instr}
    (h : ∀ i ∈ body, instrAllCallTargets mod P i) :
    instrAllCallTargets mod P (.loop bt body) := by
  simpa [instrAllCallTargets] using h

private theorem allCallTargets_if {mod : Module} {P : Nat → Prop} {bt : BlockType} {t e : List Instr}
    (ht : ∀ i ∈ t, instrAllCallTargets mod P i) (he : ∀ i ∈ e, instrAllCallTargets mod P i) :
    instrAllCallTargets mod P (.if_ bt t e) := by
  simp only [instrAllCallTargets]; exact ⟨ht, he⟩

private theorem allCallTargets_call {mod : Module} {P : Nat → Prop} {fnIdx : Nat}
    (h : P fnIdx) : instrAllCallTargets mod P (.call fnIdx) := by
  simpa [instrAllCallTargets] using h

/-- Recursively decompose any concrete instruction list (including nested `block`/`loop`/`if_` and `++`)
    into only its `.call`, `.call_indirect`, and abstract sub-list obligations. -/
local macro "peel_calls" : tactic =>
  `(tactic| (
    repeat' (first
      | exact allCallTargets_nil
      | refine allCallTargets_append ?_ ?_
      | refine allCallTargets_cons ?_ ?_
      | refine allCallTargets_block ?_
      | refine allCallTargets_loop ?_
      | refine allCallTargets_if ?_ ?_
      | refine allCallTargets_call ?_
      | (unfold instrAllCallTargets; exact trivial))))

/-! ## Fast segment lookup for `helperFuncs` and `compileCheckerModule` -/

private theorem checkerMod_helper {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {i : Nat} (hi : i < (driverLayout tab p cfg).helperCount) :
    (compileCheckerModule tab fnTree p cfg).funcs[i]? = (driverLayout tab p cfg).helperFuncs[i]? := by
  simp only [compileCheckerModule]
  rw [List.getElem?_append_left (by simp [WasmLayout.helperFuncs_length]; omega)]
  rw [List.getElem?_append_left (by rw [WasmLayout.helperFuncs_length]; exact hi)]

private theorem checkerMod_userFn {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {i : Nat} (hi : i < p.length) :
    let Lyt := driverLayout tab p cfg
    (compileCheckerModule tab fnTree p cfg).funcs[Lyt.fnOfL i]? =
      (p[i]?).map (fun (_, fd) => compileOneFn tab Lyt fnTree (progNLocals p) cfg.directRank i fd) := by
  intro Lyt
  have hhc : Lyt.helperCount = (driverLayout tab p cfg).helperCount := rfl
  simp only [compileCheckerModule, WasmLayout.fnOfL, hhc]
  rw [List.getElem?_append_left (by
    simp only [List.length_append, WasmLayout.helperFuncs_length, compileProgFnsIter_length]; omega)]
  rw [List.getElem?_append_right (by rw [WasmLayout.helperFuncs_length]; omega)]
  rw [WasmLayout.helperFuncs_length, Nat.add_sub_cancel_left, compileProgFnsIter_getElem?]

private theorem checkerMod_driverFn {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (k : Nat) :
    let Lyt := driverLayout tab p cfg
    let checkIdx := (fnTree.find (L.nameCode cfg.checkFn)).getD 0
    (compileCheckerModule tab fnTree p cfg).funcs[Lyt.drvBase + k]? =
      (Driver.driverFuncs tab Lyt cfg checkIdx)[k]? := by
  intro Lyt checkIdx
  have hpre : (Lyt.helperFuncs ++ compileProgFnsIter tab Lyt fnTree (progNLocals p) cfg.directRank p).length =
      Lyt.drvBase := by
    simp [Lyt, WasmLayout.drvBase, WasmLayout.helperFuncs_length, compileProgFnsIter_length,
      driverLayout, layoutOf]
  simp only [compileCheckerModule]
  rw [List.getElem?_append_right (by rw [hpre]; exact Nat.le_add_right _ _), hpre, Nat.add_sub_cancel_left]

private theorem helperFuncs_get_lt5 (Lyt : WasmLayout) :
    Lyt.helperFuncs[0]? = some Lyt.mkFnMulhi ∧
    Lyt.helperFuncs[1]? = some Lyt.mkFnLdRom ∧
    Lyt.helperFuncs[2]? = some Lyt.mkFnLdRom8x8 ∧
    Lyt.helperFuncs[3]? = some Lyt.mkFnLdRomSlice ∧
    Lyt.helperFuncs[4]? = some Lyt.mkFnLdRom8x8Slice := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [WasmLayout.helperFuncs]

private theorem helperFuncs_get_fnLd8 (Lyt : WasmLayout) {j : Nat} (hj : j < Lyt.nb) :
    Lyt.helperFuncs[Lyt.fnLd8 j]? = some (Lyt.mkFnLd8 j) := by
  simp only [WasmLayout.helperFuncs, WasmLayout.fnLd8, List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  rw [List.getElem?_append_left (by simp; omega)]
  simp [hj]

private theorem helperFuncs_get_fnSt8 (Lyt : WasmLayout) {j : Nat} (hj : j < Lyt.nb) :
    Lyt.helperFuncs[Lyt.fnSt8 j]? = some (Lyt.mkFnSt8 j) := by
  simp only [WasmLayout.helperFuncs, WasmLayout.fnSt8, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_left (by simp; omega)]
  simp [show 5 + Lyt.nb + j - 5 - Lyt.nb = j by omega, hj]

private theorem helperFuncs_get_fnLd8x8 (Lyt : WasmLayout) {j : Nat} (hj : j < Lyt.nb) :
    Lyt.helperFuncs[Lyt.fnLd8x8 j]? = some (Lyt.mkFnLd8x8 j) := by
  simp only [WasmLayout.helperFuncs, WasmLayout.fnLd8x8, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_left (by simp; omega)]
  simp [show 5 + 2 * Lyt.nb + j - 5 - Lyt.nb - Lyt.nb = j by omega, hj]

private theorem helperFuncs_get_wordSeg (Lyt : WasmLayout) (k : Nat) :
    Lyt.helperFuncs[Lyt.wordFnBase + k]? =
      ((List.range Lyt.nw).map Lyt.mkFnLd64 ++
       ((List.range Lyt.nw).map Lyt.mkFnSt64 ++
       ((List.range Lyt.nw).map Lyt.mkFnLd32 ++
       ((List.range Lyt.nw).map Lyt.mkFnSt32 ++
       ((List.range Lyt.nw).map Lyt.mkFnLd32h ++
       ((List.range Lyt.nw).map Lyt.mkFnLd64t ++
       ((List.range Lyt.nw).map Lyt.mkFnSt64t ++
       ((List.range Lyt.nw).map Lyt.mkFnLd32t ++
       ((List.range Lyt.nw).map Lyt.mkFnSt32t ++
       ((List.range Lyt.nw).map Lyt.mkFnLd32ht ++
       ((List.range Lyt.nw).map Lyt.mkFnLen64t ++
       [Lyt.mkFnStackGrow, Lyt.mkFnTrampoline])))))))))))[k]? := by
  simp only [WasmLayout.helperFuncs, WasmLayout.wordFnBase, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  congr 1; simp; omega

private theorem helperFuncs_get_fnLd64 (Lyt : WasmLayout) {j : Nat} (hj : j < Lyt.nw) :
    Lyt.helperFuncs[Lyt.fnLd64 j]? = some (Lyt.mkFnLd64 j) := by
  simp only [WasmLayout.fnLd64]
  rw [helperFuncs_get_wordSeg Lyt j, List.getElem?_append_left (by simp; exact hj)]
  simp [hj]

private theorem helperFuncs_get_fnSt64 (Lyt : WasmLayout) {j : Nat} (hj : j < Lyt.nw) :
    Lyt.helperFuncs[Lyt.fnSt64 j]? = some (Lyt.mkFnSt64 j) := by
  simp only [WasmLayout.fnSt64, show Lyt.wordFnBase + Lyt.nw + j = Lyt.wordFnBase + (Lyt.nw + j) by omega]
  rw [helperFuncs_get_wordSeg Lyt _, List.getElem?_append_right (by simp),
      List.getElem?_append_left (by simp; omega)]
  simp [show Lyt.nw + j - Lyt.nw = j by omega, hj]

private theorem helperFuncs_get_fnLd32 (Lyt : WasmLayout) {j : Nat} (hj : j < Lyt.nw) :
    Lyt.helperFuncs[Lyt.fnLd32 j]? = some (Lyt.mkFnLd32 j) := by
  simp only [WasmLayout.fnLd32, show Lyt.wordFnBase + 2 * Lyt.nw + j = Lyt.wordFnBase + (2 * Lyt.nw + j) by omega]
  rw [helperFuncs_get_wordSeg Lyt _, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
  simp [show 2 * Lyt.nw + j - Lyt.nw - Lyt.nw = j by omega, hj]

private theorem helperFuncs_get_fnSt32 (Lyt : WasmLayout) {j : Nat} (hj : j < Lyt.nw) :
    Lyt.helperFuncs[Lyt.fnSt32 j]? = some (Lyt.mkFnSt32 j) := by
  simp only [WasmLayout.fnSt32, show Lyt.wordFnBase + 3 * Lyt.nw + j = Lyt.wordFnBase + (3 * Lyt.nw + j) by omega]
  rw [helperFuncs_get_wordSeg Lyt _, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_left (by simp; omega)]
  simp [show 3 * Lyt.nw + j - Lyt.nw - Lyt.nw - Lyt.nw = j by omega, hj]

private theorem helperFuncs_get_fnLd32h (Lyt : WasmLayout) {j : Nat} (hj : j < Lyt.nw) :
    Lyt.helperFuncs[Lyt.fnLd32h j]? = some (Lyt.mkFnLd32h j) := by
  simp only [WasmLayout.fnLd32h, show Lyt.wordFnBase + 4 * Lyt.nw + j = Lyt.wordFnBase + (4 * Lyt.nw + j) by omega]
  rw [helperFuncs_get_wordSeg Lyt _, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
  simp [show 4 * Lyt.nw + j - Lyt.nw - Lyt.nw - Lyt.nw - Lyt.nw = j by omega, hj]

private theorem helperFuncs_get_tierSeg (Lyt : WasmLayout) (k : Nat) :
    Lyt.helperFuncs[Lyt.wordFnBase + 5 * Lyt.nw + k]? =
      ((List.range Lyt.nw).map Lyt.mkFnLd64t ++
       ((List.range Lyt.nw).map Lyt.mkFnSt64t ++
       ((List.range Lyt.nw).map Lyt.mkFnLd32t ++
       ((List.range Lyt.nw).map Lyt.mkFnSt32t ++
       ((List.range Lyt.nw).map Lyt.mkFnLd32ht ++
       ((List.range Lyt.nw).map Lyt.mkFnLen64t ++
       [Lyt.mkFnStackGrow, Lyt.mkFnTrampoline]))))))[k]? := by
  rw [show Lyt.wordFnBase + 5 * Lyt.nw + k = Lyt.wordFnBase + (5 * Lyt.nw + k) by omega]
  rw [helperFuncs_get_wordSeg Lyt _]
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
  congr 1; simp; omega

private theorem helperFuncs_get_fnLd64t (Lyt : WasmLayout) {j : Nat} (hj : j < Lyt.nw) :
    Lyt.helperFuncs[Lyt.fnLd64t j]? = some (Lyt.mkFnLd64t j) := by
  simp only [WasmLayout.fnLd64t]
  rw [helperFuncs_get_tierSeg Lyt j, List.getElem?_append_left (by simp; exact hj)]
  simp [hj]

private theorem helperFuncs_get_fnSt64t (Lyt : WasmLayout) {j : Nat} (hj : j < Lyt.nw) :
    Lyt.helperFuncs[Lyt.fnSt64t j]? = some (Lyt.mkFnSt64t j) := by
  simp only [WasmLayout.fnSt64t, show Lyt.wordFnBase + 6 * Lyt.nw + j = Lyt.wordFnBase + 5 * Lyt.nw + (Lyt.nw + j) by omega]
  rw [helperFuncs_get_tierSeg Lyt _, List.getElem?_append_right (by simp),
      List.getElem?_append_left (by simp; omega)]
  simp [show Lyt.nw + j - Lyt.nw = j by omega, hj]

private theorem helperFuncs_get_fnLd32t (Lyt : WasmLayout) {j : Nat} (hj : j < Lyt.nw) :
    Lyt.helperFuncs[Lyt.fnLd32t j]? = some (Lyt.mkFnLd32t j) := by
  simp only [WasmLayout.fnLd32t, show Lyt.wordFnBase + 7 * Lyt.nw + j = Lyt.wordFnBase + 5 * Lyt.nw + (2 * Lyt.nw + j) by omega]
  rw [helperFuncs_get_tierSeg Lyt _, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
  simp [show 2 * Lyt.nw + j - Lyt.nw - Lyt.nw = j by omega, hj]

private theorem helperFuncs_get_fnSt32t (Lyt : WasmLayout) {j : Nat} (hj : j < Lyt.nw) :
    Lyt.helperFuncs[Lyt.fnSt32t j]? = some (Lyt.mkFnSt32t j) := by
  simp only [WasmLayout.fnSt32t, show Lyt.wordFnBase + 8 * Lyt.nw + j = Lyt.wordFnBase + 5 * Lyt.nw + (3 * Lyt.nw + j) by omega]
  rw [helperFuncs_get_tierSeg Lyt _, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_left (by simp; omega)]
  simp [show 3 * Lyt.nw + j - Lyt.nw - Lyt.nw - Lyt.nw = j by omega, hj]

private theorem helperFuncs_get_fnLd32ht (Lyt : WasmLayout) {j : Nat} (hj : j < Lyt.nw) :
    Lyt.helperFuncs[Lyt.fnLd32ht j]? = some (Lyt.mkFnLd32ht j) := by
  simp only [WasmLayout.fnLd32ht, show Lyt.wordFnBase + 9 * Lyt.nw + j = Lyt.wordFnBase + 5 * Lyt.nw + (4 * Lyt.nw + j) by omega]
  rw [helperFuncs_get_tierSeg Lyt _, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
  simp [show 4 * Lyt.nw + j - Lyt.nw - Lyt.nw - Lyt.nw - Lyt.nw = j by omega, hj]

private theorem helperFuncs_get_fnLen64t (Lyt : WasmLayout) {j : Nat} (hj : j < Lyt.nw) :
    Lyt.helperFuncs[Lyt.fnLen64t j]? = some (Lyt.mkFnLen64t j) := by
  simp only [WasmLayout.fnLen64t, show Lyt.wordFnBase + 10 * Lyt.nw + j = Lyt.wordFnBase + 5 * Lyt.nw + (5 * Lyt.nw + j) by omega]
  rw [helperFuncs_get_tierSeg Lyt _, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_left (by simp; omega)]
  simp [show 5 * Lyt.nw + j - Lyt.nw - Lyt.nw - Lyt.nw - Lyt.nw - Lyt.nw = j by omega, hj]

private theorem helperFuncs_get_fnStackGrow (Lyt : WasmLayout) :
    Lyt.helperFuncs[Lyt.fnStackGrow]? = some Lyt.mkFnStackGrow := by
  simp only [WasmLayout.fnStackGrow, show Lyt.wordFnBase + 11 * Lyt.nw = Lyt.wordFnBase + 5 * Lyt.nw + 6 * Lyt.nw by omega]
  rw [helperFuncs_get_tierSeg Lyt (6 * Lyt.nw),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
  simp [show 6 * Lyt.nw - Lyt.nw - Lyt.nw - Lyt.nw - Lyt.nw - Lyt.nw - Lyt.nw = 0 by omega]

private theorem helperFuncs_get_fnTrampoline (Lyt : WasmLayout) :
    Lyt.helperFuncs[Lyt.fnTrampoline]? = some Lyt.mkFnTrampoline := by
  simp only [WasmLayout.fnTrampoline,
    show Lyt.wordFnBase + 11 * Lyt.nw + 1 = Lyt.wordFnBase + 5 * Lyt.nw + (6 * Lyt.nw + 1) by omega]
  rw [helperFuncs_get_tierSeg Lyt (6 * Lyt.nw + 1),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
  simp [show 6 * Lyt.nw + 1 - Lyt.nw - Lyt.nw - Lyt.nw - Lyt.nw - Lyt.nw - Lyt.nw = 1 by omega]

/-! ## Depth 0 & Depth 1: All Wasm helper functions below `fnTrampoline` -/

private theorem depth0_fnMulhi {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig} :
    HasMaxCallDepth (compileCheckerModule tab fnTree p cfg) 0 (driverLayout tab p cfg).fnMulhi := by
  let Lyt := driverLayout tab p cfg
  refine ⟨Lyt.mkFnMulhi, ?_, ?_⟩
  · rw [checkerMod_helper (by simp [WasmLayout.fnMulhi, WasmLayout.helperCount, WasmLayout.wordFnBase])]
    exact (helperFuncs_get_lt5 Lyt).1
  · simp only [WasmLayout.mkFnMulhi]; peel_calls

private theorem depth0_fnLdRom {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig} :
    HasMaxCallDepth (compileCheckerModule tab fnTree p cfg) 0 (driverLayout tab p cfg).fnLdRom := by
  let Lyt := driverLayout tab p cfg
  refine ⟨Lyt.mkFnLdRom, ?_, ?_⟩
  · rw [checkerMod_helper (by simp [WasmLayout.fnLdRom, WasmLayout.helperCount, WasmLayout.wordFnBase])]
    exact (helperFuncs_get_lt5 Lyt).2.1
  · simp only [WasmLayout.mkFnLdRom]; peel_calls

private theorem depth0_fnLdRom8x8 {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig} :
    HasMaxCallDepth (compileCheckerModule tab fnTree p cfg) 0 (driverLayout tab p cfg).fnLdRom8x8 := by
  let Lyt := driverLayout tab p cfg
  refine ⟨Lyt.mkFnLdRom8x8, ?_, ?_⟩
  · rw [checkerMod_helper (by simp [WasmLayout.fnLdRom8x8, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
    exact (helperFuncs_get_lt5 Lyt).2.2.1
  · simp only [WasmLayout.mkFnLdRom8x8]; split <;> peel_calls

private theorem depth1_fnLdRomSlice {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig} :
    HasMaxCallDepth (compileCheckerModule tab fnTree p cfg) 1 (driverLayout tab p cfg).fnLdRomSlice := by
  let Lyt := driverLayout tab p cfg
  refine ⟨Lyt.mkFnLdRomSlice, ?_, ?_⟩
  · rw [checkerMod_helper (by simp [WasmLayout.fnLdRomSlice, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
    exact (helperFuncs_get_lt5 Lyt).2.2.2.1
  · simp only [WasmLayout.mkFnLdRomSlice]; peel_calls
    exact depth0_fnLdRom

private theorem depth1_fnLdRom8x8Slice {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig} :
    HasMaxCallDepth (compileCheckerModule tab fnTree p cfg) 1 (driverLayout tab p cfg).fnLdRom8x8Slice := by
  let Lyt := driverLayout tab p cfg
  refine ⟨Lyt.mkFnLdRom8x8Slice, ?_, ?_⟩
  · rw [checkerMod_helper (by simp [WasmLayout.fnLdRom8x8Slice, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
    exact (helperFuncs_get_lt5 Lyt).2.2.2.2
  · simp only [WasmLayout.mkFnLdRom8x8Slice]; peel_calls
    exact depth0_fnLdRom8x8

private theorem depth0_wordBaseHelper {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig} :
    let Lyt := driverLayout tab p cfg
    let mod := compileCheckerModule tab fnTree p cfg
    (∀ j < Lyt.nb, HasMaxCallDepth mod 0 (Lyt.fnLd8 j) ∧
                   HasMaxCallDepth mod 0 (Lyt.fnSt8 j) ∧
                   HasMaxCallDepth mod 0 (Lyt.fnLd8x8 j)) ∧
    (∀ j < Lyt.nw, HasMaxCallDepth mod 0 (Lyt.fnLd64 j) ∧
                   HasMaxCallDepth mod 0 (Lyt.fnSt64 j) ∧
                   HasMaxCallDepth mod 0 (Lyt.fnLd32 j) ∧
                   HasMaxCallDepth mod 0 (Lyt.fnSt32 j) ∧
                   HasMaxCallDepth mod 0 (Lyt.fnLd32h j) ∧
                   HasMaxCallDepth mod 0 (Lyt.fnLen64t j)) ∧
    HasMaxCallDepth mod 0 Lyt.fnStackGrow := by
  intro Lyt mod
  have hnbEq : (driverLayout tab p cfg).nb = Lyt.nb := rfl
  have hnwEq : (driverLayout tab p cfg).nw = Lyt.nw := rfl
  refine ⟨fun j hj => ⟨?_, ?_, ?_⟩, fun j hj => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨Lyt.mkFnLd8 j, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnLd8, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnLd8 Lyt hj
    · simp only [WasmLayout.mkFnLd8]; peel_calls
  · refine ⟨Lyt.mkFnSt8 j, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnSt8, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnSt8 Lyt hj
    · simp only [WasmLayout.mkFnSt8]; peel_calls
  · refine ⟨Lyt.mkFnLd8x8 j, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnLd8x8, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnLd8x8 Lyt hj
    · simp only [WasmLayout.mkFnLd8x8]; peel_calls
  · refine ⟨Lyt.mkFnLd64 j, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnLd64, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnLd64 Lyt hj
    · simp only [WasmLayout.mkFnLd64]; peel_calls
  · refine ⟨Lyt.mkFnSt64 j, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnSt64, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnSt64 Lyt hj
    · simp only [WasmLayout.mkFnSt64, WasmLayout.frozenGuard, WasmLayout.emitGrowToWord]
      split <;> peel_calls
  · refine ⟨Lyt.mkFnLd32 j, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnLd32, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnLd32 Lyt hj
    · simp only [WasmLayout.mkFnLd32]; peel_calls
  · refine ⟨Lyt.mkFnSt32 j, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnSt32, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnSt32 Lyt hj
    · simp only [WasmLayout.mkFnSt32, WasmLayout.frozenGuard, WasmLayout.emitGrowToWord]
      split <;> peel_calls
  · refine ⟨Lyt.mkFnLd32h j, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnLd32h, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnLd32h Lyt hj
    · simp only [WasmLayout.mkFnLd32h]; peel_calls
  · refine ⟨Lyt.mkFnLen64t j, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnLen64t, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnLen64t Lyt hj
    · simp only [WasmLayout.mkFnLen64t]; peel_calls
  · refine ⟨Lyt.mkFnStackGrow, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnStackGrow, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnStackGrow Lyt
    · simp only [WasmLayout.mkFnStackGrow]; peel_calls

/-- Every Wasm helper function strictly below `fnTrampoline` has static call depth `≤ 1`. -/
theorem helper_lt_trampoline_depth1 {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {k : Nat} (hk : k < (driverLayout tab p cfg).fnTrampoline) :
    HasMaxCallDepth (compileCheckerModule tab fnTree p cfg) 1 k := by
  let Lyt := driverLayout tab p cfg
  have hnbEq : (driverLayout tab p cfg).nb = Lyt.nb := rfl
  have hnwEq : (driverLayout tab p cfg).nw = Lyt.nw := rfl
  have ⟨hb0, hw0, hsg0⟩ := depth0_wordBaseHelper (tab := tab) (fnTree := fnTree) (p := p) (cfg := cfg)
  have htierLt : ∀ j < Lyt.nw, Lyt.tier1Idx j < Lyt.nw := fun j hj => by
    simp only [WasmLayout.tier1Idx]; split <;> omega
  simp only [WasmLayout.fnTrampoline, WasmLayout.wordFnBase, hnbEq, hnwEq] at hk
  by_cases h0 : k < 5
  · match k with
    | 0 => exact depth0_fnMulhi.mono (by omega)
    | 1 => exact depth0_fnLdRom.mono (by omega)
    | 2 => exact depth0_fnLdRom8x8.mono (by omega)
    | 3 => exact depth1_fnLdRomSlice
    | 4 => exact depth1_fnLdRom8x8Slice
    | _ + 5 => omega
  by_cases h1 : k < 5 + Lyt.nb
  · have := (hb0 (k - 5) (by omega)).1.mono (b2 := 1) (by omega)
    simpa [Lyt, WasmLayout.fnLd8, show 5 + (k - 5) = k by omega] using this
  by_cases h2 : k < 5 + 2 * Lyt.nb
  · have := (hb0 (k - (5 + Lyt.nb)) (by omega)).2.1.mono (b2 := 1) (by omega)
    simpa [Lyt, WasmLayout.fnSt8, show 5 + Lyt.nb + (k - (5 + Lyt.nb)) = k by omega] using this
  by_cases h3 : k < 5 + 3 * Lyt.nb
  · have := (hb0 (k - (5 + 2 * Lyt.nb)) (by omega)).2.2.mono (b2 := 1) (by omega)
    simpa [Lyt, WasmLayout.fnLd8x8, show 5 + 2 * Lyt.nb + (k - (5 + 2 * Lyt.nb)) = k by omega] using this
  by_cases h4 : k < 5 + 3 * Lyt.nb + Lyt.nw
  · have := (hw0 (k - (5 + 3 * Lyt.nb)) (by omega)).1.mono (b2 := 1) (by omega)
    simpa [Lyt, WasmLayout.fnLd64, WasmLayout.wordFnBase, show 5 + 3 * Lyt.nb + (k - (5 + 3 * Lyt.nb)) = k by omega] using this
  by_cases h5 : k < 5 + 3 * Lyt.nb + 2 * Lyt.nw
  · have := (hw0 (k - (5 + 3 * Lyt.nb + Lyt.nw)) (by omega)).2.1.mono (b2 := 1) (by omega)
    simpa [Lyt, WasmLayout.fnSt64, WasmLayout.wordFnBase, show 5 + 3 * Lyt.nb + Lyt.nw + (k - (5 + 3 * Lyt.nb + Lyt.nw)) = k by omega] using this
  by_cases h6 : k < 5 + 3 * Lyt.nb + 3 * Lyt.nw
  · have := (hw0 (k - (5 + 3 * Lyt.nb + 2 * Lyt.nw)) (by omega)).2.2.1.mono (b2 := 1) (by omega)
    simpa [Lyt, WasmLayout.fnLd32, WasmLayout.wordFnBase, show 5 + 3 * Lyt.nb + 2 * Lyt.nw + (k - (5 + 3 * Lyt.nb + 2 * Lyt.nw)) = k by omega] using this
  by_cases h7 : k < 5 + 3 * Lyt.nb + 4 * Lyt.nw
  · have := (hw0 (k - (5 + 3 * Lyt.nb + 3 * Lyt.nw)) (by omega)).2.2.2.1.mono (b2 := 1) (by omega)
    simpa [Lyt, WasmLayout.fnSt32, WasmLayout.wordFnBase, show 5 + 3 * Lyt.nb + 3 * Lyt.nw + (k - (5 + 3 * Lyt.nb + 3 * Lyt.nw)) = k by omega] using this
  by_cases h8 : k < 5 + 3 * Lyt.nb + 5 * Lyt.nw
  · have := (hw0 (k - (5 + 3 * Lyt.nb + 4 * Lyt.nw)) (by omega)).2.2.2.2.1.mono (b2 := 1) (by omega)
    simpa [Lyt, WasmLayout.fnLd32h, WasmLayout.wordFnBase, show 5 + 3 * Lyt.nb + 4 * Lyt.nw + (k - (5 + 3 * Lyt.nb + 4 * Lyt.nw)) = k by omega] using this
  by_cases h9 : k < 5 + 3 * Lyt.nb + 6 * Lyt.nw
  · let j := k - (5 + 3 * Lyt.nb + 5 * Lyt.nw)
    have hj : j < Lyt.nw := by omega
    have hkeq : k = Lyt.fnLd64t j := by simp only [j, WasmLayout.fnLd64t, WasmLayout.wordFnBase]; omega
    rw [hkeq]
    refine ⟨Lyt.mkFnLd64t j, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnLd64t, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnLd64t Lyt hj
    · simp only [WasmLayout.mkFnLd64t]; peel_calls
      · exact (hw0 (Lyt.tier1Idx j) (htierLt j hj)).1
      · exact (hw0 j hj).1
  by_cases h10 : k < 5 + 3 * Lyt.nb + 7 * Lyt.nw
  · let j := k - (5 + 3 * Lyt.nb + 6 * Lyt.nw)
    have hj : j < Lyt.nw := by omega
    have hkeq : k = Lyt.fnSt64t j := by simp only [j, WasmLayout.fnSt64t, WasmLayout.wordFnBase]; omega
    rw [hkeq]
    refine ⟨Lyt.mkFnSt64t j, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnSt64t, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnSt64t Lyt hj
    · simp only [WasmLayout.mkFnSt64t]; peel_calls
      · exact (hw0 (Lyt.tier1Idx j) (htierLt j hj)).2.1
      · exact (hw0 j hj).2.1
  by_cases h11 : k < 5 + 3 * Lyt.nb + 8 * Lyt.nw
  · let j := k - (5 + 3 * Lyt.nb + 7 * Lyt.nw)
    have hj : j < Lyt.nw := by omega
    have hkeq : k = Lyt.fnLd32t j := by simp only [j, WasmLayout.fnLd32t, WasmLayout.wordFnBase]; omega
    rw [hkeq]
    refine ⟨Lyt.mkFnLd32t j, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnLd32t, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnLd32t Lyt hj
    · simp only [WasmLayout.mkFnLd32t]; peel_calls
      · exact (hw0 (Lyt.tier1Idx j) (htierLt j hj)).2.2.1
      · exact (hw0 j hj).2.2.1
  by_cases h12 : k < 5 + 3 * Lyt.nb + 9 * Lyt.nw
  · let j := k - (5 + 3 * Lyt.nb + 8 * Lyt.nw)
    have hj : j < Lyt.nw := by omega
    have hkeq : k = Lyt.fnSt32t j := by simp only [j, WasmLayout.fnSt32t, WasmLayout.wordFnBase]; omega
    rw [hkeq]
    refine ⟨Lyt.mkFnSt32t j, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnSt32t, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnSt32t Lyt hj
    · simp only [WasmLayout.mkFnSt32t]; peel_calls
      · exact (hw0 (Lyt.tier1Idx j) (htierLt j hj)).2.2.2.1
      · exact (hw0 j hj).2.2.2.1
  by_cases h13 : k < 5 + 3 * Lyt.nb + 10 * Lyt.nw
  · let j := k - (5 + 3 * Lyt.nb + 9 * Lyt.nw)
    have hj : j < Lyt.nw := by omega
    have hkeq : k = Lyt.fnLd32ht j := by simp only [j, WasmLayout.fnLd32ht, WasmLayout.wordFnBase]; omega
    rw [hkeq]
    refine ⟨Lyt.mkFnLd32ht j, ?_, ?_⟩
    · rw [checkerMod_helper (by simp only [WasmLayout.fnLd32ht, WasmLayout.helperCount, WasmLayout.wordFnBase, hnbEq, hnwEq]; omega)]
      exact helperFuncs_get_fnLd32ht Lyt hj
    · simp only [WasmLayout.mkFnLd32ht]; peel_calls
      · exact (hw0 (Lyt.tier1Idx j) (htierLt j hj)).2.2.2.2.1
      · exact (hw0 j hj).2.2.2.2.1
  by_cases h14 : k < 5 + 3 * Lyt.nb + 11 * Lyt.nw
  · have := (hw0 (k - (5 + 3 * Lyt.nb + 10 * Lyt.nw)) (by omega)).2.2.2.2.2.mono (b2 := 1) (by omega)
    simpa [Lyt, WasmLayout.fnLen64t, WasmLayout.wordFnBase,
      show 5 + 3 * Lyt.nb + 10 * Lyt.nw + (k - (5 + 3 * Lyt.nb + 10 * Lyt.nw)) = k by omega] using this
  · have hkeq : k = Lyt.fnStackGrow := by simp only [WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega
    rw [hkeq]; exact hsg0.mono (by omega)

/-! ## Expressions, conditions, and direct statements -/

private theorem compileExpr_callTargets {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {P : Nat → Prop} (hH : ∀ k < (driverLayout tab p cfg).fnTrampoline, P k) {nloc : Nat} :
    ∀ (e : L.Expr), exprWf tab nloc e = true →
      ∀ i ∈ compileExpr tab (driverLayout tab p cfg) e,
        instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i := by
  have hnb : (driverLayout tab p cfg).nb = tab.nb := rfl
  have hnw : (driverLayout tab p cfg).nw = tab.nw := rfl
  intro e
  induction e with
  | const _ | var _ | len8 _ | len64 _ | glob _ =>
    intro _; simp only [compileExpr]; peel_calls
  | bin op a b iha ihb =>
    intro hwf
    simp only [exprWf, Bool.and_eq_true] at hwf
    simp only [compileExpr]; peel_calls
    · exact iha hwf.1
    · exact ihb hwf.2
    · cases op <;> (simp only [compileBinOp]; peel_calls)
      exact hH _ (by simp only [WasmLayout.fnMulhi, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
  | cmpw c a b iha ihb =>
    intro hwf
    simp only [exprWf, Bool.and_eq_true] at hwf
    simp only [compileExpr]; peel_calls
    · exact iha hwf.1
    · exact ihb hwf.2
    · cases c <;> (simp only [compileCmp]; peel_calls)
  | ld8 a e ih =>
    intro hwf
    simp only [exprWf, Bool.and_eq_true] at hwf
    have hp8 : tab.pos8 a < (driverLayout tab p cfg).nb := by rw [hnb]; exact tab.pos8_lt hwf.1
    simp only [compileExpr]; peel_calls
    · exact ih hwf.2
    · exact hH _ (by simp only [WasmLayout.fnLd8, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
  | ld64 a e ih =>
    intro hwf
    simp only [exprWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < (driverLayout tab p cfg).nw := by
      have ⟨_, h2⟩ := tab.pos64_lt hwf.1; simp only [wordIdx, hnw]; omega
    simp only [compileExpr]; peel_calls
    · exact ih hwf.2
    · exact hH _ (by simp only [WasmLayout.fnLd64, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
  | ldc d e ih =>
    intro hwf
    simp only [exprWf, Bool.and_eq_true] at hwf
    simp only [compileExpr]; peel_calls
    · exact ih hwf.2
    · exact hH _ (by simp only [WasmLayout.fnLdRomSlice, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
  | ld64t a t e iht ihe =>
    intro hwf
    simp only [exprWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < (driverLayout tab p cfg).nw := by
      have ⟨_, h2⟩ := tab.pos64_lt (tab.adj64 a hwf.1.1).1; simp only [wordIdx, hnw]; omega
    simp only [compileExpr]; peel_calls
    · exact iht hwf.1.2
    · exact ihe hwf.2
    · exact hH _ (by simp only [WasmLayout.fnLd64t, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
  | len64t a t iht =>
    intro hwf
    simp only [exprWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < (driverLayout tab p cfg).nw := by
      have ⟨_, h2⟩ := tab.pos64_lt (tab.adj64 a hwf.1).1; simp only [wordIdx, hnw]; omega
    simp only [compileExpr]; peel_calls
    · exact iht hwf.2
    · exact hH _ (by simp only [WasmLayout.fnLen64t, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
  | ld8x8 src e ih =>
    intro hwf
    cases src with
    | arr a =>
      simp only [exprWf, bsrcWf, Bool.and_eq_true] at hwf
      have hp8 : tab.pos8 a < (driverLayout tab p cfg).nb := by rw [hnb]; exact tab.pos8_lt hwf.1
      simp only [compileExpr]; peel_calls
      · exact ih hwf.2
      · exact hH _ (by simp only [WasmLayout.fnLd8x8, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
    | rom d =>
      simp only [exprWf, Bool.and_eq_true] at hwf
      simp only [compileExpr]; peel_calls
      · exact ih hwf.2
      · exact hH _ (by simp only [WasmLayout.fnLdRom8x8Slice, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
  | ld32t a t e iht ihe =>
    intro hwf
    simp only [exprWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < (driverLayout tab p cfg).nw := by
      have ⟨_, h2⟩ := tab.pos64_lt (tier32Dom_dom0 hwf.1.1); simp only [wordIdx, hnw]; omega
    simp only [compileExpr]; peel_calls
    · exact iht hwf.1.2
    · exact ihe hwf.2
    · exact hH _ (by simp only [WasmLayout.fnLd32t, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
  | ld32h a t e hiFlag iht ihe =>
    intro hwf
    simp only [exprWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < (driverLayout tab p cfg).nw := by
      have ⟨_, h2⟩ := tab.pos64_lt (tab.adj64 a hwf.1.1).1; simp only [wordIdx, hnw]; omega
    simp only [compileExpr]; peel_calls
    · exact iht hwf.1.2
    · exact ihe hwf.2
    · exact hH _ (by simp only [WasmLayout.fnLd32ht, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)

private theorem compileCond_callTargets {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {P : Nat → Prop} (hH : ∀ k < (driverLayout tab p cfg).fnTrampoline, P k) {nloc : Nat} :
    ∀ (c : L.Cond), condWf tab nloc c = true →
      ∀ i ∈ compileCond tab (driverLayout tab p cfg) c,
        instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i := by
  intro c
  induction c with
  | cmp op a b =>
    intro hwf
    simp only [condWf, Bool.and_eq_true] at hwf
    simp only [compileCond]; peel_calls
    · exact compileExpr_callTargets hH a hwf.1
    · exact compileExpr_callTargets hH b hwf.2
    · cases op <;> (simp only [compileCmp]; peel_calls)
  | not c ih =>
    intro hwf
    simp only [compileCond]; peel_calls
    exact ih hwf
  | and a b iha ihb =>
    intro hwf
    simp only [condWf, Bool.and_eq_true] at hwf
    simp only [compileCond]; peel_calls
    · exact iha hwf.1
    · exact ihb hwf.2
  | or a b iha ihb =>
    intro hwf
    simp only [condWf, Bool.and_eq_true] at hwf
    simp only [compileCond]; peel_calls
    · exact iha hwf.1
    · exact ihb hwf.2

private theorem compileStmt_callTargets {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (htree : fnIdxTree p = some fnTree) (rank : Array Nat)
    {P : Nat → Prop} (hH : ∀ k < (driverLayout tab p cfg).fnTrampoline, P k)
    (hCall : ∀ idx < p.length, 0 < rank.getD idx 0 → P ((driverLayout tab p cfg).fnOfL idx))
    {nloc : Nat} (s : L.Stmt) (brk : Option Nat)
    (hwf : stmtWf tab fnTree (progParamArity p) nloc s = true)
    (hdir : stmtOnlyDirect fnTree rank s = true) :
    ∀ i ∈ compileStmt tab (driverLayout tab p cfg) fnTree nloc brk s,
      instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i := by
  have hnb : (driverLayout tab p cfg).nb = tab.nb := rfl
  have hnw : (driverLayout tab p cfg).nw = tab.nw := rfl
  induction s generalizing brk with
  | skip => simp only [compileStmt]; peel_calls
  | set x e =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    simp only [compileStmt]; peel_calls
    exact compileExpr_callTargets hH e hwf.2
  | st8 a idx e =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    have hp8 : tab.pos8 a < (driverLayout tab p cfg).nb := by rw [hnb]; exact tab.pos8_lt hwf.1.1
    simp only [compileStmt]; peel_calls
    · exact compileExpr_callTargets hH idx hwf.1.2
    · exact compileExpr_callTargets hH e hwf.2
    · exact hH _ (by simp only [WasmLayout.fnSt8, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
  | st64 a idx e =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < (driverLayout tab p cfg).nw := by
      have ⟨_, h2⟩ := tab.pos64_lt hwf.1.1; simp only [wordIdx, hnw]; omega
    simp only [compileStmt]; peel_calls
    · exact compileExpr_callTargets hH idx hwf.1.2
    · exact compileExpr_callTargets hH e hwf.2
    · exact hH _ (by simp only [WasmLayout.fnSt64, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
  | st64t a t idx e =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < (driverLayout tab p cfg).nw := by
      have ⟨_, h2⟩ := tab.pos64_lt (tab.adj64 a hwf.1.1.1).1; simp only [wordIdx, hnw]; omega
    simp only [compileStmt]; peel_calls
    · exact compileExpr_callTargets hH t hwf.1.1.2
    · exact compileExpr_callTargets hH idx hwf.1.2
    · exact compileExpr_callTargets hH e hwf.2
    · exact hH _ (by simp only [WasmLayout.fnSt64t, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
  | st32t a t idx e =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < (driverLayout tab p cfg).nw := by
      have ⟨_, h2⟩ := tab.pos64_lt (tier32Dom_dom0 hwf.1.1.1); simp only [wordIdx, hnw]; omega
    simp only [compileStmt]; peel_calls
    · exact compileExpr_callTargets hH t hwf.1.1.2
    · exact compileExpr_callTargets hH idx hwf.1.2
    · exact compileExpr_callTargets hH e hwf.2
    · exact hH _ (by simp only [WasmLayout.fnSt32t, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
  | gset g e =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    simp only [compileStmt]; peel_calls
    exact compileExpr_callTargets hH e hwf.2
  | seq s1 s2 ih1 ih2 =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    simp only [stmtOnlyDirect, Bool.and_eq_true] at hdir
    exact allCallTargets_append (ih1 brk hwf.1 hdir.1) (ih2 brk hwf.2 hdir.2)
  | ite c s1 s2 ih1 ih2 =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    simp only [stmtOnlyDirect, Bool.and_eq_true] at hdir
    simp only [compileStmt]; peel_calls
    · exact compileCond_callTargets hH c hwf.1.1
    · exact ih1 _ hwf.1.2 hdir.1
    · exact ih2 _ hwf.2 hdir.2
  | «while» c body ih =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    simp only [stmtOnlyDirect] at hdir
    simp only [compileStmt]; peel_calls
    · exact compileCond_callTargets hH c hwf.1
    · exact ih (some 1) hwf.2 hdir
  | brk =>
    cases brk with
    | some _ => simp only [compileStmt]; peel_calls
    | none =>
      simp only [compileStmt, zeroResFrom]; peel_calls
      refine allCallTargets_flatMap fun _ _ => by peel_calls
  | ret es =>
    simp only [stmtWf, Bool.and_eq_true, List.all_eq_true] at hwf
    simp only [compileStmt, zeroResFrom]; peel_calls
    · exact allCallTargets_flatMap fun e he => compileExpr_callTargets hH e (hwf.2 e he)
    · intro i hi; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hi; unfold instrAllCallTargets; exact trivial
    · intro i hi; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; unfold instrAllCallTargets; exact trivial
    · exact allCallTargets_flatMap fun _ _ => by peel_calls
  | abort e =>
    simp only [stmtWf] at hwf
    simp only [compileStmt]; peel_calls
    exact compileExpr_callTargets hH e hwf
  | call xs f args =>
    simp only [stmtWf, Bool.and_eq_true, List.all_eq_true] at hwf
    simp only [stmtOnlyDirect] at hdir
    cases hf : fnTree.find (L.nameCode f) with
    | none => rw [hf] at hdir; cases hdir
    | some idx =>
      rw [hf, decide_eq_true_eq] at hdir
      obtain ⟨_, hgetP, _, _⟩ := fnTree_find_spec htree hf
      have hidxLt : idx < p.length := (List.getElem?_eq_some_iff.mp hgetP).1
      simp only [compileStmt, hf]; peel_calls
      · exact allCallTargets_flatMap fun e he => compileExpr_callTargets hH e (hwf.1.2 e he)
      · exact hCall idx hidxLt hdir
      · exact allCallTargets_flatMap fun _ _ => by split <;> peel_calls
  | copy64 d di s si n =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    have hwa : ∀ (w : L.WArr) (sL : Nat), warrWf tab nloc w = true →
        (∀ i ∈ emitWArrTier tab (driverLayout tab p cfg) w,
          instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i) ∧
        (∀ i ∈ emitWArrLen tab (driverLayout tab p cfg) w sL,
          instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i) ∧
        (∀ (idI : List Instr), (∀ i ∈ idI, instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i) →
          ∀ i ∈ emitWArrLd tab (driverLayout tab p cfg) w sL idI,
            instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i) ∧
        (∀ (idI vI : List Instr),
          (∀ i ∈ idI, instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i) →
          (∀ i ∈ vI, instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i) →
          ∀ i ∈ emitWArrSt tab (driverLayout tab p cfg) w sL idI vI,
            instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i) := by
      intro w sL hw
      cases w with
      | plain a =>
        have hp64 : wordIdx tab ↑a < (driverLayout tab p cfg).nw := by
          have ⟨_, h2⟩ := tab.pos64_lt hw; simp only [wordIdx, hnw]; omega
        refine ⟨by simp only [emitWArrTier]; peel_calls,
          by simp only [emitWArrLen]; peel_calls,
          fun idI hid => by
            simp only [emitWArrLd]; peel_calls
            · exact hid
            · exact hH _ (by simp only [WasmLayout.fnLd64, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega),
          fun idI vI hid hv => by
            simp only [emitWArrSt]; peel_calls
            · exact hid
            · exact hv
            · exact hH _ (by simp only [WasmLayout.fnSt64, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)⟩
      | tier a t =>
        simp only [warrWf, Bool.and_eq_true] at hw
        have hp64 : wordIdx tab ↑a < (driverLayout tab p cfg).nw := by
          have ⟨_, h2⟩ := tab.pos64_lt (tab.adj64 a hw.1).1; simp only [wordIdx, hnw]; omega
        refine ⟨by simp only [emitWArrTier]; exact compileExpr_callTargets hH t hw.2,
          by simp only [emitWArrLen]; peel_calls
             exact hH _ (by simp only [WasmLayout.fnLen64t, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega),
          fun idI hid => by
            simp only [emitWArrLd]; peel_calls
            · exact hid
            · exact hH _ (by simp only [WasmLayout.fnLd64t, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega),
          fun idI vI hid hv => by
            simp only [emitWArrSt]; peel_calls
            · exact hid
            · exact hv
            · exact hH _ (by simp only [WasmLayout.fnSt64t, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)⟩
    have hd := hwa d nloc hwf.1.1.1.1
    have hs := hwa s (nloc + 2) hwf.1.1.2
    simp only [compileStmt, emitSliceCheck]; peel_calls
    · exact hd.1
    · exact compileExpr_callTargets hH di hwf.1.1.1.2
    · exact hs.1
    · exact compileExpr_callTargets hH si hwf.1.2
    · exact compileExpr_callTargets hH n hwf.2
    · exact hd.2.1
    · exact hs.2.1
    · exact hd.2.2.2 _ _ (by peel_calls) (hs.2.2.1 _ (by peel_calls))
  | copy8w d di s si n =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    have hwa : ∀ (w : L.WArr) (sL : Nat), warrWf tab nloc w = true →
        (∀ i ∈ emitWArrTier tab (driverLayout tab p cfg) w,
          instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i) ∧
        (∀ i ∈ emitWArrLen tab (driverLayout tab p cfg) w sL,
          instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i) ∧
        (∀ (idI vI : List Instr),
          (∀ i ∈ idI, instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i) →
          (∀ i ∈ vI, instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i) →
          ∀ i ∈ emitWArrSt tab (driverLayout tab p cfg) w sL idI vI,
            instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i) := by
      intro w sL hw
      cases w with
      | plain a =>
        have hp64 : wordIdx tab ↑a < (driverLayout tab p cfg).nw := by
          have ⟨_, h2⟩ := tab.pos64_lt hw; simp only [wordIdx, hnw]; omega
        refine ⟨by simp only [emitWArrTier]; peel_calls,
          by simp only [emitWArrLen]; peel_calls,
          fun idI vI hid hv => by
            simp only [emitWArrSt]; peel_calls
            · exact hid
            · exact hv
            · exact hH _ (by simp only [WasmLayout.fnSt64, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)⟩
      | tier a t =>
        simp only [warrWf, Bool.and_eq_true] at hw
        have hp64 : wordIdx tab ↑a < (driverLayout tab p cfg).nw := by
          have ⟨_, h2⟩ := tab.pos64_lt (tab.adj64 a hw.1).1; simp only [wordIdx, hnw]; omega
        refine ⟨by simp only [emitWArrTier]; exact compileExpr_callTargets hH t hw.2,
          by simp only [emitWArrLen]; peel_calls
             exact hH _ (by simp only [WasmLayout.fnLen64t, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega),
          fun idI vI hid hv => by
            simp only [emitWArrSt]; peel_calls
            · exact hid
            · exact hv
            · exact hH _ (by simp only [WasmLayout.fnSt64t, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)⟩
    have hbsrc : ∀ (idI : List Instr),
        (∀ i ∈ idI, instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i) →
        ∀ i ∈ emitBSrcLd tab (driverLayout tab p cfg) s idI,
          instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i := by
      intro idI hid
      cases s with
      | arr a =>
        have hp8 : tab.pos8 a < (driverLayout tab p cfg).nb := by rw [hnb]; exact tab.pos8_lt hwf.1.1.2
        simp only [emitBSrcLd]; peel_calls
        · exact hid
        · exact hH _ (by simp only [WasmLayout.fnLd8, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
      | rom d =>
        simp only [emitBSrcLd]; peel_calls
        · exact hid
        · exact hH _ (by simp only [WasmLayout.fnLdRomSlice, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
    have hd := hwa d nloc hwf.1.1.1.1
    simp only [compileStmt, emitSliceCheck]; peel_calls
    · exact hd.1
    · exact compileExpr_callTargets hH di hwf.1.1.1.2
    · exact compileExpr_callTargets hH si hwf.1.2
    · exact compileExpr_callTargets hH n hwf.2
    · exact hd.2.1
    · cases s <;> (simp only [emitBSrcLen]; peel_calls)
    · exact hd.2.2 _ _ (by peel_calls) (hbsrc _ (by peel_calls))
  | scan8 x s idx e c =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    have hbsrc : ∀ (idI : List Instr),
        (∀ i ∈ idI, instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i) →
        ∀ i ∈ emitBSrcLd tab (driverLayout tab p cfg) s idI,
          instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i := by
      intro idI hid
      cases s with
      | arr a =>
        have hp8 : tab.pos8 a < (driverLayout tab p cfg).nb := by rw [hnb]; exact tab.pos8_lt hwf.1.1.1.1.2
        simp only [emitBSrcLd]; peel_calls
        · exact hid
        · exact hH _ (by simp only [WasmLayout.fnLd8, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
      | rom d =>
        simp only [emitBSrcLd]; peel_calls
        · exact hid
        · exact hH _ (by simp only [WasmLayout.fnLdRomSlice, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)
    simp only [compileStmt]; peel_calls
    · exact compileExpr_callTargets hH idx hwf.1.1.1.2
    · exact compileExpr_callTargets hH e hwf.1.1.2
    · cases s <;> (simp only [emitBSrcLen]; peel_calls)
    · exact hbsrc _ (by peel_calls)
    · exact hH _ (by simp only [WasmLayout.fnLdRomSlice, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]; omega)

/-! ## Direct L functions (`rank = r > 0` ⇒ depth `≤ r + 1 ≤ maxDirectRank + 1`) -/

private theorem compileStmt_callsBelow_targets {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (htree : fnIdxTree p = some fnTree)
    {bound : Nat} {P : Nat → Prop} (hH : ∀ k < (driverLayout tab p cfg).fnTrampoline, P k)
    (hCall : ∀ idx < p.length, 0 < cfg.directRank.getD idx 0 → cfg.directRank.getD idx 0 ≤ bound →
      P ((driverLayout tab p cfg).fnOfL idx))
    {nloc : Nat} (s : L.Stmt) (brk : Option Nat)
    (hwf : stmtWf tab fnTree (progParamArity p) nloc s = true)
    (hcb : stmtCallsBelow fnTree cfg.directRank bound s = true) :
    ∀ i ∈ compileStmt tab (driverLayout tab p cfg) fnTree nloc brk s,
      instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i := by
  induction s generalizing brk with
  | seq s1 s2 ih1 ih2 =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    simp only [stmtCallsBelow, Bool.and_eq_true] at hcb
    exact allCallTargets_append (ih1 brk hwf.1 hcb.1) (ih2 brk hwf.2 hcb.2)
  | ite c s1 s2 ih1 ih2 =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    simp only [stmtCallsBelow, Bool.and_eq_true] at hcb
    simp only [compileStmt]; peel_calls
    · exact compileCond_callTargets hH c hwf.1.1
    · exact ih1 _ hwf.1.2 hcb.1
    · exact ih2 _ hwf.2 hcb.2
  | «while» c body ih =>
    simp only [stmtWf, Bool.and_eq_true] at hwf
    simp only [stmtCallsBelow] at hcb
    simp only [compileStmt]; peel_calls
    · exact compileCond_callTargets hH c hwf.1
    · exact ih (some 1) hwf.2 hcb
  | call xs f args =>
    simp only [stmtWf, Bool.and_eq_true, List.all_eq_true] at hwf
    simp only [stmtCallsBelow] at hcb
    cases hf : fnTree.find (L.nameCode f) with
    | none => rw [hf] at hcb; cases hcb
    | some idx =>
      rw [hf, decide_eq_true_eq] at hcb
      obtain ⟨_, hgetP, _, _⟩ := fnTree_find_spec htree hf
      have hidxLt : idx < p.length := (List.getElem?_eq_some_iff.mp hgetP).1
      simp only [compileStmt, hf]; peel_calls
      · exact allCallTargets_flatMap fun e he => compileExpr_callTargets hH e (hwf.1.2 e he)
      · exact hCall idx hidxLt hcb.1 hcb.2
      · exact allCallTargets_flatMap fun _ _ => by split <;> peel_calls
  | skip | set _ _ | st8 _ _ _ | st64 _ _ _ | st64t _ _ _ _ | st32t _ _ _ _ | gset _ _
  | brk | ret _ | abort _ | copy64 _ _ _ _ _ | copy8w _ _ _ _ _ | scan8 _ _ _ _ _ =>
    exact compileStmt_callTargets htree #[] hH (fun _ _ h => by simp at h) _ brk hwf rfl

theorem directFn_callDepth {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p)
    (hrank : directRankWf p fnTree cfg.directRank maxDirectRank = true) :
    ∀ (r : Nat) (idx : Nat), idx < p.length →
      0 < cfg.directRank.getD idx 0 → cfg.directRank.getD idx 0 ≤ r →
      HasMaxCallDepth (compileCheckerModule tab fnTree p cfg) (r + 1) ((driverLayout tab p cfg).fnOfL idx) := by
  intro r
  induction r with
  | zero => intro _ _ hpos hle; omega
  | succ r ih =>
    intro idx hlt hpos hle
    obtain ⟨⟨f, fd⟩, hget⟩ : ∃ x, p[idx]? = some x := Option.isSome_iff_exists.mp (by simp [hlt])
    have hmem : (f, fd) ∈ p := List.mem_of_getElem? hget
    have hfdWf := hp.allFns f fd hmem
    simp only [fnWf, Bool.and_eq_true] at hfdWf
    have hrankIdx : fnDirectRankWf fnTree cfg.directRank maxDirectRank idx fd = true := by
      simp only [directRankWf, List.all_eq_true] at hrank
      have hgetZ : (p.zipIdx)[idx]? = some ((f, fd), idx) := by simp [List.getElem?_zipIdx, hget]
      exact hrank ((f, fd), idx) (List.mem_of_getElem? hgetZ)
    simp only [fnDirectRankWf, beq_iff_eq, show cfg.directRank.getD idx 0 ≠ 0 by omega,
      ↓reduceIte, Bool.and_eq_true] at hrankIdx
    let Lyt := driverLayout tab p cfg
    refine ⟨compileFn tab Lyt fnTree fd, ?_, ?_⟩
    · rw [checkerMod_userFn hlt, hget]; simp only [Option.map_some, compileOneFn, hpos, ↓reduceIte]; rfl
    · simp only [compileFn, zeroResFrom]; peel_calls
      · exact compileStmt_callsBelow_targets hp.treeEq
          (fun k hk => (helper_lt_trampoline_depth1 hk).mono (by omega))
          (fun j hjLt hjPos hjLe => ih j hjLt hjPos (by omega))
          fd.body none hfdWf.2 hrankIdx.2
      · exact allCallTargets_flatMap fun _ _ => by peel_calls

/-! ## Trampoline CFG functions (`rank = 0` ⇒ depth `≤ maxDirectRank + 2`) -/

private theorem mem_fst_of_mem_zipIdx {α : Type} {xs : List α} {p : α × Nat} (h : p ∈ xs.zipIdx) :
    p.1 ∈ xs := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h
  simp only [List.getElem_zipIdx] at heq
  rw [← heq]
  exact List.getElem_mem _

private theorem lowerStmtToCfg_blocks_ok {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {nloc : Nat} (s : L.Stmt) (nextPC : Nat) (brkPC : Option Nat) (blocks : Array CfgBlock)
    (hwf : stmtWf tab fnTree (progParamArity p) nloc s = true)
    (hprev : ∀ blk ∈ blocks.toList,
      match blk with
      | .atom s' _ _ => stmtWf tab fnTree (progParamArity p) nloc s' = true ∧ stmtOnlyDirect fnTree cfg.directRank s' = true
      | .branch c _ _ => condWf tab nloc c = true
      | .call _ _ args _ => args.all (exprWf tab nloc) = true
      | _ => True) :
    ∀ blk ∈ (lowerStmtToCfg fnTree (progNLocals p) cfg.directRank nextPC brkPC s blocks).2.toList,
      match blk with
      | .atom s' _ _ => stmtWf tab fnTree (progParamArity p) nloc s' = true ∧ stmtOnlyDirect fnTree cfg.directRank s' = true
      | .branch c _ _ => condWf tab nloc c = true
      | .call _ _ args _ => args.all (exprWf tab nloc) = true
      | _ => True := by
  induction s generalizing nextPC brkPC blocks with
  | seq s1 s2 ih1 ih2 =>
    unfold lowerStmtToCfg
    split
    · rename_i hdir
      intro blk hblk
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hblk
      rcases hblk with h | rfl
      · exact hprev blk h
      · exact ⟨hwf, hdir⟩
    · simp only [stmtWf, Bool.and_eq_true] at hwf
      exact ih1 _ brkPC _ hwf.1 (ih2 nextPC brkPC blocks hwf.2 hprev)
  | ite c s1 s2 ih1 ih2 =>
    unfold lowerStmtToCfg
    split
    · rename_i hdir
      intro blk hblk
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hblk
      rcases hblk with h | rfl
      · exact hprev blk h
      · exact ⟨hwf, hdir⟩
    · simp only [stmtWf, Bool.and_eq_true] at hwf
      have hb1 := ih1 nextPC brkPC blocks hwf.1.2 hprev
      have hb2 := ih2 nextPC brkPC _ hwf.2 hb1
      intro blk hblk
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hblk
      rcases hblk with h | rfl
      · exact hb2 blk h
      · exact hwf.1.1
  | «while» c body ih =>
    unfold lowerStmtToCfg
    split
    · rename_i hdir
      intro blk hblk
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hblk
      rcases hblk with h | rfl
      · exact hprev blk h
      · exact ⟨hwf, hdir⟩
    · simp only [stmtWf, Bool.and_eq_true] at hwf
      have hb1 : ∀ blk ∈ ((blocks.push .exit).push (.whileTick blocks.size)).toList,
          match blk with
          | .atom s' _ _ => stmtWf tab fnTree (progParamArity p) nloc s' = true ∧ stmtOnlyDirect fnTree cfg.directRank s' = true
          | .branch c _ _ => condWf tab nloc c = true
          | .call _ _ args _ => args.all (exprWf tab nloc) = true
          | _ => True := by
        intro blk hblk
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hblk
        rcases hblk with (h | rfl) | rfl
        · exact hprev blk h
        · trivial
        · trivial
      have hb2 := ih (blocks.push .exit).size (some nextPC) ((blocks.push .exit).push (.whileTick blocks.size)) hwf.2 hb1
      intro blk hblk
      have hmem := Array.mem_toList_iff.mp hblk
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hmem
      simp only [Array.size_setIfInBounds] at hi
      by_cases hidx : i = blocks.size
      · by_cases hlt : blocks.size < (lowerStmtToCfg fnTree (progNLocals p) cfg.directRank (blocks.push .exit).size (some nextPC) body ((blocks.push .exit).push (.whileTick blocks.size))).2.size
        · simp only [Array.setIfInBounds, hlt, ↓reduceDIte, hidx, Array.getElem_set_self]
          exact hwf.1
        · simp only [Array.setIfInBounds, hlt, ↓reduceDIte]
          exact hb2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
      · by_cases hlt : blocks.size < (lowerStmtToCfg fnTree (progNLocals p) cfg.directRank (blocks.push .exit).size (some nextPC) body ((blocks.push .exit).push (.whileTick blocks.size))).2.size
        · simp only [Array.setIfInBounds, hlt, ↓reduceDIte]
          rw [Array.getElem_set_ne hlt hi (Ne.symm hidx)]
          exact hb2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
        · simp only [Array.setIfInBounds, hlt, ↓reduceDIte]
          exact hb2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  | call xs f args =>
    unfold lowerStmtToCfg
    split
    · rename_i hdir
      intro blk hblk
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hblk
      rcases hblk with h | rfl
      · exact hprev blk h
      · exact ⟨hwf, hdir⟩
    · simp only [stmtWf, Bool.and_eq_true] at hwf
      cases hf : fnTree.find (L.nameCode f) with
      | none => rw [hf] at hwf; simp at hwf
      | some idx =>
        intro blk hblk
        simp only [hf, Array.toList_push, List.mem_append, List.mem_singleton] at hblk
        rcases hblk with (h | rfl) | rfl
        · exact hprev blk h
        · trivial
        · exact hwf.1.2
  | skip | set _ _ | st8 _ _ _ | st64 _ _ _ | st64t _ _ _ _ | st32t _ _ _ _ | gset _ _
  | brk | ret _ | abort _ | copy64 _ _ _ _ _ | copy8w _ _ _ _ _ | scan8 _ _ _ _ _ =>
    unfold lowerStmtToCfg
    split
    · rename_i hdir
      intro blk hblk
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hblk
      rcases hblk with h | rfl
      · exact hprev blk h
      · exact ⟨hwf, hdir⟩
    · rename_i hnd; simp [stmtOnlyDirect] at hnd

private theorem emitLoadLocals_noCalls {mod : Module} {P : Nat → Prop} (Lyt : WasmLayout) (fpLoc count : Nat) :
    ∀ i ∈ emitLoadLocals Lyt fpLoc count, instrAllCallTargets mod P i := by
  unfold emitLoadLocals
  split
  · exact allCallTargets_nil
  · peel_calls; exact allCallTargets_flatMap fun _ _ => by peel_calls

private theorem emitSpillLocals_noCalls {mod : Module} {P : Nat → Prop} (Lyt : WasmLayout) (fpLoc count : Nat) :
    ∀ i ∈ emitSpillLocals Lyt fpLoc count, instrAllCallTargets mod P i := by
  unfold emitSpillLocals
  split
  · exact allCallTargets_nil
  · peel_calls; exact allCallTargets_flatMap fun _ _ => by peel_calls

private theorem compileCfgBlock_callTargets {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (htree : fnIdxTree p = some fnTree)
    {P : Nat → Prop} (hH : ∀ k < (driverLayout tab p cfg).fnTrampoline, P k)
    (hCall : ∀ idx < p.length, 0 < cfg.directRank.getD idx 0 → P ((driverLayout tab p cfg).fnOfL idx))
    {selfIdx sBase depth : Nat} (blk : CfgBlock)
    (hblk : match blk with
      | .atom s' _ _ => stmtWf tab fnTree (progParamArity p) sBase s' = true ∧ stmtOnlyDirect fnTree cfg.directRank s' = true
      | .branch c _ _ => condWf tab sBase c = true
      | .call _ _ args _ => args.all (exprWf tab sBase) = true
      | _ => True) :
    ∀ i ∈ compileCfgBlock tab (driverLayout tab p cfg) fnTree selfIdx sBase depth blk,
      instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i := by
  cases blk with
  | atom s nextPC brkPC =>
    cases brkPC with
    | none =>
      simp only [compileCfgBlock]; peel_calls
      exact compileStmt_callTargets htree cfg.directRank hH hCall s none hblk.1 hblk.2
    | some _ =>
      simp only [compileCfgBlock]; peel_calls
      exact compileStmt_callTargets htree cfg.directRank hH hCall s (some 0) hblk.1 hblk.2
  | branch c _ _ =>
    simp only [compileCfgBlock]; peel_calls
    exact compileCond_callTargets hH c hblk
  | whileTick _ =>
    simp only [compileCfgBlock]; peel_calls
  | call _ _ args _ =>
    simp only [List.all_eq_true] at hblk
    simp only [compileCfgBlock]; peel_calls
    · exact hH _ (by simp [WasmLayout.fnStackGrow, WasmLayout.fnTrampoline])
    · refine allCallTargets_flatMap fun pair hpair => ?_
      have he : pair.1 ∈ args := mem_fst_of_mem_zipIdx hpair
      peel_calls
      exact compileExpr_callTargets hH pair.1 (hblk pair.1 he)
  | recv _ _ =>
    simp only [compileCfgBlock]; peel_calls
    exact allCallTargets_flatMap fun _ _ => by split <;> peel_calls
  | exit =>
    simp only [compileCfgBlock, zeroResFrom]; peel_calls
    exact allCallTargets_flatMap fun _ _ => by peel_calls

private theorem compileCfgDispatch_callTargets {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (htree : fnIdxTree p = some fnTree)
    {P : Nat → Prop} (hH : ∀ k < (driverLayout tab p cfg).fnTrampoline, P k)
    (hCall : ∀ idx < p.length, 0 < cfg.directRank.getD idx 0 → P ((driverLayout tab p cfg).fnOfL idx))
    {selfIdx sBase : Nat} (blocks : Array CfgBlock)
    (hblks : ∀ blk ∈ blocks.toList,
      match blk with
      | .atom s' _ _ => stmtWf tab fnTree (progParamArity p) sBase s' = true ∧ stmtOnlyDirect fnTree cfg.directRank s' = true
      | .branch c _ _ => condWf tab sBase c = true
      | .call _ _ args _ => args.all (exprWf tab sBase) = true
      | _ => True)
    (lo hi depth : Nat) :
    ∀ i ∈ compileCfgDispatch tab (driverLayout tab p cfg) fnTree selfIdx sBase blocks lo hi depth,
      instrAllCallTargets (compileCheckerModule tab fnTree p cfg) P i := by
  unfold compileCfgDispatch
  split
  · cases hget : blocks[lo]? with
    | none => peel_calls
    | some blk =>
      exact compileCfgBlock_callTargets htree hH hCall blk
        (hblks blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget)))
  · peel_calls
    · exact compileCfgDispatch_callTargets htree hH hCall blocks hblks lo (lo + (hi - lo) / 2) (depth + 1)
    · exact compileCfgDispatch_callTargets htree hH hCall blocks hblks (lo + (hi - lo) / 2) hi (depth + 1)
termination_by hi - lo
decreasing_by all_goals omega

/-- Every L function (whether direct or trampoline CFG) has static Wasm call depth `≤ maxDirectRank + 2` (= 15). -/
theorem userFn_callDepth {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p)
    (hrank : directRankWf p fnTree cfg.directRank maxDirectRank = true)
    {idx : Nat} (hlt : idx < p.length) :
    HasMaxCallDepth (compileCheckerModule tab fnTree p cfg) (maxDirectRank + 2)
      ((driverLayout tab p cfg).fnOfL idx) := by
  have hrankAll := hrank
  simp only [directRankWf, List.all_eq_true] at hrankAll
  obtain ⟨⟨f, fd⟩, hget⟩ : ∃ x, p[idx]? = some x := Option.isSome_iff_exists.mp (by simp [hlt])
  have hmem : (f, fd) ∈ p := List.mem_of_getElem? hget
  have hfdWf := hp.allFns f fd hmem
  simp only [fnWf, Bool.and_eq_true] at hfdWf
  have hgetZ : (p.zipIdx)[idx]? = some ((f, fd), idx) := by simp [List.getElem?_zipIdx, hget]
  have hrIdx := hrankAll ((f, fd), idx) (List.mem_of_getElem? hgetZ)
  by_cases hdir : 0 < cfg.directRank.getD idx 0
  · simp only [fnDirectRankWf, beq_iff_eq, show cfg.directRank.getD idx 0 ≠ 0 by omega,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrIdx
    exact (directFn_callDepth hp hrank maxDirectRank idx hlt hdir hrIdx.1).mono (by omega)
  · have hzero : cfg.directRank.getD idx 0 = 0 := by omega
    let Lyt := driverLayout tab p cfg
    refine ⟨compileCfgFn tab Lyt fnTree (progNLocals p) cfg.directRank idx fd, ?_, ?_⟩
    · rw [checkerMod_userFn hlt, hget]
      simp only [Option.map_some, compileOneFn, hzero, Nat.lt_irrefl, ↓reduceIte]; rfl
    · simp only [compileCfgFn]
      have hblks := lowerStmtToCfg_blocks_ok (tab := tab) (fnTree := fnTree) (p := p) (cfg := cfg)
        fd.body 0 none #[.exit] hfdWf.2 (fun blk hblk => by
          have : blk = .exit := by simpa using hblk
          subst this; trivial)
      have hH : ∀ k < Lyt.fnTrampoline, HasMaxCallDepth (compileCheckerModule tab fnTree p cfg) (maxDirectRank + 1) k :=
        fun k hk => (helper_lt_trampoline_depth1 hk).mono (by omega)
      have hCall : ∀ j < p.length, 0 < cfg.directRank.getD j 0 →
          HasMaxCallDepth (compileCheckerModule tab fnTree p cfg) (maxDirectRank + 1) (Lyt.fnOfL j) := by
        intro j hjLt hjPos
        obtain ⟨⟨fj, fdj⟩, hgetj⟩ : ∃ x, p[j]? = some x := Option.isSome_iff_exists.mp (by simp [hjLt])
        have hgetZj : (p.zipIdx)[j]? = some ((fj, fdj), j) := by simp [List.getElem?_zipIdx, hgetj]
        have hrj := hrankAll ((fj, fdj), j) (List.mem_of_getElem? hgetZj)
        simp only [fnDirectRankWf, beq_iff_eq, show cfg.directRank.getD j 0 ≠ 0 by omega,
          ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrj
        exact directFn_callDepth hp hrank maxDirectRank j hjLt hjPos hrj.1
      peel_calls
      · exact emitLoadLocals_noCalls Lyt _ _
      · exact emitLoadLocals_noCalls Lyt _ _
      · exact compileCfgDispatch_callTargets hp.treeEq hH hCall _ hblks 0 _ 0
      · exact emitSpillLocals_noCalls Lyt _ _

/-! ## `fnTrampoline` (depth `≤ maxDirectRank + 3` = 16) and exported driver entries (`≤ maxDirectRank + 4` = 17) -/

/-- `fnTrampoline` has statically bounded Wasm call depth `≤ maxDirectRank + 3` (= 16),
    covering BOTH its `.call fnStackGrow` and its `.call_indirect (tyVoid 0) 0` over
    every function placed in `table 0` by `mod.elems`. -/
theorem trampoline_callDepth {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p)
    (hrank : directRankWf p fnTree cfg.directRank maxDirectRank = true) :
    HasMaxCallDepth (compileCheckerModule tab fnTree p cfg) (maxDirectRank + 3)
      (driverLayout tab p cfg).fnTrampoline := by
  let Lyt := driverLayout tab p cfg
  let mod := compileCheckerModule tab fnTree p cfg
  have hlt : Lyt.fnTrampoline < Lyt.helperCount := by
    simp [Lyt, WasmLayout.fnTrampoline, WasmLayout.helperCount]
  have hgetTramp : mod.funcs[Lyt.fnTrampoline]? = some Lyt.mkFnTrampoline := by
    rw [checkerMod_helper hlt]
    exact helperFuncs_get_fnTrampoline Lyt
  have hsg : HasMaxCallDepth mod (maxDirectRank + 2) Lyt.fnStackGrow :=
    (helper_lt_trampoline_depth1 (by simp [Lyt, WasmLayout.fnStackGrow, WasmLayout.fnTrampoline])).mono (by omega)
  have hind : instrAllCallTargets mod (HasMaxCallDepth mod (maxDirectRank + 2))
      (.call_indirect (Lyt.tyVoid 0) 0) := by
    unfold instrAllCallTargets
    refine ⟨by simp [mod, compileCheckerModule, WasmLayout.tableSection], ?_⟩
    intro seg hseg _ fnIdx hfn
    simp only [mod, compileCheckerModule, WasmLayout.elemSection, List.mem_singleton] at hseg
    subst hseg
    simp only [List.mem_map, List.mem_range] at hfn
    obtain ⟨idx, hidxLt, rfl⟩ := hfn
    exact userFn_callDepth hp hrank hidxLt
  refine ⟨Lyt.mkFnTrampoline, hgetTramp, ?_⟩
  simp only [WasmLayout.mkFnTrampoline]; peel_calls
  · exact hsg
  · exact hind

/-- Every exported function in `compileCheckerModule` (`ca_start`, `ca_start_c`,
    `ca_start_a`, `ca_start_ac`, `ca_check_b`) has statically bounded host Wasm call-stack
    depth `≤ maxDirectRank + 4` (= 17 nested calls, i.e. at most 18 host frames including entry)
    across BOTH `.call` and `.call_indirect`. -/
theorem compileCheckerModule_bounded_call_depth {tab : L.Tab} {fnTree : L.NTree}
    {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p)
    (hrank : directRankWf p fnTree cfg.directRank maxDirectRank = true)
    (hout : tab.dom64 ↑cfg.outArr = true)
    (hhdrf : tab.dom64 ↑cfg.hdrfArr = true)
    (hfrozen : ∀ s ∈ cfg.frozenIds, tab.dom64 s = true) :
    let mod := compileCheckerModule tab fnTree p cfg
    ∀ exp ∈ mod.exports, ∀ idx, exp.desc = .func idx →
      HasMaxCallDepth mod (maxDirectRank + 4) idx := by
  intro mod
  let Lyt := driverLayout tab p cfg
  let checkIdx := (fnTree.find (L.nameCode cfg.checkFn)).getD 0
  have htramp : HasMaxCallDepth mod (maxDirectRank + 3) Lyt.fnTrampoline :=
    trampoline_callDepth hp hrank
  have ⟨_, hw0, _⟩ := depth0_wordBaseHelper (tab := tab) (fnTree := fnTree) (p := p) (cfg := cfg)
  have hcopyIn : HasMaxCallDepth mod (maxDirectRank + 3) Lyt.fnCopyInFromSol := by
    have h0 : HasMaxCallDepth mod 0 Lyt.fnCopyInFromSol := by
      refine ⟨Driver.mkFnCopyInFromSol tab Lyt cfg, ?_, ?_⟩
      · have h := checkerMod_driverFn (tab := tab) (fnTree := fnTree) (p := p) (cfg := cfg) 0
        simpa [Lyt, WasmLayout.fnCopyInFromSol, Driver.driverFuncs] using h
      · simp only [Driver.mkFnCopyInFromSol]; peel_calls
    exact h0.mono (by omega)
  have hcopyHdrf : HasMaxCallDepth mod (maxDirectRank + 3) Lyt.fnCopyHdrfFromOut := by
    have houtW : wordIdx tab ↑cfg.outArr < Lyt.nw := by
      have ⟨_, h2⟩ := tab.pos64_lt hout; simp only [wordIdx, Lyt, driverLayout, layoutOf]; omega
    have hhdrfW : wordIdx tab ↑cfg.hdrfArr < Lyt.nw := by
      have ⟨_, h2⟩ := tab.pos64_lt hhdrf; simp only [wordIdx, Lyt, driverLayout, layoutOf]; omega
    have h1 : HasMaxCallDepth mod 1 Lyt.fnCopyHdrfFromOut := by
      refine ⟨Driver.mkFnCopyHdrfFromOut tab Lyt cfg, ?_, ?_⟩
      · have h := checkerMod_driverFn (tab := tab) (fnTree := fnTree) (p := p) (cfg := cfg) 1
        simpa [Lyt, WasmLayout.fnCopyHdrfFromOut, Driver.driverFuncs] using h
      · simp only [Driver.mkFnCopyHdrfFromOut]; peel_calls
        · exact (hw0 _ houtW).1
        · exact (hw0 _ hhdrfW).2.1
    exact h1.mono (by omega)
  let P : Nat → Prop := HasMaxCallDepth mod (maxDirectRank + 3)
  have hChkStat : ∀ i ∈ Driver.emitCheckStatusRet Lyt, instrAllCallTargets mod P i := by
    simp only [Driver.emitCheckStatusRet]; peel_calls
  have hChkBuf : ∀ mIdx lIdx, ∀ i ∈ Driver.emitCheckHostByteBuf Lyt mIdx lIdx, instrAllCallTargets mod P i := by
    intro mIdx lIdx
    simp only [Driver.emitCheckHostByteBuf, Driver.emitDeclineRet]; peel_calls
  have hInit : ∀ inL pL, ∀ i ∈ Driver.emitInitLoadMem tab Lyt cfg inL pL, instrAllCallTargets mod P i := by
    intro inL pL
    simp only [Driver.emitInitLoadMem]
    refine allCallTargets_append (allCallTargets_append (allCallTargets_append (allCallTargets_append
      (hChkBuf _ _) (hChkBuf _ _)) ?_) ?_) (by peel_calls)
    · exact allCallTargets_flatMap fun _ _ => by split <;> (try split) <;> peel_calls
    · exact allCallTargets_flatMap fun _ _ => by peel_calls
  have hRun : ∀ mv, ∀ i ∈ Driver.emitRunCheck Lyt cfg checkIdx mv, instrAllCallTargets mod P i := by
    intro mv
    simp only [Driver.emitRunCheck]; peel_calls
    exact htramp
  have hSeq0 : ∀ i ∈ Driver.emitSeqMem0 tab Lyt cfg, instrAllCallTargets mod P i := by
    simp only [Driver.emitSeqMem0]
    refine allCallTargets_append (allCallTargets_append (by peel_calls; exact hcopyHdrf) ?_) (by peel_calls)
    exact allCallTargets_flatMap fun _ _ => by peel_calls
  have hLoadFrozen : ∀ pair ∈ cfg.frozenIds.zipIdx,
      ∀ i ∈ Driver.emitLoadOneFrozen tab Lyt pair.2 pair.1 3 5 6 7 8, instrAllCallTargets mod P i := by
    intro pair hpair
    have hmem : pair.1 ∈ cfg.frozenIds := mem_fst_of_mem_zipIdx hpair
    have hwLt : wordIdx tab pair.1 < Lyt.nw := by
      have ⟨_, h2⟩ := tab.pos64_lt (hfrozen pair.1 hmem)
      simp only [wordIdx, Lyt, driverLayout, layoutOf]; omega
    simp only [Driver.emitLoadOneFrozen, Driver.emitDeclineRet]; peel_calls
    exact (hw0 _ hwLt).2.1.mono (by omega)
  -- Dispatch on all 12 exports in `checkerExports` (5 functions + 5 memories + 2 globals)
  intro exp hexp idx hdesc
  simp only [mod, compileCheckerModule, Driver.checkerExports, List.mem_cons, List.not_mem_nil, or_false] at hexp
  rcases hexp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try cases hdesc
  -- 1. ca_start
  · refine ⟨Driver.mkFnCaStart tab Lyt cfg checkIdx, ?_, ?_⟩
    · have h := checkerMod_driverFn (tab := tab) (fnTree := fnTree) (p := p) (cfg := cfg) 2
      simpa [Lyt, WasmLayout.fnCaStart, Driver.driverFuncs] using h
    · simp only [Driver.mkFnCaStart]
      refine allCallTargets_append (allCallTargets_append (allCallTargets_append (allCallTargets_append
        (allCallTargets_append (allCallTargets_append (allCallTargets_append (allCallTargets_append
          (hInit 0 1) (hRun 3)) hChkStat) (by peel_calls)) hSeq0) (by peel_calls)) (hRun 2)) hChkStat) (by peel_calls)
  -- 2. ca_start_c
  · refine ⟨Driver.mkFnCaStartC tab Lyt cfg checkIdx, ?_, ?_⟩
    · have h := checkerMod_driverFn (tab := tab) (fnTree := fnTree) (p := p) (cfg := cfg) 3
      simpa [Lyt, WasmLayout.fnCaStartC, Driver.driverFuncs] using h
    · simp only [Driver.mkFnCaStartC]
      refine allCallTargets_append (allCallTargets_append (allCallTargets_append (allCallTargets_append
        (allCallTargets_append (allCallTargets_append (allCallTargets_append (allCallTargets_append
        (allCallTargets_append (allCallTargets_append (allCallTargets_append (allCallTargets_append
        (allCallTargets_append (allCallTargets_append (allCallTargets_append (allCallTargets_append
        (allCallTargets_append (allCallTargets_append
          (hChkBuf _ _) (hInit 0 2)) (hRun 4)) hChkStat) (by peel_calls; exact hcopyIn))
          (hRun 5)) hChkStat) (by peel_calls))
          (hRun 6)) hChkStat) (by peel_calls))
          hSeq0) (by peel_calls))
          (hRun 8)) hChkStat) (by peel_calls))
          (hRun 9)) hChkStat) (by peel_calls)
  -- 3. ca_start_a
  · refine ⟨Driver.mkFnCaStartA tab Lyt cfg checkIdx, ?_, ?_⟩
    · have h := checkerMod_driverFn (tab := tab) (fnTree := fnTree) (p := p) (cfg := cfg) 4
      simpa [Lyt, WasmLayout.fnCaStartA, Driver.driverFuncs] using h
    · simp only [Driver.mkFnCaStartA]
      refine allCallTargets_append (allCallTargets_append (allCallTargets_append
        (hInit 0 1) (hRun 1)) hChkStat) (by peel_calls)
  -- 4. ca_start_ac
  · refine ⟨Driver.mkFnCaStartAC tab Lyt cfg checkIdx, ?_, ?_⟩
    · have h := checkerMod_driverFn (tab := tab) (fnTree := fnTree) (p := p) (cfg := cfg) 5
      simpa [Lyt, WasmLayout.fnCaStartAC, Driver.driverFuncs] using h
    · simp only [Driver.mkFnCaStartAC]
      refine allCallTargets_append (allCallTargets_append (allCallTargets_append (allCallTargets_append
        (allCallTargets_append (allCallTargets_append (allCallTargets_append (allCallTargets_append
        (allCallTargets_append (allCallTargets_append
          (hChkBuf _ _) (hInit 0 2)) (hRun 4)) hChkStat) (by peel_calls; exact hcopyIn))
          (hRun 5)) hChkStat) (by peel_calls))
          (hRun 7)) hChkStat) (by peel_calls)
  -- 5. ca_check_b
  · refine ⟨Driver.mkFnCaCheckB tab Lyt cfg checkIdx, ?_, ?_⟩
    · have h := checkerMod_driverFn (tab := tab) (fnTree := fnTree) (p := p) (cfg := cfg) 6
      simpa [Lyt, WasmLayout.fnCaCheckB, Driver.driverFuncs] using h
    · simp only [Driver.mkFnCaCheckB]
      refine allCallTargets_append (allCallTargets_append (allCallTargets_append ?_ (hRun 2)) hChkStat) (by peel_calls)
      peel_calls
      · exact allCallTargets_flatMap fun _ _ => by peel_calls
      · exact allCallTargets_flatMap fun _ _ => by peel_calls
      · exact allCallTargets_flatMap hLoadFrozen

end ConAguaWasm.Compiler
