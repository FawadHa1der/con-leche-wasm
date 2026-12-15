import ConAguaWasm.Compiler.StmtProof

/-!
# Syntactic Frame Preservation & Stack Memory Lemmas (`ConAguaWasm.Compiler.IterFrame`)

Provides the two foundational layers needed for the iterative Wasm64 trampoline proof:
1. **Syntactic Frame Preservation (`compileStmt_frame_preserved`):**
   Every compiled direct-only statement (`stmtOnlyDirect = true`) never touches locals
   `≥ nloc + 6` (preserving `pcLoc = nloc + 6` in `compileCfgFn`) and never mutates
   `memStack`, `gFP .. gAction`, or `tables` (preserving all caller activation frames on
   the 16 GiB `memory64` stack).
2. **Stack Memory Operations (`memStack`):**
   Exact little-endian word load/store lemmas plus full specifications for `emitLoadLocals`,
   `emitSpillLocals`, argument staging (`storeCallArgs`), and call result reception (`recvLocs`).
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-! ## Section 1: Syntactic frame preservation (`localsBelow` & `preservesMemGlob`) -/

/-- Well-formedness predicate for the `memStack` `memory64` instance. -/
abbrev StackMemWf (sm : MemInst) : Prop :=
  sm.Wf ∧ sm.is64 = true ∧ sm.max = some capPages ∧ sm.pages ≤ capPages

/-- Function predicate accepting all helpers strictly below `fnStackGrow` and all
    direct-compiled L functions (`0 < directRank[idx]`). -/
def isDirectOrLHelper (Lyt : WasmLayout) (nFns : Nat) (directRank : Array Nat) (fnIdx : Nat) : Bool :=
  decide (fnIdx < Lyt.fnStackGrow) ||
  (decide (Lyt.helperCount ≤ fnIdx) && decide (fnIdx < Lyt.helperCount + nFns) &&
   decide (0 < directRank.getD (fnIdx - Lyt.helperCount) 0))

theorem TrampFrame.of_memGlobEq {Lyt : WasmLayout} {st st' : Store}
    (h : st.memGlobEq Lyt.memStack Lyt.gFP st') : TrampFrame Lyt st st' :=
  ⟨h.1, fun g hg _ => h.2.1 g hg, h.2.2⟩

/-! ### Combinators for `List.all (Instr.localsBelow n)` and `List.all (Instr.preservesMemGlob ...)` -/

private theorem all_lb_nil {n : Nat} : ([] : List Instr).all (Instr.localsBelow n) = true := rfl

private theorem all_lb_cons {n : Nat} {x : Instr} {xs : List Instr}
    (hx : x.localsBelow n = true) (hxs : xs.all (Instr.localsBelow n) = true) :
    (x :: xs).all (Instr.localsBelow n) = true := by
  simp [hx, hxs]

private theorem all_lb_append {n : Nat} {xs ys : List Instr}
    (hx : xs.all (Instr.localsBelow n) = true) (hy : ys.all (Instr.localsBelow n) = true) :
    (xs ++ ys).all (Instr.localsBelow n) = true := by
  simp [hx, hy]

private theorem all_lb_flatMap {α : Type} {n : Nat} {xs : List α} {f : α → List Instr}
    (hf : ∀ x ∈ xs, (f x).all (Instr.localsBelow n) = true) :
    (xs.flatMap f).all (Instr.localsBelow n) = true := by
  simp only [List.all_eq_true, List.mem_flatMap] at hf ⊢
  rintro i ⟨x, hx, hi⟩
  exact hf x hx i hi

private theorem lb_block {n : Nat} {bt : BlockType} {b : List Instr}
    (h : b.all (Instr.localsBelow n) = true) : (Instr.block bt b).localsBelow n = true := by
  simpa [Instr.localsBelow] using h

private theorem lb_loop {n : Nat} {bt : BlockType} {b : List Instr}
    (h : b.all (Instr.localsBelow n) = true) : (Instr.loop bt b).localsBelow n = true := by
  simpa [Instr.localsBelow] using h

private theorem lb_if {n : Nat} {bt : BlockType} {t e : List Instr}
    (ht : t.all (Instr.localsBelow n) = true) (he : e.all (Instr.localsBelow n) = true) :
    (Instr.if_ bt t e).localsBelow n = true := by
  simp [Instr.localsBelow, ht, he]

private theorem lb_local_set {n x : Nat} (h : x < n) : (Instr.local_set x).localsBelow n = true := by
  simp [Instr.localsBelow, h]

local macro "peel_lb" : tactic =>
  `(tactic| (
    repeat' (first
      | exact all_lb_nil
      | refine all_lb_append ?_ ?_
      | refine all_lb_cons ?_ ?_
      | refine lb_block ?_
      | refine lb_loop ?_
      | refine lb_if ?_ ?_
      | exact lb_local_set (by (try dsimp only [L.Var] at *); omega)
      | (unfold Instr.localsBelow; rfl))))

private theorem all_pmg_nil {mIdx gMin : Nat} {fnSafe : Nat → Bool} :
    ([] : List Instr).all (Instr.preservesMemGlob mIdx gMin fnSafe) = true := rfl

private theorem all_pmg_cons {mIdx gMin : Nat} {fnSafe : Nat → Bool} {x : Instr} {xs : List Instr}
    (hx : x.preservesMemGlob mIdx gMin fnSafe = true)
    (hxs : xs.all (Instr.preservesMemGlob mIdx gMin fnSafe) = true) :
    (x :: xs).all (Instr.preservesMemGlob mIdx gMin fnSafe) = true := by
  simp [hx, hxs]

private theorem all_pmg_append {mIdx gMin : Nat} {fnSafe : Nat → Bool} {xs ys : List Instr}
    (hx : xs.all (Instr.preservesMemGlob mIdx gMin fnSafe) = true)
    (hy : ys.all (Instr.preservesMemGlob mIdx gMin fnSafe) = true) :
    (xs ++ ys).all (Instr.preservesMemGlob mIdx gMin fnSafe) = true := by
  simp [hx, hy]

private theorem all_pmg_flatMap {α : Type} {mIdx gMin : Nat} {fnSafe : Nat → Bool}
    {xs : List α} {f : α → List Instr}
    (hf : ∀ x ∈ xs, (f x).all (Instr.preservesMemGlob mIdx gMin fnSafe) = true) :
    (xs.flatMap f).all (Instr.preservesMemGlob mIdx gMin fnSafe) = true := by
  simp only [List.all_eq_true, List.mem_flatMap] at hf ⊢
  rintro i ⟨x, hx, hi⟩
  exact hf x hx i hi

private theorem pmg_block {mIdx gMin : Nat} {fnSafe : Nat → Bool} {bt : BlockType} {b : List Instr}
    (h : b.all (Instr.preservesMemGlob mIdx gMin fnSafe) = true) :
    (Instr.block bt b).preservesMemGlob mIdx gMin fnSafe = true := by
  simpa [Instr.preservesMemGlob] using h

private theorem pmg_loop {mIdx gMin : Nat} {fnSafe : Nat → Bool} {bt : BlockType} {b : List Instr}
    (h : b.all (Instr.preservesMemGlob mIdx gMin fnSafe) = true) :
    (Instr.loop bt b).preservesMemGlob mIdx gMin fnSafe = true := by
  simpa [Instr.preservesMemGlob] using h

private theorem pmg_if {mIdx gMin : Nat} {fnSafe : Nat → Bool} {bt : BlockType} {t e : List Instr}
    (ht : t.all (Instr.preservesMemGlob mIdx gMin fnSafe) = true)
    (he : e.all (Instr.preservesMemGlob mIdx gMin fnSafe) = true) :
    (Instr.if_ bt t e).preservesMemGlob mIdx gMin fnSafe = true := by
  simp [Instr.preservesMemGlob, ht, he]

private theorem pmg_call {mIdx gMin : Nat} {fnSafe : Nat → Bool} {fnIdx : Nat}
    (h : fnSafe fnIdx = true) :
    (Instr.call fnIdx).preservesMemGlob mIdx gMin fnSafe = true := by
  simpa [Instr.preservesMemGlob] using h

private theorem pmg_global_set {mIdx gMin : Nat} {fnSafe : Nat → Bool} {g : Nat}
    (h : g < gMin) :
    (Instr.global_set g).preservesMemGlob mIdx gMin fnSafe = true := by
  simp [Instr.preservesMemGlob, h]

private theorem pmg_i64_store {mIdx gMin : Nat} {fnSafe : Nat → Bool} {m : MemArg}
    (h : m.memIdx ≠ mIdx) :
    (Instr.i64_store m).preservesMemGlob mIdx gMin fnSafe = true := by
  simp [Instr.preservesMemGlob, h]

private theorem pmg_i32_store8 {mIdx gMin : Nat} {fnSafe : Nat → Bool} {m : MemArg}
    (h : m.memIdx ≠ mIdx) :
    (Instr.i32_store8 m).preservesMemGlob mIdx gMin fnSafe = true := by
  simp [Instr.preservesMemGlob, h]

private theorem pmg_i64_store8 {mIdx gMin : Nat} {fnSafe : Nat → Bool} {m : MemArg}
    (h : m.memIdx ≠ mIdx) :
    (Instr.i64_store8 m).preservesMemGlob mIdx gMin fnSafe = true := by
  simp [Instr.preservesMemGlob, h]

private theorem pmg_i64_store32 {mIdx gMin : Nat} {fnSafe : Nat → Bool} {m : MemArg}
    (h : m.memIdx ≠ mIdx) :
    (Instr.i64_store32 m).preservesMemGlob mIdx gMin fnSafe = true := by
  simp [Instr.preservesMemGlob, h]

private theorem pmg_memory_grow {mIdx gMin : Nat} {fnSafe : Nat → Bool} {m : Nat}
    (h : m ≠ mIdx) :
    (Instr.memory_grow m).preservesMemGlob mIdx gMin fnSafe = true := by
  simp [Instr.preservesMemGlob, h]

local macro "peel_pmg" : tactic =>
  `(tactic| (
    repeat' (first
      | exact all_pmg_nil
      | refine all_pmg_append ?_ ?_
      | refine all_pmg_cons ?_ ?_
      | refine pmg_block ?_
      | refine pmg_loop ?_
      | refine pmg_if ?_ ?_
      | refine pmg_call ?_
      | refine pmg_global_set ?_
      | refine pmg_i64_store ?_
      | refine pmg_i32_store8 ?_
      | refine pmg_i64_store8 ?_
      | refine pmg_i64_store32 ?_
      | refine pmg_memory_grow ?_
      | (unfold Instr.preservesMemGlob; rfl))))

/-! ### `localsBelow` for `compileExpr`, `compileCond`, `compileStmt` -/

theorem compileExpr_localsBelow (tab : L.Tab) (Lyt : WasmLayout) (k : Nat) :
    ∀ e : L.Expr, (compileExpr tab Lyt e).all (Instr.localsBelow k) = true
  | .const _ | .var _ | .len8 _ | .len64 _ | .glob _ => by simp only [compileExpr]; peel_lb
  | .bin op a b => by
    simp only [compileExpr]; peel_lb
    · exact compileExpr_localsBelow tab Lyt k a
    · exact compileExpr_localsBelow tab Lyt k b
    · cases op <;> (simp only [compileBinOp]; peel_lb)
  | .cmpw c a b => by
    simp only [compileExpr]; peel_lb
    · exact compileExpr_localsBelow tab Lyt k a
    · exact compileExpr_localsBelow tab Lyt k b
    · cases c <;> (simp only [compileCmp]; peel_lb)
  | .ld8 _ i | .ld64 _ i | .ldc _ i | .len64t _ i => by
    simp only [compileExpr]; peel_lb; exact compileExpr_localsBelow tab Lyt k i
  | .ld64t _ t i | .ld32t _ t i | .ld32h _ t i _ => by
    simp only [compileExpr]; peel_lb
    · exact compileExpr_localsBelow tab Lyt k t
    · exact compileExpr_localsBelow tab Lyt k i
  | .ld8x8 src i => by
    cases src <;> (simp only [compileExpr]; peel_lb; exact compileExpr_localsBelow tab Lyt k i)

theorem compileCond_localsBelow (tab : L.Tab) (Lyt : WasmLayout) (k : Nat) :
    ∀ c : L.Cond, (compileCond tab Lyt c).all (Instr.localsBelow k) = true
  | .cmp op a b => by
    simp only [compileCond]; peel_lb
    · exact compileExpr_localsBelow tab Lyt k a
    · exact compileExpr_localsBelow tab Lyt k b
    · cases op <;> (simp only [compileCmp]; peel_lb)
  | .and p q => by
    simp only [compileCond]; peel_lb
    · exact compileCond_localsBelow tab Lyt k p
    · exact compileCond_localsBelow tab Lyt k q
  | .or p q => by
    simp only [compileCond]; peel_lb
    · exact compileCond_localsBelow tab Lyt k p
    · exact compileCond_localsBelow tab Lyt k q
  | .not p => by
    simp only [compileCond]; peel_lb
    exact compileCond_localsBelow tab Lyt k p

theorem compileStmt_localsBelow (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree)
    (arity : Array Nat) (nloc : Nat) :
    ∀ (s : L.Stmt) (brk : Option Nat),
      stmtWf tab fnTree arity nloc s = true →
      (compileStmt tab Lyt fnTree nloc brk s).all (Instr.localsBelow (nloc + 6)) = true := by
  intro s
  induction s with
  | skip => intro _ _; simp only [compileStmt]; peel_lb
  | set x e =>
    intro _ hwf; simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hx : (x : Nat) < nloc := hwf.1
    simp only [compileStmt]; peel_lb; exact compileExpr_localsBelow tab Lyt _ e
  | st8 _ i e | st64 _ i e =>
    intro _ _; simp only [compileStmt]; peel_lb
    · exact compileExpr_localsBelow tab Lyt _ i
    · exact compileExpr_localsBelow tab Lyt _ e
  | st64t _ t i e | st32t _ t i e =>
    intro _ _; simp only [compileStmt]; peel_lb
    · exact compileExpr_localsBelow tab Lyt _ t
    · exact compileExpr_localsBelow tab Lyt _ i
    · exact compileExpr_localsBelow tab Lyt _ e
  | gset _ e =>
    intro _ _; simp only [compileStmt]; peel_lb; exact compileExpr_localsBelow tab Lyt _ e
  | seq s1 s2 ih1 ih2 =>
    intro brk hwf; simp only [stmtWf, Bool.and_eq_true] at hwf
    exact all_lb_append (ih1 brk hwf.1) (ih2 brk hwf.2)
  | ite c s1 s2 ih1 ih2 =>
    intro brk hwf; simp only [stmtWf, Bool.and_eq_true] at hwf
    simp only [compileStmt]; peel_lb
    · exact compileCond_localsBelow tab Lyt _ c
    · exact ih1 _ hwf.1.2
    · exact ih2 _ hwf.2
  | «while» c body ih =>
    intro _ hwf; simp only [stmtWf, Bool.and_eq_true] at hwf
    simp only [compileStmt]; peel_lb
    · exact compileCond_localsBelow tab Lyt _ c
    · exact ih (some 1) hwf.2
  | brk =>
    intro brk _
    cases brk with
    | some _ => simp only [compileStmt]; peel_lb
    | none => simp only [compileStmt, zeroResFrom]; peel_lb; exact all_lb_flatMap fun _ _ => by peel_lb
  | ret es =>
    intro _ _
    simp only [compileStmt, zeroResFrom]; peel_lb
    · exact all_lb_flatMap fun e _ => compileExpr_localsBelow tab Lyt _ e
    · simp only [List.all_eq_true]; intro i hi
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hi; unfold Instr.localsBelow; rfl
    · simp only [List.all_eq_true]; intro i hi
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; unfold Instr.localsBelow; rfl
    · exact all_lb_flatMap fun _ _ => by peel_lb
  | abort e =>
    intro _ _; simp only [compileStmt]; peel_lb; exact compileExpr_localsBelow tab Lyt _ e
  | call xs f args =>
    intro _ hwf; simp only [stmtWf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    simp only [compileStmt]
    cases fnTree.find (L.nameCode f) with
    | none => peel_lb
    | some _ =>
      peel_lb
      · exact all_lb_flatMap fun e _ => compileExpr_localsBelow tab Lyt _ e
      · refine all_lb_flatMap fun pair hpair => ?_
        have hx : pair.1 < nloc := by
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hpair
          simp only [List.getElem_zipIdx] at heq
          have : pair.1 ∈ xs := by rw [← heq]; exact List.getElem_mem _
          exact hwf.1.1.2 pair.1 this
        split <;> peel_lb
  | copy64 d di s si n =>
    intro _ _
    simp only [compileStmt, emitSliceCheck]; peel_lb
    · cases d <;> (simp only [emitWArrTier]; try peel_lb; try exact compileExpr_localsBelow tab Lyt _ _)
    · exact compileExpr_localsBelow tab Lyt _ di
    · cases s <;> (simp only [emitWArrTier]; try peel_lb; try exact compileExpr_localsBelow tab Lyt _ _)
    · exact compileExpr_localsBelow tab Lyt _ si
    · exact compileExpr_localsBelow tab Lyt _ n
    · cases d <;> (simp only [emitWArrLen]; peel_lb)
    · cases s <;> (simp only [emitWArrLen]; peel_lb)
    · cases d <;> cases s <;> (simp only [emitWArrSt, emitWArrLd]; peel_lb)
  | copy8w d di s si n =>
    intro _ _
    simp only [compileStmt, emitSliceCheck]; peel_lb
    · cases d <;> (simp only [emitWArrTier]; try peel_lb; try exact compileExpr_localsBelow tab Lyt _ _)
    · exact compileExpr_localsBelow tab Lyt _ di
    · exact compileExpr_localsBelow tab Lyt _ si
    · exact compileExpr_localsBelow tab Lyt _ n
    · cases d <;> (simp only [emitWArrLen]; peel_lb)
    · cases s <;> (simp only [emitBSrcLen]; peel_lb)
    · cases d <;> cases s <;> (simp only [emitWArrSt, emitBSrcLd]; peel_lb)
  | scan8 x s i e _ =>
    intro _ hwf; simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hx : x < nloc := hwf.1.1.1.1.1
    simp only [compileStmt]; peel_lb
    · exact compileExpr_localsBelow tab Lyt _ i
    · exact compileExpr_localsBelow tab Lyt _ e
    · cases s <;> (simp only [emitBSrcLen]; peel_lb)
    · cases s <;> (simp only [emitBSrcLd]; peel_lb)

/-! ### `preservesMemGlob` for helpers, expressions, conditions, direct statements & functions -/

private theorem fnSafe_of_lt_stackGrow {Lyt : WasmLayout} {nFns : Nat} {rank : Array Nat}
    {k : Nat} (hk : k < Lyt.fnStackGrow) :
    isDirectOrLHelper Lyt nFns rank k = true := by
  simp [isDirectOrLHelper, hk]

private theorem fnSafe_of_direct {Lyt : WasmLayout} {nFns : Nat} {rank : Array Nat}
    {idx : Nat} (hlt : idx < nFns) (hdir : 0 < rank.getD idx 0) :
    isDirectOrLHelper Lyt nFns rank (Lyt.fnOfL idx) = true := by
  simp only [isDirectOrLHelper, WasmLayout.fnOfL, Bool.or_eq_true, Bool.and_eq_true,
    Nat.add_sub_cancel_left]
  exact Or.inr ⟨⟨decide_eq_true (Nat.le_add_right _ _),
    decide_eq_true (Nat.add_lt_add_left hlt _)⟩, decide_eq_true hdir⟩

private theorem helper_lt_stackGrow_preservesMemGlob {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (nFns : Nat) (rank : Array Nat) :
    ∀ fnIdx fn, fnIdx < Lyt.fnStackGrow → mod.funcs[fnIdx]? = some fn →
      fn.body.all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt nFns rank)) = true := by
  intro fnIdx fn hlt hget
  have htierLt : ∀ j < Lyt.nw, Lyt.tier1Idx j < Lyt.nw := fun j hj => by
    simp only [WasmLayout.tier1Idx]; split <;> omega
  have hlt' := hlt
  simp only [WasmLayout.fnStackGrow, WasmLayout.wordFnBase] at hlt'
  by_cases h0 : fnIdx < 5
  · match fnIdx with
    | 0 =>
      rw [show (0 : Nat) = Lyt.fnMulhi from rfl, mod_fnMulhi hm] at hget
      cases hget; simp only [WasmLayout.mkFnMulhi]; peel_pmg
    | 1 =>
      rw [show (1 : Nat) = Lyt.fnLdRom from rfl, mod_fnLdRom hm] at hget
      cases hget; simp only [WasmLayout.mkFnLdRom]; peel_pmg
    | 2 =>
      rw [show (2 : Nat) = Lyt.fnLdRom8x8 from rfl, mod_fnLdRom8x8 hm] at hget
      cases hget; simp only [WasmLayout.mkFnLdRom8x8]; split <;> peel_pmg
    | 3 =>
      rw [show (3 : Nat) = Lyt.fnLdRomSlice from rfl, mod_fnLdRomSlice hm] at hget
      cases hget; simp only [WasmLayout.mkFnLdRomSlice]; peel_pmg
      exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLdRom, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
    | 4 =>
      rw [show (4 : Nat) = Lyt.fnLdRom8x8Slice from rfl, mod_fnLdRom8x8Slice hm] at hget
      cases hget; simp only [WasmLayout.mkFnLdRom8x8Slice]; peel_pmg
      exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLdRom8x8, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
    | _ + 5 => omega
  by_cases h1 : fnIdx < 5 + Lyt.nb
  · let q := fnIdx - 5
    have hq : q < Lyt.nb := by omega
    rw [show fnIdx = Lyt.fnLd8 q by simp [q, WasmLayout.fnLd8]; omega, mod_fnLd8 hm hq] at hget
    cases hget; simp only [WasmLayout.mkFnLd8]; peel_pmg
  by_cases h2 : fnIdx < 5 + 2 * Lyt.nb
  · let q := fnIdx - (5 + Lyt.nb)
    have hq : q < Lyt.nb := by omega
    rw [show fnIdx = Lyt.fnSt8 q by simp [q, WasmLayout.fnSt8]; omega, mod_fnSt8 hm hq] at hget
    cases hget; simp only [WasmLayout.mkFnSt8]; peel_pmg
    simp only [WasmLayout.memByte, WasmLayout.memStack]; omega
  by_cases h3 : fnIdx < 5 + 3 * Lyt.nb
  · let q := fnIdx - (5 + 2 * Lyt.nb)
    have hq : q < Lyt.nb := by omega
    rw [show fnIdx = Lyt.fnLd8x8 q by simp [q, WasmLayout.fnLd8x8]; omega, mod_fnLd8x8 hm hq] at hget
    cases hget; simp only [WasmLayout.mkFnLd8x8]; peel_pmg
  by_cases h4 : fnIdx < 5 + 3 * Lyt.nb + Lyt.nw
  · let j := fnIdx - (5 + 3 * Lyt.nb)
    have hj : j < Lyt.nw := by omega
    rw [show fnIdx = Lyt.fnLd64 j by simp [j, WasmLayout.fnLd64, WasmLayout.wordFnBase]; omega, mod_fnLd64 hm hj] at hget
    cases hget; simp only [WasmLayout.mkFnLd64]; peel_pmg
  by_cases h5 : fnIdx < 5 + 3 * Lyt.nb + 2 * Lyt.nw
  · let j := fnIdx - (5 + 3 * Lyt.nb + Lyt.nw)
    have hj : j < Lyt.nw := by omega
    rw [show fnIdx = Lyt.fnSt64 j by simp [j, WasmLayout.fnSt64, WasmLayout.wordFnBase]; omega, mod_fnSt64 hm hj] at hget
    cases hget; simp only [WasmLayout.mkFnSt64, WasmLayout.frozenGuard, WasmLayout.emitGrowToWord]
    split <;> (peel_pmg <;> (simp only [WasmLayout.memWord, WasmLayout.memStack]; omega))
  by_cases h6 : fnIdx < 5 + 3 * Lyt.nb + 3 * Lyt.nw
  · let j := fnIdx - (5 + 3 * Lyt.nb + 2 * Lyt.nw)
    have hj : j < Lyt.nw := by omega
    rw [show fnIdx = Lyt.fnLd32 j by simp [j, WasmLayout.fnLd32, WasmLayout.wordFnBase]; omega, mod_fnLd32 hm hj] at hget
    cases hget; simp only [WasmLayout.mkFnLd32]; peel_pmg
  by_cases h7 : fnIdx < 5 + 3 * Lyt.nb + 4 * Lyt.nw
  · let j := fnIdx - (5 + 3 * Lyt.nb + 3 * Lyt.nw)
    have hj : j < Lyt.nw := by omega
    rw [show fnIdx = Lyt.fnSt32 j by simp [j, WasmLayout.fnSt32, WasmLayout.wordFnBase]; omega, mod_fnSt32 hm hj] at hget
    cases hget; simp only [WasmLayout.mkFnSt32, WasmLayout.frozenGuard, WasmLayout.emitGrowToWord]
    split <;> (peel_pmg <;> (simp only [WasmLayout.memWord, WasmLayout.memStack]; omega))
  by_cases h8 : fnIdx < 5 + 3 * Lyt.nb + 5 * Lyt.nw
  · let j := fnIdx - (5 + 3 * Lyt.nb + 4 * Lyt.nw)
    have hj : j < Lyt.nw := by omega
    rw [show fnIdx = Lyt.fnLd32h j by simp [j, WasmLayout.fnLd32h, WasmLayout.wordFnBase]; omega, mod_fnLd32h hm hj] at hget
    cases hget; simp only [WasmLayout.mkFnLd32h]; peel_pmg
  by_cases h9 : fnIdx < 5 + 3 * Lyt.nb + 6 * Lyt.nw
  · let j := fnIdx - (5 + 3 * Lyt.nb + 5 * Lyt.nw)
    have hj : j < Lyt.nw := by omega
    have ht := htierLt j hj
    rw [show fnIdx = Lyt.fnLd64t j by simp [j, WasmLayout.fnLd64t, WasmLayout.wordFnBase]; omega, mod_fnLd64t hm hj] at hget
    cases hget; simp only [WasmLayout.mkFnLd64t]; peel_pmg <;>
      exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLd64, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  by_cases h10 : fnIdx < 5 + 3 * Lyt.nb + 7 * Lyt.nw
  · let j := fnIdx - (5 + 3 * Lyt.nb + 6 * Lyt.nw)
    have hj : j < Lyt.nw := by omega
    have ht := htierLt j hj
    rw [show fnIdx = Lyt.fnSt64t j by simp [j, WasmLayout.fnSt64t, WasmLayout.wordFnBase]; omega, mod_fnSt64t hm hj] at hget
    cases hget; simp only [WasmLayout.mkFnSt64t]; peel_pmg <;>
      exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnSt64, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  by_cases h11 : fnIdx < 5 + 3 * Lyt.nb + 8 * Lyt.nw
  · let j := fnIdx - (5 + 3 * Lyt.nb + 7 * Lyt.nw)
    have hj : j < Lyt.nw := by omega
    have ht := htierLt j hj
    rw [show fnIdx = Lyt.fnLd32t j by simp [j, WasmLayout.fnLd32t, WasmLayout.wordFnBase]; omega, mod_fnLd32t hm hj] at hget
    cases hget; simp only [WasmLayout.mkFnLd32t]; peel_pmg <;>
      exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLd32, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  by_cases h12 : fnIdx < 5 + 3 * Lyt.nb + 9 * Lyt.nw
  · let j := fnIdx - (5 + 3 * Lyt.nb + 8 * Lyt.nw)
    have hj : j < Lyt.nw := by omega
    have ht := htierLt j hj
    rw [show fnIdx = Lyt.fnSt32t j by simp [j, WasmLayout.fnSt32t, WasmLayout.wordFnBase]; omega, mod_fnSt32t hm hj] at hget
    cases hget; simp only [WasmLayout.mkFnSt32t]; peel_pmg <;>
      exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnSt32, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  by_cases h13 : fnIdx < 5 + 3 * Lyt.nb + 10 * Lyt.nw
  · let j := fnIdx - (5 + 3 * Lyt.nb + 9 * Lyt.nw)
    have hj : j < Lyt.nw := by omega
    have ht := htierLt j hj
    rw [show fnIdx = Lyt.fnLd32ht j by simp [j, WasmLayout.fnLd32ht, WasmLayout.wordFnBase]; omega, mod_fnLd32ht hm hj] at hget
    cases hget; simp only [WasmLayout.mkFnLd32ht]; peel_pmg <;>
      exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLd32h, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  · let j := fnIdx - (5 + 3 * Lyt.nb + 10 * Lyt.nw)
    have hj : j < Lyt.nw := by omega
    rw [show fnIdx = Lyt.fnLen64t j by simp [j, WasmLayout.fnLen64t, WasmLayout.wordFnBase]; omega, mod_fnLen64t hm hj] at hget
    cases hget; simp only [WasmLayout.mkFnLen64t]; peel_pmg

theorem compileExpr_preservesMemGlob {tab : L.Tab} {Lyt : WasmLayout}
    (hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw) (nFns : Nat) (rank : Array Nat) {nloc : Nat} :
    ∀ e : L.Expr, exprWf tab nloc e = true →
      (compileExpr tab Lyt e).all
        (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt nFns rank)) = true := by
  intro e
  induction e with
  | const _ | var _ | len8 _ | len64 _ | glob _ =>
    intro _; simp only [compileExpr]; peel_pmg
  | bin op a b iha ihb =>
    intro hwf; simp only [exprWf, Bool.and_eq_true] at hwf
    simp only [compileExpr]; peel_pmg
    · exact iha hwf.1
    · exact ihb hwf.2
    · cases op <;> (simp only [compileBinOp]; peel_pmg)
      exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnMulhi, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  | cmpw c a b iha ihb =>
    intro hwf; simp only [exprWf, Bool.and_eq_true] at hwf
    simp only [compileExpr]; peel_pmg
    · exact iha hwf.1
    · exact ihb hwf.2
    · cases c <;> (simp only [compileCmp]; peel_pmg)
  | ld8 a e ih =>
    intro hwf; simp only [exprWf, Bool.and_eq_true] at hwf
    have hp8 : tab.pos8 a < Lyt.nb := by rw [hnb]; exact tab.pos8_lt hwf.1
    simp only [compileExpr]; peel_pmg
    · exact ih hwf.2
    · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLd8, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  | ld64 a e ih =>
    intro hwf; simp only [exprWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < Lyt.nw := by have ⟨_, h2⟩ := tab.pos64_lt hwf.1; simp only [wordIdx, hnw]; omega
    simp only [compileExpr]; peel_pmg
    · exact ih hwf.2
    · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLd64, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  | ldc _ e ih =>
    intro hwf; simp only [exprWf, Bool.and_eq_true] at hwf
    simp only [compileExpr]; peel_pmg
    · exact ih hwf.2
    · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLdRomSlice, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  | ld64t a t e iht ihe =>
    intro hwf; simp only [exprWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < Lyt.nw := by
      have ⟨_, h2⟩ := tab.pos64_lt (tab.adj64 a hwf.1.1).1; simp only [wordIdx, hnw]; omega
    simp only [compileExpr]; peel_pmg
    · exact iht hwf.1.2
    · exact ihe hwf.2
    · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLd64t, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  | len64t a t iht =>
    intro hwf; simp only [exprWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < Lyt.nw := by
      have ⟨_, h2⟩ := tab.pos64_lt (tab.adj64 a hwf.1).1; simp only [wordIdx, hnw]; omega
    simp only [compileExpr]; peel_pmg
    · exact iht hwf.2
    · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLen64t, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  | ld8x8 src e ih =>
    intro hwf
    cases src with
    | arr a =>
      simp only [exprWf, bsrcWf, Bool.and_eq_true] at hwf
      have hp8 : tab.pos8 a < Lyt.nb := by rw [hnb]; exact tab.pos8_lt hwf.1
      simp only [compileExpr]; peel_pmg
      · exact ih hwf.2
      · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLd8x8, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
    | rom _ =>
      simp only [exprWf, Bool.and_eq_true] at hwf
      simp only [compileExpr]; peel_pmg
      · exact ih hwf.2
      · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLdRom8x8Slice, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  | ld32t a t e iht ihe =>
    intro hwf; simp only [exprWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < Lyt.nw := by
      have ⟨_, h2⟩ := tab.pos64_lt (tier32Dom_dom0 hwf.1.1); simp only [wordIdx, hnw]; omega
    simp only [compileExpr]; peel_pmg
    · exact iht hwf.1.2
    · exact ihe hwf.2
    · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLd32t, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  | ld32h a t e _ iht ihe =>
    intro hwf; simp only [exprWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < Lyt.nw := by
      have ⟨_, h2⟩ := tab.pos64_lt (tab.adj64 a hwf.1.1).1; simp only [wordIdx, hnw]; omega
    simp only [compileExpr]; peel_pmg
    · exact iht hwf.1.2
    · exact ihe hwf.2
    · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLd32ht, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)

theorem compileCond_preservesMemGlob {tab : L.Tab} {Lyt : WasmLayout}
    (hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw) (nFns : Nat) (rank : Array Nat) {nloc : Nat} :
    ∀ c : L.Cond, condWf tab nloc c = true →
      (compileCond tab Lyt c).all
        (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt nFns rank)) = true := by
  intro c
  induction c with
  | cmp op a b =>
    intro hwf; simp only [condWf, Bool.and_eq_true] at hwf
    simp only [compileCond]; peel_pmg
    · exact compileExpr_preservesMemGlob hnb hnw nFns rank a hwf.1
    · exact compileExpr_preservesMemGlob hnb hnw nFns rank b hwf.2
    · cases op <;> (simp only [compileCmp]; peel_pmg)
  | not p ih =>
    intro hwf; simp only [compileCond]; peel_pmg; exact ih hwf
  | and p q ihp ihq =>
    intro hwf; simp only [condWf, Bool.and_eq_true] at hwf
    simp only [compileCond]; peel_pmg
    · exact ihp hwf.1
    · exact ihq hwf.2
  | or p q ihp ihq =>
    intro hwf; simp only [condWf, Bool.and_eq_true] at hwf
    simp only [compileCond]; peel_pmg
    · exact ihp hwf.1
    · exact ihq hwf.2

private theorem zeroResFrom_preservesMemGlob (Lyt : WasmLayout) (nFns : Nat) (rank : Array Nat) (start : Nat) :
    (zeroResFrom Lyt start).all
      (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt nFns rank)) = true := by
  simp only [zeroResFrom]
  refine all_pmg_flatMap fun k hk => ?_
  simp only [List.mem_range] at hk
  peel_pmg
  simp only [WasmLayout.gRes, WasmLayout.gFP, WasmLayout.gSolLen]; omega

theorem compileStmt_preservesMemGlob {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree} {p : L.Prog}
    (hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw) (hnres : Lyt.nres = tab.nres) (hng : Lyt.ng = tab.ng)
    (htree : fnIdxTree p = some fnTree) (rank : Array Nat) {nloc : Nat} :
    ∀ (s : L.Stmt) (brk : Option Nat),
      stmtWf tab fnTree (progParamArity p) nloc s = true →
      stmtOnlyDirect fnTree rank s = true →
      (compileStmt tab Lyt fnTree nloc brk s).all
        (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true := by
  intro s
  induction s with
  | skip => intro _ _ _; simp only [compileStmt]; peel_pmg
  | set _ e =>
    intro _ hwf _; simp only [stmtWf, Bool.and_eq_true] at hwf
    simp only [compileStmt]; peel_pmg
    exact compileExpr_preservesMemGlob hnb hnw p.length rank e hwf.2
  | st8 a idx e =>
    intro _ hwf _; simp only [stmtWf, Bool.and_eq_true] at hwf
    have hp8 : tab.pos8 a < Lyt.nb := by rw [hnb]; exact tab.pos8_lt hwf.1.1
    simp only [compileStmt]; peel_pmg
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank idx hwf.1.2
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank e hwf.2
    · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnSt8, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  | st64 a idx e =>
    intro _ hwf _; simp only [stmtWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < Lyt.nw := by have ⟨_, h2⟩ := tab.pos64_lt hwf.1.1; simp only [wordIdx, hnw]; omega
    simp only [compileStmt]; peel_pmg
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank idx hwf.1.2
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank e hwf.2
    · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnSt64, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  | st64t a t idx e =>
    intro _ hwf _; simp only [stmtWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < Lyt.nw := by
      have ⟨_, h2⟩ := tab.pos64_lt (tab.adj64 a hwf.1.1.1).1; simp only [wordIdx, hnw]; omega
    simp only [compileStmt]; peel_pmg
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank t hwf.1.1.2
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank idx hwf.1.2
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank e hwf.2
    · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnSt64t, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  | st32t a t idx e =>
    intro _ hwf _; simp only [stmtWf, Bool.and_eq_true] at hwf
    have hp64 : wordIdx tab ↑a < Lyt.nw := by
      have ⟨_, h2⟩ := tab.pos64_lt (tier32Dom_dom0 hwf.1.1.1); simp only [wordIdx, hnw]; omega
    simp only [compileStmt]; peel_pmg
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank t hwf.1.1.2
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank idx hwf.1.2
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank e hwf.2
    · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnSt32t, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
  | gset g e =>
    intro _ hwf _; simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [compileStmt]; peel_pmg
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank e hwf.2
    · simp only [WasmLayout.gVar, WasmLayout.gFP, WasmLayout.gSolLen, hng]; omega
  | seq s1 s2 ih1 ih2 =>
    intro brk hwf hdir
    simp only [stmtWf, Bool.and_eq_true] at hwf
    simp only [stmtOnlyDirect, Bool.and_eq_true] at hdir
    exact all_pmg_append (ih1 brk hwf.1 hdir.1) (ih2 brk hwf.2 hdir.2)
  | ite c s1 s2 ih1 ih2 =>
    intro brk hwf hdir
    simp only [stmtWf, Bool.and_eq_true] at hwf
    simp only [stmtOnlyDirect, Bool.and_eq_true] at hdir
    simp only [compileStmt]; peel_pmg
    · exact compileCond_preservesMemGlob hnb hnw p.length rank c hwf.1.1
    · exact ih1 _ hwf.1.2 hdir.1
    · exact ih2 _ hwf.2 hdir.2
  | «while» c body ih =>
    intro _ hwf hdir
    simp only [stmtWf, Bool.and_eq_true] at hwf
    simp only [stmtOnlyDirect] at hdir
    simp only [compileStmt]; peel_pmg
    · exact compileCond_preservesMemGlob hnb hnw p.length rank c hwf.1
    · exact ih (some 1) hwf.2 hdir
    · simp only [WasmLayout.gStatus, WasmLayout.gFP, WasmLayout.gSolLen]; omega
    · simp only [WasmLayout.gFuel, WasmLayout.gFP, WasmLayout.gSolLen]; omega
  | brk =>
    intro brk _ _
    cases brk with
    | some _ => simp only [compileStmt]; peel_pmg
    | none =>
      simp only [compileStmt]; peel_pmg
      exact zeroResFrom_preservesMemGlob Lyt p.length rank 0
  | ret es =>
    intro _ hwf _
    simp only [stmtWf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    simp only [compileStmt]; peel_pmg
    · exact all_pmg_flatMap fun e he => compileExpr_preservesMemGlob hnb hnw p.length rank e (hwf.2 e he)
    · simp only [List.all_eq_true]; intro i hi
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hi; unfold Instr.preservesMemGlob; rfl
    · simp only [List.all_eq_true]; intro i hi
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hi
      simp only [List.mem_reverse, List.mem_range] at hidx
      simp only [Instr.preservesMemGlob, decide_eq_true_eq, WasmLayout.gRes, WasmLayout.gFP, WasmLayout.gSolLen]
      omega
    · exact zeroResFrom_preservesMemGlob Lyt p.length rank _
  | abort e =>
    intro _ hwf _; simp only [stmtWf] at hwf
    simp only [compileStmt]; peel_pmg
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank e hwf
    · simp only [WasmLayout.gErrcode, WasmLayout.gFP, WasmLayout.gSolLen]; omega
    · simp only [WasmLayout.gStatus, WasmLayout.gFP, WasmLayout.gSolLen]; omega
  | call xs f args =>
    intro _ hwf hdir
    simp only [stmtWf, Bool.and_eq_true, List.all_eq_true] at hwf
    simp only [stmtOnlyDirect] at hdir
    cases hf : fnTree.find (L.nameCode f) with
    | none => rw [hf] at hdir; cases hdir
    | some idx =>
      rw [hf, decide_eq_true_eq] at hdir
      obtain ⟨_, hgetP, _, _⟩ := fnTree_find_spec htree hf
      have hidxLt : idx < p.length := (List.getElem?_eq_some_iff.mp hgetP).1
      simp only [compileStmt, hf]; peel_pmg
      · exact all_pmg_flatMap fun e he => compileExpr_preservesMemGlob hnb hnw p.length rank e (hwf.1.2 e he)
      · simp only [WasmLayout.gStatus, WasmLayout.gFP, WasmLayout.gSolLen]; omega
      · simp only [WasmLayout.gFuel, WasmLayout.gFP, WasmLayout.gSolLen]; omega
      · exact fnSafe_of_direct hidxLt hdir
      · exact all_pmg_flatMap fun _ _ => by split <;> peel_pmg
  | copy64 d di s si n =>
    intro _ hwf _; simp only [stmtWf, Bool.and_eq_true] at hwf
    have hwa : ∀ (w : L.WArr) (sL : Nat), warrWf tab nloc w = true →
        (emitWArrTier tab Lyt w).all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true ∧
        (emitWArrLen tab Lyt w sL).all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true ∧
        (∀ idI, idI.all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true →
          (emitWArrLd tab Lyt w sL idI).all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true) ∧
        (∀ idI vI, idI.all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true →
          vI.all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true →
          (emitWArrSt tab Lyt w sL idI vI).all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true) := by
      intro w sL hw
      cases w with
      | plain a =>
        have hp64 : wordIdx tab ↑a < Lyt.nw := by have ⟨_, h2⟩ := tab.pos64_lt hw; simp only [wordIdx, hnw]; omega
        refine ⟨by simp only [emitWArrTier]; peel_pmg, by simp only [emitWArrLen]; peel_pmg,
          fun idI hid => by
            simp only [emitWArrLd]; peel_pmg
            · exact hid
            · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLd64, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega),
          fun idI vI hid hv => by
            simp only [emitWArrSt]; peel_pmg
            · exact hid
            · exact hv
            · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnSt64, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)⟩
      | tier a t =>
        simp only [warrWf, Bool.and_eq_true] at hw
        have hp64 : wordIdx tab ↑a < Lyt.nw := by
          have ⟨_, h2⟩ := tab.pos64_lt (tab.adj64 a hw.1).1; simp only [wordIdx, hnw]; omega
        refine ⟨by simp only [emitWArrTier]; exact compileExpr_preservesMemGlob hnb hnw p.length rank t hw.2,
          by simp only [emitWArrLen]; peel_pmg
             exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLen64t, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega),
          fun idI hid => by
            simp only [emitWArrLd]; peel_pmg
            · exact hid
            · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLd64t, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega),
          fun idI vI hid hv => by
            simp only [emitWArrSt]; peel_pmg
            · exact hid
            · exact hv
            · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnSt64t, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)⟩
    have hd := hwa d nloc hwf.1.1.1.1
    have hs := hwa s (nloc + 2) hwf.1.1.2
    simp only [compileStmt, emitSliceCheck]; peel_pmg
    · exact hd.1
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank di hwf.1.1.1.2
    · exact hs.1
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank si hwf.1.2
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank n hwf.2
    · exact hd.2.1
    · exact hs.2.1
    · exact hd.2.2.2 _ _ (by peel_pmg) (hs.2.2.1 _ (by peel_pmg))
  | copy8w d di s si n =>
    intro _ hwf _; simp only [stmtWf, Bool.and_eq_true] at hwf
    have hwa : ∀ (w : L.WArr) (sL : Nat), warrWf tab nloc w = true →
        (emitWArrTier tab Lyt w).all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true ∧
        (emitWArrLen tab Lyt w sL).all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true ∧
        (∀ idI vI, idI.all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true →
          vI.all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true →
          (emitWArrSt tab Lyt w sL idI vI).all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true) := by
      intro w sL hw
      cases w with
      | plain a =>
        have hp64 : wordIdx tab ↑a < Lyt.nw := by have ⟨_, h2⟩ := tab.pos64_lt hw; simp only [wordIdx, hnw]; omega
        refine ⟨by simp only [emitWArrTier]; peel_pmg, by simp only [emitWArrLen]; peel_pmg,
          fun idI vI hid hv => by
            simp only [emitWArrSt]; peel_pmg
            · exact hid
            · exact hv
            · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnSt64, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)⟩
      | tier a t =>
        simp only [warrWf, Bool.and_eq_true] at hw
        have hp64 : wordIdx tab ↑a < Lyt.nw := by
          have ⟨_, h2⟩ := tab.pos64_lt (tab.adj64 a hw.1).1; simp only [wordIdx, hnw]; omega
        refine ⟨by simp only [emitWArrTier]; exact compileExpr_preservesMemGlob hnb hnw p.length rank t hw.2,
          by simp only [emitWArrLen]; peel_pmg
             exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLen64t, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega),
          fun idI vI hid hv => by
            simp only [emitWArrSt]; peel_pmg
            · exact hid
            · exact hv
            · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnSt64t, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)⟩
    have hbsrc : ∀ idI, idI.all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true →
        (emitBSrcLd tab Lyt s idI).all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true := by
      intro idI hid
      cases s with
      | arr a =>
        have hp8 : tab.pos8 a < Lyt.nb := by rw [hnb]; exact tab.pos8_lt hwf.1.1.2
        simp only [emitBSrcLd]; peel_pmg
        · exact hid
        · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLd8, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
      | rom _ =>
        simp only [emitBSrcLd]; peel_pmg
        · exact hid
        · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLdRomSlice, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
    have hd := hwa d nloc hwf.1.1.1.1
    simp only [compileStmt, emitSliceCheck]; peel_pmg
    · exact hd.1
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank di hwf.1.1.1.2
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank si hwf.1.2
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank n hwf.2
    · exact hd.2.1
    · cases s <;> (simp only [emitBSrcLen]; peel_pmg)
    · exact hd.2.2 _ _ (by peel_pmg) (hbsrc _ (by peel_pmg))
  | scan8 _ s idx e _ =>
    intro _ hwf _; simp only [stmtWf, Bool.and_eq_true] at hwf
    have hbsrc : ∀ idI, idI.all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true →
        (emitBSrcLd tab Lyt s idI).all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP (isDirectOrLHelper Lyt p.length rank)) = true := by
      intro idI hid
      cases s with
      | arr a =>
        have hp8 : tab.pos8 a < Lyt.nb := by rw [hnb]; exact tab.pos8_lt hwf.1.1.1.1.2
        simp only [emitBSrcLd]; peel_pmg
        · exact hid
        · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLd8, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
      | rom _ =>
        simp only [emitBSrcLd]; peel_pmg
        · exact hid
        · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLdRomSlice, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)
    simp only [compileStmt]; peel_pmg
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank idx hwf.1.1.1.2
    · exact compileExpr_preservesMemGlob hnb hnw p.length rank e hwf.1.1.2
    · cases s <;> (simp only [emitBSrcLen]; peel_pmg)
    · exact hbsrc _ (by peel_pmg)
    · exact fnSafe_of_lt_stackGrow (by simp [WasmLayout.fnLdRomSlice, WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega)

theorem directOrLHelper_preservesMemGlob {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {mod : Module} (hp : ProgModWf tab Lyt fnTree p mod) :
    ∀ fnIdx fn, isDirectOrLHelper Lyt p.length hp.directRank fnIdx = true →
      mod.funcs[fnIdx]? = some fn →
      fn.body.all (Instr.preservesMemGlob Lyt.memStack Lyt.gFP
        (isDirectOrLHelper Lyt p.length hp.directRank)) = true := by
  intro fnIdx fn hsafe hget
  simp only [isDirectOrLHelper, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsafe
  rcases hsafe with hlt | ⟨⟨hge, hhi⟩, hdir⟩
  · exact helper_lt_stackGrow_preservesMemGlob hp.toModuleWfFor p.length hp.directRank fnIdx fn hlt hget
  · let idx := fnIdx - Lyt.helperCount
    have hidxLt : idx < p.length := by omega
    obtain ⟨⟨f, fd⟩, hgetP⟩ : ∃ x, p[idx]? = some x := Option.isSome_iff_exists.mp (by simp [hidxLt])
    have hfnEq : fnIdx = Lyt.fnOfL idx := by simp only [idx, WasmLayout.fnOfL]; omega
    rw [hfnEq, mod_fnOfL_direct hp hgetP hdir] at hget
    cases hget
    have hfdWf := hp.allFns f fd (List.mem_of_getElem? hgetP)
    simp only [fnWf, Bool.and_eq_true] at hfdWf
    have hdirBody := directRank_body_direct hp hgetP hdir
    simp only [compileFn]
    exact all_pmg_append
      (compileStmt_preservesMemGlob hp.toModuleWfFor.nbEq hp.toModuleWfFor.nwEq
        hp.toModuleWfFor.nresEq hp.toModuleWfFor.ngEq hp.treeEq hp.directRank fd.body none hfdWf.2 hdirBody)
      (zeroResFrom_preservesMemGlob Lyt p.length hp.directRank 0)

/-- Executing any direct-only statement preserves locals `≥ nloc + 6` (including `pcLoc`)
    as well as `memStack`, `gFP .. gAction`, and `tables`. -/
theorem compileStmt_frame_preserved {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {mod : Module} (hp : ProgModWf tab Lyt fnTree p mod)
    (oracle : GrowOracle) (fuel : Nat) (lbls : List Nat)
    {nloc : Nat} (s : L.Stmt) (brk : Option Nat) (locs : Array Val) (st : Store)
    (hwf : stmtWf tab fnTree (progParamArity p) nloc s = true)
    (hdir : stmtOnlyDirect fnTree hp.directRank s = true) :
    (evalInstrs mod oracle fuel 0 lbls (compileStmt tab Lyt fnTree nloc brk s) [] locs st).locsAboveEq (nloc + 6) locs ∧
    (evalInstrs mod oracle fuel 0 lbls (compileStmt tab Lyt fnTree nloc brk s) [] locs st).memGlobEq Lyt.memStack Lyt.gFP st :=
  ⟨evalInstrs_localsBelow mod oracle (nloc + 6) fuel 0 lbls _ [] locs st
      (compileStmt_localsBelow tab Lyt fnTree (progParamArity p) nloc s brk hwf),
   evalInstrs_preservesMemGlob mod oracle Lyt.memStack Lyt.gFP
      (isDirectOrLHelper Lyt p.length hp.directRank)
      (directOrLHelper_preservesMemGlob hp) fuel 0 lbls _ [] locs st
      (compileStmt_preservesMemGlob hp.toModuleWfFor.nbEq hp.toModuleWfFor.nwEq
        hp.toModuleWfFor.nresEq hp.toModuleWfFor.ngEq hp.treeEq hp.directRank s brk hwf hdir)⟩

/-- Direct calls (`compileFn`) also preserve `memStack`, `gFP .. gAction`, and `tables`. -/
theorem evalCall_direct_trampFrame {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {mod : Module} (hp : ProgModWf tab Lyt fnTree p mod)
    (oracle : GrowOracle) (fuel : Nat) {idx : Nat} (hlt : idx < p.length)
    (hdir : 0 < hp.directRank.getD idx 0) (args : List Val) (st : Store) :
    (evalCall mod oracle fuel (Lyt.fnOfL idx) args st).memGlobEq Lyt.memStack Lyt.gFP st :=
  (evalLoop_evalCall_preservesMemGlob mod oracle Lyt.memStack Lyt.gFP
    (isDirectOrLHelper Lyt p.length hp.directRank)
    (directOrLHelper_preservesMemGlob hp) fuel).2
    (Lyt.fnOfL idx) args st (fnSafe_of_direct hlt hdir)

/-! ## Section 2: `memStack` word load/store & frame transfer lemmas -/

theorem evalInstr_loadStackWord (mod : Module) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) (Lyt : WasmLayout) {sm : MemInst} {fp v : L.Word} {offWords : Nat}
    (stk : List Val) (locs : Array Val) (st : Store)
    (hsm : st.mems[Lyt.memStack]? = some sm) (his64 : sm.is64 = true)
    (hfp : fp.toNat < capWords)
    (hrd : readU64LE sm.data (8 * (fp.toNat + offWords)) = some v) :
    evalInstr mod oracle fuel fnRet lbls
      (.i64_load { align := 3, memIdx := Lyt.memStack, offset := 8 * offWords })
      (.i64 (fp <<< 3) :: stk) locs st =
      .normal (.i64 v :: stk) locs st := by
  have hshl : (fp <<< 3).toNat = 8 * fp.toNat := u64_shl3 hfp
  have haddr : (fp <<< 3).toNat + 8 * offWords = 8 * (fp.toNat + offWords) := by omega
  simp only [evalInstr, stepInstr, hsm, his64, memAddrNat, ↓reduceIte, haddr, hrd]

theorem evalInstr_storeStackWord {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store} (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (hfrozLt : ∀ j ∈ Lyt.frozenW, j < Lyt.nw)
    (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat)
    {sm : MemInst} {fp v : L.Word} {offWords : Nat}
    (stk : List Val) (locs : Array Val)
    (hsm : st.mems[Lyt.memStack]? = some sm) (hsmWf : StackMemWf sm)
    (hfp : fp.toNat < capWords) (hfit : fp.toNat + offWords < sm.pages * 8192) :
    ∃ sm' st',
      evalInstr mod oracle fuel fnRet lbls
        (.i64_store { align := 3, memIdx := Lyt.memStack, offset := 8 * offWords })
        (.i64 v :: .i64 (fp <<< 3) :: stk) locs st = .normal stk locs st' ∧
      MemRel tab Lyt frozenRO m st' ∧
      LFrame tab Lyt frozenRO m m st st' ∧
      st'.globals = st.globals ∧
      st'.tables = st.tables ∧
      st'.mems[Lyt.memStack]? = some sm' ∧
      StackMemWf sm' ∧
      sm'.pages = sm.pages ∧
      readU64LE sm'.data (8 * (fp.toNat + offWords)) = some v ∧
      (∀ w, w ≠ fp.toNat + offWords → readU64LE sm'.data (8 * w) = readU64LE sm.data (8 * w)) := by
  have ⟨hmLt, hsmGet⟩ := Array.getElem?_eq_some_iff.mp hsm
  have hshl : (fp <<< 3).toNat = 8 * fp.toNat := u64_shl3 hfp
  have haddr : (fp <<< 3).toNat + 8 * offWords = 8 * (fp.toNat + offWords) := by omega
  have h8fit : 8 * (fp.toNat + offWords) + 8 ≤ sm.data.size := by
    rw [hsmWf.1.1]; simp only [pageSize]; omega
  obtain ⟨data', hwr, hsz, hrdSame, houtside⟩ := readU64LE_writeU64LE_same (v := v) h8fit
  let sm' : MemInst := { sm with data := data' }
  let st' : Store := { st with mems := st.mems.set Lyt.memStack sm' hmLt }
  have hsm'Wf : StackMemWf sm' :=
    ⟨⟨by simp [sm', hsz, hsmWf.1.1], hsmWf.1.2.1, hsmWf.1.2.2⟩, hsmWf.2⟩
  have hsm'sz : sm'.data.size = sm.data.size := hsz
  have ⟨hrel', hfr'⟩ := memRel_updateStackMem hm hrel hfrozLt hmLt sm' st.growCount hsm'Wf
  refine ⟨sm', st', ?_, hrel', hfr', rfl, rfl, Array.getElem?_set_self hmLt, hsm'Wf, rfl, hrdSame, ?_⟩
  · simp only [evalInstr, stepInstr, hmLt, ↓reduceDIte, hsmGet, hsmWf.2.1, memAddrNat, ↓reduceIte,
      haddr, hwr, st', sm']
  · intro w hne
    by_cases hw : 8 * w + 8 ≤ sm.data.size
    · exact readU64LE_congr (by omega) hw fun k hk => houtside (8 * w + k) (by omega) (by omega)
    · simp only [readU64LE, hw, show ¬ (8 * w + 8 ≤ sm'.data.size) by omega, ↓reduceDIte]

private theorem evalInstrs_loadLocalsLoop (mod : Module) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) (Lyt : WasmLayout) (fpBytesLoc : Nat) {sm : MemInst} {fp : L.Word}
    (st : Store) (hsm : st.mems[Lyt.memStack]? = some sm) (his64 : sm.is64 = true)
    (hfp : fp.toNat < capWords) (vals : Nat → L.Word) :
    ∀ (count : Nat) (locs : Array Val),
      count ≤ fpBytesLoc →
      fpBytesLoc < locs.size →
      locs[fpBytesLoc]? = some (.i64 (fp <<< 3)) →
      (∀ i (hi : i < locs.size), ∃ w, locs[i] = .i64 w) →
      (∀ k < count, readU64LE sm.data (8 * (fp.toNat + 3 + k)) = some (vals k)) →
      ∃ locs',
        evalInstrs mod oracle fuel fnRet lbls
          ((List.range count).flatMap fun k =>
            [.local_get fpBytesLoc,
             .i64_load { align := 3, memIdx := Lyt.memStack, offset := 8 * (3 + k) },
             .local_set k]) [] locs st = .normal [] locs' st ∧
        locs'.size = locs.size ∧
        (∀ i (hi : i < locs'.size), ∃ w, locs'[i] = .i64 w) ∧
        (∀ k < count, locs'[k]? = some (.i64 (vals k))) ∧
        (∀ k, count ≤ k → locs'[k]? = locs[k]?)
  | 0, locs, _, _, _, hall, _ =>
    ⟨locs, rfl, rfl, hall, (fun _ hk => nomatch hk), fun _ _ => rfl⟩
  | count + 1, locs, hle, hfpLt, hfpVal, hall, hrd => by
    obtain ⟨locs1, hev1, hsz1, hall1, hload1, hkeep1⟩ :=
      evalInstrs_loadLocalsLoop mod oracle fuel fnRet lbls Lyt fpBytesLoc st hsm his64 hfp vals
        count locs (by omega) hfpLt hfpVal hall (fun k hk => hrd k (by omega))
    have hfpVal1 : locs1[fpBytesLoc]? = some (.i64 (fp <<< 3)) := by
      rw [hkeep1 fpBytesLoc (by omega)]; exact hfpVal
    have hcntLt : count < locs1.size := by omega
    obtain ⟨w0, hw0⟩ := hall1 count hcntLt
    have hgetC : locs1[count]? = some (.i64 w0) := by rw [Array.getElem?_eq_getElem hcntLt, hw0]
    have hrdC : readU64LE sm.data (8 * (fp.toNat + (3 + count))) = some (vals count) := by
      simpa [Nat.add_assoc] using hrd count (Nat.lt_succ_self count)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalInstrs_append, hev1]
    dsimp only []
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hfpVal1]
    rw [evalInstrs_cons, evalInstr_loadStackWord mod oracle fuel fnRet lbls Lyt [] locs1 st hsm his64 hfp hrdC]
    dsimp only []
    rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle fuel fnRet lbls [] locs1 st hgetC]
    let locs2 := locs1.set count (.i64 (vals count)) hcntLt
    refine ⟨locs2, rfl, by simp [locs2, hsz1], ?_, ?_, ?_⟩
    · intro i hi
      by_cases hic : i = count
      · subst i; exact ⟨vals count, by simp [locs2]⟩
      · rw [Array.getElem_set_ne (h := Ne.symm hic)]
        exact hall1 i (by simpa [locs2] using hi)
    · intro k hk
      by_cases hkc : k = count
      · subst k; exact Array.getElem?_set_self hcntLt
      · rw [Array.getElem?_set_ne hcntLt (Ne.symm hkc)]
        exact hload1 k (by omega)
    · intro k hk
      rw [Array.getElem?_set_ne hcntLt (by omega)]
      exact hkeep1 k (by omega)

/-- Soundness of `emitLoadLocals`: loads `count` words from `memStack[gFP + 3 .. gFP + 3 + count)`
    into locals `0 .. count - 1`. -/
theorem evalInstrs_emitLoadLocals (mod : Module) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) (Lyt : WasmLayout) (fpBytesLoc count : Nat)
    {sm : MemInst} {fp : L.Word} (locs : Array Val) (st : Store) (vals : Nat → L.Word)
    (hsm : st.mems[Lyt.memStack]? = some sm) (his64 : sm.is64 = true)
    (hgfp : st.globals[Lyt.gFP]? = some (.i64 fp)) (hfp : fp.toNat < capWords)
    (hle : count ≤ fpBytesLoc) (hfpLt : fpBytesLoc < locs.size)
    (hall : ∀ i (hi : i < locs.size), ∃ w, locs[i] = .i64 w)
    (hrd : ∀ k < count, readU64LE sm.data (8 * (fp.toNat + 3 + k)) = some (vals k)) :
    ∃ locs',
      evalInstrs mod oracle fuel fnRet lbls (emitLoadLocals Lyt fpBytesLoc count) [] locs st =
        .normal [] locs' st ∧
      locs'.size = locs.size ∧
      (∀ i (hi : i < locs'.size), ∃ w, locs'[i] = .i64 w) ∧
      (∀ k < count, locs'[k]? = some (.i64 (vals k))) ∧
      (∀ k, count ≤ k → k ≠ fpBytesLoc → locs'[k]? = locs[k]?) := by
  unfold emitLoadLocals
  by_cases hcz : count = 0
  · subst hcz; exact ⟨locs, rfl, rfl, hall, (fun _ hk => nomatch hk), fun _ _ _ => rfl⟩
  · simp only [beq_iff_eq, hcz, ↓reduceIte]
    rw [evalInstrs_append]
    obtain ⟨w0, hw0⟩ := hall fpBytesLoc hfpLt
    have hgetFp : locs[fpBytesLoc]? = some (.i64 w0) := by rw [Array.getElem?_eq_getElem hfpLt, hw0]
    let locs0 := locs.set fpBytesLoc (.i64 (fp <<< 3)) hfpLt
    have hpre : evalInstrs mod oracle fuel fnRet lbls
        [.global_get Lyt.gFP, .i64_const 3, .i64_shl, .local_set fpBytesLoc] [] locs st =
        .normal [] locs0 st := by
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgfp]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle fuel fnRet lbls [] locs st hgetFp]
    rw [hpre]; dsimp only []
    have hall0 : ∀ i (hi : i < locs0.size), ∃ w, locs0[i] = .i64 w := by
      intro i hi
      by_cases hif : i = fpBytesLoc
      · subst i; exact ⟨fp <<< 3, by simp [locs0]⟩
      · rw [Array.getElem_set_ne (h := Ne.symm hif)]
        exact hall i (by simpa [locs0] using hi)
    obtain ⟨locs', hev', hsz', hall', hload', hkeep'⟩ :=
      evalInstrs_loadLocalsLoop mod oracle fuel fnRet lbls Lyt fpBytesLoc st hsm his64 hfp vals
        count locs0 hle (by simp [locs0, hfpLt]) (Array.getElem?_set_self hfpLt) hall0 hrd
    refine ⟨locs', hev', by simp [hsz', locs0], hall', hload', fun k hk hne => ?_⟩
    rw [hkeep' k hk, Array.getElem?_set_ne hfpLt (Ne.symm hne)]

private theorem evalInstrs_spillLocalsLoop {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} (hm : ModuleWfFor tab Lyt mod) (hfrozLt : ∀ j ∈ Lyt.frozenW, j < Lyt.nw)
    (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat) (fpBytesLoc : Nat)
    {fp : L.Word} (loc : L.Locals) (locs : Array Val)
    (hfp : fp.toNat < capWords) (hfpVal : locs[fpBytesLoc]? = some (.i64 (fp <<< 3))) :
    ∀ (count : Nat) (sm : MemInst) (st : Store),
      MemRel tab Lyt frozenRO m st →
      st.mems[Lyt.memStack]? = some sm →
      StackMemWf sm →
      fp.toNat + 3 + count ≤ sm.pages * 8192 →
      (∀ k < count, locs[k]? = some (.i64 (loc k))) →
      ∃ sm' st',
        evalInstrs mod oracle fuel fnRet lbls
          ((List.range count).flatMap fun k =>
            [.local_get fpBytesLoc, .local_get k,
             .i64_store { align := 3, memIdx := Lyt.memStack, offset := 8 * (3 + k) }]) [] locs st =
          .normal [] locs st' ∧
        MemRel tab Lyt frozenRO m st' ∧
        LFrame tab Lyt frozenRO m m st st' ∧
        st'.globals = st.globals ∧
        st'.tables = st.tables ∧
        st'.mems[Lyt.memStack]? = some sm' ∧
        StackMemWf sm' ∧
        sm'.pages = sm.pages ∧
        (∀ k < count, readU64LE sm'.data (8 * (fp.toNat + 3 + k)) = some (loc k)) ∧
        (∀ w, (w < fp.toNat + 3 ∨ fp.toNat + 3 + count ≤ w) →
          readU64LE sm'.data (8 * w) = readU64LE sm.data (8 * w))
  | 0, sm, st, hrel, hsm, hsmWf, _, _ =>
    ⟨sm, st, rfl, hrel, LFrame.refl .., rfl, rfl, hsm, hsmWf, rfl, (fun _ hk => nomatch hk), fun _ _ => rfl⟩
  | count + 1, sm, st, hrel, hsm, hsmWf, hfit, hlocs => by
    obtain ⟨sm1, st1, hev1, hrel1, hfr1, hgl1, htb1, hsm1, hsm1Wf, hpg1, hsp1, hout1⟩ :=
      evalInstrs_spillLocalsLoop hm hfrozLt oracle fuel fnRet lbls fpBytesLoc loc locs hfp hfpVal
        count sm st hrel hsm hsmWf (by omega) (fun k hk => hlocs k (by omega))
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalInstrs_append, hev1]
    dsimp only []
    have hgetC := hlocs count (Nat.lt_succ_self count)
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hfpVal]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgetC]
    rw [evalInstrs_singleton]
    obtain ⟨sm2, st2, hst2, hrel2, hfr2, hgl2, htb2, hsm2, hsm2Wf, hpg2, hrd2, hout2⟩ :=
      evalInstr_storeStackWord hm hrel1 hfrozLt oracle fuel fnRet lbls (offWords := 3 + count)
        (v := loc count) [] locs hsm1 hsm1Wf hfp (by omega)
    rw [hst2]
    refine ⟨sm2, st2, rfl, hrel2, hfr1.trans hfr2, hgl2.trans hgl1, htb2.trans htb1,
      hsm2, hsm2Wf, hpg2.trans hpg1, ?_, ?_⟩
    · intro k hk
      by_cases hkc : k = count
      · subst k; simpa [Nat.add_assoc] using hrd2
      · rw [hout2 (fp.toNat + 3 + k) (by omega)]
        exact hsp1 k (by omega)
    · intro w hdisj
      rw [hout2 w (by omega)]
      exact hout1 w (by omega)

/-- Soundness of `emitSpillLocals`: spills locals `0 .. count - 1` into `memStack[gFP + 3 .. gFP + 3 + count)`,
    leaving all words outside `[gFP + 3, gFP + 3 + count)` and all locals `≠ fpBytesLoc` untouched. -/
theorem evalInstrs_emitSpillLocals {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store} (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (hfrozLt : ∀ j ∈ Lyt.frozenW, j < Lyt.nw)
    (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat) (fpBytesLoc count : Nat)
    {sm : MemInst} {fp : L.Word} (loc : L.Locals) (locs : Array Val)
    (hsm : st.mems[Lyt.memStack]? = some sm) (hsmWf : StackMemWf sm)
    (hgfp : st.globals[Lyt.gFP]? = some (.i64 fp)) (hfp : fp.toNat < capWords)
    (hfit : fp.toNat + 3 + count ≤ sm.pages * 8192)
    (hle : count ≤ fpBytesLoc) (hfpLt : fpBytesLoc < locs.size)
    (hall : ∀ i (hi : i < locs.size), ∃ w, locs[i] = .i64 w)
    (hlocs : ∀ k < count, locs[k]? = some (.i64 (loc k))) :
    ∃ locs' sm' st',
      evalInstrs mod oracle fuel fnRet lbls (emitSpillLocals Lyt fpBytesLoc count) [] locs st =
        .normal [] locs' st' ∧
      MemRel tab Lyt frozenRO m st' ∧
      LFrame tab Lyt frozenRO m m st st' ∧
      st'.globals = st.globals ∧
      st'.tables = st.tables ∧
      st'.mems[Lyt.memStack]? = some sm' ∧
      StackMemWf sm' ∧
      sm'.pages = sm.pages ∧
      (∀ k < count, readU64LE sm'.data (8 * (fp.toNat + 3 + k)) = some (loc k)) ∧
      (∀ w, (w < fp.toNat + 3 ∨ fp.toNat + 3 + count ≤ w) →
        readU64LE sm'.data (8 * w) = readU64LE sm.data (8 * w)) ∧
      locs'.size = locs.size ∧
      (∀ i (hi : i < locs'.size), ∃ w, locs'[i] = .i64 w) ∧
      (∀ k, k ≠ fpBytesLoc → locs'[k]? = locs[k]?) := by
  unfold emitSpillLocals
  by_cases hcz : count = 0
  · subst hcz
    exact ⟨locs, sm, st, rfl, hrel, LFrame.refl .., rfl, rfl, hsm, hsmWf, rfl,
      (fun _ hk => nomatch hk), (fun _ _ => rfl), rfl, hall, fun _ _ => rfl⟩
  · simp only [beq_iff_eq, hcz, ↓reduceIte]
    rw [evalInstrs_append]
    obtain ⟨w0, hw0⟩ := hall fpBytesLoc hfpLt
    have hgetFp : locs[fpBytesLoc]? = some (.i64 w0) := by rw [Array.getElem?_eq_getElem hfpLt, hw0]
    let locs0 := locs.set fpBytesLoc (.i64 (fp <<< 3)) hfpLt
    have hpre : evalInstrs mod oracle fuel fnRet lbls
        [.global_get Lyt.gFP, .i64_const 3, .i64_shl, .local_set fpBytesLoc] [] locs st =
        .normal [] locs0 st := by
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgfp]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle fuel fnRet lbls [] locs st hgetFp]
    rw [hpre]; dsimp only []
    have hlocs0 : ∀ k < count, locs0[k]? = some (.i64 (loc k)) := fun k hk => by
      rw [Array.getElem?_set_ne hfpLt (by omega)]; exact hlocs k hk
    have hall0 : ∀ i (hi : i < locs0.size), ∃ w, locs0[i] = .i64 w := by
      intro i hi
      by_cases hif : i = fpBytesLoc
      · subst i; exact ⟨fp <<< 3, by simp [locs0]⟩
      · rw [Array.getElem_set_ne (h := Ne.symm hif)]
        exact hall i (by simpa [locs0] using hi)
    obtain ⟨sm', st', hev', hrel', hfr', hgl', htb', hsm', hsm'Wf, hpg', hsp', hout'⟩ :=
      evalInstrs_spillLocalsLoop hm hfrozLt oracle fuel fnRet lbls fpBytesLoc loc locs0 hfp
        (Array.getElem?_set_self hfpLt) count sm st hrel hsm hsmWf hfit hlocs0
    exact ⟨locs0, sm', st', hev', hrel', hfr', hgl', htb', hsm', hsm'Wf, hpg', hsp', hout',
      by simp [locs0], hall0, fun k hne => Array.getElem?_set_ne hfpLt (Ne.symm hne)⟩

/-- Soundness of staging call arguments into `memStack[gSP + 3 + base ..]` in `CfgBlock.call`. -/
theorem evalInstrs_storeCallArgs {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {nloc : Nat} {loc : L.Locals} {locs : Array Val}
    (hm : ModuleWfFor tab Lyt mod) (hfrozLt : ∀ j ∈ Lyt.frozenW, j < Lyt.nw)
    (hloc : LocRel nloc loc locs)
    (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat) {sp : L.Word}
    (hsp : sp.toNat < capWords) :
    ∀ (args : List L.Expr) (base : Nat) (sm : MemInst) (st : Store),
      args.all (exprWf tab nloc) = true →
      MemRel tab Lyt frozenRO m st →
      st.mems[Lyt.memStack]? = some sm →
      StackMemWf sm →
      st.globals[Lyt.gSP]? = some (.i64 sp) →
      sp.toNat + 3 + base + args.length ≤ sm.pages * 8192 →
      evalInstrs mod oracle fuel fnRet lbls
        ((args.zipIdx base).flatMap fun (e, k) =>
          [.global_get Lyt.gSP, .i64_const 3, .i64_shl] ++
          compileExpr tab Lyt e ++
          [.i64_store { align := 3, memIdx := Lyt.memStack, offset := 8 * (3 + k) }])
        [] locs st = .exhausted ∨
      evalInstrs mod oracle fuel fnRet lbls
        ((args.zipIdx base).flatMap fun (e, k) =>
          [.global_get Lyt.gSP, .i64_const 3, .i64_shl] ++
          compileExpr tab Lyt e ++
          [.i64_store { align := 3, memIdx := Lyt.memStack, offset := 8 * (3 + k) }])
        [] locs st = .trap ∨
      ∃ (vs : List L.Word) (sm' : MemInst) (st' : Store),
        vs.length = args.length ∧
        evalInstrs mod oracle fuel fnRet lbls
          ((args.zipIdx base).flatMap fun (e, k) =>
            [.global_get Lyt.gSP, .i64_const 3, .i64_shl] ++
            compileExpr tab Lyt e ++
            [.i64_store { align := 3, memIdx := Lyt.memStack, offset := 8 * (3 + k) }])
          [] locs st = .normal [] locs st' ∧
        (L.evalArgs args).run ⟨m, loc⟩ = .ok (vs, ⟨m, loc⟩) ∧
        MemRel tab Lyt frozenRO m st' ∧
        LFrame tab Lyt frozenRO m m st st' ∧
        st'.globals = st.globals ∧
        st'.tables = st.tables ∧
        st'.mems[Lyt.memStack]? = some sm' ∧
        StackMemWf sm' ∧
        sm'.pages = sm.pages ∧
        (∀ k (hk : k < vs.length), readU64LE sm'.data (8 * (sp.toNat + 3 + base + k)) = some vs[k]) ∧
        (∀ w, (w < sp.toNat + 3 + base ∨ sp.toNat + 3 + base + vs.length ≤ w) →
          readU64LE sm'.data (8 * w) = readU64LE sm.data (8 * w))
  | [], base, sm, st, _, hrel, hsm, hsmWf, _, _ =>
    Or.inr (Or.inr ⟨[], sm, st, rfl, rfl, rfl, hrel, LFrame.refl .., rfl, rfl, hsm, hsmWf, rfl,
      (fun _ hk => nomatch hk), fun _ _ => rfl⟩)
  | e :: es, base, sm, st, hwf, hrel, hsm, hsmWf, hgsp, hfit => by
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    simp only [List.zipIdx_cons, List.flatMap_cons]
    rw [evalInstrs_append, evalInstrs_append, evalInstrs_append]
    have hpre : evalInstrs mod oracle fuel fnRet lbls
        [.global_get Lyt.gSP, .i64_const 3, .i64_shl] [] locs st =
        .normal [.i64 (sp <<< 3)] locs st := by
      simp only [evalInstrs, stepInstrs, stepInstr, hgsp]
    rw [hpre]; dsimp only []
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls e hwf.1 [.i64 (sp <<< 3)] with
      he | ht | ⟨v, hxe, hee⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxe]; dsimp only []
      rw [evalInstrs_singleton]
      obtain ⟨sm1, st1, hst1, hrel1, hfr1, hgl1, htb1, hsm1, hsm1Wf, hpg1, hrd1, hout1⟩ :=
        evalInstr_storeStackWord hm hrel hfrozLt oracle fuel fnRet lbls (offWords := 3 + base)
          (v := v) [] locs hsm hsmWf hsp (by simp only [List.length_cons] at hfit; omega)
      rw [hst1]; dsimp only []
      have hgsp1 : st1.globals[Lyt.gSP]? = some (.i64 sp) := by rw [hgl1]; exact hgsp
      rcases evalInstrs_storeCallArgs hm hfrozLt hloc oracle fuel fnRet lbls hsp
          es (base + 1) sm1 st1 hwf.2 hrel1 hsm1 hsm1Wf hgsp1 (by simp only [List.length_cons] at hfit; omega) with
        he | ht | ⟨vs, sm2, st2, hvlen, hev2, hees, hrel2, hfr2, hgl2, htb2, hsm2, hsm2Wf, hpg2, hrd2, hout2⟩
      · left; exact he
      · right; left; exact ht
      · right; right
        refine ⟨v :: vs, sm2, st2, by simp [hvlen], hev2, ?_, hrel2, hfr1.trans hfr2,
          hgl2.trans hgl1, htb2.trans htb1, hsm2, hsm2Wf, hpg2.trans hpg1, ?_, ?_⟩
        · simp only [L.evalArgs, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure,
            Except.pure] at hee hees ⊢
          rw [hee]; dsimp only []; rw [hees]
        · intro k hk
          cases k with
          | zero =>
            rw [hout2 (sp.toNat + 3 + base + 0) (by omega)]
            simpa [Nat.add_assoc] using hrd1
          | succ k =>
            have h := hrd2 k (by simp at hk; omega)
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
        · intro w hdisj
          rw [hout2 w (by simp at hdisj; omega)]
          exact hout1 w (by simp at hdisj; omega)

private theorem list_drop_headD' {α : Type} (rs : List α) (off : Nat) (d : α) :
    (rs.drop off).headD d = rs.getD off d := by
  cases h : rs[off]? with
  | none =>
    have hge : rs.length ≤ off := List.getElem?_eq_none_iff.mp h
    simp [List.drop_eq_nil_of_le hge, List.getD, h]
  | some v =>
    have hlt : off < rs.length := (List.getElem?_eq_some_iff.mp h).1
    have hdrop : rs.drop off = v :: rs.drop (off + 1) := by
      have := List.drop_eq_getElem_cons hlt
      rw [(List.getElem?_eq_some_iff.mp h).2] at this
      exact this
    simp [hdrop, List.getD, h]

/-- Soundness of `CfgBlock.recv` result assignment, preserving `LocRel` AND `LocsAboveEq`. -/
theorem evalInstrs_recvLocs {nloc : Nat} (Lyt : WasmLayout) (mod : Module)
    (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat) (m : L.Mem) (st : Store)
    (rs : List L.Word) (hres : ∀ i < Lyt.nres, st.globals[Lyt.gRes i]? = some (.i64 (rs.getD i 0))) :
    ∀ (xs : List L.Var) (off : Nat) (loc : L.Locals) (locs : Array Val),
      off + xs.length ≤ Lyt.nres →
      xs.all (fun x => decide (x < nloc)) = true →
      LocRel nloc loc locs →
      ∃ locs',
        evalInstrs mod oracle fuel fnRet lbls
          ((xs.zipIdx off).flatMap fun (x, i) =>
            if i < Lyt.nres then [.global_get (Lyt.gRes i), .local_set x]
            else [.i64_const 0, .local_set x]) [] locs st = .normal [] locs' st ∧
        LocRel nloc (L.St.setLocs ⟨m, loc⟩ xs (rs.drop off)).loc locs' ∧
        LocsAboveEq nloc locs locs'
  | [], _, loc, locs, _, _, hloc => ⟨locs, rfl, hloc, LocsAboveEq.refl nloc locs⟩
  | x :: xs, off, loc, locs, hle, hall, hloc => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨hx, hxs⟩ := hall
    have hx' : (x : Nat) < nloc := hx
    simp only [List.length_cons] at hle
    have hoff : off < Lyt.nres := by omega
    simp only [List.zipIdx_cons, List.flatMap_cons, hoff, ↓reduceIte]
    rw [evalInstrs_append]
    have hget := hloc.agree x hx'
    have hltX := (Array.getElem?_eq_some_iff.mp hget).1
    have hstep1 : evalInstrs mod oracle fuel fnRet lbls
        [.global_get (Lyt.gRes off), .local_set x] [] locs st =
        .normal [] (locs.set x (.i64 (rs.getD off 0)) hltX) st := by
      rw [evalInstrs_cons]
      have hg : evalInstr mod oracle fuel fnRet lbls (.global_get (Lyt.gRes off)) [] locs st =
          .normal [.i64 (rs.getD off 0)] locs st := by
        simp [evalInstr, stepInstr, hres off hoff]
      rw [hg]; dsimp only []; rw [evalInstrs_singleton]
      exact evalInstr_local_set_i64 mod oracle fuel fnRet lbls [] locs st hget
    rw [hstep1]; dsimp only []
    have hloc1 := hloc.setLoc hx' (rs.getD off 0)
    have hab1 : LocsAboveEq nloc locs (locs.set x (.i64 (rs.getD off 0)) hltX) :=
      LocsAboveEq.set_lt (Nat.lt_of_lt_of_le hx' (Nat.le_add_right _ _)) hltX _
    obtain ⟨locs', hev', hloc', hab2⟩ := evalInstrs_recvLocs Lyt mod oracle fuel fnRet lbls m st rs hres
      xs (off + 1) (fun y => if y = x then rs.getD off 0 else loc y) _ (by omega) hxs hloc1
    refine ⟨locs', hev', ?_, hab1.trans hab2⟩
    have htail : (rs.drop off).tail = rs.drop (off + 1) := by
      rw [← List.drop_one, List.drop_drop, Nat.add_comm]
    simpa only [L.St.setLocs, L.St.setLoc, list_drop_headD', htail] using hloc'

end ConAguaWasm.Compiler
