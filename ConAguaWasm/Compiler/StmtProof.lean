import ConAguaWasm.Compiler.ExprProof

/-!
# Simulation Proofs for Statements & Functions (`ConAguaWasm.Compiler.StmtProof`)

Proves end-to-end simulation of `compileStmt` and `compileFn` over ALL Wasm interpreter fuels
and ALL non-deterministic `GrowOracle`s:
- `ProgModWf`: module well-formedness extending `ModuleWfFor` with compiled L functions.
- `evalInstrs_compileStmt`: statement-level simulation relating Wasm execution to `L.exec`.
- `evalCall_compileFn`: function-level simulation relating Wasm calls to `L.run`.
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-! ## Program-module well-formedness -/

structure ProgModWf (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree)
    (p : L.Prog) (mod : Module) extends ModuleWfFor tab Lyt mod where
  directRank : Array Nat
  nFnsEq : Lyt.nFns = p.length
  nFnsLt : Lyt.nFns < 2 ^ 32
  treeEq : fnIdxTree p = some fnTree
  fnsEq : ∀ i < p.length,
    mod.funcs[Lyt.fnOfL i]? = (p[i]?).map (fun (_, fd) => compileOneFn tab Lyt fnTree (progNLocals p) directRank i fd)
  rankWf : directRankWf p fnTree directRank maxDirectRank = true
  allFns : ∀ f fd, (f, fd) ∈ p → fnWf tab fnTree (progParamArity p) fd = true
  maxParamsGeFn : ∀ f fd, (f, fd) ∈ p → fd.nparams ≤ Lyt.maxParams
  maxLocalsGeFn : ∀ f fd, (f, fd) ∈ p → fd.nlocals ≤ Lyt.maxLocals
  maxLocalsLe : 3 + Lyt.maxLocals ≤ capWords
  frozenWLt : ∀ j ∈ Lyt.frozenW, j < Lyt.nw

theorem mod_fnOfL_direct {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree} {p : L.Prog} {mod : Module}
    (hp : ProgModWf tab Lyt fnTree p mod) {idx : Nat} {f : L.FnName} {fd : L.FunDecl}
    (hget : p[idx]? = some (f, fd)) (hdir : 0 < hp.directRank.getD idx 0) :
    mod.funcs[Lyt.fnOfL idx]? = some (compileFn tab Lyt fnTree fd) := by
  have hlt : idx < p.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [hp.fnsEq idx hlt, hget]
  simp only [Option.map_some, compileOneFn, hdir, ↓reduceIte]

theorem mod_fnOfL_cfg {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree} {p : L.Prog} {mod : Module}
    (hp : ProgModWf tab Lyt fnTree p mod) {idx : Nat} {f : L.FnName} {fd : L.FunDecl}
    (hget : p[idx]? = some (f, fd)) (hcfg : hp.directRank.getD idx 0 = 0) :
    mod.funcs[Lyt.fnOfL idx]? = some (compileCfgFn tab Lyt fnTree (progNLocals p) hp.directRank idx fd) := by
  have hlt : idx < p.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [hp.fnsEq idx hlt, hget]
  simp only [Option.map_some, compileOneFn, hcfg, Nat.lt_irrefl, ↓reduceIte]

theorem directRank_body_direct {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree} {p : L.Prog} {mod : Module}
    (hp : ProgModWf tab Lyt fnTree p mod) {idx : Nat} {f : L.FnName} {fd : L.FunDecl}
    (hget : p[idx]? = some (f, fd)) (hdir : 0 < hp.directRank.getD idx 0) :
    stmtOnlyDirect fnTree hp.directRank fd.body = true := by
  have hwf := hp.rankWf
  simp only [directRankWf, List.all_eq_true] at hwf
  have hmem : ((f, fd), idx) ∈ p.zipIdx := by
    have hlt : idx < p.length := (List.getElem?_eq_some_iff.mp hget).1
    have hgetZ : (p.zipIdx)[idx]? = some ((f, fd), idx) := by
      simp [List.getElem?_zipIdx, hget]
    exact List.mem_of_getElem? hgetZ
  have hfn := hwf ((f, fd), idx) hmem
  simp only [fnDirectRankWf, beq_iff_eq, show hp.directRank.getD idx 0 ≠ 0 by omega,
    ↓reduceIte, Bool.and_eq_true] at hfn
  exact stmtOnlyDirect_of_callsBelow fd.body hfn.2

/-! ## Clean structured-control and global/local step lemmas -/

theorem evalInstr_if_empty_false (mod : Module) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) (thn els : List Instr) (stk : List Val) (locs : Array Val) (st : Store) :
    evalInstr mod oracle fuel fnRet lbls (.if_ .empty thn els) (.i32 0 :: stk) locs st =
      match evalInstrs mod oracle fuel fnRet (0 :: lbls) els [] locs st with
      | .normal [] locs' st' => .normal stk locs' st'
      | .normal (_ :: _) _ _ => .trap
      | .br 0 [] locs' st' => .normal stk locs' st'
      | .br 0 (_ :: _) _ _ => .trap
      | .br (d + 1) vals locs' st' => .br d vals locs' st'
      | .ret vals st' => .ret vals st'
      | .trap => .trap
      | .exhausted => .exhausted := by
  simp only [evalInstr, evalInstrs, stepInstr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    BlockType.results, List.length_nil]
  cases stepInstrs mod oracle (evalLoop mod oracle fuel) (evalCall mod oracle fuel)
      fnRet (0 :: lbls) els [] locs st with
  | normal inner locs' st' => cases inner <;> rfl
  | br d vals locs' st' =>
    cases d with
    | zero => cases vals <;> rfl
    | succ d => rfl
  | ret vals st' => rfl
  | trap => rfl
  | exhausted => rfl

theorem evalInstr_if_empty_true (mod : Module) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) (thn els : List Instr) (stk : List Val) (locs : Array Val) (st : Store) :
    evalInstr mod oracle fuel fnRet lbls (.if_ .empty thn els) (.i32 1 :: stk) locs st =
      match evalInstrs mod oracle fuel fnRet (0 :: lbls) thn [] locs st with
      | .normal [] locs' st' => .normal stk locs' st'
      | .normal (_ :: _) _ _ => .trap
      | .br 0 [] locs' st' => .normal stk locs' st'
      | .br 0 (_ :: _) _ _ => .trap
      | .br (d + 1) vals locs' st' => .br d vals locs' st'
      | .ret vals st' => .ret vals st'
      | .trap => .trap
      | .exhausted => .exhausted := by
  simp only [evalInstr, evalInstrs, stepInstr, show ((1 : UInt32) != 0) = true by decide,
    ↓reduceIte, BlockType.results, List.length_nil]
  cases stepInstrs mod oracle (evalLoop mod oracle fuel) (evalCall mod oracle fuel)
      fnRet (0 :: lbls) thn [] locs st with
  | normal inner locs' st' => cases inner <;> rfl
  | br d vals locs' st' =>
    cases d with
    | zero => cases vals <;> rfl
    | succ d => rfl
  | ret vals st' => rfl
  | trap => rfl
  | exhausted => rfl

theorem evalInstr_if_empty_nz (mod : Module) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) (thn els : List Instr) {c : UInt32} (hc : c ≠ 0)
    (stk : List Val) (locs : Array Val) (st : Store) :
    evalInstr mod oracle fuel fnRet lbls (.if_ .empty thn els) (.i32 c :: stk) locs st =
      match evalInstrs mod oracle fuel fnRet (0 :: lbls) thn [] locs st with
      | .normal [] locs' st' => .normal stk locs' st'
      | .normal (_ :: _) _ _ => .trap
      | .br 0 [] locs' st' => .normal stk locs' st'
      | .br 0 (_ :: _) _ _ => .trap
      | .br (d + 1) vals locs' st' => .br d vals locs' st'
      | .ret vals st' => .ret vals st'
      | .trap => .trap
      | .exhausted => .exhausted := by
  have hne : (c != 0) = true := bne_iff_ne.mpr hc
  simp only [evalInstr, evalInstrs, stepInstr, hne, ↓reduceIte, BlockType.results, List.length_nil]
  cases stepInstrs mod oracle (evalLoop mod oracle fuel) (evalCall mod oracle fuel)
      fnRet (0 :: lbls) thn [] locs st with
  | normal inner locs' st' => cases inner <;> rfl
  | br d vals locs' st' =>
    cases d with
    | zero => cases vals <;> rfl
    | succ d => rfl
  | ret vals st' => rfl
  | trap => rfl
  | exhausted => rfl

theorem evalInstr_block_empty (mod : Module) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) (body : List Instr) (stk : List Val) (locs : Array Val) (st : Store) :
    evalInstr mod oracle fuel fnRet lbls (.block .empty body) stk locs st =
      match evalInstrs mod oracle fuel fnRet (0 :: lbls) body [] locs st with
      | .normal [] locs' st' => .normal stk locs' st'
      | .normal (_ :: _) _ _ => .trap
      | .br 0 [] locs' st' => .normal stk locs' st'
      | .br 0 (_ :: _) _ _ => .trap
      | .br (d + 1) vals locs' st' => .br d vals locs' st'
      | .ret vals st' => .ret vals st'
      | .trap => .trap
      | .exhausted => .exhausted := by
  simp only [evalInstr, evalInstrs, stepInstr, BlockType.results, List.length_nil]
  cases stepInstrs mod oracle (evalLoop mod oracle fuel) (evalCall mod oracle fuel)
      fnRet (0 :: lbls) body [] locs st with
  | normal inner locs' st' => cases inner <;> rfl
  | br d vals locs' st' =>
    cases d with
    | zero => cases vals <;> rfl
    | succ d => rfl
  | ret vals st' => rfl
  | trap => rfl
  | exhausted => rfl

theorem evalInstr_loop_empty (mod : Module) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) (body : List Instr) (stk : List Val) (locs : Array Val) (st : Store) :
    evalInstr mod oracle fuel fnRet lbls (.loop .empty body) stk locs st =
      match evalInstrs mod oracle fuel fnRet (0 :: lbls) body [] locs st with
      | .normal [] locs' st' => .normal stk locs' st'
      | .normal (_ :: _) _ _ => .trap
      | .br 0 _ locs' st' =>
        match evalLoop mod oracle fuel .empty body fnRet lbls locs' st' with
        | .normal inner locs'' st'' => .normal (inner ++ stk) locs'' st''
        | .br d vals locs'' st'' => .br d vals locs'' st''
        | .ret vals st'' => .ret vals st''
        | .trap => .trap
        | .exhausted => .exhausted
      | .br (d + 1) vals locs' st' => .br d vals locs' st'
      | .ret vals st' => .ret vals st'
      | .trap => .trap
      | .exhausted => .exhausted := by
  simp only [evalInstr, evalInstrs, stepInstr, BlockType.results, List.length_nil]
  cases stepInstrs mod oracle (evalLoop mod oracle fuel) (evalCall mod oracle fuel)
      fnRet (0 :: lbls) body [] locs st with
  | normal inner locs' st' => cases inner <;> rfl
  | br d vals locs' st' => cases d <;> rfl
  | ret vals st' => rfl
  | trap => rfl
  | exhausted => rfl

theorem evalInstrs_cons (mod : Module) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) (i : Instr) (is : List Instr) (stk : List Val)
    (locs : Array Val) (st : Store) :
    evalInstrs mod oracle fuel fnRet lbls (i :: is) stk locs st =
      match evalInstr mod oracle fuel fnRet lbls i stk locs st with
      | .normal stk' locs' st' => evalInstrs mod oracle fuel fnRet lbls is stk' locs' st'
      | other => other := rfl

theorem evalInstrs_nil (mod : Module) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) (stk : List Val) (locs : Array Val) (st : Store) :
    evalInstrs mod oracle fuel fnRet lbls [] stk locs st = .normal stk locs st := rfl

theorem evalInstrs_singleton (mod : Module) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) (i : Instr) (stk : List Val) (locs : Array Val) (st : Store) :
    evalInstrs mod oracle fuel fnRet lbls [i] stk locs st =
      evalInstr mod oracle fuel fnRet lbls i stk locs st := by
  rw [evalInstrs_cons]
  cases evalInstr mod oracle fuel fnRet lbls i stk locs st <;> rfl

theorem evalInstr_global_set {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) {g : Nat} {v0 v : Val} (stk : List Val) (locs : Array Val) (st : Store)
    (hg : g < Lyt.totalGlobals) (hget : st.globals[g]? = some v0) (hty : v0.ty = v.ty) :
    evalInstr mod oracle fuel fnRet lbls (.global_set g) (v :: stk) locs st =
      .normal stk locs { st with globals := st.globals.set g v (Array.getElem?_eq_some_iff.mp hget).1 } := by
  obtain ⟨gd, hgd, hmut⟩ := globalSection_mutable Lyt hg
  have ⟨hlt, hval⟩ := Array.getElem?_eq_some_iff.mp hget
  simp only [evalInstr, stepInstr, hm.globalsEq, hgd, hmut, ↓reduceIte, hlt, ↓reduceDIte, hval,
    hty, beq_self_eq_true]

theorem evalInstr_global_set_i64 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) {g : Nat} {v0 v : L.Word} (stk : List Val) (locs : Array Val) (st : Store)
    (hg : g < Lyt.totalGlobals) (hget : st.globals[g]? = some (.i64 v0)) :
    evalInstr mod oracle fuel fnRet lbls (.global_set g) (.i64 v :: stk) locs st =
      .normal stk locs { st with globals := st.globals.set g (.i64 v) (Array.getElem?_eq_some_iff.mp hget).1 } :=
  evalInstr_global_set hm oracle fuel fnRet lbls stk locs st hg hget rfl

theorem evalInstr_global_set_i32 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) {g : Nat} {v0 v : UInt32} (stk : List Val) (locs : Array Val) (st : Store)
    (hg : g < Lyt.totalGlobals) (hget : st.globals[g]? = some (.i32 v0)) :
    evalInstr mod oracle fuel fnRet lbls (.global_set g) (.i32 v :: stk) locs st =
      .normal stk locs { st with globals := st.globals.set g (.i32 v) (Array.getElem?_eq_some_iff.mp hget).1 } :=
  evalInstr_global_set hm oracle fuel fnRet lbls stk locs st hg hget rfl

theorem evalInstr_local_set_i64 (mod : Module) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) {x : Nat} {v0 v : L.Word} (stk : List Val) (locs : Array Val) (st : Store)
    (hget : locs[x]? = some (.i64 v0)) :
    evalInstr mod oracle fuel fnRet lbls (.local_set x) (.i64 v :: stk) locs st =
      .normal stk (locs.set x (.i64 v) (Array.getElem?_eq_some_iff.mp hget).1) st := by
  have ⟨hlt, hval⟩ := Array.getElem?_eq_some_iff.mp hget
  simp only [evalInstr, stepInstr, hlt, ↓reduceDIte, hval, Val.ty, beq_self_eq_true, ↓reduceIte]

/-! ## Store-update helpers preserving `MemRel` and `LFrame` -/

theorem memRel_set_global {tab : L.Tab} {Lyt : WasmLayout} {frozenRO : Bool}
    {m : L.Mem} {st : Store} (hrel : MemRel tab Lyt frozenRO m st)
    {g : Nat} (hlt : g < st.globals.size) (v : Val)
    (hStatus : g ≠ Lyt.gStatus) (hFrozen : g ≠ Lyt.gFrozenRO)
    (hErr : g = Lyt.gErrcode → ∃ w, v = .i64 w)
    (hFuel : g = Lyt.gFuel → ∃ w, v = .i64 w)
    (hRes : ∀ i < Lyt.nres, g = Lyt.gRes i → ∃ w, v = .i64 w)
    (hGVar : ∀ gv : L.GVar, gv.id < tab.ng → g ≠ Lyt.gVar gv.id)
    (hLen8 : ∀ a, tab.dom8 a = true → g ≠ Lyt.gLen (tab.pos8 a))
    (hLen64 : ∀ s, tab.dom64 s = true → g ≠ Lyt.gLen (tab.pos64 s))
    (hExtra : (g = Lyt.gSolLen → ∃ w, v = .i64 w) ∧
              (g = Lyt.gBufLen → ∃ w, v = .i64 w) ∧
              (g = Lyt.gBufPhase → ∃ w, v = .i64 w))
    (hTramp : g < Lyt.gFP ∨ ∃ w, v = .i64 w) :
    MemRel tab Lyt frozenRO m { st with globals := st.globals.set g v hlt } := by
  refine ⟨hrel.memsSize, by simp [hrel.globsSize], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrel.romRel, ?_, ?_⟩
  · rw [Array.getElem?_set_ne hlt hStatus]; exact hrel.statusVal
  · rw [Array.getElem?_set_ne hlt hFrozen]; exact hrel.frozenROVal
  · by_cases he : g = Lyt.gErrcode
    · obtain ⟨w, rfl⟩ := hErr he
      refine ⟨w, ?_⟩; subst he
      rw [Array.getElem?_set_self hlt]
    · rw [Array.getElem?_set_ne hlt he]; exact hrel.errcodeTy
  · by_cases hf : g = Lyt.gFuel
    · obtain ⟨w, rfl⟩ := hFuel hf
      refine ⟨w, ?_⟩; subst hf
      rw [Array.getElem?_set_self hlt]
    · rw [Array.getElem?_set_ne hlt hf]; exact hrel.fuelTy
  · intro i hi
    by_cases hr : g = Lyt.gRes i
    · obtain ⟨w, rfl⟩ := hRes i hi hr
      refine ⟨w, ?_⟩; subst hr
      rw [Array.getElem?_set_self hlt]
    · rw [Array.getElem?_set_ne hlt hr]; exact hrel.resTy i hi
  · intro gv hgv
    rw [Array.getElem?_set_ne hlt (hGVar gv hgv)]; exact hrel.globsRel gv hgv
  · intro a ha
    obtain ⟨len, mem, hgl, hm, ha8⟩ := hrel.arr8Rel a ha
    exact ⟨len, mem, by rw [Array.getElem?_set_ne hlt (hLen8 a ha)]; exact hgl, hm, ha8⟩
  · intro s hs
    obtain ⟨len, mem, hgl, hm, ha64⟩ := hrel.arr64Rel s hs
    exact ⟨len, mem, by rw [Array.getElem?_set_ne hlt (hLen64 s hs)]; exact hgl, hm, ha64⟩
  · refine ⟨?_, ?_, ?_⟩
    · by_cases h : g = Lyt.gSolLen
      · obtain ⟨w, rfl⟩ := hExtra.1 h; subst h
        exact ⟨w, by rw [Array.getElem?_set_self hlt]⟩
      · rw [Array.getElem?_set_ne hlt h]; exact hrel.extraGlobsTy.1
    · by_cases h : g = Lyt.gBufLen
      · obtain ⟨w, rfl⟩ := hExtra.2.1 h; subst h
        exact ⟨w, by rw [Array.getElem?_set_self hlt]⟩
      · rw [Array.getElem?_set_ne hlt h]; exact hrel.extraGlobsTy.2.1
    · by_cases h : g = Lyt.gBufPhase
      · obtain ⟨w, rfl⟩ := hExtra.2.2 h; subst h
        exact ⟨w, by rw [Array.getElem?_set_self hlt]⟩
      · rw [Array.getElem?_set_ne hlt h]; exact hrel.extraGlobsTy.2.2
  · rcases hTramp with hltFP | ⟨w, rfl⟩
    · exact hrel.trampWf.of_setGlob_lt hlt v hltFP
    · refine ⟨hrel.trampWf.stackMem, fun k hk1 hk2 => ?_, hrel.trampWf.tablesEq⟩
      by_cases hgk : g = k
      · subst hgk; exact ⟨w, Array.getElem?_set_self hlt⟩
      · rw [Array.getElem?_set_ne hlt hgk]; exact hrel.trampWf.trampGlobs k hk1 hk2

private theorem lframe_set_global {tab : L.Tab} {Lyt : WasmLayout} {frozenRO : Bool}
    {m : L.Mem} {st : Store} {g : Nat} (hlt : g < st.globals.size) (v : Val)
    (hFrozen : g ≠ Lyt.gFrozenRO)
    (hLen : ∀ p < Lyt.nb + Lyt.nw, g ≠ Lyt.gLen p)
    (hSol : g ≠ Lyt.gSolLen) (hBuf : g ≠ Lyt.gBufLen) (hPh : g ≠ Lyt.gBufPhase) :
    LFrame tab Lyt frozenRO m m st { st with globals := st.globals.set g v hlt } :=
  ⟨fun p hp => Array.getElem?_set_ne hlt (hLen p hp),
   Array.getElem?_set_ne hlt hFrozen,
   ⟨Array.getElem?_set_ne hlt hSol,
    Array.getElem?_set_ne hlt hBuf,
    Array.getElem?_set_ne hlt hPh⟩,
   ⟨rfl, rfl, rfl⟩,
   fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩⟩

theorem MemRel.setTrampGlob {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store} (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    {g : Nat} (hge : Lyt.gFP ≤ g) (hlt : g < st.globals.size) (w : L.Word) :
    MemRel tab Lyt frozenRO m { st with globals := st.globals.set g (.i64 w) hlt } ∧
    LFrame tab Lyt frozenRO m m st { st with globals := st.globals.set g (.i64 w) hlt } := by
  have hng := hm.ngEq; have hnb := hm.nbEq; have hnw := hm.nwEq
  have hgfp : Lyt.gFP = Lyt.gSolLen + 3 := rfl
  have hsol : Lyt.gSolLen = 4 + Lyt.nres + Lyt.ng + Lyt.nb + Lyt.nw := rfl
  refine ⟨memRel_set_global hrel hlt (.i64 w)
      (by simp only [WasmLayout.gStatus] at *; omega)
      (by simp only [WasmLayout.gFrozenRO] at *; omega)
      (fun _ => ⟨w, rfl⟩)
      (fun _ => ⟨w, rfl⟩)
      (fun _ _ _ => ⟨w, rfl⟩)
      (fun gv hgv => by simp only [WasmLayout.gVar]; omega)
      (fun a ha => by have := tab.pos8_lt ha; simp only [WasmLayout.gLen]; omega)
      (fun s hs => by have := (tab.pos64_lt hs).2; simp only [WasmLayout.gLen]; omega)
      ⟨fun _ => ⟨w, rfl⟩, fun _ => ⟨w, rfl⟩, fun _ => ⟨w, rfl⟩⟩
      (Or.inr ⟨w, rfl⟩),
    lframe_set_global hlt (.i64 w)
      (by simp only [WasmLayout.gFrozenRO]; omega)
      (fun p hp => by simp only [WasmLayout.gLen]; omega)
      (by omega)
      (by simp only [WasmLayout.gBufLen]; omega)
      (by simp only [WasmLayout.gBufPhase]; omega)⟩

theorem MemRel.setFuel {tab : L.Tab} {Lyt : WasmLayout} {frozenRO : Bool}
    {m : L.Mem} {st : Store} (hrel : MemRel tab Lyt frozenRO m st)
    (hlt : Lyt.gFuel < st.globals.size) (F : L.Word) :
    MemRel tab Lyt frozenRO m { st with globals := st.globals.set Lyt.gFuel (.i64 F) hlt } ∧
    LFrame tab Lyt frozenRO m m st { st with globals := st.globals.set Lyt.gFuel (.i64 F) hlt } := by
  refine ⟨memRel_set_global hrel hlt (.i64 F) (by simp [WasmLayout.gFuel, WasmLayout.gStatus])
      (by simp [WasmLayout.gFuel, WasmLayout.gFrozenRO])
      (fun h => by simp [WasmLayout.gFuel, WasmLayout.gErrcode] at h)
      (fun _ => ⟨F, rfl⟩)
      (fun i _ h => by simp only [WasmLayout.gFuel, WasmLayout.gRes] at h; omega)
      (fun gv _ => by simp only [WasmLayout.gFuel, WasmLayout.gVar]; omega)
      (fun a _ => by simp only [WasmLayout.gFuel, WasmLayout.gLen]; omega)
      (fun s _ => by simp only [WasmLayout.gFuel, WasmLayout.gLen]; omega)
      ⟨fun h => by simp only [WasmLayout.gFuel, WasmLayout.gSolLen] at h; omega,
       fun h => by simp only [WasmLayout.gFuel, WasmLayout.gBufLen, WasmLayout.gSolLen] at h; omega,
       fun h => by simp only [WasmLayout.gFuel, WasmLayout.gBufPhase, WasmLayout.gSolLen] at h; omega⟩
      (Or.inr ⟨F, rfl⟩),
    lframe_set_global hlt (.i64 F)
      (by simp [WasmLayout.gFuel, WasmLayout.gFrozenRO])
      (fun p _ => by simp only [WasmLayout.gFuel, WasmLayout.gLen]; omega)
      (by simp only [WasmLayout.gFuel, WasmLayout.gSolLen]; omega)
      (by simp only [WasmLayout.gFuel, WasmLayout.gBufLen, WasmLayout.gSolLen]; omega)
      (by simp only [WasmLayout.gFuel, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)⟩

theorem MemRel.setRes {tab : L.Tab} {Lyt : WasmLayout} {frozenRO : Bool}
    {m : L.Mem} {st : Store} (hrel : MemRel tab Lyt frozenRO m st)
    {i : Nat} (hi : i < Lyt.nres) (hlt : Lyt.gRes i < st.globals.size) (v : L.Word) :
    MemRel tab Lyt frozenRO m { st with globals := st.globals.set (Lyt.gRes i) (.i64 v) hlt } ∧
    LFrame tab Lyt frozenRO m m st { st with globals := st.globals.set (Lyt.gRes i) (.i64 v) hlt } := by
  refine ⟨memRel_set_global hrel hlt (.i64 v)
      (by simp only [WasmLayout.gRes, WasmLayout.gStatus]; omega)
      (by simp only [WasmLayout.gRes, WasmLayout.gFrozenRO]; omega)
      (fun h => by simp only [WasmLayout.gRes, WasmLayout.gErrcode] at h; omega)
      (fun h => by simp only [WasmLayout.gRes, WasmLayout.gFuel] at h; omega)
      (fun _ _ _ => ⟨v, rfl⟩)
      (fun gv _ => by simp only [WasmLayout.gRes, WasmLayout.gVar]; omega)
      (fun a _ => by simp only [WasmLayout.gRes, WasmLayout.gLen]; omega)
      (fun s _ => by simp only [WasmLayout.gRes, WasmLayout.gLen]; omega)
      ⟨fun h => by simp only [WasmLayout.gRes, WasmLayout.gSolLen] at h; omega,
       fun h => by simp only [WasmLayout.gRes, WasmLayout.gBufLen, WasmLayout.gSolLen] at h; omega,
       fun h => by simp only [WasmLayout.gRes, WasmLayout.gBufPhase, WasmLayout.gSolLen] at h; omega⟩
      (Or.inr ⟨v, rfl⟩),
    lframe_set_global hlt (.i64 v)
      (by simp only [WasmLayout.gRes, WasmLayout.gFrozenRO]; omega)
      (fun p _ => by simp only [WasmLayout.gRes, WasmLayout.gLen]; omega)
      (by simp only [WasmLayout.gRes, WasmLayout.gSolLen]; omega)
      (by simp only [WasmLayout.gRes, WasmLayout.gBufLen, WasmLayout.gSolLen]; omega)
      (by simp only [WasmLayout.gRes, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)⟩

theorem MemRel.setErrcode {tab : L.Tab} {Lyt : WasmLayout} {frozenRO : Bool}
    {m : L.Mem} {st : Store} (hrel : MemRel tab Lyt frozenRO m st)
    (hlt : Lyt.gErrcode < st.globals.size) (k : L.Word) :
    MemRel tab Lyt frozenRO m { st with globals := st.globals.set Lyt.gErrcode (.i64 k) hlt } ∧
    LFrame tab Lyt frozenRO m m st { st with globals := st.globals.set Lyt.gErrcode (.i64 k) hlt } := by
  refine ⟨memRel_set_global hrel hlt (.i64 k)
      (by simp [WasmLayout.gErrcode, WasmLayout.gStatus])
      (by simp [WasmLayout.gErrcode, WasmLayout.gFrozenRO])
      (fun _ => ⟨k, rfl⟩)
      (fun h => by simp [WasmLayout.gErrcode, WasmLayout.gFuel] at h)
      (fun _ _ h => by simp only [WasmLayout.gErrcode, WasmLayout.gRes] at h; omega)
      (fun gv _ => by simp only [WasmLayout.gErrcode, WasmLayout.gVar]; omega)
      (fun a _ => by simp only [WasmLayout.gErrcode, WasmLayout.gLen]; omega)
      (fun s _ => by simp only [WasmLayout.gErrcode, WasmLayout.gLen]; omega)
      ⟨fun h => by simp only [WasmLayout.gErrcode, WasmLayout.gSolLen] at h; omega,
       fun h => by simp only [WasmLayout.gErrcode, WasmLayout.gBufLen, WasmLayout.gSolLen] at h; omega,
       fun h => by simp only [WasmLayout.gErrcode, WasmLayout.gBufPhase, WasmLayout.gSolLen] at h; omega⟩
      (Or.inr ⟨k, rfl⟩),
    lframe_set_global hlt (.i64 k)
      (by simp [WasmLayout.gErrcode, WasmLayout.gFrozenRO])
      (fun p _ => by simp only [WasmLayout.gErrcode, WasmLayout.gLen]; omega)
      (by simp only [WasmLayout.gErrcode, WasmLayout.gSolLen]; omega)
      (by simp only [WasmLayout.gErrcode, WasmLayout.gBufLen, WasmLayout.gSolLen]; omega)
      (by simp only [WasmLayout.gErrcode, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)⟩

theorem MemRel.setGVar {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store} (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    {g : L.GVar} (hg : g.id < tab.ng) (hlt : Lyt.gVar g.id < st.globals.size) (v : L.Word) :
    MemRel tab Lyt frozenRO (m.setG g v) { st with globals := st.globals.set (Lyt.gVar g.id) (.i64 v) hlt } ∧
    LFrame tab Lyt frozenRO m (m.setG g v) st { st with globals := st.globals.set (Lyt.gVar g.id) (.i64 v) hlt } := by
  have hng := hm.ngEq
  have hneLen : ∀ p, Lyt.gVar g.id ≠ Lyt.gLen p := fun p => by
    simp only [WasmLayout.gVar, WasmLayout.gLen]; omega
  refine ⟨⟨hrel.memsSize, by simp [hrel.globsSize], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrel.romRel, ?_, ?_⟩,
    ⟨fun p _ => Array.getElem?_set_ne hlt (hneLen p),
     Array.getElem?_set_ne hlt (by simp only [WasmLayout.gVar, WasmLayout.gFrozenRO]; omega),
     ⟨Array.getElem?_set_ne hlt (by simp only [WasmLayout.gVar, WasmLayout.gSolLen]; omega),
      Array.getElem?_set_ne hlt (by simp only [WasmLayout.gVar, WasmLayout.gBufLen, WasmLayout.gSolLen]; omega),
      Array.getElem?_set_ne hlt (by simp only [WasmLayout.gVar, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)⟩,
     ⟨rfl, rfl, rfl⟩,
     fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩⟩⟩
  · rw [Array.getElem?_set_ne hlt (by simp only [WasmLayout.gVar, WasmLayout.gStatus]; omega)]; exact hrel.statusVal
  · rw [Array.getElem?_set_ne hlt (by simp only [WasmLayout.gVar, WasmLayout.gFrozenRO]; omega)]; exact hrel.frozenROVal
  · rw [Array.getElem?_set_ne hlt (by simp only [WasmLayout.gVar, WasmLayout.gErrcode]; omega)]; exact hrel.errcodeTy
  · rw [Array.getElem?_set_ne hlt (by simp only [WasmLayout.gVar, WasmLayout.gFuel]; omega)]; exact hrel.fuelTy
  · intro i hi
    rw [Array.getElem?_set_ne hlt (by simp only [WasmLayout.gVar, WasmLayout.gRes]; omega)]; exact hrel.resTy i hi
  · intro g' hg'
    by_cases heq : g' = g
    · subst heq
      simp only [L.Mem.setG, ↓reduceIte]
      rw [Array.getElem?_set_self hlt]
    · have hne : g'.id ≠ g.id := fun h => heq (by cases g; cases g'; simp_all)
      simp only [L.Mem.setG, heq, ↓reduceIte]
      rw [Array.getElem?_set_ne hlt (by simp only [WasmLayout.gVar]; omega)]
      exact hrel.globsRel g' hg'
  · intro a ha
    obtain ⟨len, mem, hgl, hm', ha8⟩ := hrel.arr8Rel a ha
    exact ⟨len, mem, by rw [Array.getElem?_set_ne hlt (hneLen (tab.pos8 a))]; exact hgl, hm', ha8⟩
  · intro s hs
    obtain ⟨len, mem, hgl, hm', ha64⟩ := hrel.arr64Rel s hs
    exact ⟨len, mem, by rw [Array.getElem?_set_ne hlt (hneLen (tab.pos64 s))]; exact hgl, hm', ha64⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [Array.getElem?_set_ne hlt (by simp only [WasmLayout.gVar, WasmLayout.gSolLen]; omega)]; exact hrel.extraGlobsTy.1
    · rw [Array.getElem?_set_ne hlt (by simp only [WasmLayout.gVar, WasmLayout.gBufLen, WasmLayout.gSolLen]; omega)]; exact hrel.extraGlobsTy.2.1
    · rw [Array.getElem?_set_ne hlt (by simp only [WasmLayout.gVar, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)]; exact hrel.extraGlobsTy.2.2
  · exact hrel.trampWf.of_setGlob_lt hlt (.i64 v) (by simp only [WasmLayout.gVar, WasmLayout.gFP, WasmLayout.gSolLen]; omega)

theorem LFrame.setStatus {tab : L.Tab} {Lyt : WasmLayout} {frozenRO : Bool}
    {m : L.Mem} {st : Store} (hlt : Lyt.gStatus < st.globals.size) (s : UInt32) :
    LFrame tab Lyt frozenRO m m st { st with globals := st.globals.set Lyt.gStatus (.i32 s) hlt } :=
  lframe_set_global hlt (.i32 s)
    (by simp [WasmLayout.gStatus, WasmLayout.gFrozenRO])
    (fun p _ => by simp only [WasmLayout.gStatus, WasmLayout.gLen]; omega)
    (by simp only [WasmLayout.gStatus, WasmLayout.gSolLen]; omega)
    (by simp only [WasmLayout.gStatus, WasmLayout.gBufLen, WasmLayout.gSolLen]; omega)
    (by simp only [WasmLayout.gStatus, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)

/-! ## Result-global and call-local assignment helpers -/

private theorem evalInstrs_zeroResRange {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    {frozenRO : Bool} {m : L.Mem}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat)
    (start : Nat) (stk : List Val) (locs : Array Val) :
    ∀ (n : Nat) (st : Store) (F : L.Word),
      start + n ≤ Lyt.nres →
      MemRel tab Lyt frozenRO m st →
      st.globals[Lyt.gFuel]? = some (.i64 F) →
      ∃ st',
        evalInstrs mod oracle fuel fnRet lbls
          ((List.range n).flatMap fun k => [.i64_const 0, .global_set (Lyt.gRes (start + k))])
          stk locs st = .normal stk locs st' ∧
        MemRel tab Lyt frozenRO m st' ∧
        LFrame tab Lyt frozenRO m m st st' ∧
        st'.globals[Lyt.gFuel]? = some (.i64 F) ∧
        (∀ i < start, st'.globals[Lyt.gRes i]? = st.globals[Lyt.gRes i]?) ∧
        (∀ k < n, st'.globals[Lyt.gRes (start + k)]? = some (.i64 0))
  | 0, st, F, _, hrel, hfuel =>
    ⟨st, rfl, hrel, LFrame.refl .., hfuel, fun _ _ => rfl, fun _ hk => nomatch hk⟩
  | n + 1, st, F, hle, hrel, hfuel => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalInstrs_append]
    obtain ⟨st1, hev1, hrel1, hfr1, hfuel1, hkeep1, hzero1⟩ :=
      evalInstrs_zeroResRange hm oracle fuel fnRet lbls start stk locs n st F (by omega) hrel hfuel
    rw [hev1]; dsimp only []
    have hi : start + n < Lyt.nres := by omega
    obtain ⟨v0, hv0⟩ := hrel1.resTy (start + n) hi
    have hgLt : Lyt.gRes (start + n) < Lyt.totalGlobals := by
      simp only [WasmLayout.gRes, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
    have hstep := evalInstr_global_set hm oracle fuel fnRet lbls (v := .i64 0) stk locs st1 hgLt hv0 rfl
    have hlt1 := (Array.getElem?_eq_some_iff.mp hv0).1
    let st2 : Store := { st1 with globals := st1.globals.set (Lyt.gRes (start + n)) (.i64 0) hlt1 }
    have ⟨hrel2, hfr2⟩ := hrel1.setRes hi hlt1 0
    refine ⟨st2, ?_, hrel2, hfr1.trans hfr2, ?_, ?_, ?_⟩
    · rw [evalInstrs_cons]; dsimp only [evalInstr, stepInstr]
      rw [evalInstrs_singleton]; exact hstep
    · rw [Array.getElem?_set_ne hlt1 (by simp only [WasmLayout.gRes, WasmLayout.gFuel]; omega)]; exact hfuel1
    · intro i his
      rw [Array.getElem?_set_ne hlt1 (by simp only [WasmLayout.gRes]; omega)]
      exact hkeep1 i his
    · intro k hk
      by_cases hkn : k = n
      · subst hkn; exact Array.getElem?_set_self hlt1
      · rw [Array.getElem?_set_ne hlt1 (by simp only [WasmLayout.gRes]; omega)]
        exact hzero1 k (by omega)

theorem evalInstrs_zeroResFrom {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    {frozenRO : Bool} {m : L.Mem}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat)
    (start : Nat) (hstart : start ≤ Lyt.nres) (stk : List Val) (locs : Array Val)
    (st : Store) (F : L.Word) (hrel : MemRel tab Lyt frozenRO m st)
    (hfuel : st.globals[Lyt.gFuel]? = some (.i64 F)) :
    ∃ st',
      evalInstrs mod oracle fuel fnRet lbls (zeroResFrom Lyt start) stk locs st = .normal stk locs st' ∧
      MemRel tab Lyt frozenRO m st' ∧
      LFrame tab Lyt frozenRO m m st st' ∧
      st'.globals[Lyt.gFuel]? = some (.i64 F) ∧
      (∀ i < start, st'.globals[Lyt.gRes i]? = st.globals[Lyt.gRes i]?) ∧
      (∀ i, start ≤ i → i < Lyt.nres → st'.globals[Lyt.gRes i]? = some (.i64 0)) := by
  obtain ⟨st', hev, hrel', hfr', hfuel', hkeep, hzero⟩ :=
    evalInstrs_zeroResRange hm oracle fuel fnRet lbls start stk locs (Lyt.nres - start) st F
      (by omega) hrel hfuel
  refine ⟨st', hev, hrel', hfr', hfuel', hkeep, fun i hlo hhi => ?_⟩
  have h := hzero (i - start) (by omega)
  rwa [show start + (i - start) = i by omega] at h

private theorem list_rev_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ xs, P xs := by
  intro xs
  have h : ∀ rs : List α, P rs.reverse := by
    intro rs
    induction rs with
    | nil => exact hnil
    | cons x rs ih =>
      rw [List.reverse_cons]
      exact hsnoc rs.reverse x ih
  simpa using h xs.reverse

theorem evalInstrs_storeRes {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    {frozenRO : Bool} {m : L.Mem}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat)
    (stk : List Val) (locs : Array Val) :
    ∀ (vs : List L.Word) (st : Store) (F : L.Word),
      vs.length ≤ Lyt.nres →
      MemRel tab Lyt frozenRO m st →
      st.globals[Lyt.gFuel]? = some (.i64 F) →
      ∃ st',
        evalInstrs mod oracle fuel fnRet lbls
          ((List.range vs.length).reverse.map fun i => .global_set (Lyt.gRes i))
          ((vs.map Val.i64).reverse ++ stk) locs st = .normal stk locs st' ∧
        MemRel tab Lyt frozenRO m st' ∧
        LFrame tab Lyt frozenRO m m st st' ∧
        st'.globals[Lyt.gFuel]? = some (.i64 F) ∧
        (∀ i (hi : i < vs.length), st'.globals[Lyt.gRes i]? = some (.i64 vs[i])) ∧
        (∀ i, vs.length ≤ i → i < Lyt.nres → st'.globals[Lyt.gRes i]? = st.globals[Lyt.gRes i]?) := by
  intro vs
  induction vs using list_rev_ind with
  | hnil =>
    intro st F _ hrel hfuel
    exact ⟨st, rfl, hrel, LFrame.refl .., hfuel, (fun _ hi => nomatch hi), fun _ _ _ => rfl⟩
  | hsnoc vs v ih =>
    intro st F hle hrel hfuel
    have hlen : (vs ++ [v]).length = vs.length + 1 := by simp
    have hrange : ((List.range (vs ++ [v]).length).reverse.map fun i => Instr.global_set (Lyt.gRes i)) =
        .global_set (Lyt.gRes vs.length) :: ((List.range vs.length).reverse.map fun i => .global_set (Lyt.gRes i)) := by
      simp [hlen, List.range_succ, List.reverse_append]
    have hstk : ((vs ++ [v]).map Val.i64).reverse ++ stk = .i64 v :: ((vs.map Val.i64).reverse ++ stk) := by
      simp [List.map_append, List.reverse_append]
    have hi : vs.length < Lyt.nres := by omega
    obtain ⟨v0, hv0⟩ := hrel.resTy vs.length hi
    have hgLt : Lyt.gRes vs.length < Lyt.totalGlobals := by
      simp only [WasmLayout.gRes, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
    have hlt0 := (Array.getElem?_eq_some_iff.mp hv0).1
    let st1 : Store := { st with globals := st.globals.set (Lyt.gRes vs.length) (.i64 v) hlt0 }
    have ⟨hrel1, hfr1⟩ := hrel.setRes hi hlt0 v
    have hfuel1 : st1.globals[Lyt.gFuel]? = some (.i64 F) := by
      rw [Array.getElem?_set_ne hlt0 (by simp only [WasmLayout.gRes, WasmLayout.gFuel]; omega)]; exact hfuel
    rw [hrange, hstk, evalInstrs_cons, evalInstr_global_set_i64 hm oracle fuel fnRet lbls _ locs st hgLt hv0]
    dsimp only []
    obtain ⟨st2, hev2, hrel2, hfr2, hfuel2, hres2, hkeep2⟩ := ih st1 F (by omega) hrel1 hfuel1
    refine ⟨st2, hev2, hrel2, hfr1.trans hfr2, hfuel2, ?_, ?_⟩
    · intro i hi'
      by_cases hil : i < vs.length
      · rw [List.getElem_append_left hil]; exact hres2 i hil
      · have heqi : i = vs.length := by simp at hi'; omega
        subst heqi
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
        rw [hkeep2 vs.length (Nat.le_refl _) hi]
        exact Array.getElem?_set_self hlt0
    · intro i hlo hhi
      rw [hkeep2 i (by simp at hlo; omega) hhi]
      exact Array.getElem?_set_ne hlt0 (by simp only [WasmLayout.gRes]; simp at hlo; omega)

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (i : Nat) (d : α) (h : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

private theorem list_getD_of_ge {α : Type} (xs : List α) (i : Nat) (d : α) (h : xs.length ≤ i) :
    xs.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

private theorem list_drop_headD {α : Type} (rs : List α) (off : Nat) (d : α) :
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

private theorem evalInstrs_setCallLocs {nloc : Nat} (Lyt : WasmLayout) (mod : Module)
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
        LocRel nloc (L.St.setLocs ⟨m, loc⟩ xs (rs.drop off)).loc locs'
  | [], _, loc, locs, _, _, hloc => ⟨locs, rfl, hloc⟩
  | x :: xs, off, loc, locs, hle, hall, hloc => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨hx, hxs⟩ := hall
    simp only [List.length_cons] at hle
    have hoff : off < Lyt.nres := by omega
    simp only [List.zipIdx_cons, List.flatMap_cons, hoff, ↓reduceIte]
    rw [evalInstrs_append]
    have hget := hloc.agree x hx
    have hstep1 : evalInstrs mod oracle fuel fnRet lbls
        [.global_get (Lyt.gRes off), .local_set x] [] locs st =
        .normal [] (locs.set x (.i64 (rs.getD off 0)) (Array.getElem?_eq_some_iff.mp hget).1) st := by
      rw [evalInstrs_cons]
      have hg : evalInstr mod oracle fuel fnRet lbls (.global_get (Lyt.gRes off)) [] locs st =
          .normal [.i64 (rs.getD off 0)] locs st := by
        simp [evalInstr, stepInstr, hres off hoff]
      rw [hg]; dsimp only []; rw [evalInstrs_singleton]
      exact evalInstr_local_set_i64 mod oracle fuel fnRet lbls [] locs st hget
    rw [hstep1]; dsimp only []
    have hloc1 : LocRel nloc (fun y => if y = x then rs.getD off 0 else loc y)
        (locs.set x (.i64 (rs.getD off 0)) (Array.getElem?_eq_some_iff.mp hget).1) :=
      hloc.setLoc hx (rs.getD off 0)
    obtain ⟨locs', hev', hloc'⟩ := evalInstrs_setCallLocs Lyt mod oracle fuel fnRet lbls m st rs hres
      xs (off + 1) (fun y => if y = x then rs.getD off 0 else loc y) _ (by omega) hxs hloc1
    refine ⟨locs', hev', ?_⟩
    have htail : (rs.drop off).tail = rs.drop (off + 1) := by
      rw [← List.drop_one, List.drop_drop, Nat.add_comm]
    simpa only [L.St.setLocs, L.St.setLoc, list_drop_headD, htail] using hloc'

/-! ## Block-primitive operand emitters (`emitWArrLd`, `emitWArrSt`, `emitBSrcLd`) -/

private theorem evalInstrs_emitWArrLd {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    {frozenRO : Bool} {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat)
    (w : L.WArr) (nloc : Nat) (hw : warrWf tab nloc w = true)
    (tierLoc : Nat) (tv idx : L.Word) (idxInstrs : List Instr)
    (stk : List Val) (locs : Array Val)
    (htv : locs[tierLoc]? = some (.i64 tv))
    (hidx : ∀ s0, evalInstrs mod oracle fuel fnRet lbls idxInstrs s0 locs st =
      .normal (.i64 idx :: s0) locs st) :
    let arr : L.TieredArray := match w with | .plain a => ↑a | .tier a _ => L.tierA a tv
    evalInstrs mod oracle fuel fnRet lbls (emitWArrLd tab Lyt w tierLoc idxInstrs) stk locs st = .exhausted ∨
    evalInstrs mod oracle fuel fnRet lbls (emitWArrLd tab Lyt w tierLoc idxInstrs) stk locs st = .trap ∨
    ∃ (h : idx.toNat < (m.arr64 arr).size),
      evalInstrs mod oracle fuel fnRet lbls (emitWArrLd tab Lyt w tierLoc idxInstrs) stk locs st =
        .normal (.i64 (m.arr64 arr)[idx.toNat] :: stk) locs st := by
  cases w with
  | plain a =>
    have hj : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm hw
    simp only [emitWArrLd]
    rw [evalInstrs_append, hidx]; dsimp only []
    simp only [evalInstrs, stepInstrs, stepInstr, mod_fnLd64 hm hj, hm.typesEq,
      WasmLayout.mkFnLd64, typeSection_tyI64ToI64, List.length_singleton, popN_push1,
      List.reverse_cons, List.reverse_nil, List.nil_append, valsMatchTypes, Val.ty,
      beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rcases evalCall_fnLd64 hm hrel oracle fuel hw idx with he | ht | ⟨hlt, hok⟩
    · left; rw [he]
    · right; left; rw [ht]
    · right; right; exact ⟨hlt, by rw [hok]; rfl⟩
  | tier a t =>
    simp only [warrWf, Bool.and_eq_true] at hw
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm (tab.adj64 a hw.1).1
    simp only [emitWArrLd]
    rw [evalInstrs_append, evalInstrs_append]
    have hpre : evalInstrs mod oracle fuel fnRet lbls [.local_get tierLoc] stk locs st =
        .normal (.i64 tv :: stk) locs st := by simp [evalInstrs, stepInstrs, stepInstr, htv]
    rw [hpre]; dsimp only []; rw [hidx]; dsimp only []
    simp only [evalInstrs, stepInstrs, stepInstr, mod_fnLd64t hm hj0, hm.typesEq,
      WasmLayout.mkFnLd64t, typeSection_tyI64I64ToI64, List.length_cons, List.length_nil,
      Nat.reduceAdd, popN_push2, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rcases evalCall_fnLd64t hm hrel oracle fuel hw.1 tv idx with he | ht | ⟨hlt, hok⟩
    · left; rw [he]
    · right; left; rw [ht]
    · right; right; exact ⟨hlt, by rw [hok]; rfl⟩

private theorem evalInstrs_emitBSrcLd {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    {frozenRO : Bool} {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat)
    (s : L.BSrc) (hs : bsrcWf tab s = true) (idx : L.Word) (idxInstrs : List Instr)
    (stk : List Val) (locs : Array Val)
    (hidx : ∀ s0, evalInstrs mod oracle fuel fnRet lbls idxInstrs s0 locs st =
      .normal (.i64 idx :: s0) locs st) :
    evalInstrs mod oracle fuel fnRet lbls (emitBSrcLd tab Lyt s idxInstrs) stk locs st = .exhausted ∨
    evalInstrs mod oracle fuel fnRet lbls (emitBSrcLd tab Lyt s idxInstrs) stk locs st = .trap ∨
    ∃ (h : idx.toNat < (m.src8 s).size),
      evalInstrs mod oracle fuel fnRet lbls (emitBSrcLd tab Lyt s idxInstrs) stk locs st =
        .normal (.i64 ((m.src8 s)[idx.toNat]).toUInt64 :: stk) locs st := by
  cases s with
  | arr a =>
    have hp : tab.pos8 a < Lyt.nb := by rw [hm.nbEq]; exact tab.pos8_lt hs
    simp only [emitBSrcLd]
    rw [evalInstrs_append, hidx]; dsimp only []
    simp only [evalInstrs, stepInstrs, stepInstr, mod_fnLd8 hm hp, hm.typesEq,
      WasmLayout.mkFnLd8, typeSection_tyI64ToI64, List.length_singleton, popN_push1,
      List.reverse_cons, List.reverse_nil, List.nil_append, valsMatchTypes, Val.ty,
      beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rcases evalCall_fnLd8 hm hrel oracle fuel hs idx with he | ht | ⟨hlt, hok⟩
    · left; rw [he]
    · right; left; rw [ht]
    · right; right; exact ⟨hlt, by rw [hok]; rfl⟩
  | rom d =>
    simp only [emitBSrcLd]
    rw [evalInstrs_append, evalInstrs_append]
    have hpre : evalInstrs mod oracle fuel fnRet lbls
        [.i64_const (UInt64.ofNat (L.romIdx d tab.rom)), .i64_const (UInt64.ofNat d.length)]
        stk locs st =
        .normal (.i64 (UInt64.ofNat d.length) :: .i64 (UInt64.ofNat (L.romIdx d tab.rom)) :: stk)
          locs st := rfl
    rw [hpre]; dsimp only []; rw [hidx]; dsimp only []
    simp only [evalInstrs, stepInstrs, stepInstr, mod_fnLdRomSlice hm, hm.typesEq,
      WasmLayout.mkFnLdRomSlice, typeSection_tyI64I64I64ToI64, List.length_cons, List.length_nil,
      Nat.reduceAdd, popN_push3, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rcases evalCall_fnLdRomSlice hm oracle fuel d hs idx st hrel.romRel with he | ht | ⟨hlt, hok⟩
    · left; rw [he]
    · right; left; rw [ht]
    · right; right
      refine ⟨by simpa [L.Mem.src8] using hlt, ?_⟩
      rw [hok]; rfl

private theorem evalInstrs_emitWArrSt {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    {frozenRO : Bool} {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat)
    (w : L.WArr) (nloc : Nat) (hw : warrWf tab nloc w = true)
    (tierLoc : Nat) (tv idx val : L.Word) (idxInstrs valInstrs : List Instr)
    (stk : List Val) (locs : Array Val)
    (htv : locs[tierLoc]? = some (.i64 tv))
    (hidx : ∀ s0, evalInstrs mod oracle fuel fnRet lbls idxInstrs s0 locs st =
      .normal (.i64 idx :: s0) locs st)
    (hval : ∀ s0, evalInstrs mod oracle fuel fnRet lbls valInstrs s0 locs st =
      .normal (.i64 val :: s0) locs st) :
    let arr : L.TieredArray := match w with | .plain a => ↑a | .tier a _ => L.tierA a tv
    evalInstrs mod oracle fuel fnRet lbls (emitWArrSt tab Lyt w tierLoc idxInstrs valInstrs) stk locs st = .exhausted ∨
    evalInstrs mod oracle fuel fnRet lbls (emitWArrSt tab Lyt w tierLoc idxInstrs valInstrs) stk locs st = .trap ∨
    ∃ st',
      evalInstrs mod oracle fuel fnRet lbls (emitWArrSt tab Lyt w tierLoc idxInstrs valInstrs) stk locs st =
        .normal stk locs st' ∧
      idx.toNat < (m.arr64 arr).size ∧
      MemRel tab Lyt frozenRO (m.set64 arr idx val) st' ∧
      LFrame tab Lyt frozenRO m (m.set64 arr idx val) st st' ∧
      st'.globals = st.globals := by
  cases w with
  | plain a =>
    have hj : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm hw
    have hmaxp : 2 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    simp only [emitWArrSt]
    rw [evalInstrs_append, evalInstrs_append, hidx]; dsimp only []; rw [hval]; dsimp only []
    simp only [evalInstrs, stepInstrs, stepInstr, mod_fnSt64 hm hj, hm.typesEq,
      WasmLayout.mkFnSt64, typeSection_tyVoid Lyt hmaxp, List.replicate_succ, List.replicate_zero, List.length_cons,
      List.length_nil, Nat.reduceAdd, popN_push2, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true,
      Bool.and_self, ↓reduceIte]
    rcases evalCall_fnSt64 hm hrel oracle fuel hw idx val with he | ht | ⟨st', hok, hlt, _, hrel', hfr', hgl⟩
    · left; rw [he]
    · right; left; rw [ht]
    · right; right; exact ⟨st', by rw [hok]; rfl, hlt, hrel', hfr', hgl⟩
  | tier a t =>
    simp only [warrWf, Bool.and_eq_true] at hw
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm (tab.adj64 a hw.1).1
    have hmaxp : 3 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    simp only [emitWArrSt]
    rw [evalInstrs_append, evalInstrs_append, evalInstrs_append]
    have hpre : evalInstrs mod oracle fuel fnRet lbls [.local_get tierLoc] stk locs st =
        .normal (.i64 tv :: stk) locs st := by simp [evalInstrs, stepInstrs, stepInstr, htv]
    rw [hpre]; dsimp only []; rw [hidx]; dsimp only []; rw [hval]; dsimp only []
    simp only [evalInstrs, stepInstrs, stepInstr, mod_fnSt64t hm hj0, hm.typesEq,
      WasmLayout.mkFnSt64t, typeSection_tyVoid Lyt hmaxp, List.replicate_succ, List.replicate_zero,
      List.length_cons, List.length_nil, Nat.reduceAdd, popN_push3,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rcases evalCall_fnSt64t hm hrel oracle fuel hw.1 tv idx val with
      he | ht | ⟨st', hok, hlt, _, hrel', hfr', hgl⟩
    · left; rw [he]
    · right; left; rw [ht]
    · right; right; exact ⟨st', by rw [hok]; rfl, hlt, hrel', hfr', hgl⟩

/-! ## Block-primitive loop proofs (`copy64`, `copy8w`, `scan8`) -/

private theorem arr64_size_set64 (m : L.Mem) (d : L.TieredArray) (i v : L.Word) (a : L.TieredArray) :
    ((m.set64 d i v).arr64 a).size = (m.arr64 a).size := by
  simp only [L.Mem.set64, L.Mem.arr64]
  by_cases h : a = d
  · simp [h]
  · simp [h]

private theorem evalLoop_copy64 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (nloc : Nat) (lbls : List Nat)
    (d s : L.WArr) (hd : warrWf tab nloc d = true) (hs : warrWf tab nloc s = true)
    (dtier di stier si n : L.Word) (loc : L.Locals) :
    let s0 := nloc
    let s1 := nloc + 1
    let s2 := nloc + 2
    let s3 := nloc + 3
    let s4 := nloc + 4
    let s5 := nloc + 5
    let da : L.TieredArray := match d with | .plain a => ↑a | .tier a _ => L.tierA a dtier
    let sa : L.TieredArray := match s with | .plain a => ↑a | .tier a _ => L.tierA a stier
    let body : List Instr :=
      [.local_get s5, .local_get s4, .i64_ge_u, .br_if 1] ++
      emitWArrSt tab Lyt d s0 [.local_get s1, .local_get s5, .i64_add]
        (emitWArrLd tab Lyt s s2 [.local_get s3, .local_get s5, .i64_add]) ++
      [.local_get s5, .i64_const 1, .i64_add, .local_set s5, .br 0]
    ∀ (fuel : Nat) (m : L.Mem) (st : Store) (locs : Array Val) (j : L.Word),
      MemRel tab Lyt frozenRO m st →
      LocRel nloc loc locs →
      di.toNat + n.toNat ≤ (m.arr64 da).size →
      si.toNat + n.toNat ≤ (m.arr64 sa).size →
      j.toNat ≤ n.toNat →
      locs[s0]? = some (.i64 dtier) →
      locs[s1]? = some (.i64 di) →
      locs[s2]? = some (.i64 stier) →
      locs[s3]? = some (.i64 si) →
      locs[s4]? = some (.i64 n) →
      locs[s5]? = some (.i64 j) →
      evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs st = .exhausted ∨
      evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs st = .trap ∨
      ∃ locs' st',
        evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs st =
          .br 0 [] locs' st' ∧
        MemRel tab Lyt frozenRO (m.copy64 da (di + j) sa (si + j) (n.toNat - j.toNat)) st' ∧
        LFrame tab Lyt frozenRO m (m.copy64 da (di + j) sa (si + j) (n.toNat - j.toNat)) st st' ∧
        LocRel nloc loc locs' ∧
        st'.globals = st.globals := by
  intro s0 s1 s2 s3 s4 s5 da sa body fuel
  induction fuel with
  | zero =>
    intro m st locs j hrel hloc hdi hsi hjle hs0 hs1 hs2 hs3 hs4 hs5
    rw [evalInstr_loop_empty]
    simp only [body]
    rw [evalInstrs_append, evalInstrs_append]
    by_cases hdone : n ≤ j
    · have hjeq : n.toNat - j.toNat = 0 := by have := UInt64.le_iff_toNat_le.mp hdone; omega
      have hchk : evalInstrs mod oracle 0 0 (0 :: 0 :: lbls)
          [.local_get s5, .local_get s4, .i64_ge_u, .br_if 1] [] locs st = .br 1 [] locs st := by
        simp [evalInstrs, stepInstrs, stepInstr, hs5, hs4, hdone, boolToI32_true, popN]
      rw [hchk]; right; right
      refine ⟨locs, st, rfl, by rw [hjeq]; exact hrel, by rw [hjeq]; exact LFrame.refl .., hloc, rfl⟩
    · have hchk : evalInstrs mod oracle 0 0 (0 :: 0 :: lbls)
          [.local_get s5, .local_get s4, .i64_ge_u, .br_if 1] [] locs st = .normal [] locs st := by
        simp [evalInstrs, stepInstrs, stepInstr, hs5, hs4, hdone, boolToI32_false]
      rw [hchk]; dsimp only []
      have hidxS : ∀ stk0, evalInstrs mod oracle 0 0 (0 :: 0 :: lbls)
          [.local_get s3, .local_get s5, .i64_add] stk0 locs st =
          .normal (.i64 (si + j) :: stk0) locs st := fun stk0 => by
        simp [evalInstrs, stepInstrs, stepInstr, hs3, hs5]
      have hidxD : ∀ stk0, evalInstrs mod oracle 0 0 (0 :: 0 :: lbls)
          [.local_get s1, .local_get s5, .i64_add] stk0 locs st =
          .normal (.i64 (di + j) :: stk0) locs st := fun stk0 => by
        simp [evalInstrs, stepInstrs, stepInstr, hs1, hs5]
      cases d with
      | plain a =>
        simp only [emitWArrSt]
        rw [evalInstrs_append, evalInstrs_append, hidxD]; dsimp only []
        rcases evalInstrs_emitWArrLd hm hrel oracle 0 0 (0 :: 0 :: lbls) s nloc hs s2 stier (si + j)
            [.local_get s3, .local_get s5, .i64_add] [.i64 (di + j)] locs hs2 hidxS with h1 | h1 | ⟨_, h1⟩
        · left; rw [h1]
        · right; left; rw [h1]
        · rw [h1]; dsimp only []
          have hj := wordIdx_lt hm hd
          have hmaxp : 2 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
          left
          simp [evalInstrs, stepInstrs, stepInstr, mod_fnSt64 hm hj, hm.typesEq,
            WasmLayout.mkFnSt64, typeSection_tyVoid Lyt hmaxp, popN_push2, valsMatchTypes,
            Val.ty, evalCall]
      | tier a t =>
        simp only [warrWf, Bool.and_eq_true] at hd
        simp only [emitWArrSt]
        rw [evalInstrs_append, evalInstrs_append, evalInstrs_append]
        have hdt : evalInstrs mod oracle 0 0 (0 :: 0 :: lbls) [.local_get s0] [] locs st =
            .normal [.i64 dtier] locs st := by simp [evalInstrs, stepInstrs, stepInstr, hs0]
        rw [hdt]; dsimp only []; rw [hidxD]; dsimp only []
        rcases evalInstrs_emitWArrLd hm hrel oracle 0 0 (0 :: 0 :: lbls) s nloc hs s2 stier (si + j)
            [.local_get s3, .local_get s5, .i64_add] [.i64 (di + j), .i64 dtier] locs hs2 hidxS with h1 | h1 | ⟨_, h1⟩
        · left; rw [h1]
        · right; left; rw [h1]
        · rw [h1]; dsimp only []
          have hj0 := wordIdx_lt hm (tab.adj64 a hd.1).1
          have hmaxp : 3 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
          left
          simp [evalInstrs, stepInstrs, stepInstr, mod_fnSt64t hm hj0, hm.typesEq,
            WasmLayout.mkFnSt64t, typeSection_tyVoid Lyt hmaxp, popN_push3, valsMatchTypes,
            Val.ty, evalCall]
  | succ fuel ih =>
    intro m st locs j hrel hloc hdi hsi hjle hs0 hs1 hs2 hs3 hs4 hs5
    rw [evalInstr_loop_empty]
    simp only [body]
    rw [evalInstrs_append, evalInstrs_append]
    by_cases hdone : n ≤ j
    · have hjeq : n.toNat - j.toNat = 0 := by have := UInt64.le_iff_toNat_le.mp hdone; omega
      have hchk : evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
          [.local_get s5, .local_get s4, .i64_ge_u, .br_if 1] [] locs st = .br 1 [] locs st := by
        simp [evalInstrs, stepInstrs, stepInstr, hs5, hs4, hdone, boolToI32_true, popN]
      rw [hchk]; right; right
      refine ⟨locs, st, rfl, by rw [hjeq]; exact hrel, by rw [hjeq]; exact LFrame.refl .., hloc, rfl⟩
    · have hjlt : j.toNat < n.toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr hdone; omega
      have hchk : evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
          [.local_get s5, .local_get s4, .i64_ge_u, .br_if 1] [] locs st = .normal [] locs st := by
        simp [evalInstrs, stepInstrs, stepInstr, hs5, hs4, hdone, boolToI32_false]
      rw [hchk]; dsimp only []
      have hidxS : ∀ stk0, evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
          [.local_get s3, .local_get s5, .i64_add] stk0 locs st =
          .normal (.i64 (si + j) :: stk0) locs st := fun stk0 => by
        simp [evalInstrs, stepInstrs, stepInstr, hs3, hs5]
      have hidxD : ∀ stk0, evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
          [.local_get s1, .local_get s5, .i64_add] stk0 locs st =
          .normal (.i64 (di + j) :: stk0) locs st := fun stk0 => by
        simp [evalInstrs, stepInstrs, stepInstr, hs1, hs5]
      have hstStep :
          evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
            (emitWArrSt tab Lyt d s0 [.local_get s1, .local_get s5, .i64_add]
              (emitWArrLd tab Lyt s s2 [.local_get s3, .local_get s5, .i64_add])) [] locs st = .exhausted ∨
          evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
            (emitWArrSt tab Lyt d s0 [.local_get s1, .local_get s5, .i64_add]
              (emitWArrLd tab Lyt s s2 [.local_get s3, .local_get s5, .i64_add])) [] locs st = .trap ∨
          ∃ st1,
            evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
              (emitWArrSt tab Lyt d s0 [.local_get s1, .local_get s5, .i64_add]
                (emitWArrLd tab Lyt s s2 [.local_get s3, .local_get s5, .i64_add])) [] locs st =
              .normal [] locs st1 ∧
            MemRel tab Lyt frozenRO (m.set64 da (di + j) ((m.arr64 sa)[(si + j).toNat]!)) st1 ∧
            LFrame tab Lyt frozenRO m (m.set64 da (di + j) ((m.arr64 sa)[(si + j).toNat]!)) st st1 ∧
            st1.globals = st.globals := by
        have hld_aux : ∀ stk0,
            evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
              (emitWArrLd tab Lyt s s2 [.local_get s3, .local_get s5, .i64_add]) stk0 locs st = .exhausted ∨
            evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
              (emitWArrLd tab Lyt s s2 [.local_get s3, .local_get s5, .i64_add]) stk0 locs st = .trap ∨
            ∃ (h : (si + j).toNat < (m.arr64 sa).size),
              evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
                (emitWArrLd tab Lyt s s2 [.local_get s3, .local_get s5, .i64_add]) stk0 locs st =
                .normal (.i64 (m.arr64 sa)[(si + j).toNat] :: stk0) locs st := fun stk0 =>
          evalInstrs_emitWArrLd hm hrel oracle (fuel + 1) 0 (0 :: 0 :: lbls) s nloc hs s2 stier (si + j)
            [.local_get s3, .local_get s5, .i64_add] stk0 locs hs2 hidxS
        cases d with
        | plain a =>
          simp only [emitWArrSt]
          rw [evalInstrs_append, evalInstrs_append, hidxD]; dsimp only []
          rcases hld_aux [.i64 (di + j)] with he | ht | ⟨hltS, hld⟩
          · exact Or.inl (by rw [he])
          · exact Or.inr (Or.inl (by rw [ht]))
          · rw [hld]; dsimp only []
            have hbang : (m.arr64 sa)[(si + j).toNat]! = (m.arr64 sa)[(si + j).toNat]'hltS :=
              getElem!_pos (m.arr64 sa) _ hltS
            have hjW := wordIdx_lt hm hd
            have hmaxp : 2 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
            simp only [evalInstrs, stepInstrs, stepInstr, mod_fnSt64 hm hjW, hm.typesEq,
              WasmLayout.mkFnSt64, typeSection_tyVoid Lyt hmaxp, List.replicate_succ, List.replicate_zero,
              List.length_cons, List.length_nil, Nat.reduceAdd, popN_push2,
              List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            rcases evalCall_fnSt64 hm hrel oracle (fuel + 1) hd (di + j) (m.arr64 sa)[(si + j).toNat] with
              he | ht | ⟨st1, hok, _, _, hrel1, hfr1, hgl1⟩
            · exact Or.inl (by rw [he])
            · exact Or.inr (Or.inl (by rw [ht]))
            · exact Or.inr (Or.inr ⟨st1, by rw [hok]; rfl, by rw [hbang]; exact hrel1,
                by rw [hbang]; exact hfr1, hgl1⟩)
        | tier a t =>
          simp only [warrWf, Bool.and_eq_true] at hd
          simp only [emitWArrSt]
          rw [evalInstrs_append, evalInstrs_append, evalInstrs_append]
          have hdt : evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls) [.local_get s0] [] locs st =
              .normal [.i64 dtier] locs st := by simp [evalInstrs, stepInstrs, stepInstr, hs0]
          rw [hdt]; dsimp only []; rw [hidxD]; dsimp only []
          rcases hld_aux [.i64 (di + j), .i64 dtier] with he | ht | ⟨hltS, hld⟩
          · exact Or.inl (by rw [he])
          · exact Or.inr (Or.inl (by rw [ht]))
          · rw [hld]; dsimp only []
            have hbang : (m.arr64 sa)[(si + j).toNat]! = (m.arr64 sa)[(si + j).toNat]'hltS :=
              getElem!_pos (m.arr64 sa) _ hltS
            have hj0 := wordIdx_lt hm (tab.adj64 a hd.1).1
            have hmaxp : 3 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
            simp only [evalInstrs, stepInstrs, stepInstr, mod_fnSt64t hm hj0, hm.typesEq,
              WasmLayout.mkFnSt64t, typeSection_tyVoid Lyt hmaxp, List.replicate_succ, List.replicate_zero,
              List.length_cons, List.length_nil, Nat.reduceAdd, popN_push3,
              List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            rcases evalCall_fnSt64t hm hrel oracle (fuel + 1) hd.1 dtier (di + j) (m.arr64 sa)[(si + j).toNat] with
              he | ht | ⟨st1, hok, _, _, hrel1, hfr1, hgl1⟩
            · exact Or.inl (by rw [he])
            · exact Or.inr (Or.inl (by rw [ht]))
            · exact Or.inr (Or.inr ⟨st1, by rw [hok]; rfl, by rw [hbang]; exact hrel1,
                by rw [hbang]; exact hfr1, hgl1⟩)
      rcases hstStep with he | ht | ⟨st1, hstOk, hrel1, hfr1, hgl1⟩
      · left; rw [he]
      · right; left; rw [ht]
      · rw [hstOk]; dsimp only []
        have hs5Lt := (Array.getElem?_eq_some_iff.mp hs5).1
        let locs1 := locs.set s5 (.i64 (j + 1)) hs5Lt
        have hstepInc : evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
            [.local_get s5, .i64_const 1, .i64_add, .local_set s5, .br 0] [] locs st1 =
            .br 0 [] locs1 st1 := by
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs5]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle (fuel + 1) 0 (0 :: 0 :: lbls) [] locs st1 hs5]
          simp [evalInstrs, stepInstrs, stepInstr, popN, locs1]
        rw [hstepInc]
        have hloc1 : LocRel nloc loc locs1 := hloc.setScratch (by omega) (by omega) (j + 1)
        have hj1_toNat : (j + 1).toNat = j.toNat + 1 := by
          have := n.toNat_lt
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
        have hrem : n.toNat - j.toNat = (n.toNat - (j + 1).toNat) + 1 := by omega
        let m1 := m.set64 da (di + j) ((m.arr64 sa)[(si + j).toNat]!)
        have hdi1 : di.toNat + n.toNat ≤ (m1.arr64 da).size := by rw [arr64_size_set64]; exact hdi
        have hsi1 : si.toNat + n.toNat ≤ (m1.arr64 sa).size := by rw [arr64_size_set64]; exact hsi
        have hs0' : locs1[s0]? = some (.i64 dtier) := by rw [Array.getElem?_set_ne hs5Lt (by dsimp only [s0, s5]; omega)]; exact hs0
        have hs1' : locs1[s1]? = some (.i64 di) := by rw [Array.getElem?_set_ne hs5Lt (by dsimp only [s1, s5]; omega)]; exact hs1
        have hs2' : locs1[s2]? = some (.i64 stier) := by rw [Array.getElem?_set_ne hs5Lt (by dsimp only [s2, s5]; omega)]; exact hs2
        have hs3' : locs1[s3]? = some (.i64 si) := by rw [Array.getElem?_set_ne hs5Lt (by dsimp only [s3, s5]; omega)]; exact hs3
        have hs4' : locs1[s4]? = some (.i64 n) := by rw [Array.getElem?_set_ne hs5Lt (by dsimp only [s4, s5]; omega)]; exact hs4
        have hs5' : locs1[s5]? = some (.i64 (j + 1)) := Array.getElem?_set_self hs5Lt
        rcases ih m1 st1 locs1 (j + 1) hrel1 hloc1 hdi1 hsi1 (by omega)
            hs0' hs1' hs2' hs3' hs4' hs5' with he2 | ht2 | ⟨locs2, st2, hloop2, hrel2, hfr2, hloc2, hgl2⟩
        · left
          change (match evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs1 st1 with
              | Outcome.normal inner locs'' st'' => Outcome.normal (inner ++ []) locs'' st''
              | Outcome.br d vals locs'' st'' => Outcome.br d vals locs'' st''
              | Outcome.ret vals st'' => Outcome.ret vals st''
              | Outcome.trap => Outcome.trap | Outcome.exhausted => Outcome.exhausted) = Outcome.exhausted
          rw [he2]
        · right; left
          change (match evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs1 st1 with
              | Outcome.normal inner locs'' st'' => Outcome.normal (inner ++ []) locs'' st''
              | Outcome.br d vals locs'' st'' => Outcome.br d vals locs'' st''
              | Outcome.ret vals st'' => Outcome.ret vals st''
              | Outcome.trap => Outcome.trap | Outcome.exhausted => Outcome.exhausted) = Outcome.trap
          rw [ht2]
        · right; right
          have hcopyEq : m.copy64 da (di + j) sa (si + j) (n.toNat - j.toNat) =
              m1.copy64 da (di + (j + 1)) sa (si + (j + 1)) (n.toNat - (j + 1).toNat) := by
            rw [hrem, L.Mem.copy64, UInt64.add_assoc, UInt64.add_assoc]
          refine ⟨locs2, st2, ?_, hcopyEq.symm ▸ hrel2, hcopyEq.symm ▸ (hfr1.trans hfr2),
            hloc2, hgl2.trans hgl1⟩
          change (match evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs1 st1 with
              | Outcome.normal inner locs'' st'' => Outcome.normal (inner ++ []) locs'' st''
              | Outcome.br d vals locs'' st'' => Outcome.br d vals locs'' st''
              | Outcome.ret vals st'' => Outcome.ret vals st''
              | Outcome.trap => Outcome.trap | Outcome.exhausted => Outcome.exhausted) = Outcome.br 0 [] locs2 st2
          rw [hloop2]

private theorem src8_set64 (m : L.Mem) (d : L.TieredArray) (i v : L.Word) (s : L.BSrc) :
    (m.set64 d i v).src8 s = m.src8 s := by
  cases s <;> rfl

private theorem evalLoop_copy8w {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (nloc : Nat) (lbls : List Nat)
    (d : L.WArr) (s : L.BSrc) (hd : warrWf tab nloc d = true) (hs : bsrcWf tab s = true)
    (dtier di si n : L.Word) (loc : L.Locals) :
    let s0 := nloc
    let s1 := nloc + 1
    let s2 := nloc + 2
    let s3 := nloc + 3
    let s4 := nloc + 4
    let da : L.TieredArray := match d with | .plain a => ↑a | .tier a _ => L.tierA a dtier
    let body : List Instr :=
      [.local_get s4, .local_get s3, .i64_ge_u, .br_if 1] ++
      emitWArrSt tab Lyt d s0 [.local_get s1, .local_get s4, .i64_add]
        (emitBSrcLd tab Lyt s [.local_get s2, .local_get s4, .i64_add]) ++
      [.local_get s4, .i64_const 1, .i64_add, .local_set s4, .br 0]
    ∀ (fuel : Nat) (m : L.Mem) (st : Store) (locs : Array Val) (j : L.Word),
      MemRel tab Lyt frozenRO m st →
      LocRel nloc loc locs →
      di.toNat + n.toNat ≤ (m.arr64 da).size →
      si.toNat + n.toNat ≤ (m.src8 s).size →
      j.toNat ≤ n.toNat →
      locs[s0]? = some (.i64 dtier) →
      locs[s1]? = some (.i64 di) →
      locs[s2]? = some (.i64 si) →
      locs[s3]? = some (.i64 n) →
      locs[s4]? = some (.i64 j) →
      evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs st = .exhausted ∨
      evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs st = .trap ∨
      ∃ locs' st',
        evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs st =
          .br 0 [] locs' st' ∧
        MemRel tab Lyt frozenRO (m.copy8w da (di + j) (m.src8 s) (si + j) (n.toNat - j.toNat)) st' ∧
        LFrame tab Lyt frozenRO m (m.copy8w da (di + j) (m.src8 s) (si + j) (n.toNat - j.toNat)) st st' ∧
        LocRel nloc loc locs' ∧
        st'.globals = st.globals := by
  intro s0 s1 s2 s3 s4 da body fuel
  induction fuel with
  | zero =>
    intro m st locs j hrel hloc hdi hsi hjle hs0 hs1 hs2 hs3 hs4
    rw [evalInstr_loop_empty]
    simp only [body]
    rw [evalInstrs_append, evalInstrs_append]
    by_cases hdone : n ≤ j
    · have hjeq : n.toNat - j.toNat = 0 := by have := UInt64.le_iff_toNat_le.mp hdone; omega
      have hchk : evalInstrs mod oracle 0 0 (0 :: 0 :: lbls)
          [.local_get s4, .local_get s3, .i64_ge_u, .br_if 1] [] locs st = .br 1 [] locs st := by
        simp [evalInstrs, stepInstrs, stepInstr, hs4, hs3, hdone, boolToI32_true, popN]
      rw [hchk]; right; right
      refine ⟨locs, st, rfl, by rw [hjeq]; exact hrel, by rw [hjeq]; exact LFrame.refl .., hloc, rfl⟩
    · have hchk : evalInstrs mod oracle 0 0 (0 :: 0 :: lbls)
          [.local_get s4, .local_get s3, .i64_ge_u, .br_if 1] [] locs st = .normal [] locs st := by
        simp [evalInstrs, stepInstrs, stepInstr, hs4, hs3, hdone, boolToI32_false]
      rw [hchk]; dsimp only []
      have hidxS : ∀ stk0, evalInstrs mod oracle 0 0 (0 :: 0 :: lbls)
          [.local_get s2, .local_get s4, .i64_add] stk0 locs st =
          .normal (.i64 (si + j) :: stk0) locs st := fun stk0 => by
        simp [evalInstrs, stepInstrs, stepInstr, hs2, hs4]
      have hidxD : ∀ stk0, evalInstrs mod oracle 0 0 (0 :: 0 :: lbls)
          [.local_get s1, .local_get s4, .i64_add] stk0 locs st =
          .normal (.i64 (di + j) :: stk0) locs st := fun stk0 => by
        simp [evalInstrs, stepInstrs, stepInstr, hs1, hs4]
      cases d with
      | plain a =>
        simp only [emitWArrSt]
        rw [evalInstrs_append, evalInstrs_append, hidxD]; dsimp only []
        rcases evalInstrs_emitBSrcLd hm hrel oracle 0 0 (0 :: 0 :: lbls) s hs (si + j)
            [.local_get s2, .local_get s4, .i64_add] [.i64 (di + j)] locs hidxS with h1 | h1 | ⟨_, h1⟩
        · left; rw [h1]
        · right; left; rw [h1]
        · rw [h1]; dsimp only []
          have hjW := wordIdx_lt hm hd
          have hmaxp : 2 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
          left
          simp [evalInstrs, stepInstrs, stepInstr, mod_fnSt64 hm hjW, hm.typesEq,
            WasmLayout.mkFnSt64, typeSection_tyVoid Lyt hmaxp, popN_push2, valsMatchTypes,
            Val.ty, evalCall]
      | tier a t =>
        simp only [warrWf, Bool.and_eq_true] at hd
        simp only [emitWArrSt]
        rw [evalInstrs_append, evalInstrs_append, evalInstrs_append]
        have hdt : evalInstrs mod oracle 0 0 (0 :: 0 :: lbls) [.local_get s0] [] locs st =
            .normal [.i64 dtier] locs st := by simp [evalInstrs, stepInstrs, stepInstr, hs0]
        rw [hdt]; dsimp only []; rw [hidxD]; dsimp only []
        rcases evalInstrs_emitBSrcLd hm hrel oracle 0 0 (0 :: 0 :: lbls) s hs (si + j)
            [.local_get s2, .local_get s4, .i64_add] [.i64 (di + j), .i64 dtier] locs hidxS with h1 | h1 | ⟨_, h1⟩
        · left; rw [h1]
        · right; left; rw [h1]
        · rw [h1]; dsimp only []
          have hj0 := wordIdx_lt hm (tab.adj64 a hd.1).1
          have hmaxp : 3 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
          left
          simp [evalInstrs, stepInstrs, stepInstr, mod_fnSt64t hm hj0, hm.typesEq,
            WasmLayout.mkFnSt64t, typeSection_tyVoid Lyt hmaxp, popN_push3, valsMatchTypes,
            Val.ty, evalCall]
  | succ fuel ih =>
    intro m st locs j hrel hloc hdi hsi hjle hs0 hs1 hs2 hs3 hs4
    rw [evalInstr_loop_empty]
    simp only [body]
    rw [evalInstrs_append, evalInstrs_append]
    by_cases hdone : n ≤ j
    · have hjeq : n.toNat - j.toNat = 0 := by have := UInt64.le_iff_toNat_le.mp hdone; omega
      have hchk : evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
          [.local_get s4, .local_get s3, .i64_ge_u, .br_if 1] [] locs st = .br 1 [] locs st := by
        simp [evalInstrs, stepInstrs, stepInstr, hs4, hs3, hdone, boolToI32_true, popN]
      rw [hchk]; right; right
      refine ⟨locs, st, rfl, by rw [hjeq]; exact hrel, by rw [hjeq]; exact LFrame.refl .., hloc, rfl⟩
    · have hjlt : j.toNat < n.toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr hdone; omega
      have hchk : evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
          [.local_get s4, .local_get s3, .i64_ge_u, .br_if 1] [] locs st = .normal [] locs st := by
        simp [evalInstrs, stepInstrs, stepInstr, hs4, hs3, hdone, boolToI32_false]
      rw [hchk]; dsimp only []
      have hidxS : ∀ stk0, evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
          [.local_get s2, .local_get s4, .i64_add] stk0 locs st =
          .normal (.i64 (si + j) :: stk0) locs st := fun stk0 => by
        simp [evalInstrs, stepInstrs, stepInstr, hs2, hs4]
      have hidxD : ∀ stk0, evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
          [.local_get s1, .local_get s4, .i64_add] stk0 locs st =
          .normal (.i64 (di + j) :: stk0) locs st := fun stk0 => by
        simp [evalInstrs, stepInstrs, stepInstr, hs1, hs4]
      have hstStep :
          evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
            (emitWArrSt tab Lyt d s0 [.local_get s1, .local_get s4, .i64_add]
              (emitBSrcLd tab Lyt s [.local_get s2, .local_get s4, .i64_add])) [] locs st = .exhausted ∨
          evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
            (emitWArrSt tab Lyt d s0 [.local_get s1, .local_get s4, .i64_add]
              (emitBSrcLd tab Lyt s [.local_get s2, .local_get s4, .i64_add])) [] locs st = .trap ∨
          ∃ st1,
            evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
              (emitWArrSt tab Lyt d s0 [.local_get s1, .local_get s4, .i64_add]
                (emitBSrcLd tab Lyt s [.local_get s2, .local_get s4, .i64_add])) [] locs st =
              .normal [] locs st1 ∧
            MemRel tab Lyt frozenRO (m.set64 da (di + j) ((m.src8 s)[(si + j).toNat]!).toUInt64) st1 ∧
            LFrame tab Lyt frozenRO m (m.set64 da (di + j) ((m.src8 s)[(si + j).toNat]!).toUInt64) st st1 ∧
            st1.globals = st.globals := by
        have hld_aux : ∀ stk0,
            evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
              (emitBSrcLd tab Lyt s [.local_get s2, .local_get s4, .i64_add]) stk0 locs st = .exhausted ∨
            evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
              (emitBSrcLd tab Lyt s [.local_get s2, .local_get s4, .i64_add]) stk0 locs st = .trap ∨
            ∃ (h : (si + j).toNat < (m.src8 s).size),
              evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
                (emitBSrcLd tab Lyt s [.local_get s2, .local_get s4, .i64_add]) stk0 locs st =
                .normal (.i64 ((m.src8 s)[(si + j).toNat]).toUInt64 :: stk0) locs st := fun stk0 =>
          evalInstrs_emitBSrcLd hm hrel oracle (fuel + 1) 0 (0 :: 0 :: lbls) s hs (si + j)
            [.local_get s2, .local_get s4, .i64_add] stk0 locs hidxS
        cases d with
        | plain a =>
          simp only [emitWArrSt]
          rw [evalInstrs_append, evalInstrs_append, hidxD]; dsimp only []
          rcases hld_aux [.i64 (di + j)] with he | ht | ⟨hltS, hld⟩
          · exact Or.inl (by rw [he])
          · exact Or.inr (Or.inl (by rw [ht]))
          · rw [hld]; dsimp only []
            have hbang : (m.src8 s)[(si + j).toNat]! = (m.src8 s)[(si + j).toNat]'hltS :=
              getElem!_pos (m.src8 s) _ hltS
            have hjW := wordIdx_lt hm hd
            have hmaxp : 2 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
            simp only [evalInstrs, stepInstrs, stepInstr, mod_fnSt64 hm hjW, hm.typesEq,
              WasmLayout.mkFnSt64, typeSection_tyVoid Lyt hmaxp, List.replicate_succ, List.replicate_zero,
              List.length_cons, List.length_nil, Nat.reduceAdd, popN_push2,
              List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            rcases evalCall_fnSt64 hm hrel oracle (fuel + 1) hd (di + j) ((m.src8 s)[(si + j).toNat]).toUInt64 with
              he | ht | ⟨st1, hok, _, _, hrel1, hfr1, hgl1⟩
            · exact Or.inl (by rw [he])
            · exact Or.inr (Or.inl (by rw [ht]))
            · exact Or.inr (Or.inr ⟨st1, by rw [hok]; rfl, by rw [hbang]; exact hrel1,
                by rw [hbang]; exact hfr1, hgl1⟩)
        | tier a t =>
          simp only [warrWf, Bool.and_eq_true] at hd
          simp only [emitWArrSt]
          rw [evalInstrs_append, evalInstrs_append, evalInstrs_append]
          have hdt : evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls) [.local_get s0] [] locs st =
              .normal [.i64 dtier] locs st := by simp [evalInstrs, stepInstrs, stepInstr, hs0]
          rw [hdt]; dsimp only []; rw [hidxD]; dsimp only []
          rcases hld_aux [.i64 (di + j), .i64 dtier] with he | ht | ⟨hltS, hld⟩
          · exact Or.inl (by rw [he])
          · exact Or.inr (Or.inl (by rw [ht]))
          · rw [hld]; dsimp only []
            have hbang : (m.src8 s)[(si + j).toNat]! = (m.src8 s)[(si + j).toNat]'hltS :=
              getElem!_pos (m.src8 s) _ hltS
            have hj0 := wordIdx_lt hm (tab.adj64 a hd.1).1
            have hmaxp : 3 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
            simp only [evalInstrs, stepInstrs, stepInstr, mod_fnSt64t hm hj0, hm.typesEq,
              WasmLayout.mkFnSt64t, typeSection_tyVoid Lyt hmaxp, List.replicate_succ, List.replicate_zero,
              List.length_cons, List.length_nil, Nat.reduceAdd, popN_push3,
              List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            rcases evalCall_fnSt64t hm hrel oracle (fuel + 1) hd.1 dtier (di + j)
                ((m.src8 s)[(si + j).toNat]).toUInt64 with
              he | ht | ⟨st1, hok, _, _, hrel1, hfr1, hgl1⟩
            · exact Or.inl (by rw [he])
            · exact Or.inr (Or.inl (by rw [ht]))
            · exact Or.inr (Or.inr ⟨st1, by rw [hok]; rfl, by rw [hbang]; exact hrel1,
                by rw [hbang]; exact hfr1, hgl1⟩)
      rcases hstStep with he | ht | ⟨st1, hstOk, hrel1, hfr1, hgl1⟩
      · left; rw [he]
      · right; left; rw [ht]
      · rw [hstOk]; dsimp only []
        have hs4Lt := (Array.getElem?_eq_some_iff.mp hs4).1
        let locs1 := locs.set s4 (.i64 (j + 1)) hs4Lt
        have hstepInc : evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
            [.local_get s4, .i64_const 1, .i64_add, .local_set s4, .br 0] [] locs st1 =
            .br 0 [] locs1 st1 := by
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs4]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle (fuel + 1) 0 (0 :: 0 :: lbls) [] locs st1 hs4]
          simp [evalInstrs, stepInstrs, stepInstr, popN, locs1]
        rw [hstepInc]
        have hloc1 : LocRel nloc loc locs1 := hloc.setScratch (by omega) (by omega) (j + 1)
        have hj1_toNat : (j + 1).toNat = j.toNat + 1 := by
          have := n.toNat_lt
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
        have hrem : n.toNat - j.toNat = (n.toNat - (j + 1).toNat) + 1 := by omega
        let m1 := m.set64 da (di + j) ((m.src8 s)[(si + j).toNat]!).toUInt64
        have hdi1 : di.toNat + n.toNat ≤ (m1.arr64 da).size := by rw [arr64_size_set64]; exact hdi
        have hsi1 : si.toNat + n.toNat ≤ (m1.src8 s).size := by rw [src8_set64]; exact hsi
        have hs0' : locs1[s0]? = some (.i64 dtier) := by rw [Array.getElem?_set_ne hs4Lt (by dsimp only [s0, s4]; omega)]; exact hs0
        have hs1' : locs1[s1]? = some (.i64 di) := by rw [Array.getElem?_set_ne hs4Lt (by dsimp only [s1, s4]; omega)]; exact hs1
        have hs2' : locs1[s2]? = some (.i64 si) := by rw [Array.getElem?_set_ne hs4Lt (by dsimp only [s2, s4]; omega)]; exact hs2
        have hs3' : locs1[s3]? = some (.i64 n) := by rw [Array.getElem?_set_ne hs4Lt (by dsimp only [s3, s4]; omega)]; exact hs3
        have hs4' : locs1[s4]? = some (.i64 (j + 1)) := Array.getElem?_set_self hs4Lt
        rcases ih m1 st1 locs1 (j + 1) hrel1 hloc1 hdi1 hsi1 (by omega)
            hs0' hs1' hs2' hs3' hs4' with he2 | ht2 | ⟨locs2, st2, hloop2, hrel2, hfr2, hloc2, hgl2⟩
        · left
          change (match evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs1 st1 with
              | Outcome.normal inner locs'' st'' => Outcome.normal (inner ++ []) locs'' st''
              | Outcome.br d vals locs'' st'' => Outcome.br d vals locs'' st''
              | Outcome.ret vals st'' => Outcome.ret vals st''
              | Outcome.trap => Outcome.trap | Outcome.exhausted => Outcome.exhausted) = Outcome.exhausted
          rw [he2]
        · right; left
          change (match evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs1 st1 with
              | Outcome.normal inner locs'' st'' => Outcome.normal (inner ++ []) locs'' st''
              | Outcome.br d vals locs'' st'' => Outcome.br d vals locs'' st''
              | Outcome.ret vals st'' => Outcome.ret vals st''
              | Outcome.trap => Outcome.trap | Outcome.exhausted => Outcome.exhausted) = Outcome.trap
          rw [ht2]
        · right; right
          have hcopyEq : m.copy8w da (di + j) (m.src8 s) (si + j) (n.toNat - j.toNat) =
              m1.copy8w da (di + (j + 1)) (m1.src8 s) (si + (j + 1)) (n.toNat - (j + 1).toNat) := by
            rw [hrem, L.Mem.copy8w, src8_set64, UInt64.add_assoc, UInt64.add_assoc]
          refine ⟨locs2, st2, ?_, hcopyEq.symm ▸ hrel2, hcopyEq.symm ▸ (hfr1.trans hfr2),
            hloc2, hgl2.trans hgl1⟩
          change (match evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs1 st1 with
              | Outcome.normal inner locs'' st'' => Outcome.normal (inner ++ []) locs'' st''
              | Outcome.br d vals locs'' st'' => Outcome.br d vals locs'' st''
              | Outcome.ret vals st'' => Outcome.ret vals st''
              | Outcome.trap => Outcome.trap | Outcome.exhausted => Outcome.exhausted) = Outcome.br 0 [] locs2 st2
          rw [hloop2]

private theorem evalLoop_scan8 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (nloc : Nat) (lbls : List Nat)
    (s : L.BSrc) (hs : bsrcWf tab s = true) (c : List UInt8)
    (_hcLen : c.length = 256) (hcRom : romHas c tab.rom = true)
    (e : L.Word) (_heCap : e.toNat ≤ (m.src8 s).size) (loc : L.Locals) :
    let s0 := nloc
    let s1 := nloc + 1
    let cOff := L.romIdx c tab.rom
    let body : List Instr :=
      [.local_get s0, .local_get s1, .i64_ge_u, .br_if 1] ++
      [.i64_const (UInt64.ofNat cOff), .i64_const (UInt64.ofNat c.length)] ++
      emitBSrcLd tab Lyt s [.local_get s0] ++
      [ .call Lyt.fnLdRomSlice,
        .i64_const 0, .i64_ne, .br_if 1,
        .local_get s0, .i64_const 1, .i64_add, .local_set s0,
        .br 0 ]
    ∀ (fuel : Nat) (locs : Array Val) (cur : L.Word),
      LocRel nloc loc locs →
      cur.toNat ≤ e.toNat →
      locs[s0]? = some (.i64 cur) →
      locs[s1]? = some (.i64 e) →
      evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs st = .exhausted ∨
      evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs st = .trap ∨
      ∃ locs',
        evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs st =
          .br 0 [] locs' st ∧
        LocRel nloc loc locs' ∧
        locs'[s0]? = some (.i64 (UInt64.ofNat (L.scanN (m.src8 s) c cur.toNat e.toNat))) := by
  intro s0 s1 cOff body fuel
  induction fuel with
  | zero =>
    intro locs cur hloc hle hs0 hs1
    rw [evalInstr_loop_empty]
    simp only [body]
    rw [evalInstrs_append, evalInstrs_append, evalInstrs_append]
    by_cases hdone : e ≤ cur
    · have hcurEq : cur.toNat = e.toNat := by have := UInt64.le_iff_toNat_le.mp hdone; omega
      have hchk : evalInstrs mod oracle 0 0 (0 :: 0 :: lbls)
          [.local_get s0, .local_get s1, .i64_ge_u, .br_if 1] [] locs st = .br 1 [] locs st := by
        simp [evalInstrs, stepInstrs, stepInstr, hs0, hs1, hdone, boolToI32_true, popN]
      rw [hchk]; right; right
      refine ⟨locs, rfl, hloc, ?_⟩
      unfold L.scanN; simp only [hcurEq, Nat.lt_irrefl, ↓reduceIte]
      rw [← hcurEq, UInt64.ofNat_toNat]; exact hs0
    · have hchk : evalInstrs mod oracle 0 0 (0 :: 0 :: lbls)
          [.local_get s0, .local_get s1, .i64_ge_u, .br_if 1] [] locs st = .normal [] locs st := by
        simp [evalInstrs, stepInstrs, stepInstr, hs0, hs1, hdone, boolToI32_false]
      rw [hchk]; dsimp only []
      have hpre : evalInstrs mod oracle 0 0 (0 :: 0 :: lbls)
          [.i64_const (UInt64.ofNat cOff), .i64_const (UInt64.ofNat c.length)] [] locs st =
          .normal [.i64 (UInt64.ofNat c.length), .i64 (UInt64.ofNat cOff)] locs st := rfl
      rw [hpre]; dsimp only []
      have hidx : ∀ stk0, evalInstrs mod oracle 0 0 (0 :: 0 :: lbls) [.local_get s0] stk0 locs st =
          .normal (.i64 cur :: stk0) locs st := fun stk0 => by
        simp [evalInstrs, stepInstrs, stepInstr, hs0]
      rcases evalInstrs_emitBSrcLd hm hrel oracle 0 0 (0 :: 0 :: lbls) s hs cur [.local_get s0]
          [.i64 (UInt64.ofNat c.length), .i64 (UInt64.ofNat cOff)] locs hidx with h1 | h1 | ⟨_, h1⟩
      · left; rw [h1]
      · right; left; rw [h1]
      · rw [h1]; dsimp only []; left
        simp [evalInstrs, stepInstrs, stepInstr, mod_fnLdRomSlice hm, hm.typesEq,
          WasmLayout.mkFnLdRomSlice, typeSection_tyI64I64I64ToI64, popN_push3, valsMatchTypes,
          Val.ty, evalCall]
  | succ fuel ih =>
    intro locs cur hloc hle hs0 hs1
    rw [evalInstr_loop_empty]
    simp only [body]
    rw [evalInstrs_append, evalInstrs_append, evalInstrs_append]
    by_cases hdone : e ≤ cur
    · have hcurEq : cur.toNat = e.toNat := by have := UInt64.le_iff_toNat_le.mp hdone; omega
      have hchk : evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
          [.local_get s0, .local_get s1, .i64_ge_u, .br_if 1] [] locs st = .br 1 [] locs st := by
        simp [evalInstrs, stepInstrs, stepInstr, hs0, hs1, hdone, boolToI32_true, popN]
      rw [hchk]; right; right
      refine ⟨locs, rfl, hloc, ?_⟩
      unfold L.scanN; simp only [hcurEq, Nat.lt_irrefl, ↓reduceIte]
      rw [← hcurEq, UInt64.ofNat_toNat]; exact hs0
    · have hltE : cur.toNat < e.toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr hdone; omega
      have hchk : evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
          [.local_get s0, .local_get s1, .i64_ge_u, .br_if 1] [] locs st = .normal [] locs st := by
        simp [evalInstrs, stepInstrs, stepInstr, hs0, hs1, hdone, boolToI32_false]
      rw [hchk]; dsimp only []
      have hpre : evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
          [.i64_const (UInt64.ofNat cOff), .i64_const (UInt64.ofNat c.length)] [] locs st =
          .normal [.i64 (UInt64.ofNat c.length), .i64 (UInt64.ofNat cOff)] locs st := rfl
      rw [hpre]; dsimp only []
      have hidx : ∀ stk0, evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls) [.local_get s0] stk0 locs st =
          .normal (.i64 cur :: stk0) locs st := fun stk0 => by
        simp [evalInstrs, stepInstrs, stepInstr, hs0]
      rcases evalInstrs_emitBSrcLd hm hrel oracle (fuel + 1) 0 (0 :: 0 :: lbls) s hs cur [.local_get s0]
          [.i64 (UInt64.ofNat c.length), .i64 (UInt64.ofNat cOff)] locs hidx with h1 | h1 | ⟨hltS, h1⟩
      · left; rw [h1]
      · right; left; rw [h1]
      · rw [h1]; dsimp only []
        let b : UInt8 := (m.src8 s)[cur.toNat]'hltS
        have hcallRom : evalInstr mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
            (.call Lyt.fnLdRomSlice)
            [.i64 b.toUInt64, .i64 (UInt64.ofNat c.length), .i64 (UInt64.ofNat cOff)] locs st = .exhausted ∨
            evalInstr mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
            (.call Lyt.fnLdRomSlice)
            [.i64 b.toUInt64, .i64 (UInt64.ofNat c.length), .i64 (UInt64.ofNat cOff)] locs st = .trap ∨
            ∃ (hcb : b.toUInt64.toNat < c.length),
              evalInstr mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
                (.call Lyt.fnLdRomSlice)
                [.i64 b.toUInt64, .i64 (UInt64.ofNat c.length), .i64 (UInt64.ofNat cOff)] locs st =
                .normal [.i64 c[b.toUInt64.toNat].toUInt64] locs st := by
          simp only [evalInstr, stepInstr, mod_fnLdRomSlice hm, hm.typesEq,
            WasmLayout.mkFnLdRomSlice, typeSection_tyI64I64I64ToI64, List.length_cons,
            List.length_nil, Nat.reduceAdd, popN_push3, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true,
            Bool.and_self, ↓reduceIte]
          rcases evalCall_fnLdRomSlice hm oracle (fuel + 1) c hcRom b.toUInt64 st hrel.romRel with
            he | ht | ⟨hcb, hok⟩
          · exact Or.inl (by rw [he])
          · exact Or.inr (Or.inl (by rw [ht]))
          · exact Or.inr (Or.inr ⟨hcb, by rw [hok]; rfl⟩)
        rw [evalInstrs_cons]
        rcases hcallRom with he | ht | ⟨hcb, hok⟩
        · left; rw [he]
        · right; left; rw [ht]
        · rw [hok]; dsimp only []
          have hb_toNat : b.toUInt64.toNat = b.toNat := by simp
          have hbang1 : (m.src8 s)[cur.toNat]! = b := getElem!_pos (m.src8 s) _ hltS
          have hbang2 : c[b.toNat]! = c[b.toUInt64.toNat]'hcb := by
            rw [← hb_toNat]; exact getElem!_pos c _ hcb
          let cv : UInt8 := c[b.toUInt64.toNat]'hcb
          by_cases hcv : cv ≠ 0
          · have hne64 : (cv.toUInt64 != 0) = true := by
              rw [bne_iff_ne]; intro h0; apply hcv
              have h1 := congrArg UInt64.toNat h0
              simp only [UInt8.toNat_toUInt64, UInt64.toNat_zero] at h1
              apply UInt8.toNat_inj.mp; exact h1
            have hbrk : evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
                [.i64_const 0, .i64_ne, .br_if 1, .local_get s0, .i64_const 1, .i64_add, .local_set s0, .br 0]
                [.i64 cv.toUInt64] locs st = .br 1 [] locs st := by
              simp [evalInstrs, stepInstrs, stepInstr, hne64, boolToI32_true, popN]
            rw [hbrk]; right; right
            refine ⟨locs, rfl, hloc, ?_⟩
            unfold L.scanN
            simp only [hltE, ↓reduceIte, hbang1, hbang2]
            split
            · rw [UInt64.ofNat_toNat]; exact hs0
            · rename_i hneg; exact absurd hcv hneg
          · have hcv0 : cv = 0 := Decidable.byContradiction hcv
            have heq64 : (cv.toUInt64 != 0) = false := by rw [hcv0]; decide
            have hs0Lt := (Array.getElem?_eq_some_iff.mp hs0).1
            let locs1 := locs.set s0 (.i64 (cur + 1)) hs0Lt
            have hstepNext : evalInstrs mod oracle (fuel + 1) 0 (0 :: 0 :: lbls)
                [.i64_const 0, .i64_ne, .br_if 1, .local_get s0, .i64_const 1, .i64_add, .local_set s0, .br 0]
                [.i64 cv.toUInt64] locs st = .br 0 [] locs1 st := by
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, heq64, boolToI32_false]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs0]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle (fuel + 1) 0 (0 :: 0 :: lbls) [] locs st hs0]
              simp [evalInstrs, stepInstrs, stepInstr, popN, locs1]
            rw [hstepNext]
            have hloc1 : LocRel nloc loc locs1 := hloc.setScratch (by omega) (by omega) (cur + 1)
            have hcur1 : (cur + 1).toNat = cur.toNat + 1 := by
              have := e.toNat_lt
              rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
            have hs0' : locs1[s0]? = some (.i64 (cur + 1)) := Array.getElem?_set_self hs0Lt
            have hs1' : locs1[s1]? = some (.i64 e) := by
              rw [Array.getElem?_set_ne hs0Lt (by dsimp only [s0, s1]; omega)]; exact hs1
            rcases ih locs1 (cur + 1) hloc1 (by omega) hs0' hs1' with he2 | ht2 | ⟨locs2, hloop2, hloc2, hres2⟩
            · left
              change (match evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs1 st with
                  | Outcome.normal inner locs'' st'' => Outcome.normal (inner ++ []) locs'' st''
                  | Outcome.br d vals locs'' st'' => Outcome.br d vals locs'' st''
                  | Outcome.ret vals st'' => Outcome.ret vals st''
                  | Outcome.trap => Outcome.trap | Outcome.exhausted => Outcome.exhausted) = Outcome.exhausted
              rw [he2]
            · right; left
              change (match evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs1 st with
                  | Outcome.normal inner locs'' st'' => Outcome.normal (inner ++ []) locs'' st''
                  | Outcome.br d vals locs'' st'' => Outcome.br d vals locs'' st''
                  | Outcome.ret vals st'' => Outcome.ret vals st''
                  | Outcome.trap => Outcome.trap | Outcome.exhausted => Outcome.exhausted) = Outcome.trap
              rw [ht2]
            · right; right
              have hscanEq : L.scanN (m.src8 s) c cur.toNat e.toNat =
                  L.scanN (m.src8 s) c (cur + 1).toNat e.toNat := by
                conv => lhs; unfold L.scanN
                simp only [hltE, ↓reduceIte, hbang1, hbang2, hcur1,
                  show ¬ (c[b.toUInt64.toNat] ≠ 0) from hcv]
              refine ⟨locs2, ?_, hloc2, hscanEq.symm ▸ hres2⟩
              change (match evalInstr mod oracle fuel 0 (0 :: lbls) (.loop .empty body) [] locs1 st with
                  | Outcome.normal inner locs'' st'' => Outcome.normal (inner ++ []) locs'' st''
                  | Outcome.br d vals locs'' st'' => Outcome.br d vals locs'' st''
                  | Outcome.ret vals st'' => Outcome.ret vals st''
                  | Outcome.trap => Outcome.trap | Outcome.exhausted => Outcome.exhausted) = Outcome.br 0 [] locs2 st
              rw [hloop2]

/-! ## Statement & function simulation (`evalInstrs_compileStmt`, `evalCall_compileFn`) -/

/-- Simulation postcondition for executing `compileStmt tab Lyt fnTree nloc brkDepth s`. -/
def StmtPost (tab : L.Tab) (Lyt : WasmLayout) (p : L.Prog) (frozenRO : Bool)
    (brkDepth : Option Nat) (s : L.Stmt) (nloc : Nat) (m : L.Mem) (loc : L.Locals)
    (st : Store) (F : L.Word) : Outcome → Prop
  | .exhausted => True
  | .trap => True
  | .normal stk' locs' st' =>
    stk' = [] ∧
    ∃ m' loc' F',
      F'.toNat ≤ F.toNat ∧
      (L.exec p (F.toNat + 1) s).run ⟨m, loc⟩ = .ok (.normal, ⟨m', loc'⟩) ∧
      MemRel tab Lyt frozenRO m' st' ∧
      LFrame tab Lyt frozenRO m m' st st' ∧
      LocRel nloc loc' locs' ∧
      st'.globals[Lyt.gFuel]? = some (.i64 F')
  | .br d vals locs' st' =>
    brkDepth = some d ∧ vals = [] ∧
    ∃ m' loc' F',
      F'.toNat ≤ F.toNat ∧
      (L.exec p (F.toNat + 1) s).run ⟨m, loc⟩ = .ok (.brk, ⟨m', loc'⟩) ∧
      MemRel tab Lyt frozenRO m' st' ∧
      LFrame tab Lyt frozenRO m m' st st' ∧
      LocRel nloc loc' locs' ∧
      st'.globals[Lyt.gFuel]? = some (.i64 F')
  | .ret vals st' =>
    vals = [] ∧
    (st'.globals[Lyt.gStatus]? = some (.i32 1) ∨
     (st'.globals[Lyt.gStatus]? = some (.i32 2) ∧
       ∃ e k m',
         st'.globals[Lyt.gErrcode]? = some (.i64 k) ∧
         (L.exec p (F.toNat + 1) s).run ⟨m, loc⟩ = .error e ∧
         e ≠ .outOfFuel ∧ e.code = k ∧
         LFrame tab Lyt frozenRO m m' st st') ∨
     (st'.globals[Lyt.gStatus]? = some (.i32 0) ∧
       ∃ sig m' loc' F',
         F'.toNat ≤ F.toNat ∧
         (L.exec p (F.toNat + 1) s).run ⟨m, loc⟩ = .ok (sig, ⟨m', loc'⟩) ∧
         (match brkDepth with | none => sig ≠ .normal | some _ => ∃ rs, sig = .ret rs) ∧
         MemRel tab Lyt frozenRO m' st' ∧
         LFrame tab Lyt frozenRO m m' st st' ∧
         st'.globals[Lyt.gFuel]? = some (.i64 F') ∧
         (∀ i < Lyt.nres, st'.globals[Lyt.gRes i]? = some (.i64 (sig.retVal.getD i 0)))))

private theorem block_loop_reenter (mod : Module) (oracle : GrowOracle) (wf : Nat)
    (lbls : List Nat) (body : List Instr) (locs : Array Val) (st : Store) :
    (match
        (match evalLoop mod oracle (wf + 1) .empty body 0 (0 :: lbls) locs st with
        | Outcome.normal inner locs'' st'' => Outcome.normal (inner ++ []) locs'' st''
        | Outcome.br d vals locs'' st'' => Outcome.br d vals locs'' st''
        | Outcome.ret vals st'' => Outcome.ret vals st''
        | Outcome.trap => Outcome.trap
        | Outcome.exhausted => Outcome.exhausted) with
      | Outcome.normal [] locs' st' => Outcome.normal [] locs' st'
      | Outcome.normal (_ :: _) _ _ => Outcome.trap
      | Outcome.br 0 [] locs' st' => Outcome.normal [] locs' st'
      | Outcome.br 0 (_ :: _) _ _ => Outcome.trap
      | Outcome.br (d + 1) vals locs' st' => Outcome.br d vals locs' st'
      | Outcome.ret vals st' => Outcome.ret vals st'
      | Outcome.trap => Outcome.trap
      | Outcome.exhausted => Outcome.exhausted) =
    evalInstrs mod oracle wf 0 lbls [.block .empty [.loop .empty body]] [] locs st := by
  rw [evalInstrs_singleton, evalInstr_block_empty, evalInstrs_singleton]
  change _ = match evalLoop mod oracle (wf + 1) .empty body 0 (0 :: lbls) locs st with
    | Outcome.normal [] locs' st' => Outcome.normal [] locs' st'
    | Outcome.normal (_ :: _) _ _ => Outcome.trap
    | Outcome.br 0 [] locs' st' => Outcome.normal [] locs' st'
    | Outcome.br 0 (_ :: _) _ _ => Outcome.trap
    | Outcome.br (d + 1) vals locs' st' => Outcome.br d vals locs' st'
    | Outcome.ret vals st' => Outcome.ret vals st'
    | Outcome.trap => Outcome.trap
    | Outcome.exhausted => Outcome.exhausted
  cases evalLoop mod oracle (wf + 1) .empty body 0 (0 :: lbls) locs st with
  | normal inner _ _ => cases inner <;> rfl
  | br d vals _ _ => cases d with | zero => cases vals <;> rfl | succ d => rfl
  | ret _ _ => rfl
  | trap => rfl
  | exhausted => rfl

private theorem init_callee_locRel (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree)
    (fd : L.FunDecl) (vs : List L.Word)
    (hnp : vs.length = fd.nparams) (hnl : fd.nparams ≤ fd.nlocals) :
    LocRel fd.nlocals (L.Locals.init vs)
      ((vs.map Val.i64 ++
        ((compileFn tab Lyt fnTree fd).flatLocals.map ValType.defaultVal))).toArray := by
  have hflat : (compileFn tab Lyt fnTree fd).flatLocals.map ValType.defaultVal =
      List.replicate ((fd.nlocals - fd.nparams) + 6) (Val.i64 0) := by
    simp [compileFn, Func.flatLocals, List.map_replicate, ValType.defaultVal]
  rw [hflat]
  refine ⟨by simp [hnp]; omega, ?_, ?_⟩
  · intro i hi
    simp only [List.getElem_toArray]
    by_cases hlt : i < vs.length
    · rw [List.getElem_append_left (by simp [hlt])]; exact ⟨vs[i], by simp⟩
    · rw [List.getElem_append_right (by simp; omega)]
      exact ⟨0, by simp [List.getElem_replicate]⟩
  · intro x hx
    have hxsz : x < (vs.map Val.i64 ++ List.replicate (fd.nlocals - fd.nparams + 6) (Val.i64 0)).length := by
      simp [hnp]; omega
    rw [Array.getElem?_eq_getElem (by simpa using hxsz), List.getElem_toArray]
    by_cases hlt : x < vs.length
    · rw [List.getElem_append_left (by simp [hlt])]
      simp [L.Locals.init, List.getElem?_eq_getElem hlt]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [L.Locals.init, List.getElem?_eq_none (show vs.length ≤ x by omega), List.getElem_replicate]

private theorem setLocs_mem (st : L.St) (xs : List L.Var) (vs : List L.Word) :
    (L.St.setLocs st xs vs).mem = st.mem := by
  induction xs generalizing st vs with
  | nil => rfl
  | cons x xs ih =>
    simp only [L.St.setLocs, L.St.setLoc]
    exact ih _ _

private theorem evalInstrs_warrTier {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {loc : L.Locals} {locs : Array Val} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat) (nloc : Nat)
    (hloc : LocRel nloc loc locs) (w : L.WArr) (stk : List Val) :
    warrWf tab nloc w = true →
    evalInstrs mod oracle fuel fnRet lbls (emitWArrTier tab Lyt w) stk locs st = .exhausted ∨
    evalInstrs mod oracle fuel fnRet lbls (emitWArrTier tab Lyt w) stk locs st = .trap ∨
    ∃ tv : L.Word,
      evalInstrs mod oracle fuel fnRet lbls (emitWArrTier tab Lyt w) stk locs st =
        .normal (.i64 tv :: stk) locs st ∧
      (L.warr w).run ⟨m, loc⟩ = .ok ((match w with | .plain a => ↑a | .tier a _ => L.tierA a tv), ⟨m, loc⟩) := by
  intro hw
  cases w with
  | plain a => exact Or.inr (Or.inr ⟨0, rfl, rfl⟩)
  | tier a t =>
    simp only [warrWf, Bool.and_eq_true] at hw
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls t hw.2 stk with
      he | ht | ⟨tv, hxt, het⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl ht)
    · refine Or.inr (Or.inr ⟨tv, hxt, ?_⟩)
      simp only [L.warr, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure,
        Except.pure] at het ⊢
      rw [het]

set_option maxHeartbeats 800000 in
private theorem evalInstrs_compileStmt_go {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {mod : Module} {frozenRO : Bool}
    (hp : ProgModWf tab Lyt fnTree p mod) (oracle : GrowOracle) :
    ∀ (wasmFuel : Nat)
      (_ihFuel : ∀ wf' < wasmFuel, ∀ (s : L.Stmt) (nloc : Nat) (brkDepth : Option Nat) (lbls : List Nat)
        (m : L.Mem) (loc : L.Locals) (locs : Array Val) (st : Store) (F : L.Word),
        stmtWf tab fnTree (progParamArity p) nloc s = true →
        (∀ d, brkDepth = some d → lbls[d]? = some 0) →
        MemRel tab Lyt frozenRO m st → LocRel nloc loc locs →
        st.globals[Lyt.gFuel]? = some (.i64 F) →
        stmtOnlyDirect fnTree hp.directRank s = true →
        StmtPost tab Lyt p frozenRO brkDepth s nloc m loc st F
          (evalInstrs mod oracle wf' 0 lbls (compileStmt tab Lyt fnTree nloc brkDepth s) [] locs st))
      (s : L.Stmt) (nloc : Nat) (brkDepth : Option Nat) (lbls : List Nat)
      (m : L.Mem) (loc : L.Locals) (locs : Array Val) (st : Store) (F : L.Word),
      stmtWf tab fnTree (progParamArity p) nloc s = true →
      (∀ d, brkDepth = some d → lbls[d]? = some 0) →
      MemRel tab Lyt frozenRO m st →
      LocRel nloc loc locs →
      st.globals[Lyt.gFuel]? = some (.i64 F) →
      stmtOnlyDirect fnTree hp.directRank s = true →
      StmtPost tab Lyt p frozenRO brkDepth s nloc m loc st F
        (evalInstrs mod oracle wasmFuel 0 lbls (compileStmt tab Lyt fnTree nloc brkDepth s) [] locs st)
  | _, _, .skip, _, _, _, m, loc, locs, st, F, _, _, hrel, hloc, hfuel, _ =>
    ⟨rfl, m, loc, F, Nat.le_refl _, rfl, hrel, LFrame.refl .., hloc, hfuel⟩
  | wasmFuel, _, .set x e, nloc, _, lbls, m, loc, locs, st, F, hwf, _, hrel, hloc, hfuel, _ => by
    simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨hx, hwe⟩ := hwf
    simp only [compileStmt]; rw [evalInstrs_append]
    rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls e hwe [] with
      he | ht | ⟨v, hxv, hev⟩
    · rw [he]; trivial
    · rw [ht]; trivial
    · rw [hxv]; dsimp only []; rw [evalInstrs_singleton]
      have hget := hloc.agree x hx
      rw [evalInstr_local_set_i64 mod oracle wasmFuel 0 lbls [] locs st hget]
      refine ⟨rfl, m, fun y => if y = x then v else loc y, F, Nat.le_refl _, ?_, hrel,
        LFrame.refl .., hloc.setLoc hx v, hfuel⟩
      simp only [L.exec, L.step, L.setLoc, L.St.setLoc, StateT.run, bind, StateT.bind, Except.bind,
        pure, StateT.pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at hev ⊢
      rw [hev]
  | wasmFuel, _, .st8 a i e, nloc, _, lbls, m, loc, locs, st, F, hwf, _, hrel, hloc, hfuel, _ => by
    simp only [stmtWf, Bool.and_eq_true] at hwf
    obtain ⟨⟨ha, hwi⟩, hwe⟩ := hwf
    have hp8 : tab.pos8 a < Lyt.nb := by rw [hp.toModuleWfFor.nbEq]; exact tab.pos8_lt ha
    have hmaxp : 2 ≤ Lyt.maxParams := by have := hp.toModuleWfFor.maxParamsGe; omega
    simp only [compileStmt]; rw [evalInstrs_append, evalInstrs_append]
    rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls i hwi [] with
      he | ht | ⟨idx, hxi, hei⟩
    · rw [he]; trivial
    · rw [ht]; trivial
    · rw [hxi]; dsimp only []
      rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls e hwe [.i64 idx] with
        he | ht | ⟨val, hxe, hee⟩
      · rw [he]; trivial
      · rw [ht]; trivial
      · rw [hxe]; dsimp only []
        simp only [evalInstrs, stepInstrs, stepInstr, mod_fnSt8 hp.toModuleWfFor hp8,
          hp.toModuleWfFor.typesEq, WasmLayout.mkFnSt8, typeSection_tyVoid Lyt hmaxp,
          List.replicate_succ, List.replicate_zero, List.length_cons, List.length_nil,
          Nat.reduceAdd, popN_push2, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rcases evalCall_fnSt8 hp.toModuleWfFor hrel oracle wasmFuel ha idx val with
          he | ht | ⟨st', hok, hlt, hrel', hfr', hgl⟩
        · rw [he]; trivial
        · rw [ht]; trivial
        · rw [hok]
          refine ⟨rfl, m.set8 a idx val, loc, F, Nat.le_refl _, ?_, hrel', hfr', hloc,
            by rw [hgl]; exact hfuel⟩
          simp only [L.exec, L.step, L.st8, StateT.run, bind, StateT.bind, Except.bind, pure,
            StateT.pure, Except.pure, get, getThe, MonadStateOf.get, set, MonadStateOf.set,
            StateT.get] at hei hee ⊢
          rw [hei]; dsimp only []; rw [hee]; simp only [hlt, ↓reduceIte]; rfl
  | wasmFuel, _, .st64 a i e, nloc, _, lbls, m, loc, locs, st, F, hwf, _, hrel, hloc, hfuel, _ => by
    simp only [stmtWf, Bool.and_eq_true] at hwf
    obtain ⟨⟨ha, hwi⟩, hwe⟩ := hwf
    have hj := wordIdx_lt hp.toModuleWfFor ha
    have hmaxp : 2 ≤ Lyt.maxParams := by have := hp.toModuleWfFor.maxParamsGe; omega
    simp only [compileStmt]; rw [evalInstrs_append, evalInstrs_append]
    rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls i hwi [] with
      he | ht | ⟨idx, hxi, hei⟩
    · rw [he]; trivial
    · rw [ht]; trivial
    · rw [hxi]; dsimp only []
      rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls e hwe [.i64 idx] with
        he | ht | ⟨val, hxe, hee⟩
      · rw [he]; trivial
      · rw [ht]; trivial
      · rw [hxe]; dsimp only []
        simp only [evalInstrs, stepInstrs, stepInstr, mod_fnSt64 hp.toModuleWfFor hj,
          hp.toModuleWfFor.typesEq, WasmLayout.mkFnSt64, typeSection_tyVoid Lyt hmaxp,
          List.replicate_succ, List.replicate_zero, List.length_cons, List.length_nil,
          Nat.reduceAdd, popN_push2, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rcases evalCall_fnSt64 hp.toModuleWfFor hrel oracle wasmFuel ha idx val with
          he | ht | ⟨st', hok, hlt, _, hrel', hfr', hgl⟩
        · rw [he]; trivial
        · rw [ht]; trivial
        · rw [hok]
          refine ⟨rfl, m.set64 ↑a idx val, loc, F, Nat.le_refl _, ?_, hrel', hfr', hloc,
            by rw [hgl]; exact hfuel⟩
          simp only [L.exec, L.step, L.st64, StateT.run, bind, StateT.bind, Except.bind, pure,
            StateT.pure, Except.pure, get, getThe, MonadStateOf.get, set, MonadStateOf.set,
            StateT.get] at hei hee ⊢
          rw [hei]; dsimp only []; rw [hee]; simp only [hlt, ↓reduceIte]; rfl
  | wasmFuel, _, .st64t a t i e, nloc, _, lbls, m, loc, locs, st, F, hwf, _, hrel, hloc, hfuel, _ => by
    simp only [stmtWf, Bool.and_eq_true] at hwf
    obtain ⟨⟨⟨ha, hwt⟩, hwi⟩, hwe⟩ := hwf
    have hj0 := wordIdx_lt hp.toModuleWfFor (tab.adj64 a ha).1
    have hmaxp : 3 ≤ Lyt.maxParams := by have := hp.toModuleWfFor.maxParamsGe; omega
    simp only [compileStmt]; rw [evalInstrs_append, evalInstrs_append, evalInstrs_append]
    rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls t hwt [] with
      he | ht | ⟨tv, hxt, het⟩
    · rw [he]; trivial
    · rw [ht]; trivial
    · rw [hxt]; dsimp only []
      rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls i hwi [.i64 tv] with
        he | ht | ⟨idx, hxi, hei⟩
      · rw [he]; trivial
      · rw [ht]; trivial
      · rw [hxi]; dsimp only []
        rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls e hwe [.i64 idx, .i64 tv] with
          he | ht | ⟨val, hxe, hee⟩
        · rw [he]; trivial
        · rw [ht]; trivial
        · rw [hxe]; dsimp only []
          simp only [evalInstrs, stepInstrs, stepInstr, mod_fnSt64t hp.toModuleWfFor hj0,
            hp.toModuleWfFor.typesEq, WasmLayout.mkFnSt64t, typeSection_tyVoid Lyt hmaxp,
            List.replicate_succ, List.replicate_zero, List.length_cons, List.length_nil,
            Nat.reduceAdd, popN_push3, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          rcases evalCall_fnSt64t hp.toModuleWfFor hrel oracle wasmFuel ha tv idx val with
            he | ht | ⟨st', hok, hlt, _, hrel', hfr', hgl⟩
          · rw [he]; trivial
          · rw [ht]; trivial
          · rw [hok]
            refine ⟨rfl, m.set64 (L.tierA a tv) idx val, loc, F, Nat.le_refl _, ?_, hrel', hfr',
              hloc, by rw [hgl]; exact hfuel⟩
            simp only [L.exec, L.step, L.st64, StateT.run, bind, StateT.bind, Except.bind, pure,
              StateT.pure, Except.pure, get, getThe, MonadStateOf.get, set, MonadStateOf.set,
              StateT.get] at het hei hee ⊢
            rw [het]; dsimp only []; rw [hei]; dsimp only []; rw [hee]; simp only [hlt, ↓reduceIte]; rfl
  | wasmFuel, _, .st32t a t i e, nloc, _, lbls, m, loc, locs, st, F, hwf, _, hrel, hloc, hfuel, _ => by
    simp only [stmtWf, Bool.and_eq_true] at hwf
    obtain ⟨⟨⟨ha, hwt⟩, hwi⟩, hwe⟩ := hwf
    have hj0 := wordIdx_lt hp.toModuleWfFor (tier32Dom_dom0 ha)
    have hmaxp : 3 ≤ Lyt.maxParams := by have := hp.toModuleWfFor.maxParamsGe; omega
    simp only [compileStmt]; rw [evalInstrs_append, evalInstrs_append, evalInstrs_append]
    rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls t hwt [] with
      he | ht | ⟨tv, hxt, het⟩
    · rw [he]; trivial
    · rw [ht]; trivial
    · rw [hxt]; dsimp only []
      rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls i hwi [.i64 tv] with
        he | ht | ⟨idx, hxi, hei⟩
      · rw [he]; trivial
      · rw [ht]; trivial
      · rw [hxi]; dsimp only []
        rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls e hwe [.i64 idx, .i64 tv] with
          he | ht | ⟨val, hxe, hee⟩
        · rw [he]; trivial
        · rw [ht]; trivial
        · rw [hxe]; dsimp only []
          simp only [evalInstrs, stepInstrs, stepInstr, mod_fnSt32t hp.toModuleWfFor hj0,
            hp.toModuleWfFor.typesEq, WasmLayout.mkFnSt32t, typeSection_tyVoid Lyt hmaxp,
            List.replicate_succ, List.replicate_zero, List.length_cons, List.length_nil,
            Nat.reduceAdd, popN_push3, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          have hcall32 :
              evalCall mod oracle wasmFuel (Lyt.fnSt32t (wordIdx tab ↑a)) [.i64 tv, .i64 idx, .i64 val] st = .exhausted ∨
              evalCall mod oracle wasmFuel (Lyt.fnSt32t (wordIdx tab ↑a)) [.i64 tv, .i64 idx, .i64 val] st = .trap ∨
              ∃ st', evalCall mod oracle wasmFuel (Lyt.fnSt32t (wordIdx tab ↑a)) [.i64 tv, .i64 idx, .i64 val] st = .ok [] st' ∧
                (idx / 2).toNat < (m.arr64 (L.tierA a tv)).size ∧
                (frozenRO = true → wordIdx tab (L.tierA a tv) ∉ Lyt.frozenW) ∧
                MemRel tab Lyt frozenRO (m.set32 (L.tierA a tv) idx val) st' ∧
                LFrame tab Lyt frozenRO m (m.set32 (L.tierA a tv) idx val) st st' ∧
                st'.globals = st.globals := by
            rcases tier32Dom_cases ha with ⟨rfl, h0⟩ | h1
            · simp only [L.evalE, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at het
              obtain ⟨rfl, _⟩ := het
              exact evalCall_fnSt32t_t0 hp.toModuleWfFor hrel oracle wasmFuel h0 idx val
            · exact evalCall_fnSt32t hp.toModuleWfFor hrel oracle wasmFuel h1 tv idx val
          rcases hcall32 with
            he | ht | ⟨st', hok, hlt, _, hrel', hfr', hgl⟩
          · rw [he]; trivial
          · rw [ht]; trivial
          · rw [hok]
            refine ⟨rfl, m.set32 (L.tierA a tv) idx val, loc, F, Nat.le_refl _, ?_, hrel', hfr',
              hloc, by rw [hgl]; exact hfuel⟩
            simp only [L.exec, L.step, L.st32, StateT.run, bind, StateT.bind, Except.bind, pure,
              StateT.pure, Except.pure, get, getThe, MonadStateOf.get, set, MonadStateOf.set,
              StateT.get] at het hei hee ⊢
            rw [het]; dsimp only []; rw [hei]; dsimp only []; rw [hee]; simp only [hlt, ↓reduceIte]; rfl
  | wasmFuel, _, .gset g e, nloc, _, lbls, m, loc, locs, st, F, hwf, _, hrel, hloc, hfuel, _ => by
    simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨hg, hwe⟩ := hwf
    simp only [compileStmt]; rw [evalInstrs_append]
    rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls e hwe [] with
      he | ht | ⟨v, hxv, hev⟩
    · rw [he]; trivial
    · rw [ht]; trivial
    · rw [hxv]; dsimp only []; rw [evalInstrs_singleton]
      have hget := hrel.globsRel g hg
      have hgLt : Lyt.gVar g.id < Lyt.totalGlobals := by
        have := hp.toModuleWfFor.ngEq
        simp only [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
      rw [evalInstr_global_set_i64 hp.toModuleWfFor oracle wasmFuel 0 lbls [] locs st hgLt hget]
      have hlt0 := (Array.getElem?_eq_some_iff.mp hget).1
      have ⟨hrel', hfr'⟩ := hrel.setGVar hp.toModuleWfFor hg hlt0 v
      refine ⟨rfl, m.setG g v, loc, F, Nat.le_refl _, ?_, hrel', hfr', hloc, ?_⟩
      · simp only [L.exec, L.step, L.setG, L.St.setG, StateT.run, bind, StateT.bind, Except.bind,
          pure, StateT.pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at hev ⊢
        rw [hev]
      · rw [Array.getElem?_set_ne hlt0 (by simp [WasmLayout.gVar, WasmLayout.gFuel]; omega)]
        exact hfuel
  | wasmFuel, ihFuel, .seq s t, nloc, brkDepth, lbls, m, loc, locs, st, F, hwf, hlbl, hrel, hloc, hfuel, hdir => by
    simp only [stmtWf, Bool.and_eq_true] at hwf
    obtain ⟨hws, hwt⟩ := hwf
    simp only [stmtOnlyDirect, Bool.and_eq_true] at hdir
    obtain ⟨hds, hdt⟩ := hdir
    simp only [compileStmt]; rw [evalInstrs_append]
    have hs := evalInstrs_compileStmt_go hp oracle wasmFuel ihFuel s nloc brkDepth lbls m loc locs st F
      hws hlbl hrel hloc hfuel hds
    cases hrs : evalInstrs mod oracle wasmFuel 0 lbls (compileStmt tab Lyt fnTree nloc brkDepth s) [] locs st with
    | exhausted => trivial
    | trap => trivial
    | br d vals locs1 st1 =>
      rw [hrs] at hs
      obtain ⟨hbd, hvals, m1, loc1, F1, hF1, hLs, hrel1, hfr1, hloc1, hfuel1⟩ := hs
      refine ⟨hbd, hvals, m1, loc1, F1, hF1, ?_, hrel1, hfr1, hloc1, hfuel1⟩
      simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hLs ⊢
      rw [hLs]; rfl
    | ret vals st1 =>
      rw [hrs] at hs
      obtain ⟨hvals, hs1 | ⟨hstat2, e, k, m1, herr, hLs, hne, hcode, hfr1⟩ |
        ⟨hstat0, sig, m1, loc1, F1, hF1, hLs, hsig, hrel1, hfr1, hfuel1, hres1⟩⟩ := hs
      · exact ⟨hvals, Or.inl hs1⟩
      · refine ⟨hvals, Or.inr (Or.inl ⟨hstat2, e, k, m1, herr, ?_, hne, hcode, hfr1⟩)⟩
        simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hLs ⊢
        rw [hLs]
      · refine ⟨hvals, Or.inr (Or.inr ⟨hstat0, sig, m1, loc1, F1, hF1, ?_, hsig, hrel1, hfr1, hfuel1, hres1⟩)⟩
        have hneN : sig ≠ .normal := by
          cases brkDepth with
          | none => exact hsig
          | some _ => obtain ⟨rs, rfl⟩ := hsig; simp
        simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hLs ⊢
        rw [hLs]
        cases sig with
        | normal => exact absurd rfl hneN
        | brk => rfl
        | ret _ => rfl
    | normal stk1 locs1 st1 =>
      rw [hrs] at hs
      obtain ⟨rfl, m1, loc1, F1, hF1, hLs, hrel1, hfr1, hloc1, hfuel1⟩ := hs
      dsimp only []
      have ht := evalInstrs_compileStmt_go hp oracle wasmFuel ihFuel t nloc brkDepth lbls m1 loc1 locs1 st1 F1
        hwt hlbl hrel1 hloc1 hfuel1 hdt
      cases hrt : evalInstrs mod oracle wasmFuel 0 lbls (compileStmt tab Lyt fnTree nloc brkDepth t) [] locs1 st1 with
      | exhausted => trivial
      | trap => trivial
      | normal stk2 locs2 st2 =>
        rw [hrt] at ht
        obtain ⟨rfl, m2, loc2, F2, hF2, hLt, hrel2, hfr2, hloc2, hfuel2⟩ := ht
        refine ⟨rfl, m2, loc2, F2, Nat.le_trans hF2 hF1, ?_, hrel2, hfr1.trans hfr2, hloc2, hfuel2⟩
        have hLt' := L.exec_mono (show F1.toNat + 1 ≤ F.toNat + 1 by omega) t ⟨m1, loc1⟩ _ hLt (by simp)
        simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hLs hLt' ⊢
        rw [hLs]; exact hLt'
      | br d vals locs2 st2 =>
        rw [hrt] at ht
        obtain ⟨hbd, hvals, m2, loc2, F2, hF2, hLt, hrel2, hfr2, hloc2, hfuel2⟩ := ht
        refine ⟨hbd, hvals, m2, loc2, F2, Nat.le_trans hF2 hF1, ?_, hrel2, hfr1.trans hfr2, hloc2, hfuel2⟩
        have hLt' := L.exec_mono (show F1.toNat + 1 ≤ F.toNat + 1 by omega) t ⟨m1, loc1⟩ _ hLt (by simp)
        simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hLs hLt' ⊢
        rw [hLs]; exact hLt'
      | ret vals st2 =>
        rw [hrt] at ht
        obtain ⟨hvals, hs1 | ⟨hstat2, e, k, m2, herr, hLt, hne, hcode, hfr2⟩ |
          ⟨hstat0, sig, m2, loc2, F2, hF2, hLt, hsig, hrel2, hfr2, hfuel2, hres2⟩⟩ := ht
        · exact ⟨hvals, Or.inl hs1⟩
        · refine ⟨hvals, Or.inr (Or.inl ⟨hstat2, e, k, m2, herr, ?_, hne, hcode, hfr1.trans hfr2⟩)⟩
          have hLt' := L.exec_mono (show F1.toNat + 1 ≤ F.toNat + 1 by omega) t ⟨m1, loc1⟩ _ hLt
            (by intro h; injection h with he; exact hne he)
          simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hLs hLt' ⊢
          rw [hLs]; exact hLt'
        · refine ⟨hvals, Or.inr (Or.inr ⟨hstat0, sig, m2, loc2, F2, Nat.le_trans hF2 hF1, ?_, hsig,
            hrel2, hfr1.trans hfr2, hfuel2, hres2⟩)⟩
          have hLt' := L.exec_mono (show F1.toNat + 1 ≤ F.toNat + 1 by omega) t ⟨m1, loc1⟩ _ hLt (by simp)
          simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hLs hLt' ⊢
          rw [hLs]; exact hLt'
  | wasmFuel, ihFuel, .ite c s t, nloc, brkDepth, lbls, m, loc, locs, st, F, hwf, hlbl, hrel, hloc, hfuel, hdir => by
    simp only [stmtWf, Bool.and_eq_true] at hwf
    obtain ⟨⟨hwc, hws⟩, hwt⟩ := hwf
    simp only [stmtOnlyDirect, Bool.and_eq_true] at hdir
    obtain ⟨hds, hdt⟩ := hdir
    simp only [compileStmt]; rw [evalInstrs_append]
    rcases evalInstrs_compileCond hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls c hwc [] with
      he | ht | ⟨b, hxc, hec⟩
    · rw [he]; trivial
    · rw [ht]; trivial
    · rw [hxc]; dsimp only []; rw [evalInstrs_singleton]
      have hlbl' : ∀ d, brkDepth.map (· + 1) = some d → (0 :: lbls)[d]? = some 0 := by
        intro d hd
        cases brkDepth with
        | none => simp at hd
        | some d0 =>
          simp only [Option.map_some, Option.some.injEq] at hd
          subst hd; simp [hlbl d0 rfl]
      cases b with
      | true =>
        rw [boolToI32_true, evalInstr_if_empty_true]
        have hs := evalInstrs_compileStmt_go hp oracle wasmFuel ihFuel s nloc (brkDepth.map (· + 1))
          (0 :: lbls) m loc locs st F hws hlbl' hrel hloc hfuel hds
        cases hrs : evalInstrs mod oracle wasmFuel 0 (0 :: lbls)
            (compileStmt tab Lyt fnTree nloc (brkDepth.map (· + 1)) s) [] locs st with
        | exhausted => trivial
        | trap => trivial
        | normal stk1 locs1 st1 =>
          rw [hrs] at hs
          obtain ⟨rfl, m1, loc1, F1, hF1, hLs, hrel1, hfr1, hloc1, hfuel1⟩ := hs
          refine ⟨rfl, m1, loc1, F1, hF1, ?_, hrel1, hfr1, hloc1, hfuel1⟩
          simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLs ⊢
          rw [hec]; exact hLs
        | br d vals locs1 st1 =>
          rw [hrs] at hs
          obtain ⟨hbd, rfl, m1, loc1, F1, hF1, hLs, hrel1, hfr1, hloc1, hfuel1⟩ := hs
          cases brkDepth with
          | none => simp at hbd
          | some d0 =>
            simp only [Option.map_some, Option.some.injEq] at hbd
            subst hbd
            refine ⟨rfl, rfl, m1, loc1, F1, hF1, ?_, hrel1, hfr1, hloc1, hfuel1⟩
            simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLs ⊢
            rw [hec]; exact hLs
        | ret vals st1 =>
          rw [hrs] at hs
          obtain ⟨hvals, hs1 | ⟨hstat2, e, k, m1, herr, hLs, hne, hcode, hfr1⟩ |
            ⟨hstat0, sig, m1, loc1, F1, hF1, hLs, hsig, hrel1, hfr1, hfuel1, hres1⟩⟩ := hs
          · exact ⟨hvals, Or.inl hs1⟩
          · refine ⟨hvals, Or.inr (Or.inl ⟨hstat2, e, k, m1, herr, ?_, hne, hcode, hfr1⟩)⟩
            simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLs ⊢
            rw [hec]; exact hLs
          · refine ⟨hvals, Or.inr (Or.inr ⟨hstat0, sig, m1, loc1, F1, hF1, ?_,
              by cases brkDepth <;> exact hsig, hrel1, hfr1, hfuel1, hres1⟩)⟩
            simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLs ⊢
            rw [hec]; exact hLs
      | false =>
        rw [boolToI32_false, evalInstr_if_empty_false]
        have ht := evalInstrs_compileStmt_go hp oracle wasmFuel ihFuel t nloc (brkDepth.map (· + 1))
          (0 :: lbls) m loc locs st F hwt hlbl' hrel hloc hfuel hdt
        cases hrt : evalInstrs mod oracle wasmFuel 0 (0 :: lbls)
            (compileStmt tab Lyt fnTree nloc (brkDepth.map (· + 1)) t) [] locs st with
        | exhausted => trivial
        | trap => trivial
        | normal stk1 locs1 st1 =>
          rw [hrt] at ht
          obtain ⟨rfl, m1, loc1, F1, hF1, hLt, hrel1, hfr1, hloc1, hfuel1⟩ := ht
          refine ⟨rfl, m1, loc1, F1, hF1, ?_, hrel1, hfr1, hloc1, hfuel1⟩
          simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLt ⊢
          rw [hec]; exact hLt
        | br d vals locs1 st1 =>
          rw [hrt] at ht
          obtain ⟨hbd, rfl, m1, loc1, F1, hF1, hLt, hrel1, hfr1, hloc1, hfuel1⟩ := ht
          cases brkDepth with
          | none => simp at hbd
          | some d0 =>
            simp only [Option.map_some, Option.some.injEq] at hbd
            subst hbd
            refine ⟨rfl, rfl, m1, loc1, F1, hF1, ?_, hrel1, hfr1, hloc1, hfuel1⟩
            simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLt ⊢
            rw [hec]; exact hLt
        | ret vals st1 =>
          rw [hrt] at ht
          obtain ⟨hvals, hs1 | ⟨hstat2, e, k, m1, herr, hLt, hne, hcode, hfr1⟩ |
            ⟨hstat0, sig, m1, loc1, F1, hF1, hLt, hsig, hrel1, hfr1, hfuel1, hres1⟩⟩ := ht
          · exact ⟨hvals, Or.inl hs1⟩
          · refine ⟨hvals, Or.inr (Or.inl ⟨hstat2, e, k, m1, herr, ?_, hne, hcode, hfr1⟩)⟩
            simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLt ⊢
            rw [hec]; exact hLt
          · refine ⟨hvals, Or.inr (Or.inr ⟨hstat0, sig, m1, loc1, F1, hF1, ?_,
              by cases brkDepth <;> exact hsig, hrel1, hfr1, hfuel1, hres1⟩)⟩
            simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLt ⊢
            rw [hec]; exact hLt
  | wasmFuel, ihFuel, .while c s, nloc, brkDepth, lbls, m, loc, locs, st, F, hwf, hlbl, hrel, hloc, hfuel, hdir => by
    simp only [stmtWf, Bool.and_eq_true] at hwf
    obtain ⟨hwc, hws⟩ := hwf
    simp only [stmtOnlyDirect] at hdir
    simp only [compileStmt]
    rw [evalInstrs_singleton, evalInstr_block_empty, evalInstrs_singleton, evalInstr_loop_empty]
    rw [evalInstrs_append, evalInstrs_append, evalInstrs_append]
    rcases evalInstrs_compileCond hp.toModuleWfFor hrel hloc oracle wasmFuel 0 (0 :: 0 :: lbls) c hwc [] with
      he | ht | ⟨b, hxc, hec⟩
    · rw [he]; trivial
    · rw [ht]; trivial
    · rw [hxc]; dsimp only []
      cases b with
      | false =>
        have hbrk : evalInstrs mod oracle wasmFuel 0 (0 :: 0 :: lbls) [.i32_eqz, .br_if 1]
            [boolToI32 false] locs st = .br 1 [] locs st := by
          simp [evalInstrs, stepInstrs, stepInstr, boolToI32_false, boolToI32_true, popN]
        rw [hbrk]; dsimp only []
        refine ⟨rfl, m, loc, F, Nat.le_refl _, ?_, hrel, LFrame.refl .., hloc, hfuel⟩
        simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec ⊢
        rw [hec]; rfl
      | true =>
        have hgo : evalInstrs mod oracle wasmFuel 0 (0 :: 0 :: lbls) [.i32_eqz, .br_if 1]
            [boolToI32 true] locs st = .normal [] locs st := by
          simp [evalInstrs, stepInstrs, stepInstr, boolToI32_true, boolToI32_false]
        rw [hgo]; dsimp only []
        have hlblW : ∀ d, some 1 = some d → (0 :: 0 :: lbls)[d]? = some 0 := by
          intro d hd; cases hd; rfl
        have hs := evalInstrs_compileStmt_go hp oracle wasmFuel ihFuel s nloc (some 1)
          (0 :: 0 :: lbls) m loc locs st F hws hlblW hrel hloc hfuel hdir
        cases hrs : evalInstrs mod oracle wasmFuel 0 (0 :: 0 :: lbls)
            (compileStmt tab Lyt fnTree nloc (some 1) s) [] locs st with
        | exhausted => trivial
        | trap => trivial
        | br d vals locs1 st1 =>
          rw [hrs] at hs
          obtain ⟨hbd, rfl, m1, loc1, F1, hF1, hLs, hrel1, hfr1, hloc1, hfuel1⟩ := hs
          cases hbd
          refine ⟨rfl, m1, loc1, F1, hF1, ?_, hrel1, hfr1, hloc1, hfuel1⟩
          simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLs ⊢
          rw [hec]; simp only [↓reduceIte, StateT.bind]; rw [hLs]; rfl
        | ret vals st1 =>
          rw [hrs] at hs
          obtain ⟨hvals, hs1 | ⟨hstat2, e, k, m1, herr, hLs, hne, hcode, hfr1⟩ |
            ⟨hstat0, sig, m1, loc1, F1, hF1, hLs, ⟨rs, rfl⟩, hrel1, hfr1, hfuel1, hres1⟩⟩ := hs
          · exact ⟨hvals, Or.inl hs1⟩
          · refine ⟨hvals, Or.inr (Or.inl ⟨hstat2, e, k, m1, herr, ?_, hne, hcode, hfr1⟩)⟩
            simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLs ⊢
            rw [hec]; simp only [↓reduceIte, StateT.bind]; rw [hLs]; rfl
          · refine ⟨hvals, Or.inr (Or.inr ⟨hstat0, .ret rs, m1, loc1, F1, hF1, ?_,
              by cases brkDepth <;> simp, hrel1, hfr1, hfuel1, hres1⟩)⟩
            simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLs ⊢
            rw [hec]; simp only [↓reduceIte, StateT.bind]; rw [hLs]; rfl
        | normal stk1 locs1 st1 =>
          rw [hrs] at hs
          obtain ⟨rfl, m1, loc1, F1, hF1, hLs, hrel1, hfr1, hloc1, hfuel1⟩ := hs
          dsimp only []
          by_cases hF1z : F1 = 0
          · subst hF1z
            have hgStatLt : Lyt.gStatus < Lyt.totalGlobals := by
              simp only [WasmLayout.gStatus, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
            have hstatLt := (Array.getElem?_eq_some_iff.mp hrel1.statusVal).1
            let st2 : Store := { st1 with globals := st1.globals.set Lyt.gStatus (.i32 1) hstatLt }
            have htail : evalInstrs mod oracle wasmFuel 0 (0 :: 0 :: lbls)
                [.global_get Lyt.gFuel, .i64_eqz,
                 .if_ .empty [.i32_const 1, .global_set Lyt.gStatus, .ret] [],
                 .global_get Lyt.gFuel, .i64_const 1, .i64_sub, .global_set Lyt.gFuel, .br 0]
                [] locs1 st1 = .ret [] st2 := by
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hfuel1]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, beq_self_eq_true, boolToI32_true]
              rw [evalInstrs_cons, evalInstr_if_empty_true]
              have hret1 : evalInstrs mod oracle wasmFuel 0 (0 :: 0 :: 0 :: lbls)
                  [.i32_const 1, .global_set Lyt.gStatus, .ret] [] locs1 st1 = .ret [] st2 := by
                rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                rw [evalInstrs_cons, evalInstr_global_set_i32 hp.toModuleWfFor oracle wasmFuel 0 _ [] locs1 st1
                  hgStatLt hrel1.statusVal]
                simp [evalInstrs, stepInstrs, stepInstr, popN, st2]
              rw [hret1]
            rw [htail]
            exact ⟨rfl, Or.inl (Array.getElem?_set_self hstatLt)⟩
          · have hF1ne : (F1 == 0) = false := beq_false_of_ne hF1z
            have hF1pos : 0 < F1.toNat := by
              by_cases h : F1.toNat = 0
              · exact absurd (UInt64.toNat_inj.mp (by simpa using h)) hF1z
              · omega
            have hgFuelLt : Lyt.gFuel < Lyt.totalGlobals := by
              simp only [WasmLayout.gFuel, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
            have hfuelLt := (Array.getElem?_eq_some_iff.mp hfuel1).1
            let F1' : L.Word := F1 - 1
            let st2 : Store := { st1 with globals := st1.globals.set Lyt.gFuel (.i64 F1') hfuelLt }
            have htail : evalInstrs mod oracle wasmFuel 0 (0 :: 0 :: lbls)
                [.global_get Lyt.gFuel, .i64_eqz,
                 .if_ .empty [.i32_const 1, .global_set Lyt.gStatus, .ret] [],
                 .global_get Lyt.gFuel, .i64_const 1, .i64_sub, .global_set Lyt.gFuel, .br 0]
                [] locs1 st1 = .br 0 [] locs1 st2 := by
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hfuel1]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hF1ne, boolToI32_false]
              rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hfuel1]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons, evalInstr_global_set_i64 hp.toModuleWfFor oracle wasmFuel 0 _ [] locs1 st1
                hgFuelLt hfuel1]
              simp [evalInstrs, stepInstrs, stepInstr, popN, st2, F1']
            rw [htail]
            cases wasmFuel with
            | zero => trivial
            | succ wf' =>
              have hF1'_toNat : F1'.toNat = F1.toNat - 1 :=
                u64_sub_toNat_of_le (show (1 : UInt64).toNat ≤ F1.toNat by
                  rw [show (1 : UInt64).toNat = 1 by decide]; omega)
              have ⟨hrel2, hfr2⟩ := hrel1.setFuel hfuelLt F1'
              have hfuel2 : st2.globals[Lyt.gFuel]? = some (.i64 F1') := Array.getElem?_set_self hfuelLt
              rw [block_loop_reenter]
              have hnext := ihFuel wf' (Nat.lt_succ_self wf') (.while c s) nloc brkDepth lbls
                m1 loc1 locs1 st2 F1' (by simp [stmtWf, hwc, hws]) hlbl hrel2 hloc1 hfuel2
                (by simp [stmtOnlyDirect, hdir])
              change StmtPost tab Lyt p frozenRO brkDepth (.while c s) nloc m loc st F
                (evalInstrs mod oracle wf' 0 lbls
                  (compileStmt tab Lyt fnTree nloc brkDepth (.while c s)) [] locs1 st2)
              cases hrn : evalInstrs mod oracle wf' 0 lbls
                  (compileStmt tab Lyt fnTree nloc brkDepth (.while c s)) [] locs1 st2 with
              | exhausted => trivial
              | trap => trivial
              | normal stk3 locs3 st3 =>
                rw [hrn] at hnext
                obtain ⟨rfl, m3, loc3, F3, hF3, hLw, hrel3, hfr3, hloc3, hfuel3⟩ := hnext
                refine ⟨rfl, m3, loc3, F3, by omega, ?_, hrel3, (hfr1.trans hfr2).trans hfr3, hloc3, hfuel3⟩
                have hLw' := L.exec_mono (show F1'.toNat + 1 ≤ F.toNat by omega) (.while c s) ⟨m1, loc1⟩ _ hLw (by simp)
                simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLs hLw' ⊢
                rw [hec]; simp only [↓reduceIte, StateT.bind]; rw [hLs]; exact hLw'
              | br d vals locs3 st3 =>
                rw [hrn] at hnext
                obtain ⟨hbd, hvals, m3, loc3, F3, hF3, hLw, hrel3, hfr3, hloc3, hfuel3⟩ := hnext
                refine ⟨hbd, hvals, m3, loc3, F3, by omega, ?_, hrel3, (hfr1.trans hfr2).trans hfr3, hloc3, hfuel3⟩
                have hLw' := L.exec_mono (show F1'.toNat + 1 ≤ F.toNat by omega) (.while c s) ⟨m1, loc1⟩ _ hLw (by simp)
                simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLs hLw' ⊢
                rw [hec]; simp only [↓reduceIte, StateT.bind]; rw [hLs]; exact hLw'
              | ret vals st3 =>
                rw [hrn] at hnext
                obtain ⟨hvals, hs1 | ⟨hstat2, e, k, m3, herr, hLw, hne, hcode, hfr3⟩ |
                  ⟨hstat0, sig, m3, loc3, F3, hF3, hLw, hsig, hrel3, hfr3, hfuel3, hres3⟩⟩ := hnext
                · exact ⟨hvals, Or.inl hs1⟩
                · refine ⟨hvals, Or.inr (Or.inl ⟨hstat2, e, k, m3, herr, ?_, hne, hcode,
                    (hfr1.trans hfr2).trans hfr3⟩)⟩
                  have hLw' := L.exec_mono (show F1'.toNat + 1 ≤ F.toNat by omega) (.while c s) ⟨m1, loc1⟩ _ hLw
                    (by intro h; injection h with he; exact hne he)
                  simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLs hLw' ⊢
                  rw [hec]; simp only [↓reduceIte, StateT.bind]; rw [hLs]; exact hLw'
                · refine ⟨hvals, Or.inr (Or.inr ⟨hstat0, sig, m3, loc3, F3, by omega, ?_, hsig,
                    hrel3, (hfr1.trans hfr2).trans hfr3, hfuel3, hres3⟩)⟩
                  have hLw' := L.exec_mono (show F1'.toNat + 1 ≤ F.toNat by omega) (.while c s) ⟨m1, loc1⟩ _ hLw (by simp)
                  simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hec hLs hLw' ⊢
                  rw [hec]; simp only [↓reduceIte, StateT.bind]; rw [hLs]; exact hLw'
  | wasmFuel, _, .brk, _, brkDepth, lbls, m, loc, locs, st, F, _, hlbl, hrel, hloc, hfuel, _ => by
    cases brkDepth with
    | some d =>
      simp only [compileStmt, evalInstrs, stepInstrs, stepInstr, hlbl d rfl, popN, List.length_nil,
        Nat.le_refl, List.take_zero, List.drop_zero]
      exact ⟨rfl, rfl, m, loc, F, Nat.le_refl _, rfl, hrel, LFrame.refl .., hloc, hfuel⟩
    | none =>
      simp only [compileStmt]; rw [evalInstrs_append]
      obtain ⟨st1, hzero, hrel1, hfr1, hfuel1, _, hres0⟩ :=
        evalInstrs_zeroResFrom hp.toModuleWfFor oracle wasmFuel 0 lbls 0 (Nat.zero_le _) [] locs st F hrel hfuel
      rw [hzero]; dsimp only []
      simp only [evalInstrs, stepInstrs, stepInstr, popN, List.length_nil, Nat.le_refl,
        List.take_zero, List.drop_zero]
      refine ⟨rfl, Or.inr (Or.inr ⟨hrel1.statusVal, .brk, m, loc, F, Nat.le_refl _, rfl, by simp,
        hrel1, hfr1, hfuel1, fun i hi => ?_⟩)⟩
      simpa [L.Sig.retVal, L.Sig.retOr, List.getD] using hres0 i (Nat.zero_le _) hi
  | wasmFuel, _, .ret es, nloc, brkDepth, lbls, m, loc, locs, st, F, hwf, _, hrel, hloc, hfuel, _ => by
    simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨hlen, hwes⟩ := hwf
    have hlen' : es.length ≤ Lyt.nres := by rw [hp.toModuleWfFor.nresEq]; exact hlen
    have hmin : min es.length Lyt.nres = es.length := Nat.min_eq_left hlen'
    have hsub : es.length - Lyt.nres = 0 := Nat.sub_eq_zero_of_le hlen'
    simp only [compileStmt, hmin, hsub, List.replicate_zero, List.append_nil]
    rw [evalInstrs_append, evalInstrs_append, evalInstrs_append]
    rcases evalInstrs_compileExprs hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls es hwes [] with
      he | ht | ⟨vs, hvlen, hxs, hes⟩
    · rw [he]; trivial
    · rw [ht]; trivial
    · rw [hxs, ← hvlen]; dsimp only []
      obtain ⟨st1, hst1, hrel1, hfr1, hfuel1, hres1, _⟩ :=
        evalInstrs_storeRes hp.toModuleWfFor oracle wasmFuel 0 lbls [] locs vs st F (by omega) hrel hfuel
      rw [hst1]; dsimp only []
      obtain ⟨st2, hst2, hrel2, hfr2, hfuel2, hkeep2, hzero2⟩ :=
        evalInstrs_zeroResFrom hp.toModuleWfFor oracle wasmFuel 0 lbls vs.length (by omega) [] locs st1 F hrel1 hfuel1
      rw [hst2]; dsimp only []
      simp only [evalInstrs, stepInstrs, stepInstr, popN, List.length_nil, Nat.le_refl,
        List.take_zero, List.drop_zero]
      refine ⟨rfl, Or.inr (Or.inr ⟨hrel2.statusVal, .ret vs, m, loc, F, Nat.le_refl _, ?_,
        by cases brkDepth <;> simp, hrel2, hfr1.trans hfr2, hfuel2, fun i hi => ?_⟩)⟩
      · simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure,
          Except.pure] at hes ⊢
        rw [hes]
      · simp only [L.Sig.retVal, L.Sig.retOr]
        by_cases hil : i < vs.length
        · rw [hkeep2 i hil, hres1 i hil, list_getD_eq_getElem vs i 0 hil]
        · rw [hzero2 i (by omega) hi, list_getD_of_ge vs i 0 (by omega)]
  | wasmFuel, _, .abort e, nloc, _, lbls, m, loc, locs, st, F, hwf, _, hrel, hloc, _, _ => by
    simp only [stmtWf] at hwf
    simp only [compileStmt]; rw [evalInstrs_append]
    rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls e hwf [] with
      he | ht | ⟨k, hxk, hek⟩
    · rw [he]; trivial
    · rw [ht]; trivial
    · rw [hxk]; dsimp only []
      obtain ⟨e0, he0⟩ := hrel.errcodeTy
      have hgErrLt : Lyt.gErrcode < Lyt.totalGlobals := by
        simp only [WasmLayout.gErrcode, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
      have hgStatLt : Lyt.gStatus < Lyt.totalGlobals := by
        simp only [WasmLayout.gStatus, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
      have herrLt := (Array.getElem?_eq_some_iff.mp he0).1
      let st1 : Store := { st with globals := st.globals.set Lyt.gErrcode (.i64 k) herrLt }
      have ⟨hrel1, hfr1⟩ := hrel.setErrcode herrLt k
      have hstatLt := (Array.getElem?_eq_some_iff.mp hrel1.statusVal).1
      let st2 : Store := { st1 with globals := st1.globals.set Lyt.gStatus (.i32 2) hstatLt }
      have hfr2 : LFrame tab Lyt frozenRO m m st1 st2 := LFrame.setStatus hstatLt 2
      have habort : evalInstrs mod oracle wasmFuel 0 lbls
          [.global_set Lyt.gErrcode, .i32_const 2, .global_set Lyt.gStatus, .ret] [.i64 k] locs st =
          .ret [] st2 := by
        rw [evalInstrs_cons, evalInstr_global_set_i64 hp.toModuleWfFor oracle wasmFuel 0 lbls [] locs st hgErrLt he0]
        dsimp only []
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        rw [evalInstrs_cons, evalInstr_global_set_i32 hp.toModuleWfFor oracle wasmFuel 0 lbls [] locs st1
          hgStatLt hrel1.statusVal]
        simp [evalInstrs, stepInstrs, stepInstr, popN, st2]
      rw [habort]
      refine ⟨rfl, Or.inr (Or.inl ⟨?_, .abort k, k, m, ?_, ?_, by simp, rfl, hfr1.trans hfr2⟩)⟩
      · exact Array.getElem?_set_self hstatLt
      · rw [Array.getElem?_set_ne hstatLt (by simp [WasmLayout.gStatus, WasmLayout.gErrcode])]
        exact Array.getElem?_set_self herrLt
      · simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw] at hek ⊢
        rw [hek]; rfl
  | wasmFuel, ihFuel, .call xs f args, nloc, brkDepth, lbls, m, loc, locs, st, F, hwf, _, hrel, hloc, hfuel, hdir => by
    simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨⟨hxsLen, hxsLoc⟩, hargsWf⟩, hfindMatch⟩ := hwf
    cases hfind : fnTree.find (L.nameCode f) with
    | none => rw [hfind] at hfindMatch; simp at hfindMatch
    | some idx =>
      have hdirIdx : 0 < hp.directRank.getD idx 0 := by
        simp only [stmtOnlyDirect, hfind, decide_eq_true_eq] at hdir
        exact hdir
      rw [hfind, beq_iff_eq] at hfindMatch
      obtain ⟨fd, hgetP, hlookP, hmemP⟩ := fnTree_find_spec hp.treeEq hfind
      have hnp : fd.nparams = args.length := by
        rw [progParamArity_getElem?, hgetP] at hfindMatch
        simpa using hfindMatch
      have hfdWf := hp.allFns f fd hmemP
      simp only [fnWf, Bool.and_eq_true, decide_eq_true_eq] at hfdWf
      obtain ⟨⟨hnpLe, _⟩, hbodyWf⟩ := hfdWf
      have hmaxp : fd.nparams ≤ Lyt.maxParams := hp.maxParamsGeFn f fd hmemP
      simp only [compileStmt, hfind]
      rw [evalInstrs_append, evalInstrs_append]
      rcases evalInstrs_compileExprs hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls args hargsWf [] with
        he | ht | ⟨vs, hvlen, hxs, heargs⟩
      · rw [he]; trivial
      · rw [ht]; trivial
      · rw [hxs, List.append_nil]; dsimp only []
        by_cases hFz : F = 0
        · subst hFz
          have hgStatLt : Lyt.gStatus < Lyt.totalGlobals := by
            simp only [WasmLayout.gStatus, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
          have hstatLt := (Array.getElem?_eq_some_iff.mp hrel.statusVal).1
          let st1 : Store := { st with globals := st.globals.set Lyt.gStatus (.i32 1) hstatLt }
          have hpre : evalInstrs mod oracle wasmFuel 0 lbls
              [.global_get Lyt.gFuel, .i64_eqz,
               .if_ .empty [.i32_const 1, .global_set Lyt.gStatus, .ret] [],
               .global_get Lyt.gFuel, .i64_const 1, .i64_sub, .global_set Lyt.gFuel,
               .call (Lyt.fnOfL idx), .global_get Lyt.gStatus, .if_ .empty [.ret] []]
              (vs.map Val.i64).reverse locs st = .ret [] st1 := by
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hfuel]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, beq_self_eq_true, boolToI32_true]
            rw [evalInstrs_cons, evalInstr_if_empty_true]
            have hret1 : evalInstrs mod oracle wasmFuel 0 (0 :: lbls)
                [.i32_const 1, .global_set Lyt.gStatus, .ret] [] locs st = .ret [] st1 := by
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons, evalInstr_global_set_i32 hp.toModuleWfFor oracle wasmFuel 0 _ [] locs st
                hgStatLt hrel.statusVal]
              simp [evalInstrs, stepInstrs, stepInstr, popN, st1]
            rw [hret1]
          rw [hpre]
          exact ⟨rfl, Or.inl (Array.getElem?_set_self hstatLt)⟩
        · have hFne : (F == 0) = false := beq_false_of_ne hFz
          have hFpos : 0 < F.toNat := by
            by_cases h : F.toNat = 0
            · exact absurd (UInt64.toNat_inj.mp (by simpa using h)) hFz
            · omega
          have hgFuelLt : Lyt.gFuel < Lyt.totalGlobals := by
            simp only [WasmLayout.gFuel, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
          have hfuelLt := (Array.getElem?_eq_some_iff.mp hfuel).1
          let F' : L.Word := F - 1
          let st1 : Store := { st with globals := st.globals.set Lyt.gFuel (.i64 F') hfuelLt }
          have hF'_toNat : F'.toNat = F.toNat - 1 :=
            u64_sub_toNat_of_le (show (1 : UInt64).toNat ≤ F.toNat by
              rw [show (1 : UInt64).toNat = 1 by decide]; omega)
          have ⟨hrel1, hfr1⟩ := hrel.setFuel hfuelLt F'
          have hfuel1 : st1.globals[Lyt.gFuel]? = some (.i64 F') := Array.getElem?_set_self hfuelLt
          have hpre : evalInstrs mod oracle wasmFuel 0 lbls
              [.global_get Lyt.gFuel, .i64_eqz,
               .if_ .empty [.i32_const 1, .global_set Lyt.gStatus, .ret] [],
               .global_get Lyt.gFuel, .i64_const 1, .i64_sub, .global_set Lyt.gFuel]
              (vs.map Val.i64).reverse locs st = .normal (vs.map Val.i64).reverse locs st1 := by
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hfuel]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hFne, boolToI32_false]
            rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hfuel]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
            rw [evalInstrs_singleton, evalInstr_global_set_i64 hp.toModuleWfFor oracle wasmFuel 0 _ _ locs st
              hgFuelLt hfuel]
          have hsplitMid : ([.global_get Lyt.gFuel, .i64_eqz,
              .if_ .empty [.i32_const 1, .global_set Lyt.gStatus, .ret] [],
              .global_get Lyt.gFuel, .i64_const 1, .i64_sub, .global_set Lyt.gFuel,
              .call (Lyt.fnOfL idx), .global_get Lyt.gStatus, .if_ .empty [.ret] []] : List Instr) =
              [.global_get Lyt.gFuel, .i64_eqz,
               .if_ .empty [.i32_const 1, .global_set Lyt.gStatus, .ret] [],
               .global_get Lyt.gFuel, .i64_const 1, .i64_sub, .global_set Lyt.gFuel] ++
              [.call (Lyt.fnOfL idx), .global_get Lyt.gStatus, .if_ .empty [.ret] []] := rfl
          rw [hsplitMid, evalInstrs_append, hpre]; dsimp only []
          have hvsLen : vs.length = fd.nparams := by omega
          have hpop : popN fd.nparams (vs.map Val.i64).reverse = some ((vs.map Val.i64).reverse, []) := by
            have := popN_append (vs.map Val.i64).reverse []
            simpa [hvsLen] using this
          have hmatchTy : valsMatchTypes (vs.map Val.i64) (List.replicate fd.nparams .i64) = true := by
            rw [← hvsLen]; exact valsMatchTypes_map_i64 vs
          have hcallEq : evalInstr mod oracle wasmFuel 0 lbls (.call (Lyt.fnOfL idx))
              (vs.map Val.i64).reverse locs st1 =
              match evalCall mod oracle wasmFuel (Lyt.fnOfL idx) (vs.map Val.i64) st1 with
              | .ok resVals st' => .normal resVals.reverse locs st'
              | .trap => .trap
              | .exhausted => .exhausted := by
            simp only [evalInstr, stepInstr, mod_fnOfL_direct hp hgetP hdirIdx, hp.toModuleWfFor.typesEq,
              compileFn, typeSection_tyVoid Lyt hmaxp, List.length_replicate, hpop,
              List.reverse_reverse, hmatchTy, ↓reduceIte, List.append_nil]; rfl
          rw [evalInstrs_cons, hcallEq]
          cases wasmFuel with
          | zero => trivial
          | succ wf' =>
            let calleeLocs := (vs.map Val.i64 ++
              (compileFn tab Lyt fnTree fd).flatLocals.map ValType.defaultVal).toArray
            have hcalleeLoc : LocRel fd.nlocals (L.Locals.init vs) calleeLocs :=
              init_callee_locRel tab Lyt fnTree fd vs hvsLen hnpLe
            have hcallUnf : evalCall mod oracle (wf' + 1) (Lyt.fnOfL idx) (vs.map Val.i64) st1 =
                match evalInstrs mod oracle wf' 0 [0]
                    (compileStmt tab Lyt fnTree fd.nlocals none fd.body ++ zeroResFrom Lyt 0)
                    [] calleeLocs st1 with
                | Outcome.normal [] _ st' => CallResult.ok [] st'
                | Outcome.normal (_ :: _) _ _ => CallResult.trap
                | Outcome.br 0 [] _ st' => CallResult.ok [] st'
                | Outcome.br 0 (_ :: _) _ _ => CallResult.trap
                | Outcome.br (_ + 1) _ _ _ => CallResult.trap
                | Outcome.ret [] st' => CallResult.ok [] st'
                | Outcome.ret (_ :: _) _ => CallResult.trap
                | Outcome.trap => CallResult.trap
                | Outcome.exhausted => CallResult.exhausted := by
              have hcty : (compileFn tab Lyt fnTree fd).typeIdx = Lyt.tyVoid fd.nparams := rfl
              simp only [evalCall, mod_fnOfL_direct hp hgetP hdirIdx, hp.toModuleWfFor.typesEq,
                hcty, typeSection_tyVoid Lyt hmaxp, hmatchTy, ↓reduceIte, List.length_nil]
              change _ = match stepInstrs mod oracle (evalLoop mod oracle wf') (evalCall mod oracle wf')
                  0 [0] (compileFn tab Lyt fnTree fd).body [] calleeLocs st1 with
                | Outcome.normal [] _ st' => CallResult.ok [] st'
                | Outcome.normal (_ :: _) _ _ => CallResult.trap
                | Outcome.br 0 [] _ st' => CallResult.ok [] st'
                | Outcome.br 0 (_ :: _) _ _ => CallResult.trap
                | Outcome.br (_ + 1) _ _ _ => CallResult.trap
                | Outcome.ret [] st' => CallResult.ok [] st'
                | Outcome.ret (_ :: _) _ => CallResult.trap
                | Outcome.trap => CallResult.trap
                | Outcome.exhausted => CallResult.exhausted
              cases stepInstrs mod oracle (evalLoop mod oracle wf') (evalCall mod oracle wf')
                  0 [0] (compileFn tab Lyt fnTree fd).body [] calleeLocs st1 with
              | normal stk' _ _ => cases stk' <;> rfl
              | br d vals _ _ => cases d with | zero => cases vals <;> rfl | succ d => rfl
              | ret vals _ => cases vals <;> rfl
              | trap => rfl
              | exhausted => rfl
            rw [hcallUnf, evalInstrs_append]
            have hbody := ihFuel wf' (Nat.lt_succ_self wf') fd.body fd.nlocals none [0]
              m (L.Locals.init vs) calleeLocs st1 F' hbodyWf (fun _ h => nomatch h) hrel1 hcalleeLoc hfuel1
              (directRank_body_direct hp hgetP hdirIdx)
            have hF'1 : F'.toNat + 1 = F.toNat := by omega
            cases hrb : evalInstrs mod oracle wf' 0 [0]
                (compileStmt tab Lyt fnTree fd.nlocals none fd.body) [] calleeLocs st1 with
            | exhausted => trivial
            | trap => trivial
            | br d vals _ _ =>
              rw [hrb] at hbody; exact nomatch hbody.1
            | normal stk2 locs2 st2 =>
              rw [hrb] at hbody
              obtain ⟨rfl, m2, loc2, F2, hF2, hLb, hrel2, hfr2, _, hfuel2⟩ := hbody
              dsimp only []
              obtain ⟨st3, hzero3, hrel3, hfr3, hfuel3, _, hres3⟩ :=
                evalInstrs_zeroResFrom hp.toModuleWfFor oracle wf' 0 [0] 0 (Nat.zero_le _) [] locs2 st2 F2 hrel2 hfuel2
              rw [hzero3]; dsimp only [List.reverse_nil]
              have hstat0 : evalInstrs mod oracle (wf' + 1) 0 lbls
                  [.global_get Lyt.gStatus, .if_ .empty [.ret] []] [] locs st3 = .normal [] locs st3 := by
                rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hrel3.statusVal]
                rw [evalInstrs_singleton, evalInstr_if_empty_false, evalInstrs_nil]
              rw [hstat0]; dsimp only []
              have hresNil : ∀ i < Lyt.nres, st3.globals[Lyt.gRes i]? = some (.i64 (([] : List L.Word).getD i 0)) :=
                fun i hi => by simpa [List.getD] using hres3 i (Nat.zero_le _) hi
              obtain ⟨locs', hsetL, hloc'⟩ := evalInstrs_setCallLocs Lyt mod oracle (wf' + 1) 0 lbls m2 st3 []
                hresNil xs 0 loc locs (by rw [hp.toModuleWfFor.nresEq]; omega) hxsLoc hloc
              rw [hsetL]
              refine ⟨rfl, m2, (L.St.setLocs ⟨m2, loc⟩ xs []).loc, F2, by omega, ?_, hrel3,
                (hfr1.trans hfr2).trans hfr3, by simpa using hloc', hfuel3⟩
              rw [hF'1] at hLb
              simp only [L.exec, L.step, L.invoke, L.lookupFn, L.callFn, L.setLocs, hlookP, StateT.run,
                bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
                MonadStateOf.get, set, MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet,
                StateT.get, StateT.set, StateT.modifyGet] at heargs hLb ⊢
              rw [heargs]; dsimp only []; rw [hLb]; dsimp only [L.Sig.retVal, L.Sig.retOr]
              have hmem := setLocs_mem ⟨m2, loc⟩ xs []
              cases h : L.St.setLocs ⟨m2, loc⟩ xs [] with
              | mk m' l' => rw [h] at hmem; dsimp only at hmem; subst hmem; rfl
            | ret vals st2 =>
              rw [hrb] at hbody
              obtain ⟨rfl, hs1 | ⟨hstat2, e, k, m2, herr, hLb, hne, hcode, hfr2⟩ |
                ⟨hstat0, sig, m2, loc2, F2, hF2, hLb, _, hrel2, hfr2, hfuel2, hres2⟩⟩ := hbody
              · have hretC : evalInstrs mod oracle (wf' + 1) 0 lbls
                    [.global_get Lyt.gStatus, .if_ .empty [.ret] []] [] locs st2 = .ret [] st2 := by
                  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs1]
                  rw [evalInstrs_singleton, evalInstr_if_empty_true]
                  simp [evalInstrs, stepInstrs, stepInstr, popN]
                dsimp only [List.reverse_nil]; rw [hretC]; exact ⟨rfl, Or.inl hs1⟩
              · have hretC : evalInstrs mod oracle (wf' + 1) 0 lbls
                    [.global_get Lyt.gStatus, .if_ .empty [.ret] []] [] locs st2 = .ret [] st2 := by
                  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hstat2]
                  rw [evalInstrs_singleton, evalInstr_if_empty_nz (hc := by decide)]
                  simp [evalInstrs, stepInstrs, stepInstr, popN]
                dsimp only [List.reverse_nil]; rw [hretC]
                refine ⟨rfl, Or.inr (Or.inl ⟨hstat2, e, k, m2, herr, ?_, hne, hcode, hfr1.trans hfr2⟩)⟩
                rw [hF'1] at hLb
                simp only [L.exec, L.step, L.invoke, L.lookupFn, L.callFn, hlookP, StateT.run, bind,
                  StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
                  MonadStateOf.get, set, MonadStateOf.set, StateT.get, StateT.set] at heargs hLb ⊢
                rw [heargs]; dsimp only []; rw [hLb]
              · have hstatOk : evalInstrs mod oracle (wf' + 1) 0 lbls
                    [.global_get Lyt.gStatus, .if_ .empty [.ret] []] [] locs st2 = .normal [] locs st2 := by
                  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hstat0]
                  rw [evalInstrs_singleton, evalInstr_if_empty_false, evalInstrs_nil]
                dsimp only [List.reverse_nil]; rw [hstatOk]; dsimp only []
                obtain ⟨locs', hsetL, hloc'⟩ := evalInstrs_setCallLocs Lyt mod oracle (wf' + 1) 0 lbls m2 st2
                  sig.retVal hres2 xs 0 loc locs (by rw [hp.toModuleWfFor.nresEq]; omega) hxsLoc hloc
                rw [hsetL]
                refine ⟨rfl, m2, (L.St.setLocs ⟨m2, loc⟩ xs sig.retVal).loc, F2, by omega, ?_, hrel2,
                  hfr1.trans hfr2, by simpa using hloc', hfuel2⟩
                rw [hF'1] at hLb
                simp only [L.exec, L.step, L.invoke, L.lookupFn, L.callFn, L.setLocs, hlookP, StateT.run,
                  bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
                  MonadStateOf.get, set, MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet,
                  StateT.get, StateT.set, StateT.modifyGet] at heargs hLb ⊢
                rw [heargs]; dsimp only []; rw [hLb]; dsimp only []
                have hmem := setLocs_mem ⟨m2, loc⟩ xs sig.retVal
                cases h : L.St.setLocs ⟨m2, loc⟩ xs sig.retVal with
                | mk m' l' => rw [h] at hmem; dsimp only at hmem; subst hmem; rfl
  | wasmFuel, _, .copy64 d di s si n, nloc, _, lbls, m, loc, locs, st, F, hwf, _, hrel, hloc, hfuel, _ => by
    simp only [stmtWf, Bool.and_eq_true] at hwf
    obtain ⟨⟨⟨⟨hwd, hwdi⟩, hws⟩, hwsi⟩, hwn⟩ := hwf
    let s0 := nloc; let s1 := nloc + 1; let s2 := nloc + 2
    let s3 := nloc + 3; let s4 := nloc + 4; let s5 := nloc + 5
    have hsz := hloc.sizeGe
    simp only [compileStmt]
    repeat' rw [evalInstrs_append]
    rcases evalInstrs_warrTier hp.toModuleWfFor hrel oracle wasmFuel 0 lbls nloc hloc d [] hwd with
      he | ht | ⟨dtier, hxdt, hedt⟩
    · rw [he]; trivial
    · rw [ht]; trivial
    · rw [hxdt]; dsimp only []
      rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls di hwdi [.i64 dtier] with
        he | ht | ⟨vdi, hxdi, hedi⟩
      · rw [he]; trivial
      · rw [ht]; trivial
      · rw [hxdi]; dsimp only []
        rcases evalInstrs_warrTier hp.toModuleWfFor hrel oracle wasmFuel 0 lbls nloc hloc s [.i64 vdi, .i64 dtier] hws with
          he | ht | ⟨stier, hxst, hest⟩
        · rw [he]; trivial
        · rw [ht]; trivial
        · rw [hxst]; dsimp only []
          rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls si hwsi
              [.i64 stier, .i64 vdi, .i64 dtier] with he | ht | ⟨vsi, hxsi, hesi⟩
          · rw [he]; trivial
          · rw [ht]; trivial
          · rw [hxsi]; dsimp only []
            rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls n hwn
                [.i64 vsi, .i64 stier, .i64 vdi, .i64 dtier] with he | ht | ⟨vn, hxn, hen⟩
            · rw [he]; trivial
            · rw [ht]; trivial
            · rw [hxn]; dsimp only []
              -- Store scratch locals s4..s0
              have set5 : ∃ locs1,
                  evalInstrs mod oracle wasmFuel 0 lbls
                    [.local_set s4, .local_set s3, .local_set s2, .local_set s1, .local_set s0]
                    [.i64 vn, .i64 vsi, .i64 stier, .i64 vdi, .i64 dtier] locs st = .normal [] locs1 st ∧
                  LocRel nloc loc locs1 ∧
                  locs1[s0]? = some (.i64 dtier) ∧ locs1[s1]? = some (.i64 vdi) ∧
                  locs1[s2]? = some (.i64 stier) ∧ locs1[s3]? = some (.i64 vsi) ∧
                  locs1[s4]? = some (.i64 vn) := by
                have hs4Lt : s4 < locs.size := by dsimp only [s4]; omega
                obtain ⟨w4, hw4⟩ := hloc.allI64 s4 hs4Lt
                have hg4 : locs[s4]? = some (.i64 w4) := by rw [Array.getElem?_eq_getElem hs4Lt, hw4]
                let l4 := locs.set s4 (.i64 vn) hs4Lt
                have hl4 := hloc.setScratch (s := s4) (by dsimp only [s4]; omega) (by dsimp only [s4]; omega) vn
                have hs3Lt : s3 < l4.size := by simp only [l4, Array.size_set, s3]; omega
                obtain ⟨w3, hw3⟩ := hl4.allI64 s3 hs3Lt
                have hg3 : l4[s3]? = some (.i64 w3) := by rw [Array.getElem?_eq_getElem hs3Lt, hw3]
                let l3 := l4.set s3 (.i64 vsi) hs3Lt
                have hl3 := hl4.setScratch (s := s3) (by dsimp only [s3]; omega) (by dsimp only [s3]; omega) vsi
                have hs2Lt : s2 < l3.size := by simp only [l3, l4, Array.size_set, s2]; omega
                obtain ⟨w2, hw2⟩ := hl3.allI64 s2 hs2Lt
                have hg2 : l3[s2]? = some (.i64 w2) := by rw [Array.getElem?_eq_getElem hs2Lt, hw2]
                let l2 := l3.set s2 (.i64 stier) hs2Lt
                have hl2 := hl3.setScratch (s := s2) (by dsimp only [s2]; omega) (by dsimp only [s2]; omega) stier
                have hs1Lt : s1 < l2.size := by simp only [l2, l3, l4, Array.size_set, s1]; omega
                obtain ⟨w1, hw1⟩ := hl2.allI64 s1 hs1Lt
                have hg1 : l2[s1]? = some (.i64 w1) := by rw [Array.getElem?_eq_getElem hs1Lt, hw1]
                let l1 := l2.set s1 (.i64 vdi) hs1Lt
                have hl1 := hl2.setScratch (s := s1) (by dsimp only [s1]; omega) (by dsimp only [s1]; omega) vdi
                have hs0Lt : s0 < l1.size := by simp only [l1, l2, l3, l4, Array.size_set, s0]; omega
                obtain ⟨w0, hw0⟩ := hl1.allI64 s0 hs0Lt
                have hg0 : l1[s0]? = some (.i64 w0) := by rw [Array.getElem?_eq_getElem hs0Lt, hw0]
                let l0 := l1.set s0 (.i64 dtier) hs0Lt
                have hl0 := hl1.setScratch (s := s0) (by dsimp only [s0]; omega) (by dsimp only [s0]; omega) dtier
                refine ⟨l0, ?_, hl0, ?_, ?_, ?_, ?_, ?_⟩
                · rw [evalInstrs_cons, evalInstr_local_set_i64 _ _ _ _ _ _ locs st hg4]; dsimp only []
                  rw [evalInstrs_cons, evalInstr_local_set_i64 _ _ _ _ _ _ l4 st hg3]; dsimp only []
                  rw [evalInstrs_cons, evalInstr_local_set_i64 _ _ _ _ _ _ l3 st hg2]; dsimp only []
                  rw [evalInstrs_cons, evalInstr_local_set_i64 _ _ _ _ _ _ l2 st hg1]; dsimp only []
                  rw [evalInstrs_singleton, evalInstr_local_set_i64 _ _ _ _ _ _ l1 st hg0]
                · exact Array.getElem?_set_self hs0Lt
                · rw [Array.getElem?_set_ne hs0Lt (by dsimp only [s0, s1]; omega)]; exact Array.getElem?_set_self hs1Lt
                · rw [Array.getElem?_set_ne hs0Lt (by dsimp only [s0, s2]; omega),
                      Array.getElem?_set_ne hs1Lt (by dsimp only [s1, s2]; omega)]; exact Array.getElem?_set_self hs2Lt
                · rw [Array.getElem?_set_ne hs0Lt (by dsimp only [s0, s3]; omega),
                      Array.getElem?_set_ne hs1Lt (by dsimp only [s1, s3]; omega),
                      Array.getElem?_set_ne hs2Lt (by dsimp only [s2, s3]; omega)]; exact Array.getElem?_set_self hs3Lt
                · rw [Array.getElem?_set_ne hs0Lt (by dsimp only [s0, s4]; omega),
                      Array.getElem?_set_ne hs1Lt (by dsimp only [s1, s4]; omega),
                      Array.getElem?_set_ne hs2Lt (by dsimp only [s2, s4]; omega),
                      Array.getElem?_set_ne hs3Lt (by dsimp only [s3, s4]; omega)]; exact Array.getElem?_set_self hs4Lt
              obtain ⟨locs1, hset5, hloc1, hs0_1, hs1_1, hs2_1, hs3_1, hs4_1⟩ := set5
              rw [hset5]; dsimp only []
              let da : L.TieredArray := match (generalizing := false) d with | .plain a => ↑a | .tier a _ => L.tierA a dtier
              let sa : L.TieredArray := match (generalizing := false) s with | .plain a => ↑a | .tier a _ => L.tierA a stier
              -- Check destination slice
              rcases evalInstrs_emitWArrLen hp.toModuleWfFor hrel oracle wasmFuel 0 lbls d nloc hwd s0 dtier [] locs1 hs0_1 with
                he | hdl
              · rw [he]; trivial
              · have hdl' : evalInstrs mod oracle wasmFuel 0 lbls (emitWArrLen tab Lyt d s0) [] locs1 st =
                    .normal [.i64 (m.len64 da)] locs1 st := by
                  rw [hdl]; congr 3; cases d <;> rfl
                rw [hdl']; dsimp only []
                have hs5Lt1 : s5 < locs1.size := by have := hloc1.sizeGe; dsimp only [s5]; omega
                obtain ⟨w5, hw5⟩ := hloc1.allI64 s5 hs5Lt1
                have hg5 : locs1[s5]? = some (.i64 w5) := by rw [Array.getElem?_eq_getElem hs5Lt1, hw5]
                rw [evalInstrs_singleton, evalInstr_local_set_i64 _ _ _ _ _ _ locs1 st hg5]; dsimp only []
                let locs2 := locs1.set s5 (.i64 (m.len64 da)) hs5Lt1
                have hloc2 := hloc1.setScratch (s := s5) (by dsimp only [s5]; omega) (by dsimp only [s5]; omega) (m.len64 da)
                have hs0_2 : locs2[s0]? = some (.i64 dtier) := by rw [Array.getElem?_set_ne hs5Lt1 (by dsimp only [s0, s5]; omega)]; exact hs0_1
                have hs1_2 : locs2[s1]? = some (.i64 vdi) := by rw [Array.getElem?_set_ne hs5Lt1 (by dsimp only [s1, s5]; omega)]; exact hs1_1
                have hs2_2 : locs2[s2]? = some (.i64 stier) := by rw [Array.getElem?_set_ne hs5Lt1 (by dsimp only [s2, s5]; omega)]; exact hs2_1
                have hs3_2 : locs2[s3]? = some (.i64 vsi) := by rw [Array.getElem?_set_ne hs5Lt1 (by dsimp only [s3, s5]; omega)]; exact hs3_1
                have hs4_2 : locs2[s4]? = some (.i64 vn) := by rw [Array.getElem?_set_ne hs5Lt1 (by dsimp only [s4, s5]; omega)]; exact hs4_1
                have hs5_2 : locs2[s5]? = some (.i64 (m.len64 da)) := Array.getElem?_set_self hs5Lt1
                rcases evalInstrs_emitSliceCheck mod oracle wasmFuel 0 lbls s1 s4 s5 vdi vn (m.len64 da) [] locs2 st
                    hs1_2 hs4_2 hs5_2 with htr | ⟨hdSlice, hchkD⟩
                · rw [htr]; trivial
                · rw [hchkD]; dsimp only []
                  -- Check source slice
                  rcases evalInstrs_emitWArrLen hp.toModuleWfFor hrel oracle wasmFuel 0 lbls s nloc hws s2 stier [] locs2 hs2_2 with
                    he | hsl
                  · rw [he]; trivial
                  · have hsl' : evalInstrs mod oracle wasmFuel 0 lbls (emitWArrLen tab Lyt s s2) [] locs2 st =
                        .normal [.i64 (m.len64 sa)] locs2 st := by
                      rw [hsl]; congr 3; cases s <;> rfl
                    rw [hsl']; dsimp only []
                    have hs5Lt2 := (Array.getElem?_eq_some_iff.mp hs5_2).1
                    rw [evalInstrs_singleton, evalInstr_local_set_i64 _ _ _ _ _ _ locs2 st hs5_2]; dsimp only []
                    let locs3 := locs2.set s5 (.i64 (m.len64 sa)) hs5Lt2
                    have hloc3 := hloc2.setScratch (s := s5) (by dsimp only [s5]; omega) (by dsimp only [s5]; omega) (m.len64 sa)
                    have hs0_3 : locs3[s0]? = some (.i64 dtier) := by rw [Array.getElem?_set_ne hs5Lt2 (by dsimp only [s0, s5]; omega)]; exact hs0_2
                    have hs1_3 : locs3[s1]? = some (.i64 vdi) := by rw [Array.getElem?_set_ne hs5Lt2 (by dsimp only [s1, s5]; omega)]; exact hs1_2
                    have hs2_3 : locs3[s2]? = some (.i64 stier) := by rw [Array.getElem?_set_ne hs5Lt2 (by dsimp only [s2, s5]; omega)]; exact hs2_2
                    have hs3_3 : locs3[s3]? = some (.i64 vsi) := by rw [Array.getElem?_set_ne hs5Lt2 (by dsimp only [s3, s5]; omega)]; exact hs3_2
                    have hs4_3 : locs3[s4]? = some (.i64 vn) := by rw [Array.getElem?_set_ne hs5Lt2 (by dsimp only [s4, s5]; omega)]; exact hs4_2
                    have hs5_3 : locs3[s5]? = some (.i64 (m.len64 sa)) := Array.getElem?_set_self hs5Lt2
                    rcases evalInstrs_emitSliceCheck mod oracle wasmFuel 0 lbls s3 s4 s5 vsi vn (m.len64 sa) [] locs3 st
                        hs3_3 hs4_3 hs5_3 with htr | ⟨hsSlice, hchkS⟩
                    · rw [htr]; trivial
                    · rw [hchkS]; dsimp only []
                      -- Initialize loop counter s5 := 0 and run loop
                      have hs5Lt3 := (Array.getElem?_eq_some_iff.mp hs5_3).1
                      let locs4 := locs3.set s5 (.i64 0) hs5Lt3
                      have hloc4 := hloc3.setScratch (s := s5) (by dsimp only [s5]; omega) (by dsimp only [s5]; omega) 0
                      have hs0_4 : locs4[s0]? = some (.i64 dtier) := by rw [Array.getElem?_set_ne hs5Lt3 (by dsimp only [s0, s5]; omega)]; exact hs0_3
                      have hs1_4 : locs4[s1]? = some (.i64 vdi) := by rw [Array.getElem?_set_ne hs5Lt3 (by dsimp only [s1, s5]; omega)]; exact hs1_3
                      have hs2_4 : locs4[s2]? = some (.i64 stier) := by rw [Array.getElem?_set_ne hs5Lt3 (by dsimp only [s2, s5]; omega)]; exact hs2_3
                      have hs3_4 : locs4[s3]? = some (.i64 vsi) := by rw [Array.getElem?_set_ne hs5Lt3 (by dsimp only [s3, s5]; omega)]; exact hs3_3
                      have hs4_4 : locs4[s4]? = some (.i64 vn) := by rw [Array.getElem?_set_ne hs5Lt3 (by dsimp only [s4, s5]; omega)]; exact hs4_3
                      have hs5_4 : locs4[s5]? = some (.i64 0) := Array.getElem?_set_self hs5Lt3
                      have hdaLen : (m.len64 da).toNat = (m.arr64 da).size := by
                        have hdom : tab.dom64 da = true := by
                          cases d with
                          | plain a => exact hwd
                          | tier a t => simp only [warrWf, Bool.and_eq_true] at hwd; exact tab.dom64_tierA hwd.1 dtier
                        obtain ⟨_, _, _, _, ha64⟩ := hrel.arr64Rel da hdom
                        have := ha64.lenLt; have hcap : capWords = 2 ^ 31 := rfl
                        exact u64_ofNat_toNat_of_lt (by omega)
                      have hsaLen : (m.len64 sa).toNat = (m.arr64 sa).size := by
                        have hdom : tab.dom64 sa = true := by
                          cases s with
                          | plain a => exact hws
                          | tier a t => simp only [warrWf, Bool.and_eq_true] at hws; exact tab.dom64_tierA hws.1 stier
                        obtain ⟨_, _, _, _, ha64⟩ := hrel.arr64Rel sa hdom
                        have := ha64.lenLt; have hcap : capWords = 2 ^ 31 := rfl
                        exact u64_ofNat_toNat_of_lt (by omega)
                      rw [hdaLen] at hdSlice; rw [hsaLen] at hsSlice
                      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                      rw [evalInstrs_cons, evalInstr_local_set_i64 _ _ _ _ _ _ locs3 st hs5_3]; dsimp only []
                      rw [evalInstrs_singleton, evalInstr_block_empty, evalInstrs_singleton]
                      rcases evalLoop_copy64 hp.toModuleWfFor oracle nloc lbls d s hwd hws dtier vdi stier vsi vn loc
                          wasmFuel m st locs4 0 hrel hloc4 (by cases d <;> exact hdSlice) (by cases s <;> exact hsSlice) (Nat.zero_le _)
                          hs0_4 hs1_4 hs2_4 hs3_4 hs4_4 hs5_4 with he | ht | ⟨locs5, st5, hloop, hrel5, hfr5, hloc5, hgl5⟩
                      · rw [he]; trivial
                      · rw [ht]; trivial
                      · rw [hloop]
                        have hadd0 : vdi + 0 = vdi ∧ vsi + 0 = vsi ∧ vn.toNat - (0 : UInt64).toNat = vn.toNat :=
                          ⟨UInt64.add_zero vdi, UInt64.add_zero vsi, by simp⟩
                        rw [hadd0.1, hadd0.2.1, hadd0.2.2] at hrel5 hfr5
                        refine ⟨rfl, m.copy64 da vdi sa vsi vn.toNat, loc, F, Nat.le_refl _, ?_,
                          (by cases d <;> cases s <;> exact hrel5), (by cases d <;> cases s <;> exact hfr5),
                          hloc5, by rw [hgl5]; exact hfuel⟩
                        simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind, pure,
                          Except.pure, get, getThe, MonadStateOf.get, set, MonadStateOf.set,
                          StateT.get] at hedt hedi hest hesi hen ⊢
                        rw [hedt]; dsimp only []; rw [hedi]; dsimp only []; rw [hest]; dsimp only []
                        rw [hesi]; dsimp only []; rw [hen]
                        cases d <;> cases s <;> (simp only [da, sa] at hdSlice hsSlice; simp only [hdSlice, hsSlice, and_self, ↓reduceIte]; rfl)
  | wasmFuel, _, .copy8w d di s si n, nloc, _, lbls, m, loc, locs, st, F, hwf, _, hrel, hloc, hfuel, _ => by
    simp only [stmtWf, Bool.and_eq_true] at hwf
    obtain ⟨⟨⟨⟨hwd, hwdi⟩, hws⟩, hwsi⟩, hwn⟩ := hwf
    let s0 := nloc; let s1 := nloc + 1; let s2 := nloc + 2; let s3 := nloc + 3; let s4 := nloc + 4
    have hsz := hloc.sizeGe
    simp only [compileStmt]
    repeat' rw [evalInstrs_append]
    rcases evalInstrs_warrTier hp.toModuleWfFor hrel oracle wasmFuel 0 lbls nloc hloc d [] hwd with
      he | ht | ⟨dtier, hxdt, hedt⟩
    · rw [he]; trivial
    · rw [ht]; trivial
    · rw [hxdt]; dsimp only []
      rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls di hwdi [.i64 dtier] with
        he | ht | ⟨vdi, hxdi, hedi⟩
      · rw [he]; trivial
      · rw [ht]; trivial
      · rw [hxdi]; dsimp only []
        rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls si hwsi
            [.i64 vdi, .i64 dtier] with he | ht | ⟨vsi, hxsi, hesi⟩
        · rw [he]; trivial
        · rw [ht]; trivial
        · rw [hxsi]; dsimp only []
          rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls n hwn
              [.i64 vsi, .i64 vdi, .i64 dtier] with he | ht | ⟨vn, hxn, hen⟩
          · rw [he]; trivial
          · rw [ht]; trivial
          · rw [hxn]; dsimp only []
            have set4 : ∃ locs1,
                evalInstrs mod oracle wasmFuel 0 lbls
                  [.local_set s3, .local_set s2, .local_set s1, .local_set s0]
                  [.i64 vn, .i64 vsi, .i64 vdi, .i64 dtier] locs st = .normal [] locs1 st ∧
                LocRel nloc loc locs1 ∧
                locs1[s0]? = some (.i64 dtier) ∧ locs1[s1]? = some (.i64 vdi) ∧
                locs1[s2]? = some (.i64 vsi) ∧ locs1[s3]? = some (.i64 vn) := by
              have hs3Lt : s3 < locs.size := by dsimp only [s3]; omega
              obtain ⟨w3, hw3⟩ := hloc.allI64 s3 hs3Lt
              have hg3 : locs[s3]? = some (.i64 w3) := by rw [Array.getElem?_eq_getElem hs3Lt, hw3]
              let l3 := locs.set s3 (.i64 vn) hs3Lt
              have hl3 := hloc.setScratch (s := s3) (by dsimp only [s3]; omega) (by dsimp only [s3]; omega) vn
              have hs2Lt : s2 < l3.size := by simp only [l3, Array.size_set, s2]; omega
              obtain ⟨w2, hw2⟩ := hl3.allI64 s2 hs2Lt
              have hg2 : l3[s2]? = some (.i64 w2) := by rw [Array.getElem?_eq_getElem hs2Lt, hw2]
              let l2 := l3.set s2 (.i64 vsi) hs2Lt
              have hl2 := hl3.setScratch (s := s2) (by dsimp only [s2]; omega) (by dsimp only [s2]; omega) vsi
              have hs1Lt : s1 < l2.size := by simp only [l2, l3, Array.size_set, s1]; omega
              obtain ⟨w1, hw1⟩ := hl2.allI64 s1 hs1Lt
              have hg1 : l2[s1]? = some (.i64 w1) := by rw [Array.getElem?_eq_getElem hs1Lt, hw1]
              let l1 := l2.set s1 (.i64 vdi) hs1Lt
              have hl1 := hl2.setScratch (s := s1) (by dsimp only [s1]; omega) (by dsimp only [s1]; omega) vdi
              have hs0Lt : s0 < l1.size := by simp only [l1, l2, l3, Array.size_set, s0]; omega
              obtain ⟨w0, hw0⟩ := hl1.allI64 s0 hs0Lt
              have hg0 : l1[s0]? = some (.i64 w0) := by rw [Array.getElem?_eq_getElem hs0Lt, hw0]
              let l0 := l1.set s0 (.i64 dtier) hs0Lt
              have hl0 := hl1.setScratch (s := s0) (by dsimp only [s0]; omega) (by dsimp only [s0]; omega) dtier
              refine ⟨l0, ?_, hl0, ?_, ?_, ?_, ?_⟩
              · rw [evalInstrs_cons, evalInstr_local_set_i64 _ _ _ _ _ _ locs st hg3]; dsimp only []
                rw [evalInstrs_cons, evalInstr_local_set_i64 _ _ _ _ _ _ l3 st hg2]; dsimp only []
                rw [evalInstrs_cons, evalInstr_local_set_i64 _ _ _ _ _ _ l2 st hg1]; dsimp only []
                rw [evalInstrs_singleton, evalInstr_local_set_i64 _ _ _ _ _ _ l1 st hg0]
              · exact Array.getElem?_set_self hs0Lt
              · rw [Array.getElem?_set_ne hs0Lt (by dsimp only [s0, s1]; omega)]; exact Array.getElem?_set_self hs1Lt
              · rw [Array.getElem?_set_ne hs0Lt (by dsimp only [s0, s2]; omega),
                    Array.getElem?_set_ne hs1Lt (by dsimp only [s1, s2]; omega)]; exact Array.getElem?_set_self hs2Lt
              · rw [Array.getElem?_set_ne hs0Lt (by dsimp only [s0, s3]; omega),
                    Array.getElem?_set_ne hs1Lt (by dsimp only [s1, s3]; omega),
                    Array.getElem?_set_ne hs2Lt (by dsimp only [s2, s3]; omega)]; exact Array.getElem?_set_self hs3Lt
            obtain ⟨locs1, hset4, hloc1, hs0_1, hs1_1, hs2_1, hs3_1⟩ := set4
            rw [hset4]; dsimp only []
            let da : L.TieredArray := match (generalizing := false) d with | .plain a => ↑a | .tier a _ => L.tierA a dtier
            rcases evalInstrs_emitWArrLen hp.toModuleWfFor hrel oracle wasmFuel 0 lbls d nloc hwd s0 dtier [] locs1 hs0_1 with
              he | hdl
            · rw [he]; trivial
            · have hdl' : evalInstrs mod oracle wasmFuel 0 lbls (emitWArrLen tab Lyt d s0) [] locs1 st =
                  .normal [.i64 (m.len64 da)] locs1 st := by
                rw [hdl]; congr 3; cases d <;> rfl
              rw [hdl']; dsimp only []
              have hs4Lt1 : s4 < locs1.size := by have := hloc1.sizeGe; dsimp only [s4]; omega
              obtain ⟨w4, hw4⟩ := hloc1.allI64 s4 hs4Lt1
              have hg4 : locs1[s4]? = some (.i64 w4) := by rw [Array.getElem?_eq_getElem hs4Lt1, hw4]
              rw [evalInstrs_singleton, evalInstr_local_set_i64 _ _ _ _ _ _ locs1 st hg4]; dsimp only []
              let locs2 := locs1.set s4 (.i64 (m.len64 da)) hs4Lt1
              have hloc2 := hloc1.setScratch (s := s4) (by dsimp only [s4]; omega) (by dsimp only [s4]; omega) (m.len64 da)
              have hs0_2 : locs2[s0]? = some (.i64 dtier) := by rw [Array.getElem?_set_ne hs4Lt1 (by dsimp only [s0, s4]; omega)]; exact hs0_1
              have hs1_2 : locs2[s1]? = some (.i64 vdi) := by rw [Array.getElem?_set_ne hs4Lt1 (by dsimp only [s1, s4]; omega)]; exact hs1_1
              have hs2_2 : locs2[s2]? = some (.i64 vsi) := by rw [Array.getElem?_set_ne hs4Lt1 (by dsimp only [s2, s4]; omega)]; exact hs2_1
              have hs3_2 : locs2[s3]? = some (.i64 vn) := by rw [Array.getElem?_set_ne hs4Lt1 (by dsimp only [s3, s4]; omega)]; exact hs3_1
              have hs4_2 : locs2[s4]? = some (.i64 (m.len64 da)) := Array.getElem?_set_self hs4Lt1
              rcases evalInstrs_emitSliceCheck mod oracle wasmFuel 0 lbls s1 s3 s4 vdi vn (m.len64 da) [] locs2 st
                  hs1_2 hs3_2 hs4_2 with htr | ⟨hdSlice, hchkD⟩
              · rw [htr]; trivial
              · rw [hchkD]; dsimp only []
                rw [evalInstrs_emitBSrcLen hrel oracle wasmFuel 0 lbls s hws [] locs2]; dsimp only []
                have hs4Lt2 := (Array.getElem?_eq_some_iff.mp hs4_2).1
                rw [evalInstrs_singleton, evalInstr_local_set_i64 _ _ _ _ _ _ locs2 st hs4_2]; dsimp only []
                let locs3 := locs2.set s4 (.i64 (UInt64.ofNat (m.src8 s).size)) hs4Lt2
                have hloc3 := hloc2.setScratch (s := s4) (by dsimp only [s4]; omega) (by dsimp only [s4]; omega) (UInt64.ofNat (m.src8 s).size)
                have hs0_3 : locs3[s0]? = some (.i64 dtier) := by rw [Array.getElem?_set_ne hs4Lt2 (by dsimp only [s0, s4]; omega)]; exact hs0_2
                have hs1_3 : locs3[s1]? = some (.i64 vdi) := by rw [Array.getElem?_set_ne hs4Lt2 (by dsimp only [s1, s4]; omega)]; exact hs1_2
                have hs2_3 : locs3[s2]? = some (.i64 vsi) := by rw [Array.getElem?_set_ne hs4Lt2 (by dsimp only [s2, s4]; omega)]; exact hs2_2
                have hs3_3 : locs3[s3]? = some (.i64 vn) := by rw [Array.getElem?_set_ne hs4Lt2 (by dsimp only [s3, s4]; omega)]; exact hs3_2
                have hs4_3 : locs3[s4]? = some (.i64 (UInt64.ofNat (m.src8 s).size)) := Array.getElem?_set_self hs4Lt2
                rcases evalInstrs_emitSliceCheck mod oracle wasmFuel 0 lbls s2 s3 s4 vsi vn
                    (UInt64.ofNat (m.src8 s).size) [] locs3 st hs2_3 hs3_3 hs4_3 with htr | ⟨hsSlice, hchkS⟩
                · rw [htr]; trivial
                · rw [hchkS]; dsimp only []
                  have hs4Lt3 := (Array.getElem?_eq_some_iff.mp hs4_3).1
                  let locs4 := locs3.set s4 (.i64 0) hs4Lt3
                  have hloc4 := hloc3.setScratch (s := s4) (by dsimp only [s4]; omega) (by dsimp only [s4]; omega) 0
                  have hs0_4 : locs4[s0]? = some (.i64 dtier) := by rw [Array.getElem?_set_ne hs4Lt3 (by dsimp only [s0, s4]; omega)]; exact hs0_3
                  have hs1_4 : locs4[s1]? = some (.i64 vdi) := by rw [Array.getElem?_set_ne hs4Lt3 (by dsimp only [s1, s4]; omega)]; exact hs1_3
                  have hs2_4 : locs4[s2]? = some (.i64 vsi) := by rw [Array.getElem?_set_ne hs4Lt3 (by dsimp only [s2, s4]; omega)]; exact hs2_3
                  have hs3_4 : locs4[s3]? = some (.i64 vn) := by rw [Array.getElem?_set_ne hs4Lt3 (by dsimp only [s3, s4]; omega)]; exact hs3_3
                  have hs4_4 : locs4[s4]? = some (.i64 0) := Array.getElem?_set_self hs4Lt3
                  have hdaLen : (m.len64 da).toNat = (m.arr64 da).size := by
                    have hdom : tab.dom64 da = true := by
                      cases d with
                      | plain a => exact hwd
                      | tier a t => simp only [warrWf, Bool.and_eq_true] at hwd; exact tab.dom64_tierA hwd.1 dtier
                    obtain ⟨_, _, _, _, ha64⟩ := hrel.arr64Rel da hdom
                    have := ha64.lenLt; have hcap : capWords = 2 ^ 31 := rfl
                    exact u64_ofNat_toNat_of_lt (by omega)
                  have hsLen : (UInt64.ofNat (m.src8 s).size).toNat = (m.src8 s).size := by
                    cases s with
                    | arr a =>
                      obtain ⟨_, _, _, _, ha8⟩ := hrel.arr8Rel a hws
                      have := ha8.lenLt; have hmb : maxByteLen = 2 ^ 34 := rfl
                      simp only [L.Mem.src8]
                      exact u64_ofNat_toNat_of_lt (by omega)
                    | rom d =>
                      have ⟨hb, _⟩ := romHas_spec hws
                      obtain ⟨_, _, hrom⟩ := hrel.romRel
                      have := hrom.lenLt; have hmb : maxByteLen = 2 ^ 34 := rfl
                      simp only [L.Mem.src8, List.size_toArray]
                      exact u64_ofNat_toNat_of_lt (by omega)
                  rw [hdaLen] at hdSlice; rw [hsLen] at hsSlice
                  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                  rw [evalInstrs_cons, evalInstr_local_set_i64 _ _ _ _ _ _ locs3 st hs4_3]; dsimp only []
                  rw [evalInstrs_singleton, evalInstr_block_empty, evalInstrs_singleton]
                  rcases evalLoop_copy8w hp.toModuleWfFor oracle nloc lbls d s hwd hws dtier vdi vsi vn loc
                      wasmFuel m st locs4 0 hrel hloc4 (by cases d <;> exact hdSlice) hsSlice (Nat.zero_le _)
                      hs0_4 hs1_4 hs2_4 hs3_4 hs4_4 with he | ht | ⟨locs5, st5, hloop, hrel5, hfr5, hloc5, hgl5⟩
                  · rw [he]; trivial
                  · rw [ht]; trivial
                  · rw [hloop]
                    have hadd0 : vdi + 0 = vdi ∧ vsi + 0 = vsi ∧ vn.toNat - (0 : UInt64).toNat = vn.toNat :=
                      ⟨UInt64.add_zero vdi, UInt64.add_zero vsi, by simp⟩
                    rw [hadd0.1, hadd0.2.1, hadd0.2.2] at hrel5 hfr5
                    refine ⟨rfl, m.copy8w da vdi (m.src8 s) vsi vn.toNat, loc, F, Nat.le_refl _, ?_,
                      (by cases d <;> exact hrel5), (by cases d <;> exact hfr5), hloc5, by rw [hgl5]; exact hfuel⟩
                    simp only [L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind, pure,
                      Except.pure, get, getThe, MonadStateOf.get, set, MonadStateOf.set,
                      StateT.get] at hedt hedi hesi hen ⊢
                    rw [hedt]; dsimp only []; rw [hedi]; dsimp only []; rw [hesi]; dsimp only []; rw [hen]
                    cases d <;> (simp only [da] at hdSlice; simp only [hdSlice, hsSlice, and_self, ↓reduceIte]; rfl)
  | wasmFuel, _, .scan8 x s i e c, nloc, _, lbls, m, loc, locs, st, F, hwf, _, hrel, hloc, hfuel, _ => by
    simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨⟨⟨⟨hx, hws⟩, hwi⟩, hwe⟩, hcLen⟩, hcRom⟩ := hwf
    let s0 := nloc; let s1 := nloc + 1; let s2 := nloc + 2
    have hsz := hloc.sizeGe
    simp only [compileStmt]
    repeat' rw [evalInstrs_append]
    rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls i hwi [] with
      he | ht | ⟨vi, hxi, hei⟩
    · rw [he]; trivial
    · rw [ht]; trivial
    · rw [hxi]; dsimp only []
      rcases evalInstrs_compileExpr hp.toModuleWfFor hrel hloc oracle wasmFuel 0 lbls e hwe [.i64 vi] with
        he | ht | ⟨ve, hxe, hee⟩
      · rw [he]; trivial
      · rw [ht]; trivial
      · rw [hxe]; dsimp only []
        have hs1Lt : s1 < locs.size := by dsimp only [s1]; omega
        obtain ⟨w1, hw1⟩ := hloc.allI64 s1 hs1Lt
        have hg1 : locs[s1]? = some (.i64 w1) := by rw [Array.getElem?_eq_getElem hs1Lt, hw1]
        let l1 := locs.set s1 (.i64 ve) hs1Lt
        have hl1 := hloc.setScratch (s := s1) (by dsimp only [s1]; omega) (by dsimp only [s1]; omega) ve
        have hs0Lt : s0 < l1.size := by simp only [l1, Array.size_set, s0]; omega
        obtain ⟨w0, hw0⟩ := hl1.allI64 s0 hs0Lt
        have hg0 : l1[s0]? = some (.i64 w0) := by rw [Array.getElem?_eq_getElem hs0Lt, hw0]
        let l0 := l1.set s0 (.i64 vi) hs0Lt
        have hl0 := hl1.setScratch (s := s0) (by dsimp only [s0]; omega) (by dsimp only [s0]; omega) vi
        have hset2 : evalInstrs mod oracle wasmFuel 0 lbls [.local_set s1, .local_set s0]
            [.i64 ve, .i64 vi] locs st = .normal [] l0 st := by
          rw [evalInstrs_cons, evalInstr_local_set_i64 _ _ _ _ _ _ locs st hg1]; dsimp only []
          rw [evalInstrs_singleton, evalInstr_local_set_i64 _ _ _ _ _ _ l1 st hg0]
        rw [hset2]; dsimp only []
        rw [evalInstrs_emitBSrcLen hrel oracle wasmFuel 0 lbls s hws [] l0]; dsimp only []
        have hs2Lt : s2 < l0.size := by simp only [l0, l1, Array.size_set, s2]; omega
        obtain ⟨w2, hw2⟩ := hl0.allI64 s2 hs2Lt
        have hg2 : l0[s2]? = some (.i64 w2) := by rw [Array.getElem?_eq_getElem hs2Lt, hw2]
        let l2 := l0.set s2 (.i64 (UInt64.ofNat (m.src8 s).size)) hs2Lt
        have hl2 := hl0.setScratch (s := s2) (by dsimp only [s2]; omega) (by dsimp only [s2]; omega) (UInt64.ofNat (m.src8 s).size)
        rw [evalInstrs_singleton, evalInstr_local_set_i64 _ _ _ _ _ _ l0 st hg2]; dsimp only []
        have hs0_2 : l2[s0]? = some (.i64 vi) := by
          rw [Array.getElem?_set_ne hs2Lt (by dsimp only [s0, s2]; omega)]; exact Array.getElem?_set_self hs0Lt
        have hs1_2 : l2[s1]? = some (.i64 ve) := by
          rw [Array.getElem?_set_ne hs2Lt (by dsimp only [s1, s2]; omega),
              Array.getElem?_set_ne hs0Lt (by dsimp only [s0, s1]; omega)]; exact Array.getElem?_set_self hs1Lt
        have hs2_2 : l2[s2]? = some (.i64 (UInt64.ofNat (m.src8 s).size)) := Array.getElem?_set_self hs2Lt
        have hsLen : (UInt64.ofNat (m.src8 s).size).toNat = (m.src8 s).size := by
          cases s with
          | arr a =>
            obtain ⟨_, _, _, _, ha8⟩ := hrel.arr8Rel a hws
            have := ha8.lenLt; have hmb : maxByteLen = 2 ^ 34 := rfl
            simp only [L.Mem.src8]
            exact u64_ofNat_toNat_of_lt (by omega)
          | rom d =>
            have ⟨hb, _⟩ := romHas_spec hws
            obtain ⟨_, _, hrom⟩ := hrel.romRel
            have := hrom.lenLt; have hmb : maxByteLen = 2 ^ 34 := rfl
            simp only [L.Mem.src8, List.size_toArray]
            exact u64_ofNat_toNat_of_lt (by omega)
        -- Bounds checks: vi ≤ ve and ve ≤ cap
        have hs0_2' : (l0.set s2 (.i64 (UInt64.ofNat (m.src8 s).size)) hs2Lt)[nloc]? = some (.i64 vi) := hs0_2
        have hs1_2' : (l0.set s2 (.i64 (UInt64.ofNat (m.src8 s).size)) hs2Lt)[nloc + 1]? = some (.i64 ve) := hs1_2
        have hs2_2' : (l0.set s2 (.i64 (UInt64.ofNat (m.src8 s).size)) hs2Lt)[nloc + 2]? = some (.i64 (UInt64.ofNat (m.src8 s).size)) := hs2_2
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs0_2']
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs1_2']
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        by_cases hgt1 : ve < vi
        · rw [evalInstrs_cons]
          simp only [hgt1, decide_true, boolToI32_true, evalInstr_if_empty_true, evalInstrs,
            stepInstrs, stepInstr]
          trivial
        · have hle1 : vi ≤ ve := by
            rw [UInt64.le_iff_toNat_le]; have := mt UInt64.lt_iff_toNat_lt.mpr hgt1; omega
          rw [evalInstrs_cons]
          simp only [hgt1, decide_false, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs1_2']
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs2_2']
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          by_cases hgt2 : UInt64.ofNat (m.src8 s).size < ve
          · rw [evalInstrs_cons]
            simp only [hgt2, decide_true, boolToI32_true, evalInstr_if_empty_true, evalInstrs,
              stepInstrs, stepInstr]
            trivial
          · have hle2 : ve.toNat ≤ (m.src8 s).size := by
              have := mt UInt64.lt_iff_toNat_lt.mpr hgt2; rw [hsLen] at this; omega
            rw [evalInstrs_cons]
            simp only [hgt2, decide_false, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil]
            rw [evalInstrs_cons, evalInstr_block_empty, evalInstrs_singleton]
            rcases evalLoop_scan8 hp.toModuleWfFor hrel oracle nloc lbls s hws c hcLen hcRom ve hle2 loc
                wasmFuel l2 vi hl2 (UInt64.le_iff_toNat_le.mp hle1) hs0_2 hs1_2 with
              he | ht | ⟨l3, hloop, hl3, hres3⟩
            · rw [he]; trivial
            · rw [ht]; trivial
            · rw [hloop]; dsimp only []
              have hgetX := hl3.agree x hx
              let resW := UInt64.ofNat (L.scanN (m.src8 s) c vi.toNat ve.toNat)
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hres3]
              rw [evalInstrs_singleton, evalInstr_local_set_i64 _ _ _ _ _ _ l3 st hgetX]
              refine ⟨rfl, m, fun y => if y = x then resW else loc y, F, Nat.le_refl _, ?_, hrel,
                LFrame.refl .., hl3.setLoc hx resW, hfuel⟩
              simp only [L.exec, L.step, L.setLoc, L.St.setLoc, StateT.run, bind, StateT.bind,
                Except.bind, pure, Except.pure, get, getThe, MonadStateOf.get,
                modify, modifyGet, MonadStateOf.modifyGet, StateT.get] at hei hee ⊢
              rw [hei]; dsimp only []; rw [hee]
              simp only [hle1, hle2, and_self, ↓reduceIte, resW]; rfl

/-- Main statement simulation theorem over all Wasm fuels and all `GrowOracle`s. -/
theorem evalInstrs_compileStmt {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {mod : Module} {frozenRO : Bool}
    (hp : ProgModWf tab Lyt fnTree p mod) (oracle : GrowOracle) (wasmFuel : Nat) :
    ∀ (s : L.Stmt) (nloc : Nat) (brkDepth : Option Nat) (lbls : List Nat)
      (m : L.Mem) (loc : L.Locals) (locs : Array Val) (st : Store) (F : L.Word),
      stmtWf tab fnTree (progParamArity p) nloc s = true →
      (∀ d, brkDepth = some d → lbls[d]? = some 0) →
      MemRel tab Lyt frozenRO m st →
      LocRel nloc loc locs →
      st.globals[Lyt.gFuel]? = some (.i64 F) →
      stmtOnlyDirect fnTree hp.directRank s = true →
      StmtPost tab Lyt p frozenRO brkDepth s nloc m loc st F
        (evalInstrs mod oracle wasmFuel 0 lbls (compileStmt tab Lyt fnTree nloc brkDepth s) [] locs st) := by
  induction wasmFuel using Nat.strongRecOn with
  | ind wf ih => exact evalInstrs_compileStmt_go hp oracle wf ih

/-- Function-level simulation theorem relating `evalCall` of a direct compiled L function to `L.run`. -/
theorem evalCall_compileFn {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {mod : Module} {frozenRO : Bool}
    (hp : ProgModWf tab Lyt fnTree p mod) (oracle : GrowOracle) (wasmFuel : Nat)
    {idx : Nat} {f : L.FnName} {fd : L.FunDecl}
    (hget : p[idx]? = some (f, fd)) (hlook : p.lookup f = some fd)
    (hdir : 0 < hp.directRank.getD idx 0)
    (vs : List L.Word) (hvsLen : vs.length = fd.nparams)
    {m : L.Mem} {st : Store} {F : L.Word}
    (hrel : MemRel tab Lyt frozenRO m st)
    (hfuel : st.globals[Lyt.gFuel]? = some (.i64 F)) :
    evalCall mod oracle wasmFuel (Lyt.fnOfL idx) (vs.map Val.i64) st = .exhausted ∨
    evalCall mod oracle wasmFuel (Lyt.fnOfL idx) (vs.map Val.i64) st = .trap ∨
    ∃ st',
      evalCall mod oracle wasmFuel (Lyt.fnOfL idx) (vs.map Val.i64) st = .ok [] st' ∧
      (st'.globals[Lyt.gStatus]? = some (.i32 1) ∨
       (st'.globals[Lyt.gStatus]? = some (.i32 2) ∧
         ∃ e k m',
           st'.globals[Lyt.gErrcode]? = some (.i64 k) ∧
           L.run p (F.toNat + 1) f vs m = .error e ∧
           e ≠ .outOfFuel ∧ e.code = k ∧
           LFrame tab Lyt frozenRO m m' st st') ∨
       (st'.globals[Lyt.gStatus]? = some (.i32 0) ∧
         ∃ rs m' F',
           F'.toNat ≤ F.toNat ∧
           L.run p (F.toNat + 1) f vs m = .ok (rs, m') ∧
           MemRel tab Lyt frozenRO m' st' ∧
           LFrame tab Lyt frozenRO m m' st st' ∧
           st'.globals[Lyt.gFuel]? = some (.i64 F') ∧
           (∀ i < Lyt.nres, st'.globals[Lyt.gRes i]? = some (.i64 (rs.getD i 0))))) := by
  cases wasmFuel with
  | zero => exact Or.inl rfl
  | succ wf' =>
    have hmemP : (f, fd) ∈ p := List.mem_of_getElem? hget
    have hfdWf := hp.allFns f fd hmemP
    simp only [fnWf, Bool.and_eq_true, decide_eq_true_eq] at hfdWf
    obtain ⟨⟨hnpLe, _⟩, hbodyWf⟩ := hfdWf
    have hmaxp : fd.nparams ≤ Lyt.maxParams := hp.maxParamsGeFn f fd hmemP
    have hmatchTy : valsMatchTypes (vs.map Val.i64) (List.replicate fd.nparams .i64) = true := by
      rw [← hvsLen]; exact valsMatchTypes_map_i64 vs
    let calleeLocs := (vs.map Val.i64 ++
      (compileFn tab Lyt fnTree fd).flatLocals.map ValType.defaultVal).toArray
    have hcalleeLoc : LocRel fd.nlocals (L.Locals.init vs) calleeLocs :=
      init_callee_locRel tab Lyt fnTree fd vs hvsLen hnpLe
    have hcallUnf : evalCall mod oracle (wf' + 1) (Lyt.fnOfL idx) (vs.map Val.i64) st =
        match evalInstrs mod oracle wf' 0 [0]
            (compileStmt tab Lyt fnTree fd.nlocals none fd.body ++ zeroResFrom Lyt 0)
            [] calleeLocs st with
        | Outcome.normal [] _ st' => CallResult.ok [] st'
        | Outcome.normal (_ :: _) _ _ => CallResult.trap
        | Outcome.br 0 [] _ st' => CallResult.ok [] st'
        | Outcome.br 0 (_ :: _) _ _ => CallResult.trap
        | Outcome.br (_ + 1) _ _ _ => CallResult.trap
        | Outcome.ret [] st' => CallResult.ok [] st'
        | Outcome.ret (_ :: _) _ => CallResult.trap
        | Outcome.trap => CallResult.trap
        | Outcome.exhausted => CallResult.exhausted := by
      have hcty : (compileFn tab Lyt fnTree fd).typeIdx = Lyt.tyVoid fd.nparams := rfl
      simp only [evalCall, mod_fnOfL_direct hp hget hdir, hp.toModuleWfFor.typesEq,
        hcty, typeSection_tyVoid Lyt hmaxp, hmatchTy, ↓reduceIte, List.length_nil]
      change _ = match stepInstrs mod oracle (evalLoop mod oracle wf') (evalCall mod oracle wf')
          0 [0] (compileFn tab Lyt fnTree fd).body [] calleeLocs st with
        | Outcome.normal [] _ st' => CallResult.ok [] st'
        | Outcome.normal (_ :: _) _ _ => CallResult.trap
        | Outcome.br 0 [] _ st' => CallResult.ok [] st'
        | Outcome.br 0 (_ :: _) _ _ => CallResult.trap
        | Outcome.br (_ + 1) _ _ _ => CallResult.trap
        | Outcome.ret [] st' => CallResult.ok [] st'
        | Outcome.ret (_ :: _) _ => CallResult.trap
        | Outcome.trap => CallResult.trap
        | Outcome.exhausted => CallResult.exhausted
      cases stepInstrs mod oracle (evalLoop mod oracle wf') (evalCall mod oracle wf')
          0 [0] (compileFn tab Lyt fnTree fd).body [] calleeLocs st with
      | normal stk' _ _ => cases stk' <;> rfl
      | br d vals _ _ => cases d with | zero => cases vals <;> rfl | succ d => rfl
      | ret vals _ => cases vals <;> rfl
      | trap => rfl
      | exhausted => rfl
    rw [hcallUnf, evalInstrs_append]
    have hbody := evalInstrs_compileStmt hp oracle wf' fd.body fd.nlocals none [0]
      m (L.Locals.init vs) calleeLocs st F hbodyWf (fun _ h => nomatch h) hrel hcalleeLoc hfuel
      (directRank_body_direct hp hget hdir)
    cases hrb : evalInstrs mod oracle wf' 0 [0]
        (compileStmt tab Lyt fnTree fd.nlocals none fd.body) [] calleeLocs st with
    | exhausted => exact Or.inl rfl
    | trap => exact Or.inr (Or.inl rfl)
    | br d vals _ _ => rw [hrb] at hbody; exact nomatch hbody.1
    | normal stk2 locs2 st2 =>
      rw [hrb] at hbody
      obtain ⟨rfl, m2, loc2, F2, hF2, hLb, hrel2, hfr2, _, hfuel2⟩ := hbody
      dsimp only []
      obtain ⟨st3, hzero3, hrel3, hfr3, hfuel3, _, hres3⟩ :=
        evalInstrs_zeroResFrom hp.toModuleWfFor oracle wf' 0 [0] 0 (Nat.zero_le _) [] locs2 st2 F2 hrel2 hfuel2
      rw [hzero3]; dsimp only []
      right; right
      refine ⟨st3, rfl, Or.inr (Or.inr ⟨hrel3.statusVal, [], m2, F2, hF2, ?_, hrel3, hfr2.trans hfr3,
        hfuel3, fun i hi => by simpa [List.getD] using hres3 i (Nat.zero_le _) hi⟩)⟩
      simp only [L.run, L.invoke, L.lookupFn, L.callFn, hlook, StateT.run, bind, StateT.bind, Except.bind,
        pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, set, MonadStateOf.set,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.get, StateT.set, StateT.modifyGet,
        Except.map] at hLb ⊢
      rw [hLb]; rfl
    | ret vals st2 =>
      rw [hrb] at hbody
      obtain ⟨rfl, hs1 | ⟨hstat2, e, k, m2, herr, hLb, hne, hcode, hfr2⟩ |
        ⟨hstat0, sig, m2, loc2, F2, hF2, hLb, _, hrel2, hfr2, hfuel2, hres2⟩⟩ := hbody
      · exact Or.inr (Or.inr ⟨st2, rfl, Or.inl hs1⟩)
      · right; right
        refine ⟨st2, rfl, Or.inr (Or.inl ⟨hstat2, e, k, m2, herr, ?_, hne, hcode, hfr2⟩)⟩
        simp only [L.run, L.invoke, L.lookupFn, L.callFn, hlook, StateT.run, bind, StateT.bind, Except.bind,
          pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, set, MonadStateOf.set,
          StateT.get, StateT.set, Except.map] at hLb ⊢
        rw [hLb]
      · right; right
        refine ⟨st2, rfl, Or.inr (Or.inr ⟨hstat0, sig.retVal, m2, F2, hF2, ?_, hrel2, hfr2,
          hfuel2, hres2⟩)⟩
        simp only [L.run, L.invoke, L.lookupFn, L.callFn, hlook, StateT.run, bind, StateT.bind, Except.bind,
          pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, set, MonadStateOf.set,
          modify, modifyGet, MonadStateOf.modifyGet, StateT.get, StateT.set, StateT.modifyGet,
          Except.map] at hLb ⊢
        rw [hLb]

end ConAguaWasm.Compiler
