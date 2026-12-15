import ConAguaWasm.Compiler.Driver

/-!
# Binary Well-Formedness Proofs (`ConAguaWasm.Compiler.BinWfProof`)

Proves `Module.BinWf (compileCheckerModule tab fnTree p cfg)` parametrically from:
- `ProgWasmWf tab fnTree p` (kernel-decidable AST well-formedness),
- `DriverCfgWf tab fnTree p cfg` (driver configuration well-formedness), and
- `(encodeModule (compileCheckerModule tab fnTree p cfg)).length < 2 ^ 32`
  (discharged immediately from the concrete module byte length).

Together with `Wasm.decodeModuleBytes_encodeModuleBytes`, this removes `Encode.lean`
completely from the Trusted Computing Base.
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-! ## Driver configuration well-formedness -/

/-- Well-formedness of a `DriverConfig` relative to `(tab, fnTree, p)`. -/
structure DriverCfgWf (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig) : Prop where
  checkIdx : ∃ idx fd,
    fnTree.find (L.nameCode cfg.checkFn) = some idx ∧
    p[idx]? = some (cfg.checkFn, fd) ∧
    p.lookup cfg.checkFn = some fd ∧
    fd.nparams = 0
  inDom : tab.dom8 cfg.inArr = true
  pbDom : tab.dom8 cfg.pbArr = true
  inNePb : cfg.inArr ≠ cfg.pbArr
  outDom : tab.dom64 ↑cfg.outArr = true
  hdrfDom : tab.dom64 ↑cfg.hdrfArr = true
  ctlfDom : tab.dom64 ↑cfg.ctlfArr = true
  outNeHdrf : cfg.outArr ≠ cfg.hdrfArr
  outNeCtlf : cfg.outArr ≠ cfg.ctlfArr
  hdrfNeCtlf : cfg.hdrfArr ≠ cfg.ctlfArr
  hdrHwLe : cfg.hdrHw ≤ capWords
  modeLt : cfg.modeGlob.id < tab.ng
  ploLt : cfg.ploGlob.id < tab.ng
  phiLt : cfg.phiGlob.id < tab.ng
  modeNePlo : cfg.modeGlob ≠ cfg.ploGlob
  modeNePhi : cfg.modeGlob ≠ cfg.phiGlob
  ploNePhi : cfg.ploGlob ≠ cfg.phiGlob
  frozenDom : ∀ a ∈ cfg.frozenIds, tab.dom64 a = true
  frozenNodup : cfg.frozenIds.Nodup
  hdrMinLe : 8 + 2 * cfg.frozenIds.length ≤ capWords
  ownedDom : ∀ a ∈ cfg.ownedIds, tab.dom64 a = true
  ownedDisj : ∀ a ∈ cfg.ownedIds, a ∉ cfg.frozenIds
  rankWf : directRankWf p fnTree cfg.directRank maxDirectRank = true

/-! ## General byte-length extraction from `(encodeModule m).length < 2 ^ 32` -/

theorem encodeInstrs_append (xs ys : List Instr) :
    encodeInstrs (xs ++ ys) = encodeInstrs xs ++ encodeInstrs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeInstrs, ih, List.append_assoc]

private theorem length_le_flatMap_of_mem {α β : Type} (f : α → List β) {x : α} {xs : List α}
    (hx : x ∈ xs) : (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl | htl
    · omega
    · have := ih htl; omega

private theorem encodeVec_length_lt_of_encodeOptSection {α : Type} (secId : UInt8)
    (xs : List α) (enc : α → List UInt8)
    (h : (encodeOptSection secId xs enc).length < 2 ^ 32) :
    (encodeVec enc xs).length < 2 ^ 32 := by
  cases xs with
  | nil =>
    change (encodeULEB 0 ++ []).length < 2 ^ 32
    decide
  | cons x xs =>
    simp only [encodeOptSection, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      encodeSection, List.length_append, List.length_cons, List.length_nil] at h
    omega

private theorem encodeCode_body_lt_of_encodeVec {fs : List Func} {f : Func}
    (hf : f ∈ fs) (hsec : (encodeVec encodeCode fs).length < 2 ^ 32) :
    (encodeVec encodeLocalDecl f.locals ++ encodeInstrs f.body ++ [0x0B]).length < 2 ^ 32 := by
  have h1 : (encodeCode f).length ≤ (fs.flatMap encodeCode).length :=
    length_le_flatMap_of_mem encodeCode hf
  simp only [encodeVec, List.length_append] at hsec
  simp only [encodeCode, List.length_append] at h1 ⊢
  omega

private theorem module_secLens_of_length {m : Module} (h : (encodeModule m).length < 2 ^ 32) :
    (encodeVec encodeFuncType m.types).length < 2 ^ 32 ∧
    (encodeVec (fun f => encodeULEB f.typeIdx) m.funcs).length < 2 ^ 32 ∧
    (encodeVec encodeTable m.tables).length < 2 ^ 32 ∧
    (encodeVec encodeLimits m.mems).length < 2 ^ 32 ∧
    (encodeVec encodeGlobal m.globals).length < 2 ^ 32 ∧
    (encodeVec encodeExport m.exports).length < 2 ^ 32 ∧
    (encodeVec encodeElemSeg m.elems).length < 2 ^ 32 ∧
    (encodeVec encodeCode m.funcs).length < 2 ^ 32 ∧
    (encodeVec encodeDataSeg m.data).length < 2 ^ 32 := by
  simp only [encodeModule, List.length_append] at h
  exact ⟨
    encodeVec_length_lt_of_encodeOptSection 0x01 _ _ (by omega),
    encodeVec_length_lt_of_encodeOptSection 0x03 _ _ (by omega),
    encodeVec_length_lt_of_encodeOptSection 0x04 _ _ (by omega),
    encodeVec_length_lt_of_encodeOptSection 0x05 _ _ (by omega),
    encodeVec_length_lt_of_encodeOptSection 0x06 _ _ (by omega),
    encodeVec_length_lt_of_encodeOptSection 0x07 _ _ (by omega),
    encodeVec_length_lt_of_encodeOptSection 0x09 _ _ (by omega),
    encodeVec_length_lt_of_encodeOptSection 0x0A _ _ (by omega),
    encodeVec_length_lt_of_encodeOptSection 0x0B _ _ (by omega)⟩

/-! ## `InstrsBinWf` for helpers -/

private theorem memArg_binWf {al mi off : Nat}
    (ha : al < 64) (hmi : mi < 2 ^ 32) (hoff : off < 2 ^ 64) :
    ({ align := al, memIdx := mi, offset := off } : MemArg).BinWf :=
  ⟨ha, hmi, hoff⟩

private theorem emitGrowToWord_binWf {memIdx wordIdxLoc curLoc needLoc wantLoc : Nat}
    (hm : memIdx < 2 ^ 32) (hw : wordIdxLoc < 2 ^ 32) (hc : curLoc < 2 ^ 32)
    (hn : needLoc < 2 ^ 32) (hwa : wantLoc < 2 ^ 32) :
    InstrsBinWf (WasmLayout.emitGrowToWord memIdx wordIdxLoc curLoc needLoc wantLoc) := by
  simp only [WasmLayout.emitGrowToWord, InstrsBinWf, Instr.BinWf]
  refine ⟨hw, trivial, trivial, trivial, trivial, hn,
    hc, hc, trivial, trivial, ⟨⟨hc, trivial⟩, ⟨trivial, trivial⟩⟩,
    trivial, hwa, hwa, trivial, trivial, ⟨⟨trivial, hwa, trivial⟩, trivial⟩,
    hwa, hn, trivial, ⟨⟨hn, hwa, trivial⟩, trivial⟩,
    hwa, hc, trivial, hm, trivial, trivial,
    ⟨⟨hn, hc, trivial, hm, trivial, trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩,
    trivial⟩

private theorem frozenGuard_binWf (Lyt : WasmLayout) (j : Nat) :
    InstrsBinWf (Lyt.frozenGuard j) := by
  unfold WasmLayout.frozenGuard
  split
  · refine ⟨?_, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩
    show Lyt.gFrozenRO < 2 ^ 32; simp [WasmLayout.gFrozenRO]
  · trivial

private theorem helperFuncs_binWf (tab : L.Tab) (Lyt : WasmLayout) (p : L.Prog) (frozenW : List Nat)
    (hLyt : Lyt = layoutOf tab p frozenW) (hnb : tab.nb + tab.nw + 4 < 2 ^ 32)
    (hgl : 4 + tab.nres + tab.ng + tab.nb + tab.nw + 8 < 2 ^ 32)
    (hfns : 5 + 3 * tab.nb + 11 * tab.nw + 2 + p.length + 7 < 2 ^ 32)
    (hmp : progMaxParams p + 6 < 2 ^ 32) :
    ∀ f ∈ Lyt.helperFuncs,
      f.typeIdx < 2 ^ 32 ∧ f.locals.length ≤ 1 ∧ (∀ q ∈ f.locals, q.1 < 2 ^ 32) ∧
      InstrsBinWf f.body := by
  have hnbEq : Lyt.nb = tab.nb := by rw [hLyt]; rfl
  have hnwEq : Lyt.nw = tab.nw := by rw [hLyt]; rfl
  have hnresEq : Lyt.nres = tab.nres := by rw [hLyt]; rfl
  have hngEq : Lyt.ng = tab.ng := by rw [hLyt]; rfl
  have hmpEq : Lyt.maxParams = progMaxParams p := by rw [hLyt]; rfl
  have hmemRom : Lyt.memRom < 2 ^ 32 := by simp only [WasmLayout.memRom]; omega
  have hmemStack : Lyt.memStack < 2 ^ 32 := by simp only [WasmLayout.memStack]; omega
  have hgLen : ∀ k < Lyt.nb + Lyt.nw, Lyt.gLen k < 2 ^ 32 := by
    intro k hk; simp only [WasmLayout.gLen]; omega
  have htier : ∀ j, j < Lyt.nw → Lyt.tier1Idx j < Lyt.nw := by
    intro j hj; unfold WasmLayout.tier1Idx; split <;> omega
  intro f hf
  simp only [WasmLayout.helperFuncs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hf
  rcases hf with (((((((((((((((rfl | rfl | rfl | rfl | rfl) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) |
    ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) |
    ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | (rfl | rfl)
  · -- mkFnMulhi
    simp only [WasmLayout.mkFnMulhi]
    refine ⟨by simp [WasmLayout.tyI64I64ToI64]; omega, by decide,
      fun q hq => by simp at hq; subst hq; decide, ?_⟩
    simp [InstrsBinWf, Instr.BinWf]
  · -- mkFnLdRom
    simp only [WasmLayout.mkFnLdRom]
    refine ⟨by simp [WasmLayout.tyI64ToI64]; omega, by decide, (fun _ h => nomatch h), ?_⟩
    simp [InstrsBinWf, Instr.BinWf, MemArg.BinWf, hmemRom]
  · -- mkFnLdRom8x8
    simp only [WasmLayout.mkFnLdRom8x8]
    refine ⟨by simp [WasmLayout.tyI64ToI64]; omega, by decide, (fun _ h => nomatch h), ?_⟩
    split
    · simp [InstrsBinWf, Instr.BinWf]
    · simp [InstrsBinWf, Instr.BinWf, MemArg.BinWf, hmemRom]
  · -- mkFnLdRomSlice
    simp only [WasmLayout.mkFnLdRomSlice]
    refine ⟨by simp [WasmLayout.tyI64I64I64ToI64]; omega, by decide, (fun _ h => nomatch h), ?_⟩
    simp [WasmLayout.fnLdRom, InstrsBinWf, Instr.BinWf]
  · -- mkFnLdRom8x8Slice
    simp only [WasmLayout.mkFnLdRom8x8Slice]
    refine ⟨by simp [WasmLayout.tyI64I64I64ToI64]; omega, by decide, (fun _ h => nomatch h), ?_⟩
    simp [WasmLayout.fnLdRom8x8, InstrsBinWf, Instr.BinWf]
  · -- mkFnLd8
    simp only [WasmLayout.mkFnLd8]
    refine ⟨by simp [WasmLayout.tyI64ToI64]; omega, by decide, (fun _ h => nomatch h), ?_⟩
    simp [WasmLayout.memByte, InstrsBinWf, Instr.BinWf, MemArg.BinWf,
      hgLen q (by omega), show q < 2 ^ 32 by omega]
  · -- mkFnSt8
    simp only [WasmLayout.mkFnSt8]
    refine ⟨by simp [WasmLayout.tyVoid], by decide, (fun _ h => nomatch h), ?_⟩
    simp [WasmLayout.memByte, InstrsBinWf, Instr.BinWf, MemArg.BinWf,
      hgLen q (by omega), show q < 2 ^ 32 by omega]
  · -- mkFnLd8x8
    simp only [WasmLayout.mkFnLd8x8]
    refine ⟨by simp [WasmLayout.tyI64ToI64]; omega, by decide, (fun _ h => nomatch h), ?_⟩
    simp [WasmLayout.memByte, InstrsBinWf, Instr.BinWf, MemArg.BinWf,
      hgLen q (by omega), show q < 2 ^ 32 by omega]
  · -- mkFnLd64
    simp only [WasmLayout.mkFnLd64]
    refine ⟨by simp [WasmLayout.tyI64ToI64]; omega, by decide, (fun _ h => nomatch h), ?_⟩
    have hm : Lyt.memWord j < 2 ^ 32 := by simp only [WasmLayout.memWord]; omega
    simp [InstrsBinWf, Instr.BinWf, MemArg.BinWf,
      hgLen (Lyt.memWord j) (by simp only [WasmLayout.memWord]; omega), hm]
  · -- mkFnSt64
    simp only [WasmLayout.mkFnSt64]
    refine ⟨by simp [WasmLayout.tyVoid], by decide,
      fun q hq => by simp at hq; subst hq; decide, ?_⟩
    have hm : Lyt.memWord j < 2 ^ 32 := by simp only [WasmLayout.memWord]; omega
    have hglj : Lyt.gLen (Lyt.memWord j) < 2 ^ 32 :=
      hgLen (Lyt.memWord j) (by simp only [WasmLayout.memWord]; omega)
    have hgrow := emitGrowToWord_binWf (wordIdxLoc := 0) (curLoc := 2) (needLoc := 3) (wantLoc := 4)
      hm (by decide) (by decide) (by decide) (by decide)
    apply InstrsBinWf_append (frozenGuard_binWf Lyt j)
    simp [InstrsBinWf, Instr.BinWf, MemArg.BinWf, hglj, hm, hgrow]
  · -- mkFnLd32
    simp only [WasmLayout.mkFnLd32]
    refine ⟨by simp [WasmLayout.tyI64ToI64]; omega, by decide,
      fun q hq => by simp at hq; subst hq; decide, ?_⟩
    have hm : Lyt.memWord j < 2 ^ 32 := by simp only [WasmLayout.memWord]; omega
    simp [InstrsBinWf, Instr.BinWf, MemArg.BinWf,
      hgLen (Lyt.memWord j) (by simp only [WasmLayout.memWord]; omega), hm]
  · -- mkFnSt32
    simp only [WasmLayout.mkFnSt32]
    refine ⟨by simp [WasmLayout.tyVoid], by decide,
      fun q hq => by simp at hq; subst hq; decide, ?_⟩
    have hm : Lyt.memWord j < 2 ^ 32 := by simp only [WasmLayout.memWord]; omega
    have hglj : Lyt.gLen (Lyt.memWord j) < 2 ^ 32 :=
      hgLen (Lyt.memWord j) (by simp only [WasmLayout.memWord]; omega)
    have hgrow := emitGrowToWord_binWf (wordIdxLoc := 2) (curLoc := 3) (needLoc := 4) (wantLoc := 5)
      hm (by decide) (by decide) (by decide) (by decide)
    apply InstrsBinWf_append (frozenGuard_binWf Lyt j)
    simp [InstrsBinWf, Instr.BinWf, MemArg.BinWf, hglj, hm, hgrow]
  · -- mkFnLd32h
    simp only [WasmLayout.mkFnLd32h]
    refine ⟨by simp [WasmLayout.tyI64I32ToI64]; omega, by decide, (fun _ h => nomatch h), ?_⟩
    have hm : Lyt.memWord j < 2 ^ 32 := by simp only [WasmLayout.memWord]; omega
    simp [InstrsBinWf, Instr.BinWf, MemArg.BinWf,
      hgLen (Lyt.memWord j) (by simp only [WasmLayout.memWord]; omega), hm]
  · -- mkFnLd64t
    simp only [WasmLayout.mkFnLd64t]
    refine ⟨by simp [WasmLayout.tyI64I64ToI64]; omega, by decide, (fun _ h => nomatch h), ?_⟩
    have ht := htier j hj
    simp [WasmLayout.fnLd64, WasmLayout.wordFnBase, InstrsBinWf, Instr.BinWf]
    omega
  · -- mkFnSt64t
    simp only [WasmLayout.mkFnSt64t]
    refine ⟨by simp [WasmLayout.tyVoid], by decide, (fun _ h => nomatch h), ?_⟩
    have ht := htier j hj
    simp [WasmLayout.fnSt64, WasmLayout.wordFnBase, InstrsBinWf, Instr.BinWf]
    omega
  · -- mkFnLd32t
    simp only [WasmLayout.mkFnLd32t]
    refine ⟨by simp [WasmLayout.tyI64I64ToI64]; omega, by decide, (fun _ h => nomatch h), ?_⟩
    have ht := htier j hj
    simp [WasmLayout.fnLd32, WasmLayout.wordFnBase, InstrsBinWf, Instr.BinWf]
    omega
  · -- mkFnSt32t
    simp only [WasmLayout.mkFnSt32t]
    refine ⟨by simp [WasmLayout.tyVoid], by decide, (fun _ h => nomatch h), ?_⟩
    have ht := htier j hj
    simp [WasmLayout.fnSt32, WasmLayout.wordFnBase, InstrsBinWf, Instr.BinWf]
    omega
  · -- mkFnLd32ht
    simp only [WasmLayout.mkFnLd32ht]
    refine ⟨by simp [WasmLayout.tyI64I64I32ToI64]; omega, by decide, (fun _ h => nomatch h), ?_⟩
    have ht := htier j hj
    simp [WasmLayout.fnLd32h, WasmLayout.wordFnBase, InstrsBinWf, Instr.BinWf]
    omega
  · -- mkFnLen64t
    simp only [WasmLayout.mkFnLen64t]
    refine ⟨by simp [WasmLayout.tyI64ToI64]; omega, by decide, (fun _ h => nomatch h), ?_⟩
    have ht := htier j hj
    simp [WasmLayout.gLen, WasmLayout.memWord, InstrsBinWf, Instr.BinWf]
    omega
  · -- mkFnStackGrow
    simp only [WasmLayout.mkFnStackGrow]
    refine ⟨by simp [WasmLayout.tyVoid], by decide,
      fun q hq => by simp at hq; subst hq; decide, ?_⟩
    simp [InstrsBinWf, Instr.BinWf, WasmLayout.gStatus, hmemStack]
  · -- mkFnTrampoline
    simp only [WasmLayout.mkFnTrampoline]
    refine ⟨by simp [WasmLayout.tyVoid], by decide,
      fun q hq => by simp at hq; subst hq; decide, ?_⟩
    have hfnSG : Lyt.fnStackGrow < 2 ^ 32 := by simp [WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega
    have hgFP : Lyt.gFP < 2 ^ 32 := by simp [WasmLayout.gFP, WasmLayout.gSolLen]; omega
    have hgSP : Lyt.gSP < 2 ^ 32 := by simp [WasmLayout.gSP, WasmLayout.gSolLen]; omega
    have hgCurFn : Lyt.gCurFn < 2 ^ 32 := by simp [WasmLayout.gCurFn, WasmLayout.gSolLen]; omega
    have hgCurPC : Lyt.gCurPC < 2 ^ 32 := by simp [WasmLayout.gCurPC, WasmLayout.gSolLen]; omega
    have hgAct : Lyt.gAction < 2 ^ 32 := by simp [WasmLayout.gAction, WasmLayout.gSolLen]; omega
    simp [InstrsBinWf, Instr.BinWf, MemArg.BinWf, WasmLayout.gStatus, WasmLayout.tyVoid,
      hmemStack, hfnSG, hgFP, hgSP, hgCurFn, hgCurPC, hgAct]

/-! ## `InstrsBinWf` for compiled L expressions, conditions, statements, functions -/

private theorem compileBinOp_binWf (Lyt : WasmLayout) (op : L.BinOp) :
    (compileBinOp Lyt op).BinWf := by
  cases op <;> simp [compileBinOp, WasmLayout.fnMulhi, Instr.BinWf]

private theorem compileCmp_binWf (op : L.Cmp) : (compileCmp op).BinWf := by
  cases op <;> simp [compileCmp, Instr.BinWf]

private theorem compileExpr_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree} {p : L.Prog}
    {frozenW : List Nat} (hp : ProgWasmWf tab fnTree p) (hLyt : Lyt = layoutOf tab p frozenW)
    {nloc : Nat} (hnloc : nloc < 2 ^ 32) :
    ∀ e : L.Expr, exprWf tab nloc e = true → InstrsBinWf (compileExpr tab Lyt e) := by
  have hnbEq : Lyt.nb = tab.nb := by rw [hLyt]; rfl
  have hnwEq : Lyt.nw = tab.nw := by rw [hLyt]; rfl
  have hnresEq : Lyt.nres = tab.nres := by rw [hLyt]; rfl
  have hngEq : Lyt.ng = tab.ng := by rw [hLyt]; rfl
  have hmems := hp.memsLt
  have hglobs := hp.globsLt
  have hfns := hp.fnsLt
  have hpos8 : ∀ a, tab.dom8 a = true → tab.pos8 a < tab.nb := fun _ ha => tab.pos8_lt ha
  have hwIdx : ∀ s, tab.dom64 s = true → wordIdx tab s < tab.nw := fun s hs => by
    have ⟨h1, h2⟩ := tab.pos64_lt hs
    simp only [wordIdx]; omega
  intro e
  induction e with
  | const _ => intro _; simp [compileExpr, InstrsBinWf, Instr.BinWf]
  | var x =>
    intro h; simp only [exprWf, decide_eq_true_eq] at h
    exact ⟨Nat.lt_trans h hnloc, trivial⟩
  | bin op a b iha ihb =>
    intro h; simp only [exprWf, Bool.and_eq_true] at h
    exact InstrsBinWf_append (InstrsBinWf_append (iha h.1) (ihb h.2)) ⟨compileBinOp_binWf Lyt op, trivial⟩
  | ld8 a i ihi =>
    intro h; simp only [exprWf, Bool.and_eq_true] at h
    have := hpos8 a h.1
    refine InstrsBinWf_append (ihi h.2) ⟨?_, trivial⟩
    show Lyt.fnLd8 (tab.pos8 a) < 2 ^ 32; simp only [WasmLayout.fnLd8]; omega
  | ld64 a i ihi =>
    intro h; simp only [exprWf, Bool.and_eq_true] at h
    have := hwIdx ↑a h.1
    refine InstrsBinWf_append (ihi h.2) ⟨?_, trivial⟩
    show Lyt.fnLd64 (wordIdx tab ↑a) < 2 ^ 32; simp only [WasmLayout.fnLd64, WasmLayout.wordFnBase]; omega
  | len8 a =>
    intro h; have := hpos8 a h
    refine ⟨?_, trivial⟩
    show Lyt.gLen (tab.pos8 a) < 2 ^ 32; simp only [WasmLayout.gLen]; omega
  | len64 a =>
    intro h; have ⟨_, _⟩ := tab.pos64_lt (s := ↑a) h
    refine ⟨?_, trivial⟩
    show Lyt.gLen (tab.pos64 ↑a) < 2 ^ 32; simp only [WasmLayout.gLen]; omega
  | cmpw op a b iha ihb =>
    intro h; simp only [exprWf, Bool.and_eq_true] at h
    exact InstrsBinWf_append (InstrsBinWf_append (iha h.1) (ihb h.2)) ⟨compileCmp_binWf op, trivial, trivial⟩
  | ldc d i ihi =>
    intro h; simp only [exprWf, Bool.and_eq_true] at h
    refine InstrsBinWf_append (InstrsBinWf_append (by simp [InstrsBinWf, Instr.BinWf]) (ihi h.2)) ?_
    simp [WasmLayout.fnLdRomSlice, InstrsBinWf, Instr.BinWf]
  | glob g =>
    intro h; simp only [exprWf, decide_eq_true_eq] at h
    refine ⟨?_, trivial⟩
    show Lyt.gVar g.id < 2 ^ 32; simp only [WasmLayout.gVar]; omega
  | ld64t a t i iht ihi =>
    intro h; simp only [exprWf, Bool.and_eq_true] at h
    have := hwIdx ↑a (tab.adj64 a h.1.1).1
    refine InstrsBinWf_append (InstrsBinWf_append (iht h.1.2) (ihi h.2)) ⟨?_, trivial⟩
    show Lyt.fnLd64t (wordIdx tab ↑a) < 2 ^ 32; simp only [WasmLayout.fnLd64t, WasmLayout.wordFnBase]; omega
  | len64t a t iht =>
    intro h; simp only [exprWf, Bool.and_eq_true] at h
    have := hwIdx ↑a (tab.adj64 a h.1).1
    refine InstrsBinWf_append (iht h.2) ⟨?_, trivial⟩
    show Lyt.fnLen64t (wordIdx tab ↑a) < 2 ^ 32; simp only [WasmLayout.fnLen64t, WasmLayout.wordFnBase]; omega
  | ld8x8 s i ihi =>
    intro h; simp only [exprWf, Bool.and_eq_true] at h
    cases s with
    | arr a =>
      have := hpos8 a h.1
      refine InstrsBinWf_append (ihi h.2) ⟨?_, trivial⟩
      show Lyt.fnLd8x8 (tab.pos8 a) < 2 ^ 32; simp only [WasmLayout.fnLd8x8]; omega
    | rom d =>
      refine InstrsBinWf_append (InstrsBinWf_append (by simp [InstrsBinWf, Instr.BinWf]) (ihi h.2)) ?_
      simp [WasmLayout.fnLdRom8x8Slice, InstrsBinWf, Instr.BinWf]
  | ld32t a t i iht ihi =>
    intro h; simp only [exprWf, Bool.and_eq_true] at h
    have := hwIdx ↑a (tier32Dom_dom0 h.1.1)
    refine InstrsBinWf_append (InstrsBinWf_append (iht h.1.2) (ihi h.2)) ⟨?_, trivial⟩
    show Lyt.fnLd32t (wordIdx tab ↑a) < 2 ^ 32; simp only [WasmLayout.fnLd32t, WasmLayout.wordFnBase]; omega
  | ld32h a t i hi iht ihi =>
    intro h; simp only [exprWf, Bool.and_eq_true] at h
    have := hwIdx ↑a (tab.adj64 a h.1.1).1
    refine InstrsBinWf_append (InstrsBinWf_append (iht h.1.2) (ihi h.2)) ⟨trivial, ?_, trivial⟩
    show Lyt.fnLd32ht (wordIdx tab ↑a) < 2 ^ 32; simp only [WasmLayout.fnLd32ht, WasmLayout.wordFnBase]; omega

private theorem compileCond_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree} {p : L.Prog}
    {frozenW : List Nat} (hp : ProgWasmWf tab fnTree p) (hLyt : Lyt = layoutOf tab p frozenW)
    {nloc : Nat} (hnloc : nloc < 2 ^ 32) :
    ∀ c : L.Cond, condWf tab nloc c = true → InstrsBinWf (compileCond tab Lyt c) := by
  intro c
  induction c with
  | cmp op a b =>
    intro h; simp only [condWf, Bool.and_eq_true] at h
    exact InstrsBinWf_append (InstrsBinWf_append
      (compileExpr_binWf hp hLyt hnloc a h.1) (compileExpr_binWf hp hLyt hnloc b h.2))
      ⟨compileCmp_binWf op, trivial⟩
  | and p q ihp ihq =>
    intro h; simp only [condWf, Bool.and_eq_true] at h
    exact InstrsBinWf_append (ihp h.1) ⟨⟨ihq h.2, by simp [InstrsBinWf, Instr.BinWf]⟩, trivial⟩
  | or p q ihp ihq =>
    intro h; simp only [condWf, Bool.and_eq_true] at h
    exact InstrsBinWf_append (ihp h.1) ⟨⟨by simp [InstrsBinWf, Instr.BinWf], ihq h.2⟩, trivial⟩
  | not p ihp =>
    intro h; exact InstrsBinWf_append (ihp h) (by simp [InstrsBinWf, Instr.BinWf])

private theorem zeroResFrom_binWf (Lyt : WasmLayout) (hgl : Lyt.totalGlobals < 2 ^ 32) (k : Nat) :
    InstrsBinWf (zeroResFrom Lyt k) := by
  unfold zeroResFrom
  apply InstrsBinWf_flatMap
  intro j hj
  simp only [List.mem_range] at hj
  refine ⟨trivial, ?_, trivial⟩
  show Lyt.gRes (k + j) < 2 ^ 32
  simp only [WasmLayout.gRes, WasmLayout.totalGlobals, WasmLayout.gSolLen] at hgl ⊢
  omega

private theorem emitWArrTier_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree} {p : L.Prog}
    {frozenW : List Nat} (hp : ProgWasmWf tab fnTree p) (hLyt : Lyt = layoutOf tab p frozenW)
    {nloc : Nat} (hnloc : nloc < 2 ^ 32) (w : L.WArr) (hw : warrWf tab nloc w = true) :
    InstrsBinWf (emitWArrTier tab Lyt w) := by
  cases w with
  | plain _ => simp [emitWArrTier, InstrsBinWf, Instr.BinWf]
  | tier _ t =>
    simp only [warrWf, Bool.and_eq_true] at hw
    exact compileExpr_binWf hp hLyt hnloc t hw.2

private theorem emitWArrLen_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree} {p : L.Prog}
    {frozenW : List Nat} (hp : ProgWasmWf tab fnTree p) (hLyt : Lyt = layoutOf tab p frozenW)
    {nloc : Nat} (w : L.WArr) (hw : warrWf tab nloc w = true) {tierLoc : Nat} (ht : tierLoc < 2 ^ 32) :
    InstrsBinWf (emitWArrLen tab Lyt w tierLoc) := by
  have hnbEq : Lyt.nb = tab.nb := by rw [hLyt]; rfl
  have hnwEq : Lyt.nw = tab.nw := by rw [hLyt]; rfl
  have hnresEq : Lyt.nres = tab.nres := by rw [hLyt]; rfl
  have hngEq : Lyt.ng = tab.ng := by rw [hLyt]; rfl
  have hglobs := hp.globsLt; have hfns := hp.fnsLt
  cases w with
  | plain a =>
    have ⟨_, _⟩ := tab.pos64_lt (s := ↑a) hw
    refine ⟨?_, trivial⟩
    show Lyt.gLen (tab.pos64 ↑a) < 2 ^ 32; simp only [WasmLayout.gLen]; omega
  | tier a _ =>
    simp only [warrWf, Bool.and_eq_true] at hw
    have ⟨h1, h2⟩ := tab.pos64_lt (tab.adj64 a hw.1).1
    refine ⟨ht, ?_, trivial⟩
    show Lyt.fnLen64t (wordIdx tab ↑a) < 2 ^ 32
    simp only [WasmLayout.fnLen64t, WasmLayout.wordFnBase, wordIdx]; omega

private theorem emitWArrLd_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree} {p : L.Prog}
    {frozenW : List Nat} (hp : ProgWasmWf tab fnTree p) (hLyt : Lyt = layoutOf tab p frozenW)
    {nloc : Nat} (w : L.WArr) (hw : warrWf tab nloc w = true) {tierLoc : Nat} (ht : tierLoc < 2 ^ 32)
    {idxI : List Instr} (hi : InstrsBinWf idxI) :
    InstrsBinWf (emitWArrLd tab Lyt w tierLoc idxI) := by
  have hnbEq : Lyt.nb = tab.nb := by rw [hLyt]; rfl
  have hnwEq : Lyt.nw = tab.nw := by rw [hLyt]; rfl
  have hfns := hp.fnsLt
  cases w with
  | plain a =>
    have ⟨h1, h2⟩ := tab.pos64_lt (s := ↑a) hw
    refine InstrsBinWf_append hi ⟨?_, trivial⟩
    show Lyt.fnLd64 (wordIdx tab ↑a) < 2 ^ 32
    simp only [WasmLayout.fnLd64, WasmLayout.wordFnBase, wordIdx]; omega
  | tier a _ =>
    simp only [warrWf, Bool.and_eq_true] at hw
    have ⟨h1, h2⟩ := tab.pos64_lt (tab.adj64 a hw.1).1
    refine InstrsBinWf_append (InstrsBinWf_append ⟨ht, trivial⟩ hi) ⟨?_, trivial⟩
    show Lyt.fnLd64t (wordIdx tab ↑a) < 2 ^ 32
    simp only [WasmLayout.fnLd64t, WasmLayout.wordFnBase, wordIdx]; omega

private theorem emitWArrSt_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree} {p : L.Prog}
    {frozenW : List Nat} (hp : ProgWasmWf tab fnTree p) (hLyt : Lyt = layoutOf tab p frozenW)
    {nloc : Nat} (w : L.WArr) (hw : warrWf tab nloc w = true) {tierLoc : Nat} (ht : tierLoc < 2 ^ 32)
    {idxI valI : List Instr} (hi : InstrsBinWf idxI) (hv : InstrsBinWf valI) :
    InstrsBinWf (emitWArrSt tab Lyt w tierLoc idxI valI) := by
  have hnbEq : Lyt.nb = tab.nb := by rw [hLyt]; rfl
  have hnwEq : Lyt.nw = tab.nw := by rw [hLyt]; rfl
  have hfns := hp.fnsLt
  cases w with
  | plain a =>
    have ⟨h1, h2⟩ := tab.pos64_lt (s := ↑a) hw
    refine InstrsBinWf_append (InstrsBinWf_append hi hv) ⟨?_, trivial⟩
    show Lyt.fnSt64 (wordIdx tab ↑a) < 2 ^ 32
    simp only [WasmLayout.fnSt64, WasmLayout.wordFnBase, wordIdx]; omega
  | tier a _ =>
    simp only [warrWf, Bool.and_eq_true] at hw
    have ⟨h1, h2⟩ := tab.pos64_lt (tab.adj64 a hw.1).1
    refine InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append ⟨ht, trivial⟩ hi) hv) ⟨?_, trivial⟩
    show Lyt.fnSt64t (wordIdx tab ↑a) < 2 ^ 32
    simp only [WasmLayout.fnSt64t, WasmLayout.wordFnBase, wordIdx]; omega

private theorem emitBSrcLen_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree} {p : L.Prog}
    {frozenW : List Nat} (hp : ProgWasmWf tab fnTree p) (hLyt : Lyt = layoutOf tab p frozenW)
    (s : L.BSrc) (hs : bsrcWf tab s = true) :
    InstrsBinWf (emitBSrcLen tab Lyt s) := by
  have hnbEq : Lyt.nb = tab.nb := by rw [hLyt]; rfl
  have hnwEq : Lyt.nw = tab.nw := by rw [hLyt]; rfl
  have hnresEq : Lyt.nres = tab.nres := by rw [hLyt]; rfl
  have hngEq : Lyt.ng = tab.ng := by rw [hLyt]; rfl
  have hglobs := hp.globsLt
  cases s with
  | arr a =>
    have := tab.pos8_lt hs
    refine ⟨?_, trivial⟩
    show Lyt.gLen (tab.pos8 a) < 2 ^ 32; simp only [WasmLayout.gLen]; omega
  | rom _ => simp [emitBSrcLen, InstrsBinWf, Instr.BinWf]

private theorem emitBSrcLd_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree} {p : L.Prog}
    {frozenW : List Nat} (hp : ProgWasmWf tab fnTree p) (_hLyt : Lyt = layoutOf tab p frozenW)
    (s : L.BSrc) (hs : bsrcWf tab s = true) {idxI : List Instr} (hi : InstrsBinWf idxI) :
    InstrsBinWf (emitBSrcLd tab Lyt s idxI) := by
  have hfns := hp.fnsLt
  cases s with
  | arr a =>
    have := tab.pos8_lt hs
    refine InstrsBinWf_append hi ⟨?_, trivial⟩
    show Lyt.fnLd8 (tab.pos8 a) < 2 ^ 32; simp only [WasmLayout.fnLd8]; omega
  | rom _ =>
    refine InstrsBinWf_append (InstrsBinWf_append (by simp [InstrsBinWf, Instr.BinWf]) hi)
      (by simp [WasmLayout.fnLdRomSlice, InstrsBinWf, Instr.BinWf])

private theorem emitSliceCheck_binWf {a b c : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) :
    InstrsBinWf (emitSliceCheck a b c) := by
  simp [emitSliceCheck, InstrsBinWf, Instr.BinWf, ha, hb, hc]

private theorem mem_fst_of_mem_zipIdx {α : Type} :
    ∀ (xs : List α) (n : Nat) (x : α) (i : Nat), (x, i) ∈ xs.zipIdx n → x ∈ xs
  | [], _, _, _, h => by simp at h
  | y :: ys, n, x, i, h => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_fst_of_mem_zipIdx ys (n + 1) x i htl)

private theorem compileStmt_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree} {p : L.Prog}
    {frozenW : List Nat} (hp : ProgWasmWf tab fnTree p) (hLyt : Lyt = layoutOf tab p frozenW)
    {nloc : Nat} (hnloc : nloc + 6 < 2 ^ 32) :
    ∀ (s : L.Stmt) (brkDepth : Option Nat),
      stmtWf tab fnTree (progParamArity p) nloc s = true →
      brkDepth.getD 0 + (encodeInstrs (compileStmt tab Lyt fnTree nloc brkDepth s)).length < 2 ^ 32 →
      InstrsBinWf (compileStmt tab Lyt fnTree nloc brkDepth s) := by
  have hnbEq : Lyt.nb = tab.nb := by rw [hLyt]; rfl
  have hnwEq : Lyt.nw = tab.nw := by rw [hLyt]; rfl
  have hnresEq : Lyt.nres = tab.nres := by rw [hLyt]; rfl
  have hngEq : Lyt.ng = tab.ng := by rw [hLyt]; rfl
  have hglobs := hp.globsLt; have hfns := hp.fnsLt
  have htotG : Lyt.totalGlobals < 2 ^ 32 := by
    simp only [WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
  have hnl : nloc < 2 ^ 32 := by omega
  intro s
  induction s with
  | skip => intro _ _ _; trivial
  | set x e =>
    intro _ hw _; simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact InstrsBinWf_append (compileExpr_binWf hp hLyt hnl e hw.2) ⟨Nat.lt_trans hw.1 hnl, trivial⟩
  | st8 a i e =>
    intro _ hw _; simp only [stmtWf, Bool.and_eq_true] at hw
    have := tab.pos8_lt hw.1.1
    refine InstrsBinWf_append (InstrsBinWf_append
      (compileExpr_binWf hp hLyt hnl i hw.1.2) (compileExpr_binWf hp hLyt hnl e hw.2)) ⟨?_, trivial⟩
    show Lyt.fnSt8 (tab.pos8 a) < 2 ^ 32; simp only [WasmLayout.fnSt8]; omega
  | st64 a i e =>
    intro _ hw _; simp only [stmtWf, Bool.and_eq_true] at hw
    have ⟨h1, h2⟩ := tab.pos64_lt (s := ↑a) hw.1.1
    refine InstrsBinWf_append (InstrsBinWf_append
      (compileExpr_binWf hp hLyt hnl i hw.1.2) (compileExpr_binWf hp hLyt hnl e hw.2)) ⟨?_, trivial⟩
    show Lyt.fnSt64 (wordIdx tab ↑a) < 2 ^ 32; simp only [WasmLayout.fnSt64, WasmLayout.wordFnBase, wordIdx]; omega
  | st64t a t i e =>
    intro _ hw _; simp only [stmtWf, Bool.and_eq_true] at hw
    have ⟨h1, h2⟩ := tab.pos64_lt (tab.adj64 a hw.1.1.1).1
    refine InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append
      (compileExpr_binWf hp hLyt hnl t hw.1.1.2) (compileExpr_binWf hp hLyt hnl i hw.1.2))
      (compileExpr_binWf hp hLyt hnl e hw.2)) ⟨?_, trivial⟩
    show Lyt.fnSt64t (wordIdx tab ↑a) < 2 ^ 32; simp only [WasmLayout.fnSt64t, WasmLayout.wordFnBase, wordIdx]; omega
  | st32t a t i e =>
    intro _ hw _; simp only [stmtWf, Bool.and_eq_true] at hw
    have ⟨h1, h2⟩ := tab.pos64_lt (tier32Dom_dom0 hw.1.1.1)
    refine InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append
      (compileExpr_binWf hp hLyt hnl t hw.1.1.2) (compileExpr_binWf hp hLyt hnl i hw.1.2))
      (compileExpr_binWf hp hLyt hnl e hw.2)) ⟨?_, trivial⟩
    show Lyt.fnSt32t (wordIdx tab ↑a) < 2 ^ 32; simp only [WasmLayout.fnSt32t, WasmLayout.wordFnBase, wordIdx]; omega
  | gset g e =>
    intro _ hw _; simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hw
    refine InstrsBinWf_append (compileExpr_binWf hp hLyt hnl e hw.2) ⟨?_, trivial⟩
    show Lyt.gVar g.id < 2 ^ 32; simp only [WasmLayout.gVar]; omega
  | seq s t ihs iht =>
    intro bd hw hlen
    simp only [stmtWf, Bool.and_eq_true] at hw
    simp only [compileStmt, encodeInstrs_append, List.length_append] at hlen ⊢
    exact InstrsBinWf_append (ihs bd hw.1 (by omega)) (iht bd hw.2 (by omega))
  | ite c s t ihs iht =>
    intro bd hw hlen
    simp only [stmtWf, Bool.and_eq_true] at hw
    simp only [compileStmt, encodeInstrs_append, encodeInstrs, encodeInstr, List.length_append] at hlen
    have hts : (bd.map (· + 1)).getD 0 + (encodeInstrs (compileStmt tab Lyt fnTree nloc (bd.map (· + 1)) s)).length < 2 ^ 32 := by
      split at hlen
      · simp only [encodeBlockType, List.length_append, List.length_cons, List.length_nil] at hlen
        cases bd <;> simp at hlen ⊢ <;> omega
      · simp only [encodeBlockType, List.length_append, List.length_cons, List.length_nil] at hlen
        cases bd <;> simp at hlen ⊢ <;> omega
    have htt : (bd.map (· + 1)).getD 0 + (encodeInstrs (compileStmt tab Lyt fnTree nloc (bd.map (· + 1)) t)).length < 2 ^ 32 := by
      split at hlen
      · rename_i he
        have htNil : compileStmt tab Lyt fnTree nloc (bd.map (· + 1)) t = [] := List.isEmpty_iff.mp he
        simp only [encodeBlockType, List.length_append, List.length_cons, List.length_nil] at hlen
        rw [htNil]; simp only [encodeInstrs, List.length_nil]
        cases bd <;> simp at hlen ⊢ <;> omega
      · simp only [encodeBlockType, List.length_append, List.length_cons, List.length_nil] at hlen
        cases bd <;> simp at hlen ⊢ <;> omega
    exact InstrsBinWf_append (compileCond_binWf hp hLyt hnl c hw.1.1)
      ⟨⟨ihs _ hw.1.2 hts, iht _ hw.2 htt⟩, trivial⟩
  | «while» c s ihs =>
    intro bd hw hlen
    simp only [stmtWf, Bool.and_eq_true] at hw
    simp only [compileStmt] at hlen ⊢
    have hbs : (some 1).getD 0 + (encodeInstrs (compileStmt tab Lyt fnTree nloc (some 1) s)).length < 2 ^ 32 := by
      simp only [encodeInstrs, encodeInstr, encodeBlockType, encodeInstrs_append, List.length_append,
        List.length_cons, List.length_nil, Option.getD_some] at hlen ⊢
      omega
    refine ⟨⟨InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append
      (compileCond_binWf hp hLyt hnl c hw.1)
      (by simp [InstrsBinWf, Instr.BinWf]))
      (ihs (some 1) hw.2 hbs))
      (by simp [WasmLayout.gFuel, WasmLayout.gStatus, InstrsBinWf, Instr.BinWf]),
      trivial⟩, trivial⟩
  | brk =>
    intro bd _ hlen
    cases bd with
    | none =>
      exact InstrsBinWf_append (zeroResFrom_binWf Lyt htotG 0) (by simp [InstrsBinWf, Instr.BinWf])
    | some d =>
      simp only [Option.getD_some] at hlen
      exact ⟨by show d < 2 ^ 32; omega, trivial⟩
  | ret es =>
    intro _ hw _
    simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
    refine InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append
      (InstrsBinWf_flatMap fun e he => compileExpr_binWf hp hLyt hnl e (hw.2 e he))
      (InstrsBinWf_replicate trivial))
      (InstrsBinWf_map fun i hi => by
        simp only [List.mem_reverse, List.mem_range] at hi
        show Lyt.gRes i < 2 ^ 32; simp only [WasmLayout.gRes]; omega))
      (zeroResFrom_binWf Lyt htotG _))
      (by simp [InstrsBinWf, Instr.BinWf])
  | abort e =>
    intro _ hw _
    exact InstrsBinWf_append (compileExpr_binWf hp hLyt hnl e hw)
      (by simp [WasmLayout.gErrcode, WasmLayout.gStatus, InstrsBinWf, Instr.BinWf])
  | call xs f args =>
    intro _ hw _
    simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
    obtain ⟨⟨⟨hxsLen, hxsLoc⟩, hargs⟩, hfind⟩ := hw
    simp only [compileStmt]
    cases hf : fnTree.find (L.nameCode f) with
    | none => rw [hf] at hfind; cases hfind
    | some idx =>
      have ⟨_, hget, _, _⟩ := fnTree_find_spec hp.treeEq hf
      have hidxLt : idx < p.length := (List.getElem?_eq_some_iff.mp hget).1
      refine InstrsBinWf_append (InstrsBinWf_append
        (InstrsBinWf_flatMap fun e he => compileExpr_binWf hp hLyt hnl e (hargs e he))
        ?_)
        (InstrsBinWf_flatMap fun (x, i) hxi => by
          have hxMem : x ∈ xs := mem_fst_of_mem_zipIdx xs 0 x i hxi
          have hxLt : x < nloc := hxsLoc x hxMem
          split
          · refine ⟨?_, Nat.lt_trans hxLt hnl, trivial⟩
            show Lyt.gRes i < 2 ^ 32; simp only [WasmLayout.gRes]; omega
          · exact ⟨trivial, Nat.lt_trans hxLt hnl, trivial⟩)
      simp only [InstrsBinWf, Instr.BinWf, WasmLayout.gFuel, WasmLayout.gStatus,
        WasmLayout.fnOfL, WasmLayout.helperCount, WasmLayout.wordFnBase]
      refine ⟨by decide, trivial, ⟨⟨trivial, by decide, trivial, trivial⟩, trivial⟩,
        by decide, trivial, trivial, by decide, by omega, by decide, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩
  | copy64 d di s si n =>
    intro _ hw _
    simp only [stmtWf, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨⟨hwd, hwdi⟩, hws⟩, hwsi⟩, hwn⟩ := hw
    simp only [compileStmt]
    refine InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append
      (InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append
      (InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append
        (emitWArrTier_binWf hp hLyt hnl d hwd)
        (compileExpr_binWf hp hLyt hnl di hwdi))
        (emitWArrTier_binWf hp hLyt hnl s hws))
        (compileExpr_binWf hp hLyt hnl si hwsi))
        (compileExpr_binWf hp hLyt hnl n hwn))
        (by simp only [InstrsBinWf, Instr.BinWf]; refine ⟨by omega, by omega, by omega, by omega, by omega, trivial⟩))
        (emitWArrLen_binWf hp hLyt d hwd (by omega)))
        (by simp only [InstrsBinWf, Instr.BinWf]; exact ⟨by omega, trivial⟩))
        (emitSliceCheck_binWf (by omega) (by omega) (by omega)))
        (emitWArrLen_binWf hp hLyt s hws (by omega)))
        (by simp only [InstrsBinWf, Instr.BinWf]; exact ⟨by omega, trivial⟩))
        (emitSliceCheck_binWf (by omega) (by omega) (by omega)))
      ⟨trivial, by show nloc + 5 < 2 ^ 32; omega, ⟨InstrsBinWf_append (InstrsBinWf_append
        (by simp only [InstrsBinWf, Instr.BinWf]; refine ⟨by omega, by omega, trivial, by decide, trivial⟩)
        (emitWArrSt_binWf hp hLyt d hwd (by omega)
          (by simp only [InstrsBinWf, Instr.BinWf]; refine ⟨by omega, by omega, trivial, trivial⟩)
          (emitWArrLd_binWf hp hLyt s hws (by omega) (by simp only [InstrsBinWf, Instr.BinWf]; refine ⟨by omega, by omega, trivial, trivial⟩))))
        (by simp only [InstrsBinWf, Instr.BinWf]; refine ⟨by omega, trivial, trivial, by omega, by decide, trivial⟩),
        trivial⟩, trivial⟩
  | copy8w d di s si n =>
    intro _ hw _
    simp only [stmtWf, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨⟨hwd, hwdi⟩, hws⟩, hwsi⟩, hwn⟩ := hw
    simp only [compileStmt]
    refine InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append
      (InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append
      (InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append
        (emitWArrTier_binWf hp hLyt hnl d hwd)
        (compileExpr_binWf hp hLyt hnl di hwdi))
        (compileExpr_binWf hp hLyt hnl si hwsi))
        (compileExpr_binWf hp hLyt hnl n hwn))
        (by simp only [InstrsBinWf, Instr.BinWf]; refine ⟨by omega, by omega, by omega, by omega, trivial⟩))
        (emitWArrLen_binWf hp hLyt d hwd (by omega)))
        (by simp only [InstrsBinWf, Instr.BinWf]; exact ⟨by omega, trivial⟩))
        (emitSliceCheck_binWf (by omega) (by omega) (by omega)))
        (emitBSrcLen_binWf hp hLyt s hws))
        (by simp only [InstrsBinWf, Instr.BinWf]; exact ⟨by omega, trivial⟩))
        (emitSliceCheck_binWf (by omega) (by omega) (by omega)))
      ⟨trivial, by show nloc + 4 < 2 ^ 32; omega, ⟨InstrsBinWf_append (InstrsBinWf_append
        (by simp only [InstrsBinWf, Instr.BinWf]; refine ⟨by omega, by omega, trivial, by decide, trivial⟩)
        (emitWArrSt_binWf hp hLyt d hwd (by omega)
          (by simp only [InstrsBinWf, Instr.BinWf]; refine ⟨by omega, by omega, trivial, trivial⟩)
          (emitBSrcLd_binWf hp hLyt s hws (by simp only [InstrsBinWf, Instr.BinWf]; refine ⟨by omega, by omega, trivial, trivial⟩))))
        (by simp only [InstrsBinWf, Instr.BinWf]; refine ⟨by omega, trivial, trivial, by omega, by decide, trivial⟩),
        trivial⟩, trivial⟩
  | scan8 x s i e c =>
    intro _ hw _
    simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨⟨hx, hws⟩, hwi⟩, hwe⟩, _⟩, _⟩ := hw
    simp only [compileStmt]
    refine InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append
      (InstrsBinWf_append
        (compileExpr_binWf hp hLyt hnl i hwi)
        (compileExpr_binWf hp hLyt hnl e hwe))
        (by simp only [InstrsBinWf, Instr.BinWf]; refine ⟨by omega, by omega, trivial⟩))
        (emitBSrcLen_binWf hp hLyt s hws))
        (by simp only [InstrsBinWf, Instr.BinWf]; exact ⟨by omega, trivial⟩))
      ⟨by show nloc < 2 ^ 32; omega, by show nloc + 1 < 2 ^ 32; omega, trivial, ⟨⟨trivial, trivial⟩, trivial⟩,
       by show nloc + 1 < 2 ^ 32; omega, by show nloc + 2 < 2 ^ 32; omega, trivial, ⟨⟨trivial, trivial⟩, trivial⟩,
       ⟨InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append
          (by simp only [InstrsBinWf, Instr.BinWf]; refine ⟨by omega, by omega, trivial, by decide, trivial⟩)
          ⟨trivial, trivial, trivial⟩)
          (emitBSrcLd_binWf hp hLyt s hws (by simp only [InstrsBinWf, Instr.BinWf]; exact ⟨by omega, trivial⟩)))
          (by simp only [InstrsBinWf, Instr.BinWf, WasmLayout.fnLdRomSlice]; refine ⟨by decide, trivial, trivial, by decide, by omega, trivial, trivial, by omega, by decide, trivial⟩),
         trivial⟩,
       by show nloc < 2 ^ 32; omega, Nat.lt_trans hx hnl, trivial⟩

/-! ## `InstrsBinWf` for iterative CFG lowering (`compileCfgFn`) -/

private def CfgBlockBinWf (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (nloc : Nat) : CfgBlock → Prop
  | .atom s _ _ => stmtWf tab fnTree (progParamArity p) nloc s = true
  | .branch c _ _ => condWf tab nloc c = true
  | .whileTick _ => True
  | .call _ _ args _ => args.all (exprWf tab nloc) = true ∧ args.length < 2 ^ 32
  | .recv xs _ => xs.length ≤ tab.nres ∧ xs.all (fun x => decide (x < nloc)) = true
  | .exit => True

private theorem lowerStmtToCfg_blocks_binWf {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog}
    (hp : ProgWasmWf tab fnTree p) (directRank : Array Nat) (nloc : Nat) :
    ∀ (s : L.Stmt) (nextPC : Nat) (brkPC : Option Nat) (blocks : Array CfgBlock),
      (∀ b ∈ blocks.toList, CfgBlockBinWf tab fnTree p nloc b) →
      stmtWf tab fnTree (progParamArity p) nloc s = true →
      ∀ b ∈ (lowerStmtToCfg fnTree (progNLocals p) directRank nextPC brkPC s blocks).2.toList,
        CfgBlockBinWf tab fnTree p nloc b := by
  intro s
  have hpush : ∀ (bs : Array CfgBlock) (blk : CfgBlock),
      (∀ b ∈ bs.toList, CfgBlockBinWf tab fnTree p nloc b) →
      CfgBlockBinWf tab fnTree p nloc blk →
      ∀ b ∈ (bs.push blk).toList, CfgBlockBinWf tab fnTree p nloc b := by
    intro bs blk hbs hblk b hb
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hbs b hb
    · exact hblk
  induction s with
  | seq s1 s2 ih1 ih2 =>
    intro nextPC brkPC blocks hbs hwf
    unfold lowerStmtToCfg; split
    · exact hpush blocks _ hbs hwf
    · simp only [stmtWf, Bool.and_eq_true] at hwf
      exact ih1 _ brkPC _ (ih2 nextPC brkPC blocks hbs hwf.2) hwf.1
  | ite c s1 s2 ih1 ih2 =>
    intro nextPC brkPC blocks hbs hwf
    unfold lowerStmtToCfg; split
    · exact hpush blocks _ hbs hwf
    · simp only [stmtWf, Bool.and_eq_true] at hwf
      exact hpush _ _ (ih2 nextPC brkPC _ (ih1 nextPC brkPC blocks hbs hwf.1.2) hwf.2) hwf.1.1
  | «while» c body ih =>
    intro nextPC brkPC blocks hbs hwf
    unfold lowerStmtToCfg; split
    · exact hpush blocks _ hbs hwf
    · simp only [stmtWf, Bool.and_eq_true] at hwf
      have hbs0 : ∀ b ∈ (blocks.push .exit).toList, CfgBlockBinWf tab fnTree p nloc b :=
        hpush blocks .exit hbs trivial
      have hbs1 : ∀ b ∈ ((blocks.push .exit).push (.whileTick blocks.size)).toList,
          CfgBlockBinWf tab fnTree p nloc b :=
        hpush (blocks.push .exit) (.whileTick blocks.size) hbs0 trivial
      have hbs2 := ih (blocks.push .exit).size (some nextPC)
        ((blocks.push .exit).push (.whileTick blocks.size)) hbs1 hwf.2
      intro b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      rw [Array.getElem_toList] at *
      have hi' : i < (lowerStmtToCfg fnTree (progNLocals p) directRank (blocks.push .exit).size (some nextPC) body
          ((blocks.push .exit).push (.whileTick blocks.size))).2.size := by simpa using hi
      by_cases heq : i = blocks.size
      · subst heq
        simp only [Array.setIfInBounds, hi', ↓reduceDIte, Array.getElem_set_self]
        exact hwf.1
      · simp only [Array.setIfInBounds]
        split
        · rw [Array.getElem_set_ne _ hi' (Ne.symm heq)]
          exact hbs2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi'))
        · exact hbs2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi'))
  | call xs f args =>
    intro nextPC brkPC blocks hbs hwf
    unfold lowerStmtToCfg; split
    · exact hpush blocks _ hbs hwf
    · have hwf0 := hwf
      simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      cases hf : fnTree.find (L.nameCode f) with
      | none =>
        simp only [hf]
        exact hpush blocks (.atom (.call xs f args) nextPC brkPC) hbs hwf0
      | some idx =>
        simp only [hf]
        obtain ⟨fd, hget, _, hmemP⟩ := fnTree_find_spec hp.treeEq hf
        have har : (progParamArity p)[idx]? = some fd.nparams := by simp [progParamArity, hget]
        have hlen : args.length = fd.nparams := by
          have h2 := hwf.2
          simp only [hf, har, beq_iff_eq, Option.some.injEq] at h2; exact h2.symm
        have hmp := progMaxParams_ge_mem hmemP
        have hmpLt := hp.maxParamsLt
        have hbs1 : ∀ b ∈ (blocks.push (.recv xs nextPC)).toList, CfgBlockBinWf tab fnTree p nloc b :=
          hpush blocks (.recv xs nextPC) hbs ⟨hwf.1.1.1, hwf.1.1.2⟩
        exact hpush (blocks.push (.recv xs nextPC))
          (.call idx ((progNLocals p).getD idx 0) args blocks.size) hbs1 ⟨hwf.1.2, by omega⟩
  | _ =>
    intro nextPC brkPC blocks hbs hwf
    unfold lowerStmtToCfg; split <;> exact hpush blocks _ hbs hwf

private theorem emitLoadLocals_binWf (Lyt : WasmLayout) {fpBytesLoc count : Nat}
    (hgfp : Lyt.gFP < 2 ^ 32) (hmem : Lyt.memStack < 2 ^ 32)
    (hfp : fpBytesLoc < 2 ^ 32) (hcnt : count < 2 ^ 32) :
    InstrsBinWf (emitLoadLocals Lyt fpBytesLoc count) := by
  unfold emitLoadLocals; split
  · trivial
  · refine InstrsBinWf_append (by simp [InstrsBinWf, Instr.BinWf, hgfp, hfp])
      (InstrsBinWf_flatMap fun k hk => by
        simp only [List.mem_range] at hk
        simp only [InstrsBinWf, Instr.BinWf, MemArg.BinWf]
        exact ⟨hfp, ⟨by decide, hmem, by omega⟩, by omega, trivial⟩)

private theorem emitSpillLocals_binWf (Lyt : WasmLayout) {fpBytesLoc count : Nat}
    (hgfp : Lyt.gFP < 2 ^ 32) (hmem : Lyt.memStack < 2 ^ 32)
    (hfp : fpBytesLoc < 2 ^ 32) (hcnt : count < 2 ^ 32) :
    InstrsBinWf (emitSpillLocals Lyt fpBytesLoc count) := by
  unfold emitSpillLocals; split
  · trivial
  · refine InstrsBinWf_append (by simp [InstrsBinWf, Instr.BinWf, hgfp, hfp])
      (InstrsBinWf_flatMap fun k hk => by
        simp only [List.mem_range] at hk
        simp only [InstrsBinWf, Instr.BinWf, MemArg.BinWf]
        exact ⟨hfp, by omega, ⟨by decide, hmem, by omega⟩, trivial⟩)

private theorem compileCfgBlock_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {frozenW : List Nat}
    (hp : ProgWasmWf tab fnTree p) (hLyt : Lyt = layoutOf tab p frozenW)
    {selfIdx nloc depth : Nat} (hnloc : nloc + 7 < 2 ^ 32) (hdepth : depth + 1 < 2 ^ 32)
    (blk : CfgBlock) (hblk : CfgBlockBinWf tab fnTree p nloc blk)
    (hlen : (encodeInstrs (compileCfgBlock tab Lyt fnTree selfIdx nloc depth blk)).length < 2 ^ 32) :
    InstrsBinWf (compileCfgBlock tab Lyt fnTree selfIdx nloc depth blk) := by
  have hnbEq : Lyt.nb = tab.nb := by rw [hLyt]; rfl
  have hnwEq : Lyt.nw = tab.nw := by rw [hLyt]; rfl
  have hnresEq : Lyt.nres = tab.nres := by rw [hLyt]; rfl
  have hngEq : Lyt.ng = tab.ng := by rw [hLyt]; rfl
  have hmems := hp.memsLt; have hglobs := hp.globsLt; have hfns := hp.fnsLt
  have htotG : Lyt.totalGlobals < 2 ^ 32 := by simp [WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
  have hmemStack : Lyt.memStack < 2 ^ 32 := by simp [WasmLayout.memStack]; omega
  have hfnSG : Lyt.fnStackGrow < 2 ^ 32 := by simp [WasmLayout.fnStackGrow, WasmLayout.wordFnBase]; omega
  have hgFP : Lyt.gFP < 2 ^ 32 := by simp [WasmLayout.gFP, WasmLayout.gSolLen]; omega
  have hgSP : Lyt.gSP < 2 ^ 32 := by simp [WasmLayout.gSP, WasmLayout.gSolLen]; omega
  have hgCurFn : Lyt.gCurFn < 2 ^ 32 := by simp [WasmLayout.gCurFn, WasmLayout.gSolLen]; omega
  have hgCurPC : Lyt.gCurPC < 2 ^ 32 := by simp [WasmLayout.gCurPC, WasmLayout.gSolLen]; omega
  have hgAct : Lyt.gAction < 2 ^ 32 := by simp [WasmLayout.gAction, WasmLayout.gSolLen]; omega
  have hpcLt : nloc + 6 < 2 ^ 32 := by omega
  have hnlLt : nloc < 2 ^ 32 := by omega
  cases blk with
  | atom s nextPC brkPC =>
    cases brkPC with
    | none =>
      simp only [compileCfgBlock, encodeInstrs_append, List.length_append] at hlen ⊢
      exact InstrsBinWf_append
        (compileStmt_binWf hp hLyt hpcLt s none hblk (by simp; omega))
        ⟨trivial, hpcLt, trivial⟩
    | some bpc =>
      simp only [compileCfgBlock, encodeInstrs, encodeInstr, encodeBlockType, encodeInstrs_append,
        List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      refine ⟨⟨InstrsBinWf_append
        (compileStmt_binWf hp hLyt hpcLt s (some 0) hblk (by simp; omega))
        ⟨trivial, hpcLt, by simp [Instr.BinWf], trivial⟩, trivial, hpcLt, trivial⟩, trivial⟩
  | branch c thenPC elsePC =>
    exact InstrsBinWf_append (compileCond_binWf hp hLyt hnlLt c hblk)
      ⟨⟨⟨trivial, hpcLt, trivial⟩, ⟨trivial, hpcLt, trivial⟩⟩, trivial⟩
  | whileTick hdrPC =>
    simp [compileCfgBlock, InstrsBinWf, Instr.BinWf, WasmLayout.gFuel, WasmLayout.gStatus, hpcLt]
  | call calleeIdx calleeNLocals args retPC =>
    obtain ⟨hargsWf, hargsLen⟩ := hblk
    simp only [List.all_eq_true] at hargsWf
    refine InstrsBinWf_append (InstrsBinWf_append
      (by simp [InstrsBinWf, Instr.BinWf, WasmLayout.gStatus, hgSP, hfnSG])
      (InstrsBinWf_flatMap fun (e, k) hek => by
        have heMem : e ∈ args := mem_fst_of_mem_zipIdx args 0 e k hek
        have hkLt : k < args.length := by
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hek
          simp only [List.getElem_zipIdx] at heq
          have : k = i := by simpa using congrArg Prod.snd heq.symm
          rw [this]; simpa using hi
        refine InstrsBinWf_append (InstrsBinWf_append
          (by simp [InstrsBinWf, Instr.BinWf, hgSP])
          (compileExpr_binWf hp hLyt hnlLt e (hargsWf e heMem)))
          ?_
        simp only [InstrsBinWf, Instr.BinWf, MemArg.BinWf]
        exact ⟨⟨by decide, hmemStack, by omega⟩, trivial⟩))
      (by simp [InstrsBinWf, Instr.BinWf, MemArg.BinWf, WasmLayout.gFuel, WasmLayout.gStatus,
        hgSP, hgFP, hgCurFn, hgCurPC, hgAct, hmemStack, hnlLt, hdepth])
  | recv xs nextPC =>
    obtain ⟨hxsLen, hxsAll⟩ := hblk
    simp only [List.all_eq_true, decide_eq_true_eq] at hxsAll
    simp only [compileCfgBlock]
    refine InstrsBinWf_append
      (InstrsBinWf_flatMap fun (x, i) hxi => by
        have hxMem : x ∈ xs := mem_fst_of_mem_zipIdx xs 0 x i hxi
        have hxLt : x < nloc := hxsAll x hxMem
        dsimp only []
        split
        · simp only [InstrsBinWf, Instr.BinWf]
          exact ⟨by show Lyt.gRes i < 2 ^ 32; simp only [WasmLayout.gRes]; omega, Nat.lt_trans hxLt hnlLt, trivial⟩
        · simp only [InstrsBinWf, Instr.BinWf]
          exact ⟨trivial, Nat.lt_trans hxLt hnlLt, trivial⟩)
      ⟨trivial, hpcLt, trivial⟩
  | exit =>
    exact InstrsBinWf_append (zeroResFrom_binWf Lyt htotG 0) (by simp [InstrsBinWf, Instr.BinWf])

private theorem compileCfgDispatch_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {frozenW : List Nat}
    (hp : ProgWasmWf tab fnTree p) (hLyt : Lyt = layoutOf tab p frozenW)
    {selfIdx nloc : Nat} (hnloc : nloc + 7 < 2 ^ 32)
    (blocks : Array CfgBlock) (hblocks : ∀ b ∈ blocks.toList, CfgBlockBinWf tab fnTree p nloc b) :
    ∀ (span lo hi depth : Nat),
      hi - lo = span → depth + max span 1 < 2 ^ 32 →
      (encodeInstrs (compileCfgDispatch tab Lyt fnTree selfIdx nloc blocks lo hi depth)).length < 2 ^ 32 →
      InstrsBinWf (compileCfgDispatch tab Lyt fnTree selfIdx nloc blocks lo hi depth) := by
  intro span
  induction span using Nat.strongRecOn with
  | ind span ih =>
    intro lo hi depth hspan hdepth hlen
    unfold compileCfgDispatch at hlen ⊢
    by_cases h1 : hi - lo ≤ 1
    · simp only [h1, ↓reduceDIte] at hlen ⊢
      cases hget : blocks[lo]? with
      | none => trivial
      | some blk =>
        rw [hget] at hlen
        have hloLt : lo < blocks.size := (Array.getElem?_eq_some_iff.mp hget).1
        have hblkMem : blk ∈ blocks.toList := by
          rw [Array.mem_toList_iff]
          have := (Array.getElem?_eq_some_iff.mp hget).2
          rw [← this]; exact Array.getElem_mem hloLt
        exact compileCfgBlock_binWf hp hLyt hnloc (by omega) blk (hblocks blk hblkMem) hlen
    · simp only [h1, ↓reduceDIte] at hlen ⊢
      have hlenThn : (encodeInstrs (compileCfgDispatch tab Lyt fnTree selfIdx nloc blocks lo (lo + (hi - lo) / 2) (depth + 1))).length < 2 ^ 32 := by
        simp only [encodeInstrs, encodeInstr, encodeBlockType, List.length_append, List.length_cons,
          List.length_nil] at hlen
        split at hlen <;> simp only [List.length_append, List.length_cons, List.length_nil] at hlen <;> omega
      have hlenEls : (encodeInstrs (compileCfgDispatch tab Lyt fnTree selfIdx nloc blocks (lo + (hi - lo) / 2) hi (depth + 1))).length < 2 ^ 32 := by
        simp only [encodeInstrs, encodeInstr, encodeBlockType, List.length_append, List.length_cons,
          List.length_nil] at hlen
        split at hlen
        · rename_i he
          have := List.isEmpty_iff.mp he; rw [this]; decide
        · simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
      exact ⟨by show nloc + 6 < 2 ^ 32; omega, trivial, trivial,
        ⟨ih (lo + (hi - lo) / 2 - lo) (by omega) lo (lo + (hi - lo) / 2) (depth + 1) rfl (by omega) hlenThn,
         ih (hi - (lo + (hi - lo) / 2)) (by omega) (lo + (hi - lo) / 2) hi (depth + 1) rfl (by omega) hlenEls⟩, trivial⟩

/-! ## `InstrsBinWf` for the 7 driver functions -/

private theorem emitDeclineRet_binWf (Lyt : WasmLayout) :
    InstrsBinWf (Driver.emitDeclineRet Lyt) := by
  simp [Driver.emitDeclineRet, WasmLayout.gStatus, InstrsBinWf, Instr.BinWf]

private theorem emitCheckStatusRet_binWf (Lyt : WasmLayout) :
    InstrsBinWf (Driver.emitCheckStatusRet Lyt) := by
  simp [Driver.emitCheckStatusRet, WasmLayout.gStatus, WasmLayout.gErrcode, InstrsBinWf, Instr.BinWf]

private theorem emitCheckHostByteBuf_binWf (Lyt : WasmLayout) {mIdx lenLoc : Nat}
    (hm : mIdx < 2 ^ 32) (hl : lenLoc < 2 ^ 32) :
    InstrsBinWf (Driver.emitCheckHostByteBuf Lyt mIdx lenLoc) := by
  simp [Driver.emitCheckHostByteBuf, Driver.emitDeclineRet, WasmLayout.gStatus,
    InstrsBinWf, Instr.BinWf, hm, hl]

private theorem emitInitLoadMem_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (hLyt : Lyt = driverLayout tab p cfg) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    InstrsBinWf (Driver.emitInitLoadMem tab Lyt cfg a b) := by
  have hnbEq : Lyt.nb = tab.nb := by rw [hLyt]; rfl
  have hnwEq : Lyt.nw = tab.nw := by rw [hLyt]; rfl
  have hnresEq : Lyt.nres = tab.nres := by rw [hLyt]; rfl
  have hngEq : Lyt.ng = tab.ng := by rw [hLyt]; rfl
  have hmems := hp.memsLt; have hglobs := hp.globsLt
  have hIn := tab.pos8_lt hcfg.inDom
  have hPb := tab.pos8_lt hcfg.pbDom
  refine InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append (InstrsBinWf_append
    (emitCheckHostByteBuf_binWf Lyt (by simp [WasmLayout.memByte]; omega) ha)
    (emitCheckHostByteBuf_binWf Lyt (by simp [WasmLayout.memByte]; omega) hb))
    (InstrsBinWf_flatMap fun q hq => by
      simp only [List.mem_range] at hq
      split
      · exact ⟨ha, by show Lyt.gLen q < 2 ^ 32; simp only [WasmLayout.gLen]; omega, trivial⟩
      · split
        · exact ⟨hb, by show Lyt.gLen q < 2 ^ 32; simp only [WasmLayout.gLen]; omega, trivial⟩
        · exact ⟨trivial, by show Lyt.gLen q < 2 ^ 32; simp only [WasmLayout.gLen]; omega, trivial⟩))
    (InstrsBinWf_flatMap fun j hj => by
      simp only [List.mem_range] at hj
      exact ⟨trivial, by show Lyt.gLen (Lyt.memWord j) < 2 ^ 32; simp only [WasmLayout.gLen, WasmLayout.memWord]; omega, trivial⟩))
    (by simp [WasmLayout.gFrozenRO, InstrsBinWf, Instr.BinWf])

private theorem emitRunCheck_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (hLyt : Lyt = driverLayout tab p cfg) {checkIdx : Nat} (_hck : checkIdx < p.length) (mv : UInt64) :
    InstrsBinWf (Driver.emitRunCheck Lyt cfg checkIdx mv) := by
  have hnbEq : Lyt.nb = tab.nb := by rw [hLyt]; rfl
  have hnwEq : Lyt.nw = tab.nw := by rw [hLyt]; rfl
  have hnresEq : Lyt.nres = tab.nres := by rw [hLyt]; rfl
  have hngEq : Lyt.ng = tab.ng := by rw [hLyt]; rfl
  have hglobs := hp.globsLt; have hfns := hp.fnsLt; have hmode := hcfg.modeLt
  simp only [Driver.emitRunCheck, InstrsBinWf, Instr.BinWf, WasmLayout.gVar, WasmLayout.gStatus,
    WasmLayout.gErrcode, WasmLayout.gFuel, WasmLayout.fnTrampoline, WasmLayout.wordFnBase]
  refine ⟨trivial, by omega, trivial, by decide, trivial, by decide, trivial, by decide, trivial, by omega, trivial⟩

private theorem InstrsBinWf_append_iff {xs ys : List Instr} :
    InstrsBinWf (xs ++ ys) ↔ InstrsBinWf xs ∧ InstrsBinWf ys := by
  induction xs with
  | nil => simp [InstrsBinWf]
  | cons x xs ih => simp [InstrsBinWf, ih, and_assoc]

private theorem emitSeqMem0_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (hLyt : Lyt = driverLayout tab p cfg) :
    InstrsBinWf (Driver.emitSeqMem0 tab Lyt cfg) := by
  have hnbEq : Lyt.nb = tab.nb := by rw [hLyt]; rfl
  have hnwEq : Lyt.nw = tab.nw := by rw [hLyt]; rfl
  have hnresEq : Lyt.nres = tab.nres := by rw [hLyt]; rfl
  have hngEq : Lyt.ng = tab.ng := by rw [hLyt]; rfl
  have hnFnsEq : Lyt.nFns = p.length := by rw [hLyt]; rfl
  have hglobs := hp.globsLt; have hfns := hp.fnsLt
  have ⟨_, hOut⟩ := tab.pos64_lt (s := ↑cfg.outArr) hcfg.outDom
  have ⟨_, hCtlf⟩ := tab.pos64_lt (s := ↑cfg.ctlfArr) hcfg.ctlfDom
  simp only [Driver.emitSeqMem0, InstrsBinWf_append_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [InstrsBinWf, Instr.BinWf, WasmLayout.fnCopyHdrfFromOut, WasmLayout.drvBase,
      WasmLayout.helperCount, WasmLayout.wordFnBase]
    exact ⟨by omega, trivial⟩
  · exact InstrsBinWf_flatMap fun q hq => by
      simp only [List.mem_range] at hq
      exact ⟨trivial, by show Lyt.gLen q < 2 ^ 32; simp only [WasmLayout.gLen]; omega, trivial⟩
  · simp only [InstrsBinWf, Instr.BinWf, WasmLayout.gLen]
    exact ⟨trivial, by omega, trivial, by omega, trivial⟩

private theorem driverFuncs_binWf {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (hLyt : Lyt = driverLayout tab p cfg) {checkIdx : Nat} (hck : checkIdx < p.length) :
    ∀ f ∈ Driver.driverFuncs tab Lyt cfg checkIdx,
      f.typeIdx < 2 ^ 32 ∧ f.locals.length ≤ 1 ∧ (∀ q ∈ f.locals, q.1 < 2 ^ 32) ∧
      InstrsBinWf f.body := by
  have hnbEq : Lyt.nb = tab.nb := by rw [hLyt]; rfl
  have hnwEq : Lyt.nw = tab.nw := by rw [hLyt]; rfl
  have hnresEq : Lyt.nres = tab.nres := by rw [hLyt]; rfl
  have hngEq : Lyt.ng = tab.ng := by rw [hLyt]; rfl
  have hnFnsEq : Lyt.nFns = p.length := by rw [hLyt]; rfl
  have hmpEq : Lyt.maxParams = progMaxParams p := by rw [hLyt]; rfl
  have hmems := hp.memsLt; have hglobs := hp.globsLt; have hfns := hp.fnsLt; have hmp := hp.maxParamsLt
  have hIn := tab.pos8_lt hcfg.inDom
  have ⟨hOutGe, hOutLt⟩ := tab.pos64_lt (s := ↑cfg.outArr) hcfg.outDom
  have ⟨hHdrfGe, hHdrfLt⟩ := tab.pos64_lt (s := ↑cfg.hdrfArr) hcfg.hdrfDom
  have hPlo := hcfg.ploLt; have hPhi := hcfg.phiLt
  have hMemSol : Lyt.memSol < 2 ^ 32 := by simp [WasmLayout.memSol]; omega
  have hMemBuf : Lyt.memBuf < 2 ^ 32 := by simp [WasmLayout.memBuf]; omega
  have hCopyIn : Lyt.fnCopyInFromSol < 2 ^ 32 := by
    simp [WasmLayout.fnCopyInFromSol, WasmLayout.drvBase, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega
  have hGRes0 : Lyt.gRes 0 < 2 ^ 32 := by simp [WasmLayout.gRes]
  have hGPlo : Lyt.gVar cfg.ploGlob.id < 2 ^ 32 := by simp [WasmLayout.gVar]; omega
  have hGPhi : Lyt.gVar cfg.phiGlob.id < 2 ^ 32 := by simp [WasmLayout.gVar]; omega
  have hGBufPhase : Lyt.gBufPhase < 2 ^ 32 := by
    simp [WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega
  have hDecl := emitDeclineRet_binWf Lyt
  have hChkRet := emitCheckStatusRet_binWf Lyt
  have hSeq := emitSeqMem0_binWf hp hcfg hLyt
  intro f hf
  simp only [Driver.driverFuncs, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- mkFnCopyInFromSol
    simp only [Driver.mkFnCopyInFromSol]
    refine ⟨by simp [WasmLayout.tyVoid], by decide,
      fun q hq => by simp at hq; subst hq; decide, ?_⟩
    simp [WasmLayout.memByte, WasmLayout.gLen, InstrsBinWf, Instr.BinWf,
      MemArg.BinWf, hMemSol]
    omega
  · -- mkFnCopyHdrfFromOut
    simp only [Driver.mkFnCopyHdrfFromOut]
    refine ⟨by simp [WasmLayout.tyVoid], by decide,
      fun q hq => by simp at hq; subst hq; decide, ?_⟩
    simp [WasmLayout.gFrozenRO, WasmLayout.gLen, WasmLayout.fnLd64,
      WasmLayout.fnSt64, WasmLayout.wordFnBase, wordIdx, InstrsBinWf, Instr.BinWf]
    omega
  · -- mkFnCaStart
    simp only [Driver.mkFnCaStart]
    refine ⟨by simp [WasmLayout.tyI64I64ToI64]; omega, by decide,
      fun q hq => by simp at hq; subst hq; decide, ?_⟩
    simp only [InstrsBinWf_append_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨emitInitLoadMem_binWf hp hcfg hLyt (by decide) (by decide),
      emitRunCheck_binWf hp hcfg hLyt hck 3⟩, hChkRet⟩,
      by simp [InstrsBinWf, Instr.BinWf, hGRes0, hDecl]⟩, hSeq⟩,
      by simp [InstrsBinWf, Instr.BinWf, hGPlo, hGPhi]⟩,
      emitRunCheck_binWf hp hcfg hLyt hck 2⟩, hChkRet⟩,
      by simp [InstrsBinWf, Instr.BinWf, hGRes0]⟩
  · -- mkFnCaStartC
    simp only [Driver.mkFnCaStartC]
    refine ⟨by simp [WasmLayout.tyI64I64I64ToI64]; omega, by decide,
      fun q hq => by simp at hq; subst hq; decide, ?_⟩
    simp only [InstrsBinWf_append_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      emitCheckHostByteBuf_binWf Lyt hMemSol (by decide),
      emitInitLoadMem_binWf hp hcfg hLyt (by decide) (by decide)⟩,
      emitRunCheck_binWf hp hcfg hLyt hck 4⟩, hChkRet⟩,
      by simp [InstrsBinWf, Instr.BinWf, hGRes0, hDecl, hCopyIn]⟩,
      emitRunCheck_binWf hp hcfg hLyt hck 5⟩, hChkRet⟩,
      by simp [InstrsBinWf, Instr.BinWf, hGRes0, hDecl]⟩,
      emitRunCheck_binWf hp hcfg hLyt hck 6⟩, hChkRet⟩,
      by simp [InstrsBinWf, Instr.BinWf, hGRes0, hDecl]⟩,
      hSeq⟩,
      by simp [InstrsBinWf, Instr.BinWf, hGPlo, hGPhi]⟩,
      emitRunCheck_binWf hp hcfg hLyt hck 8⟩, hChkRet⟩,
      by simp [InstrsBinWf, Instr.BinWf, hGRes0, hDecl, hGPlo, hGPhi]⟩,
      emitRunCheck_binWf hp hcfg hLyt hck 9⟩, hChkRet⟩,
      by simp [InstrsBinWf, Instr.BinWf, hGRes0]⟩
  · -- mkFnCaStartA
    simp only [Driver.mkFnCaStartA]
    refine ⟨by simp [WasmLayout.tyI64I64ToI64]; omega, by decide, (fun _ h => nomatch h), ?_⟩
    simp only [InstrsBinWf_append_iff]
    exact ⟨⟨⟨emitInitLoadMem_binWf hp hcfg hLyt (by decide) (by decide),
      emitRunCheck_binWf hp hcfg hLyt hck 1⟩, hChkRet⟩,
      by simp [InstrsBinWf, Instr.BinWf, hGRes0]⟩
  · -- mkFnCaStartAC
    simp only [Driver.mkFnCaStartAC]
    refine ⟨by simp [WasmLayout.tyI64I64I64ToI64]; omega, by decide,
      fun q hq => by simp at hq; subst hq; decide, ?_⟩
    simp only [InstrsBinWf_append_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      emitCheckHostByteBuf_binWf Lyt hMemSol (by decide),
      emitInitLoadMem_binWf hp hcfg hLyt (by decide) (by decide)⟩,
      emitRunCheck_binWf hp hcfg hLyt hck 4⟩, hChkRet⟩,
      by simp [InstrsBinWf, Instr.BinWf, hGRes0, hDecl, hCopyIn]⟩,
      emitRunCheck_binWf hp hcfg hLyt hck 5⟩, hChkRet⟩,
      by simp [InstrsBinWf, Instr.BinWf, hGRes0, hDecl]⟩,
      emitRunCheck_binWf hp hcfg hLyt hck 7⟩, hChkRet⟩,
      by simp [InstrsBinWf, Instr.BinWf, hGRes0, hDecl]⟩
  · -- mkFnCaCheckB
    simp only [Driver.mkFnCaCheckB]
    refine ⟨by simp [WasmLayout.tyI64I64ToI64]; omega, by decide,
      fun q hq => by simp at hq; subst hq; decide, ?_⟩
    simp only [InstrsBinWf_append_iff]
    refine ⟨⟨⟨?_, emitRunCheck_binWf hp hcfg hLyt hck 2⟩, hChkRet⟩,
      by simp [InstrsBinWf, Instr.BinWf, hGRes0]⟩
    have hloadOne : ∀ (a : L.TieredArray) (i : Nat), a ∈ cfg.frozenIds →
        InstrsBinWf (Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) := by
      intro a i ha
      have ⟨hge, hlt⟩ := tab.pos64_lt (hcfg.frozenDom a ha)
      simp only [Driver.emitLoadOneFrozen, InstrsBinWf, Instr.BinWf, MemArg.BinWf,
        Driver.emitDeclineRet, WasmLayout.gStatus, WasmLayout.gLen, WasmLayout.fnSt64,
        WasmLayout.wordFnBase, wordIdx]
      refine ⟨by decide, trivial, trivial, trivial, trivial, ⟨by decide, hMemBuf, by decide⟩,
        by decide, by decide, trivial, trivial, trivial, trivial, ⟨by decide, hMemBuf, by decide⟩,
        by decide, by decide, by decide, trivial,
        ⟨⟨trivial, by decide, trivial, trivial, trivial⟩, trivial⟩,
        by decide, by decide, by decide, trivial, trivial,
        ⟨⟨trivial, by decide, trivial, trivial, trivial⟩, trivial⟩,
        by decide, trivial, trivial,
        ⟨⟨trivial, by decide, trivial, trivial, trivial⟩, trivial⟩,
        by decide, by omega, trivial, by decide,
        ⟨⟨by decide, by decide, trivial, by decide, by decide, by decide, by decide, trivial,
          by decide, trivial, trivial, trivial, ⟨by decide, hMemBuf, by decide⟩,
          by omega, by decide, trivial, trivial, by decide, by decide, trivial⟩, trivial⟩,
        trivial⟩
    have hInit : InstrsBinWf
        (((List.range (tab.nb + tab.nw)).flatMap fun p => [.i64_const 0, .global_set (Lyt.gLen p)]) ++
         (cfg.ownedIds.flatMap fun a => [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))])) := by
      rw [InstrsBinWf_append_iff]
      refine ⟨InstrsBinWf_flatMap fun q hq => by
          simp only [List.mem_range] at hq
          exact ⟨trivial, by show Lyt.gLen q < 2 ^ 32; simp only [WasmLayout.gLen]; omega, trivial⟩,
        InstrsBinWf_flatMap fun a ha => by
          have ⟨_, _⟩ := tab.pos64_lt (hcfg.ownedDom a ha)
          exact ⟨trivial, by show Lyt.gLen (tab.pos64 a) < 2 ^ 32; simp only [WasmLayout.gLen]; omega, trivial⟩⟩
    have hLoadAll : InstrsBinWf
        ((cfg.frozenIds.zipIdx.flatMap fun x => Driver.emitLoadOneFrozen tab Lyt x.2 x.1 3 5 6 7 8) ++
         [.local_get 4, .global_set Lyt.gBufPhase]) := by
      rw [InstrsBinWf_append_iff]
      exact ⟨InstrsBinWf_flatMap fun x hx =>
          hloadOne x.1 x.2 (mem_fst_of_mem_zipIdx cfg.frozenIds 0 x.1 x.2 hx),
        by simp [InstrsBinWf, Instr.BinWf, hGBufPhase]⟩
    simp [InstrsBinWf, Instr.BinWf, MemArg.BinWf, WasmLayout.gFrozenRO,
      hDecl, hMemBuf, hGBufPhase, hGPlo, hGPhi, hInit, hLoadAll]

/-! ## Complete `Module.BinWf` theorem for `compileCheckerModule` -/

/-- Any well-formed compiled checker module whose encoded size fits in `2^32` bytes
    satisfies `Wasm.Module.BinWf`, hence roundtrips through `decodeModuleBytes`. -/
theorem compileCheckerModule_binWf {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (hlen : (encodeModule (compileCheckerModule tab fnTree p cfg)).length < 2 ^ 32) :
    (compileCheckerModule tab fnTree p cfg).BinWf := by
  let Lyt := driverLayout tab p cfg
  obtain ⟨checkIdx, checkFd, hfind, hget, _, _⟩ := hcfg.checkIdx
  have hckIdx : (fnTree.find (L.nameCode cfg.checkFn)).getD 0 = checkIdx := by rw [hfind]; rfl
  have hckLt : checkIdx < p.length := (List.getElem?_eq_some_iff.mp hget).1
  have hLyt : Lyt = layoutOf tab p (cfg.frozenIds.map fun a => wordIdx tab a) := rfl
  have hnbEq : Lyt.nb = tab.nb := rfl
  have hnwEq : Lyt.nw = tab.nw := rfl
  have hnresEq : Lyt.nres = tab.nres := rfl
  have hngEq : Lyt.ng = tab.ng := rfl
  have hromEq : Lyt.romLen = tab.rom.length := tab.romLen_eq
  have hnFnsEq : Lyt.nFns = p.length := rfl
  have hmpEq : Lyt.maxParams = progMaxParams p := rfl
  obtain ⟨htSec, hfSec, htabSec, hmSec, hgSec, heSec, helemSec, hcSec, hdSec⟩ := module_secLens_of_length hlen
  have hmems := hp.memsLt; have hglobs := hp.globsLt; have hfns := hp.fnsLt
  have hmp := hp.maxParamsLt; have hrom := hp.romLt
  have hmodDef : compileCheckerModule tab fnTree p cfg =
      { types := Lyt.typeSection
        funcs := Lyt.helperFuncs ++ compileProgFnsIter tab Lyt fnTree (progNLocals p) cfg.directRank p ++
          Driver.driverFuncs tab Lyt cfg checkIdx
        tables := Lyt.tableSection
        mems := Lyt.memSection
        globals := Lyt.globalSection
        exports := Driver.checkerExports tab Lyt cfg
        elems := Lyt.elemSection
        data := Driver.romDataSegs tab Lyt } := by
    simp only [compileCheckerModule, hckIdx]; rfl
  have hcodeSec : (encodeVec encodeCode
      (Lyt.helperFuncs ++ compileProgFnsIter tab Lyt fnTree (progNLocals p) cfg.directRank p ++
        Driver.driverFuncs tab Lyt cfg checkIdx)).length < 2 ^ 32 := by
    simpa only [hmodDef] using hcSec
  refine {
    typesLen := by
      rw [hmodDef]
      show Lyt.typeSection.length < 2 ^ 32
      simp only [WasmLayout.typeSection, List.length_append, List.length_map, List.length_range,
        List.length_cons, List.length_nil]
      omega
    typesWf := by
      rw [hmodDef]
      intro ft hft
      show ft.params.length < 2 ^ 32 ∧ ft.results.length < 2 ^ 32
      simp only [WasmLayout.typeSection, List.mem_append, List.mem_map, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hft
      rcases hft with ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl | rfl
      · simp; omega
      · decide
      · decide
      · decide
      · decide
      · decide
    typesSecLen := htSec
    funcsLen := by
      rw [hmodDef]
      simp only [List.length_append, WasmLayout.helperFuncs_length, WasmLayout.helperCount,
        WasmLayout.wordFnBase, compileProgFnsIter_length, Driver.driverFuncs_length]
      omega
    funcsWf := by
      intro f hf
      have hf' : f ∈ Lyt.helperFuncs ++ compileProgFnsIter tab Lyt fnTree (progNLocals p) cfg.directRank p ++
          Driver.driverFuncs tab Lyt cfg checkIdx := by
        simpa only [hmodDef] using hf
      have hblen := encodeCode_body_lt_of_encodeVec hf' hcodeSec
      simp only [List.mem_append] at hf'
      rcases hf' with (hH | hP) | hD
      · obtain ⟨h1, h2, h3, h4⟩ := helperFuncs_binWf tab Lyt p _ hLyt hmems hglobs hfns hmp f hH
        have hlc : Wasm.localCount f.locals < 2 ^ 32 := by
          cases hfl : f.locals with
          | nil => simp [Wasm.localCount]
          | cons q qs =>
            cases qs with
            | nil =>
              have hq := h3 q (by simp [hfl])
              simp [Wasm.localCount]; omega
            | cons _ _ => simp [hfl] at h2
        exact ⟨h1, by omega, h3, hlc, h4, hblen⟩
      · simp only [compileProgFnsIter, List.mem_map] at hP
        obtain ⟨⟨⟨fn, fd⟩, idx⟩, hmemZ, rfl⟩ := hP
        have hmem : (fn, fd) ∈ p := mem_fst_of_mem_zipIdx p 0 (fn, fd) idx hmemZ
        have hfw := hp.allFns fn fd hmem
        simp only [fnWf, Bool.and_eq_true, decide_eq_true_eq] at hfw
        obtain ⟨⟨hnpLe, hnlCap⟩, hsw⟩ := hfw
        have hcapW : capWords = 2 ^ 31 := rfl
        have hnlLt7 : fd.nlocals + 7 < 2 ^ 32 := by omega
        have hnlLt6 : fd.nlocals + 6 < 2 ^ 32 := by omega
        have hnpMp := progMaxParams_ge_mem hmem
        unfold compileOneFn at hblen ⊢
        by_cases hdir : 0 < cfg.directRank.getD idx 0
        · simp only [hdir, ↓reduceIte] at hblen ⊢
          have hbodyLen : (encodeInstrs (compileStmt tab Lyt fnTree fd.nlocals none fd.body)).length < 2 ^ 32 := by
            simp only [compileFn, encodeInstrs_append, List.length_append] at hblen
            omega
          refine ⟨by simp [compileFn, WasmLayout.tyVoid]; omega,
            by simp [compileFn],
            fun q hq => by simp [compileFn] at hq; subst hq; omega,
            by simp [compileFn, Wasm.localCount]; omega,
            InstrsBinWf_append
              (compileStmt_binWf hp hLyt hnlLt6 fd.body none hsw (by simpa using hbodyLen))
              (zeroResFrom_binWf Lyt (by simp [WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega) 0),
            hblen⟩
        · simp only [hdir, ↓reduceIte] at hblen ⊢
          have hrank0 : cfg.directRank.getD idx 0 = 0 := by omega
          have hnc : stmtNodeCount fd.body < 2 ^ 30 := by
            have hrw := hcfg.rankWf
            simp only [directRankWf, List.all_eq_true] at hrw
            have hfn := hrw ((fn, fd), idx) hmemZ
            simp only [fnDirectRankWf, beq_iff_eq, hrank0, ↓reduceIte, decide_eq_true_eq] at hfn
            exact hfn
          have hszLe : (lowerFnToCfg fnTree (progNLocals p) cfg.directRank fd).2.size ≤ 1 + 2 * stmtNodeCount fd.body :=
            lowerFnToCfg_size_le fnTree (progNLocals p) cfg.directRank fd
          have hblksWf : ∀ b ∈ (lowerFnToCfg fnTree (progNLocals p) cfg.directRank fd).2.toList, CfgBlockBinWf tab fnTree p fd.nlocals b :=
            lowerStmtToCfg_blocks_binWf hp cfg.directRank fd.nlocals fd.body 0 none #[.exit]
              (fun b hb => by simp at hb; subst hb; trivial) hsw
          have hdispLen : (encodeInstrs (compileCfgDispatch tab Lyt fnTree idx fd.nlocals
              (lowerFnToCfg fnTree (progNLocals p) cfg.directRank fd).2 0
              (lowerFnToCfg fnTree (progNLocals p) cfg.directRank fd).2.size 0)).length < 2 ^ 32 := by
            simp only [compileCfgFn, encodeInstrs_append, encodeInstrs, encodeInstr, encodeBlockType,
              List.length_append, List.length_cons, List.length_nil] at hblen
            split at hblen <;> simp only [List.length_append, List.length_cons, List.length_nil] at hblen <;> omega
          have hgFP : Lyt.gFP < 2 ^ 32 := by simp [WasmLayout.gFP, WasmLayout.gSolLen]; omega
          have hgSP : Lyt.gSP < 2 ^ 32 := by simp [WasmLayout.gSP, WasmLayout.gSolLen]; omega
          have hgCurPC : Lyt.gCurPC < 2 ^ 32 := by simp [WasmLayout.gCurPC, WasmLayout.gSolLen]; omega
          have hmemStack : Lyt.memStack < 2 ^ 32 := by simp [WasmLayout.memStack]; omega
          refine ⟨by simp [compileCfgFn, WasmLayout.tyVoid],
            by simp [compileCfgFn],
            fun q hq => by simp [compileCfgFn] at hq; subst hq; omega,
            by simp [compileCfgFn, Wasm.localCount]; omega, ?_, hblen⟩
          simp only [compileCfgFn]
          refine InstrsBinWf_append (InstrsBinWf_append ?_
            (emitSpillLocals_binWf Lyt hgFP hmemStack (by omega) (by omega)))
            (by simp [InstrsBinWf, Instr.BinWf, hgSP, hgFP, show fd.nlocals < 2 ^ 32 by omega, show fd.nlocals + 1 < 2 ^ 32 by omega])
          refine ⟨hgCurPC, trivial,
            ⟨InstrsBinWf_append (emitLoadLocals_binWf Lyt hgFP hmemStack (by omega) (by omega)) ⟨trivial, hnlLt6, trivial⟩,
             InstrsBinWf_append (emitLoadLocals_binWf Lyt hgFP hmemStack (by omega) (by omega)) ⟨hgCurPC, hnlLt6, trivial⟩⟩,
            ⟨InstrsBinWf_append
                (compileCfgDispatch_binWf hp hLyt hnlLt7 _ hblksWf
                  (lowerFnToCfg fnTree (progNLocals p) cfg.directRank fd).2.size 0
                  (lowerFnToCfg fnTree (progNLocals p) cfg.directRank fd).2.size 0
                  (by omega) (by omega) hdispLen)
                ⟨by simp [Instr.BinWf], trivial⟩, trivial⟩, trivial⟩
      · obtain ⟨h1, h2, h3, h4⟩ := driverFuncs_binWf hp hcfg hLyt hckLt f hD
        have hlc : Wasm.localCount f.locals < 2 ^ 32 := by
          cases hfl : f.locals with
          | nil => simp [Wasm.localCount]
          | cons q qs =>
            cases qs with
            | nil =>
              have hq := h3 q (by simp [hfl])
              simp [Wasm.localCount]; omega
            | cons _ _ => simp [hfl] at h2
        exact ⟨h1, by omega, h3, hlc, h4, hblen⟩
    fnSecLen := hfSec
    codeSecLen := hcSec
    tablesLen := by
      rw [hmodDef]; simp [WasmLayout.tableSection]
    tablesWf := by
      rw [hmodDef]
      intro lim hlim
      simp only [WasmLayout.tableSection, List.mem_singleton] at hlim
      subst hlim
      refine ⟨rfl, ?_, fun mx hmx => ?_⟩
      · simp; omega
      · cases hmx; simp; omega
    tablesSecLen := htabSec
    memsLen := by
      rw [hmodDef]
      show Lyt.memSection.length < 2 ^ 32
      simp only [WasmLayout.memSection, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil]
      omega
    memsWf := by
      rw [hmodDef]
      intro lim hlim
      simp only [WasmLayout.memSection, List.mem_append, List.mem_replicate,
        List.mem_cons, List.not_mem_nil, or_false] at hlim
      rcases hlim with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
      · exact ⟨by decide, fun mx hmx => by cases hmx; decide⟩
      · have hmb : maxByteLen = 2 ^ 34 := rfl
        have hrp : Lyt.romPages < 2 ^ 64 := by simp only [WasmLayout.romPages]; omega
        exact ⟨hrp, fun mx hmx => by cases hmx; exact hrp⟩
      · exact ⟨by decide, fun mx hmx => by cases hmx; decide⟩
      · exact ⟨by decide, fun mx hmx => by cases hmx; decide⟩
      · exact ⟨by decide, fun mx hmx => by cases hmx; decide⟩
    memsSecLen := hmSec
    globalsLen := by
      rw [hmodDef]
      show Lyt.globalSection.length < 2 ^ 32
      simp only [WasmLayout.globalSection, List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]
      omega
    globalsSecLen := hgSec
    exportsLen := by
      rw [hmodDef]
      simp only [Driver.checkerExports, List.length_cons, List.length_nil]
      decide
    exportsWf := by
      rw [hmodDef]
      intro e he
      have hIn := tab.pos8_lt hcfg.inDom
      have hPb := tab.pos8_lt hcfg.pbDom
      have ⟨_, hOut⟩ := tab.pos64_lt (s := ↑cfg.outArr) hcfg.outDom
      simp only [Driver.checkerExports, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals refine ⟨by dsimp only []; decide, ?_⟩
      all_goals simp only [ExportDesc.BinWf, WasmLayout.fnCaStart, WasmLayout.fnCaStartC,
        WasmLayout.fnCaStartA, WasmLayout.fnCaStartAC, WasmLayout.fnCaCheckB, WasmLayout.drvBase,
        WasmLayout.helperCount, WasmLayout.wordFnBase, WasmLayout.memByte, WasmLayout.memSol,
        WasmLayout.memBuf, WasmLayout.gStatus, WasmLayout.gErrcode]
      all_goals omega
    exportsSecLen := heSec
    elemsLen := by
      rw [hmodDef]; simp [WasmLayout.elemSection]
    elemsWf := by
      rw [hmodDef]
      intro e he
      simp only [WasmLayout.elemSection, List.mem_singleton] at he
      subst he
      refine ⟨by simp, by simp; omega, fun fnIdx hfn => ?_⟩
      simp only [List.mem_map, List.mem_range] at hfn
      obtain ⟨i, hi, rfl⟩ := hfn
      simp only [WasmLayout.fnOfL, WasmLayout.helperCount, WasmLayout.wordFnBase]
      omega
    elemsSecLen := helemSec
    dataLen := by
      rw [hmodDef]
      show (Driver.romDataSegs tab Lyt).length < 2 ^ 32
      unfold Driver.romDataSegs; split <;> simp
    dataWf := by
      rw [hmodDef]
      intro d hd
      have hds : d ∈ (compileCheckerModule tab fnTree p cfg).data := by rwa [hmodDef]
      have hdLe : (encodeDataSeg d).length ≤ (encodeVec encodeDataSeg (compileCheckerModule tab fnTree p cfg).data).length := by
        simp only [encodeVec, List.length_append]
        have := length_le_flatMap_of_mem encodeDataSeg hds
        omega
      have hdBytesLt : d.bytes.data.toList.length < 2 ^ 32 := by
        simp only [encodeDataSeg, encodeBytes, List.length_append] at hdLe
        omega
      simp only [Driver.romDataSegs] at hd
      split at hd
      · cases hd
      · simp only [List.mem_singleton] at hd; subst hd
        exact ⟨by simp only [WasmLayout.memRom]; omega, hdBytesLt, Or.inl rfl⟩
    dataSecLen := hdSec
  }

end ConAguaWasm.Compiler
