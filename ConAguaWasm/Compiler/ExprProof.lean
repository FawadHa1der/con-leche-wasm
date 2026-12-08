import ConAguaWasm.Compiler.HelpersProof

/-!
# Simulation Proofs for Expressions, Conditions & Operand Emitters (`ConAguaWasm.Compiler.ExprProof`)

Proves soundness of `compileExpr`, `compileExprs` (`es.flatMap compileExpr`), `compileCond`,
and the block-primitive operand emitters (`emitWArrLen`, `emitWArrLd`, `emitWArrSt`,
`emitBSrcLen`, `emitBSrcLd`, `emitSliceCheck`) over ALL fuels and ALL `GrowOracle`s.
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-! ## Small helper for `popN` on pushed arguments -/

theorem popN_push1 (v : Val) (stk : List Val) :
    popN 1 (v :: stk) = some ([v], stk) := rfl

theorem popN_push2 (v1 v0 : Val) (stk : List Val) :
    popN 2 (v1 :: v0 :: stk) = some ([v1, v0], stk) := rfl

theorem popN_push3 (v2 v1 v0 : Val) (stk : List Val) :
    popN 3 (v2 :: v1 :: v0 :: stk) = some ([v2, v1, v0], stk) := rfl

theorem popN_append (xs stk : List Val) :
    popN xs.length (xs ++ stk) = some (xs, stk) := by
  simp [popN]

theorem valsMatchTypes_map_i64 (vs : List L.Word) :
    valsMatchTypes (vs.map Val.i64) (List.replicate vs.length .i64) = true := by
  induction vs with
  | nil => rfl
  | cons _ xs ih => simp [valsMatchTypes, Val.ty, List.replicate_succ, ih]

/-! ## Binary operator & comparison step lemmas -/

private theorem evalInstr_compileCmp (mod : Module) (oracle : GrowOracle) (fuel : Nat)
    (fnRet : Nat) (lbls : List Nat) (c : L.Cmp) (x y : L.Word)
    (stk : List Val) (locs : Array Val) (st : Store) :
    evalInstr mod oracle fuel fnRet lbls (compileCmp c) (.i64 y :: .i64 x :: stk) locs st =
      .normal (boolToI32 (c.eval x y) :: stk) locs st := by
  cases c <;> rfl

private theorem evalInstrs_compileBinOp {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel : Nat)
    (fnRet : Nat) (lbls : List Nat) (op : L.BinOp) (x y : L.Word)
    (stk : List Val) (locs : Array Val) (st : Store) :
    evalInstrs mod oracle fuel fnRet lbls [compileBinOp Lyt op] (.i64 y :: .i64 x :: stk) locs st = .exhausted ∨
    evalInstrs mod oracle fuel fnRet lbls [compileBinOp Lyt op] (.i64 y :: .i64 x :: stk) locs st =
      .normal (.i64 (op.eval x y) :: stk) locs st := by
  cases op with
  | add | sub | mul | and | or | xor | shl | shr =>
    right; rfl
  | mulhi =>
    simp only [compileBinOp, evalInstrs, stepInstrs, stepInstr, mod_fnMulhi hm, hm.typesEq,
      WasmLayout.mkFnMulhi, typeSection_tyI64I64ToI64, List.length_cons, List.length_nil,
      Nat.reduceAdd, popN_push2, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rcases evalCall_fnMulhi hm oracle fuel x y st with he | hok
    · left; rw [he]
    · right; rw [hok]; rfl

/-! ## Expression compilation soundness (`compileExpr`) -/

theorem evalInstrs_compileExpr {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store} {nloc : Nat} {loc : L.Locals} {locs : Array Val}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (hloc : LocRel nloc loc locs)
    (oracle : GrowOracle) (fuel : Nat) (fnRet : Nat) (lbls : List Nat) :
    ∀ (e : L.Expr), exprWf tab nloc e = true →
      ∀ (stk : List Val),
        evalInstrs mod oracle fuel fnRet lbls (compileExpr tab Lyt e) stk locs st = .exhausted ∨
        evalInstrs mod oracle fuel fnRet lbls (compileExpr tab Lyt e) stk locs st = .trap ∨
        ∃ v : L.Word,
          evalInstrs mod oracle fuel fnRet lbls (compileExpr tab Lyt e) stk locs st =
            .normal (.i64 v :: stk) locs st ∧
          (L.evalE e).run ⟨m, loc⟩ = .ok (v, ⟨m, loc⟩)
  | .const w, _, stk => by
    right; right; exact ⟨w, rfl, rfl⟩
  | .var x, hwf, stk => by
    simp only [exprWf, decide_eq_true_eq] at hwf
    right; right
    refine ⟨loc x, ?_, rfl⟩
    simp only [compileExpr, evalInstrs, stepInstrs, stepInstr, hloc.agree x hwf]
  | .bin op a b, hwf, stk => by
    simp only [exprWf, Bool.and_eq_true] at hwf
    obtain ⟨hwa, hwb⟩ := hwf
    simp only [compileExpr]
    rw [evalInstrs_append, evalInstrs_append]
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls a hwa stk with
      he | ht | ⟨x, hxa, hea⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxa]; dsimp only []
      rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls b hwb (.i64 x :: stk) with
        he | ht | ⟨y, hyb, heb⟩
      · left; rw [he]
      · right; left; rw [ht]
      · rw [hyb]; dsimp only []
        rcases evalInstrs_compileBinOp hm oracle fuel fnRet lbls op x y stk locs st with he | hok
        · left; exact he
        · right; right; refine ⟨op.eval x y, hok, ?_⟩
          simp only [L.evalE, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure,
            Except.pure] at hea heb ⊢
          rw [hea]; dsimp only []; rw [heb]
  | .ld8 a i, hwf, stk => by
    simp only [exprWf, Bool.and_eq_true] at hwf
    obtain ⟨ha, hwi⟩ := hwf
    have hp : tab.pos8 a < Lyt.nb := by rw [hm.nbEq]; exact tab.pos8_lt ha
    simp only [compileExpr]
    rw [evalInstrs_append]
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls i hwi stk with
      he | ht | ⟨idx, hxi, hei⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxi]; dsimp only []
      simp only [evalInstrs, stepInstrs, stepInstr, mod_fnLd8 hm hp, hm.typesEq,
        WasmLayout.mkFnLd8, typeSection_tyI64ToI64, List.length_singleton, popN_push1,
        List.reverse_cons, List.reverse_nil, List.nil_append, valsMatchTypes, Val.ty,
        beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rcases evalCall_fnLd8 hm hrel oracle fuel ha idx with he | ht | ⟨hlt, hok⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨(m.arr8 a)[idx.toNat].toUInt64, ?_, ?_⟩
        · rw [hok]; rfl
        · simp only [L.evalE, L.ld8, StateT.run, bind, StateT.bind, Except.bind, pure,
            Except.pure, get, getThe, MonadStateOf.get, StateT.get] at hei ⊢
          rw [hei]; simp only [hlt, ↓reduceDIte]; rfl
  | .ld64 a i, hwf, stk => by
    simp only [exprWf, Bool.and_eq_true] at hwf
    obtain ⟨ha, hwi⟩ := hwf
    have hj : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm ha
    simp only [compileExpr]
    rw [evalInstrs_append]
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls i hwi stk with
      he | ht | ⟨idx, hxi, hei⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxi]; dsimp only []
      simp only [evalInstrs, stepInstrs, stepInstr, mod_fnLd64 hm hj, hm.typesEq,
        WasmLayout.mkFnLd64, typeSection_tyI64ToI64, List.length_singleton, popN_push1,
        List.reverse_cons, List.reverse_nil, List.nil_append, valsMatchTypes, Val.ty,
        beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rcases evalCall_fnLd64 hm hrel oracle fuel ha idx with he | ht | ⟨hlt, hok⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨(m.arr64 ↑a)[idx.toNat], ?_, ?_⟩
        · rw [hok]; rfl
        · simp only [L.evalE, L.ld64, StateT.run, bind, StateT.bind, Except.bind, pure,
            Except.pure, get, getThe, MonadStateOf.get, StateT.get] at hei ⊢
          rw [hei]; simp only [hlt, ↓reduceDIte]; rfl
  | .len8 a, hwf, stk => by
    obtain ⟨len, _, hglen, _, ha8⟩ := hrel.arr8Rel a hwf
    right; right
    refine ⟨m.len8 a, ?_, rfl⟩
    simp only [compileExpr, evalInstrs, stepInstrs, stepInstr, hglen, ha8.lenEq, L.Mem.len8]
  | .len64 a, hwf, stk => by
    obtain ⟨len, _, hglen, _, ha64⟩ := hrel.arr64Rel ↑a hwf
    right; right
    refine ⟨m.len64 ↑a, ?_, rfl⟩
    simp only [compileExpr, evalInstrs, stepInstrs, stepInstr, hglen, ha64.lenEq, L.Mem.len64]
  | .cmpw c a b, hwf, stk => by
    simp only [exprWf, Bool.and_eq_true] at hwf
    obtain ⟨hwa, hwb⟩ := hwf
    simp only [compileExpr]
    rw [evalInstrs_append, evalInstrs_append]
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls a hwa stk with
      he | ht | ⟨x, hxa, hea⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxa]; dsimp only []
      rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls b hwb (.i64 x :: stk) with
        he | ht | ⟨y, hyb, heb⟩
      · left; rw [he]
      · right; left; rw [ht]
      · rw [hyb]; dsimp only []
        right; right; refine ⟨c.evalW x y, ?_, ?_⟩
        · simp only [evalInstrs, stepInstrs_cons]
          have hcmp := evalInstr_compileCmp mod oracle fuel fnRet lbls c x y stk locs st
          simp only [evalInstr] at hcmp
          rw [hcmp]
          cases hc : c.eval x y <;> simp [L.Cmp.evalW, hc, boolToI32, stepInstr, stepInstrs]
        · simp only [L.evalE, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure,
            Except.pure] at hea heb ⊢
          rw [hea]; dsimp only []; rw [heb]
  | .ldc d i, hwf, stk => by
    simp only [exprWf, Bool.and_eq_true] at hwf
    obtain ⟨hd, hwi⟩ := hwf
    simp only [compileExpr]
    rw [evalInstrs_append, evalInstrs_append]
    have hpre : evalInstrs mod oracle fuel fnRet lbls
        [.i64_const (UInt64.ofNat (L.romIdx d tab.rom)), .i64_const (UInt64.ofNat d.length)]
        stk locs st =
        .normal (.i64 (UInt64.ofNat d.length) :: .i64 (UInt64.ofNat (L.romIdx d tab.rom)) :: stk)
          locs st := rfl
    rw [hpre]; dsimp only []
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls i hwi
        (.i64 (UInt64.ofNat d.length) :: .i64 (UInt64.ofNat (L.romIdx d tab.rom)) :: stk) with
      he | ht | ⟨idx, hxi, hei⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxi]; dsimp only []
      simp only [evalInstrs, stepInstrs, stepInstr, mod_fnLdRomSlice hm, hm.typesEq,
        WasmLayout.mkFnLdRomSlice, typeSection_tyI64I64I64ToI64, List.length_cons,
        List.length_nil, Nat.reduceAdd, popN_push3, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true,
        Bool.and_self, ↓reduceIte]
      rcases evalCall_fnLdRomSlice hm oracle fuel d hd idx st hrel.romRel with
        he | ht | ⟨hlt, hok⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨d[idx.toNat].toUInt64, ?_, ?_⟩
        · rw [hok]; rfl
        · simp only [L.evalE, L.ldc, StateT.run, bind, StateT.bind, Except.bind, pure] at hei ⊢
          rw [hei]; simp only [hlt, ↓reduceDIte]; rfl
  | .glob g, hwf, stk => by
    simp only [exprWf, decide_eq_true_eq] at hwf
    right; right
    refine ⟨m.glob g, ?_, rfl⟩
    simp only [compileExpr, evalInstrs, stepInstrs, stepInstr, hrel.globsRel g hwf]
  | .ld64t a t i, hwf, stk => by
    simp only [exprWf, Bool.and_eq_true] at hwf
    obtain ⟨⟨ha, hwt⟩, hwi⟩ := hwf
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm (tab.adj64 a ha).1
    simp only [compileExpr]
    rw [evalInstrs_append, evalInstrs_append]
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls t hwt stk with
      he | ht | ⟨tv, hxt, het⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxt]; dsimp only []
      rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls i hwi (.i64 tv :: stk) with
        he | ht | ⟨idx, hxi, hei⟩
      · left; rw [he]
      · right; left; rw [ht]
      · rw [hxi]; dsimp only []
        simp only [evalInstrs, stepInstrs, stepInstr, mod_fnLd64t hm hj0, hm.typesEq,
          WasmLayout.mkFnLd64t, typeSection_tyI64I64ToI64, List.length_cons, List.length_nil,
          Nat.reduceAdd, popN_push2, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rcases evalCall_fnLd64t hm hrel oracle fuel ha tv idx with he | ht | ⟨hlt, hok⟩
        · left; rw [he]
        · right; left; rw [ht]
        · right; right; refine ⟨(m.arr64 (L.tierA a tv))[idx.toNat], ?_, ?_⟩
          · rw [hok]; rfl
          · simp only [L.evalE, L.ld64, StateT.run, bind, StateT.bind, Except.bind, pure,
              Except.pure, get, getThe, MonadStateOf.get, StateT.get] at het hei ⊢
            rw [het]; dsimp only []; rw [hei]; simp only [hlt, ↓reduceDIte]; rfl
  | .len64t a t, hwf, stk => by
    simp only [exprWf, Bool.and_eq_true] at hwf
    obtain ⟨ha, hwt⟩ := hwf
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm (tab.adj64 a ha).1
    simp only [compileExpr]
    rw [evalInstrs_append]
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls t hwt stk with
      he | ht | ⟨tv, hxt, het⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxt]; dsimp only []
      simp only [evalInstrs, stepInstrs, stepInstr, mod_fnLen64t hm hj0, hm.typesEq,
        WasmLayout.mkFnLen64t, typeSection_tyI64ToI64, List.length_singleton, popN_push1,
        List.reverse_cons, List.reverse_nil, List.nil_append, valsMatchTypes, Val.ty,
        beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rcases evalCall_fnLen64t hm hrel oracle fuel ha tv with he | hok
      · left; rw [he]
      · right; right; refine ⟨m.len64 (L.tierA a tv), ?_, ?_⟩
        · rw [hok]; rfl
        · simp only [L.evalE, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure,
            Except.pure, get, getThe, MonadStateOf.get, StateT.get] at het ⊢
          rw [het]
  | .ld8x8 (.arr a) i, hwf, stk => by
    simp only [exprWf, bsrcWf, Bool.and_eq_true] at hwf
    obtain ⟨ha, hwi⟩ := hwf
    have hp : tab.pos8 a < Lyt.nb := by rw [hm.nbEq]; exact tab.pos8_lt ha
    simp only [compileExpr]
    rw [evalInstrs_append]
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls i hwi stk with
      he | ht | ⟨idx, hxi, hei⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxi]; dsimp only []
      simp only [evalInstrs, stepInstrs, stepInstr, mod_fnLd8x8 hm hp, hm.typesEq,
        WasmLayout.mkFnLd8x8, typeSection_tyI64ToI64, List.length_singleton, popN_push1,
        List.reverse_cons, List.reverse_nil, List.nil_append, valsMatchTypes, Val.ty,
        beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rcases evalCall_fnLd8x8 hm hrel oracle fuel ha idx with he | ht | ⟨hok8, hok⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨L.le64 (m.arr8 a) idx.toNat, ?_, ?_⟩
        · rw [hok]; rfl
        · simp only [L.evalE, L.ld8x8, L.Mem.src8, StateT.run, bind, StateT.bind, Except.bind,
            pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get] at hei ⊢
          rw [hei]; simp only [hok8, ↓reduceIte]; rfl
  | .ld8x8 (.rom d) i, hwf, stk => by
    simp only [exprWf, bsrcWf, Bool.and_eq_true] at hwf
    obtain ⟨hd, hwi⟩ := hwf
    simp only [compileExpr]
    rw [evalInstrs_append, evalInstrs_append]
    have hpre : evalInstrs mod oracle fuel fnRet lbls
        [.i64_const (UInt64.ofNat (L.romIdx d tab.rom)), .i64_const (UInt64.ofNat d.length)]
        stk locs st =
        .normal (.i64 (UInt64.ofNat d.length) :: .i64 (UInt64.ofNat (L.romIdx d tab.rom)) :: stk)
          locs st := rfl
    rw [hpre]; dsimp only []
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls i hwi
        (.i64 (UInt64.ofNat d.length) :: .i64 (UInt64.ofNat (L.romIdx d tab.rom)) :: stk) with
      he | ht | ⟨idx, hxi, hei⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxi]; dsimp only []
      simp only [evalInstrs, stepInstrs, stepInstr, mod_fnLdRom8x8Slice hm, hm.typesEq,
        WasmLayout.mkFnLdRom8x8Slice, typeSection_tyI64I64I64ToI64, List.length_cons,
        List.length_nil, Nat.reduceAdd, popN_push3, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true,
        Bool.and_self, ↓reduceIte]
      rcases evalCall_fnLdRom8x8Slice hm oracle fuel d hd idx st hrel.romRel with
        he | ht | ⟨hok8, hok⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨L.le64 d.toArray idx.toNat, ?_, ?_⟩
        · rw [hok]; rfl
        · simp only [L.evalE, L.ld8x8, L.Mem.src8, StateT.run, bind, StateT.bind, Except.bind,
            pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get] at hei ⊢
          rw [hei]; simp only [List.size_toArray, hok8, ↓reduceIte]; rfl
  | .ld32t a t i, hwf, stk => by
    simp only [exprWf, Bool.and_eq_true] at hwf
    obtain ⟨⟨ha, hwt⟩, hwi⟩ := hwf
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm (tier32Dom_dom0 ha)
    simp only [compileExpr]
    rw [evalInstrs_append, evalInstrs_append]
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls t hwt stk with
      he | ht | ⟨tv, hxt, het⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxt]; dsimp only []
      rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls i hwi (.i64 tv :: stk) with
        he | ht | ⟨idx, hxi, hei⟩
      · left; rw [he]
      · right; left; rw [ht]
      · rw [hxi]; dsimp only []
        simp only [evalInstrs, stepInstrs, stepInstr, mod_fnLd32t hm hj0, hm.typesEq,
          WasmLayout.mkFnLd32t, typeSection_tyI64I64ToI64, List.length_cons, List.length_nil,
          Nat.reduceAdd, popN_push2, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        have hcall32 :
            evalCall mod oracle fuel (Lyt.fnLd32t (wordIdx tab ↑a)) [.i64 tv, .i64 idx] st = .exhausted ∨
            evalCall mod oracle fuel (Lyt.fnLd32t (wordIdx tab ↑a)) [.i64 tv, .i64 idx] st = .trap ∨
            ∃ (h : (idx / 2).toNat < (m.arr64 (L.tierA a tv)).size),
              evalCall mod oracle fuel (Lyt.fnLd32t (wordIdx tab ↑a)) [.i64 tv, .i64 idx] st =
                .ok [.i64 (L.half32 (m.arr64 (L.tierA a tv))[(idx / 2).toNat] idx)] st := by
          rcases tier32Dom_cases ha with ⟨rfl, h0⟩ | h1
          · simp only [L.evalE, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at het
            obtain ⟨rfl, _⟩ := het
            exact evalCall_fnLd32t_t0 hm hrel oracle fuel h0 idx
          · exact evalCall_fnLd32t hm hrel oracle fuel h1 tv idx
        rcases hcall32 with he | ht | ⟨hlt, hok⟩
        · left; rw [he]
        · right; left; rw [ht]
        · right; right; refine ⟨L.half32 (m.arr64 (L.tierA a tv))[(idx / 2).toNat] idx, ?_, ?_⟩
          · rw [hok]; rfl
          · simp only [L.evalE, L.ld32, StateT.run, bind, StateT.bind, Except.bind, pure,
              Except.pure, get, getThe, MonadStateOf.get, StateT.get] at het hei ⊢
            rw [het]; dsimp only []; rw [hei]; simp only [hlt, ↓reduceDIte]; rfl
  | .ld32h a t i hi, hwf, stk => by
    simp only [exprWf, Bool.and_eq_true] at hwf
    obtain ⟨⟨ha, hwt⟩, hwi⟩ := hwf
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm (tab.adj64 a ha).1
    simp only [compileExpr]
    rw [evalInstrs_append, evalInstrs_append]
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls t hwt stk with
      he | ht | ⟨tv, hxt, het⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxt]; dsimp only []
      rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls i hwi (.i64 tv :: stk) with
        he | ht | ⟨idx, hxi, hei⟩
      · left; rw [he]
      · right; left; rw [ht]
      · rw [hxi]; dsimp only []
        simp only [evalInstrs, stepInstrs, stepInstr, mod_fnLd32ht hm hj0, hm.typesEq,
          WasmLayout.mkFnLd32ht, typeSection_tyI64I64I32ToI64, List.length_cons, List.length_nil,
          Nat.reduceAdd, popN_push3, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rcases evalCall_fnLd32ht hm hrel oracle fuel ha tv idx hi with he | ht | ⟨hlt, hok⟩
        · left; rw [he]
        · right; left; rw [ht]
        · right; right; refine ⟨L.half32b hi (m.arr64 (L.tierA a tv))[idx.toNat], ?_, ?_⟩
          · rw [hok]; rfl
          · simp only [L.evalE, L.ld64, StateT.run, bind, StateT.bind, Except.bind, pure,
              Except.pure, get, getThe, MonadStateOf.get, StateT.get] at het hei ⊢
            rw [het]; dsimp only []; rw [hei]; simp only [hlt, ↓reduceDIte]; rfl

/-! ## Expression list compilation (`es.flatMap compileExpr`) -/

theorem evalInstrs_compileExprs {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store} {nloc : Nat} {loc : L.Locals} {locs : Array Val}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (hloc : LocRel nloc loc locs)
    (oracle : GrowOracle) (fuel : Nat) (fnRet : Nat) (lbls : List Nat) :
    ∀ (es : List L.Expr), es.all (exprWf tab nloc) = true →
      ∀ (stk : List Val),
        evalInstrs mod oracle fuel fnRet lbls (es.flatMap (compileExpr tab Lyt)) stk locs st = .exhausted ∨
        evalInstrs mod oracle fuel fnRet lbls (es.flatMap (compileExpr tab Lyt)) stk locs st = .trap ∨
        ∃ vs : List L.Word,
          vs.length = es.length ∧
          evalInstrs mod oracle fuel fnRet lbls (es.flatMap (compileExpr tab Lyt)) stk locs st =
            .normal ((vs.map Val.i64).reverse ++ stk) locs st ∧
          (L.evalArgs es).run ⟨m, loc⟩ = .ok (vs, ⟨m, loc⟩)
  | [], _, stk => by
    right; right; exact ⟨[], rfl, rfl, rfl⟩
  | e :: es, hwf, stk => by
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    obtain ⟨hwe, hwes⟩ := hwf
    simp only [List.flatMap_cons]
    rw [evalInstrs_append]
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls e hwe stk with
      he | ht | ⟨v, hxv, hev⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxv]; dsimp only []
      rcases evalInstrs_compileExprs hm hrel hloc oracle fuel fnRet lbls es hwes (.i64 v :: stk) with
        he | ht | ⟨vs, hlen, hxs, hes⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right
        refine ⟨v :: vs, by simp [hlen], ?_, ?_⟩
        · rw [hxs]; simp [List.reverse_cons, List.append_assoc]
        · simp only [L.evalArgs, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure,
            Except.pure] at hev hes ⊢
          rw [hev]; dsimp only []; rw [hes]

/-! ## Condition compilation soundness (`compileCond`, short-circuiting) -/

theorem evalInstrs_compileCond {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store} {nloc : Nat} {loc : L.Locals} {locs : Array Val}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (hloc : LocRel nloc loc locs)
    (oracle : GrowOracle) (fuel : Nat) (fnRet : Nat) (lbls : List Nat) :
    ∀ (c : L.Cond), condWf tab nloc c = true →
      ∀ (stk : List Val),
        evalInstrs mod oracle fuel fnRet lbls (compileCond tab Lyt c) stk locs st = .exhausted ∨
        evalInstrs mod oracle fuel fnRet lbls (compileCond tab Lyt c) stk locs st = .trap ∨
        ∃ b : Bool,
          evalInstrs mod oracle fuel fnRet lbls (compileCond tab Lyt c) stk locs st =
            .normal (boolToI32 b :: stk) locs st ∧
          (L.evalC c).run ⟨m, loc⟩ = .ok (b, ⟨m, loc⟩)
  | .cmp op a b, hwf, stk => by
    simp only [condWf, Bool.and_eq_true] at hwf
    obtain ⟨hwa, hwb⟩ := hwf
    simp only [compileCond]
    rw [evalInstrs_append, evalInstrs_append]
    rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls a hwa stk with
      he | ht | ⟨x, hxa, hea⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxa]; dsimp only []
      rcases evalInstrs_compileExpr hm hrel hloc oracle fuel fnRet lbls b hwb (.i64 x :: stk) with
        he | ht | ⟨y, hyb, heb⟩
      · left; rw [he]
      · right; left; rw [ht]
      · rw [hyb]; dsimp only []
        right; right; refine ⟨op.eval x y, ?_, ?_⟩
        · simp only [evalInstrs, stepInstrs_cons, stepInstrs_nil]
          have hc := evalInstr_compileCmp mod oracle fuel fnRet lbls op x y stk locs st
          simp only [evalInstr] at hc
          rw [hc]
        · simp only [L.evalC, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure,
            Except.pure] at hea heb ⊢
          rw [hea]; dsimp only []; rw [heb]
  | .and p q, hwf, stk => by
    simp only [condWf, Bool.and_eq_true] at hwf
    obtain ⟨hwp, hwq⟩ := hwf
    simp only [compileCond]
    rw [evalInstrs_append]
    rcases evalInstrs_compileCond hm hrel hloc oracle fuel fnRet lbls p hwp stk with
      he | ht | ⟨bp, hxp, hep⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxp]; dsimp only []
      cases bp with
      | false =>
        right; right; refine ⟨false, ?_, ?_⟩
        · simp [evalInstrs, stepInstrs, stepInstr, boolToI32, BlockType.results, valsMatchTypes, Val.ty]
        · simp only [L.evalC, StateT.run, bind, StateT.bind, Except.bind, pure] at hep ⊢
          rw [hep]; rfl
      | true =>
        simp only [evalInstrs, stepInstrs, stepInstr, boolToI32_true,
          show ((1 : UInt32) != 0) = true by decide, ↓reduceIte,
          BlockType.results, List.length_singleton]
        rcases evalInstrs_compileCond hm hrel hloc oracle fuel fnRet (1 :: lbls) q hwq [] with
          he | ht | ⟨bq, hxq, heq⟩
        · left; simp only [evalInstrs] at he; rw [he]
        · right; left; simp only [evalInstrs] at ht; rw [ht]
        · right; right; refine ⟨bq, ?_, ?_⟩
          · simp only [evalInstrs] at hxq; rw [hxq]
            cases bq <;> simp [boolToI32, valsMatchTypes, Val.ty]
          · simp only [L.evalC, StateT.run, bind, StateT.bind, Except.bind, pure] at hep heq ⊢
            rw [hep]; exact heq
  | .or p q, hwf, stk => by
    simp only [condWf, Bool.and_eq_true] at hwf
    obtain ⟨hwp, hwq⟩ := hwf
    simp only [compileCond]
    rw [evalInstrs_append]
    rcases evalInstrs_compileCond hm hrel hloc oracle fuel fnRet lbls p hwp stk with
      he | ht | ⟨bp, hxp, hep⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxp]; dsimp only []
      cases bp with
      | true =>
        right; right; refine ⟨true, ?_, ?_⟩
        · simp [evalInstrs, stepInstrs, stepInstr, boolToI32, BlockType.results, valsMatchTypes, Val.ty]
        · simp only [L.evalC, StateT.run, bind, StateT.bind, Except.bind, pure] at hep ⊢
          rw [hep]; rfl
      | false =>
        simp only [evalInstrs, stepInstrs, stepInstr, boolToI32_false, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, BlockType.results, List.length_singleton]
        rcases evalInstrs_compileCond hm hrel hloc oracle fuel fnRet (1 :: lbls) q hwq [] with
          he | ht | ⟨bq, hxq, heq⟩
        · left; simp only [evalInstrs] at he; rw [he]
        · right; left; simp only [evalInstrs] at ht; rw [ht]
        · right; right; refine ⟨bq, ?_, ?_⟩
          · simp only [evalInstrs] at hxq; rw [hxq]
            cases bq <;> simp [boolToI32, valsMatchTypes, Val.ty]
          · simp only [L.evalC, StateT.run, bind, StateT.bind, Except.bind, pure] at hep heq ⊢
            rw [hep]; exact heq
  | .not p, hwf, stk => by
    simp only [condWf] at hwf
    simp only [compileCond]
    rw [evalInstrs_append]
    rcases evalInstrs_compileCond hm hrel hloc oracle fuel fnRet lbls p hwf stk with
      he | ht | ⟨bp, hxp, hep⟩
    · left; rw [he]
    · right; left; rw [ht]
    · rw [hxp]; dsimp only []
      right; right; refine ⟨!bp, ?_, ?_⟩
      · cases bp <;> rfl
      · simp only [L.evalC, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure,
          Except.pure] at hep ⊢
        rw [hep]

/-! ## Block-primitive operand emitters (`emitWArr*`, `emitBSrc*`, `emitSliceCheck`) -/

theorem evalInstrs_emitSliceCheck (mod : Module) (oracle : GrowOracle) (fuel : Nat)
    (fnRet : Nat) (lbls : List Nat) (idxLoc lenLoc capLoc : Nat)
    (idx len cap : UInt64) (stk : List Val) (locs : Array Val) (st : Store)
    (hi : locs[idxLoc]? = some (.i64 idx))
    (hl : locs[lenLoc]? = some (.i64 len))
    (hc : locs[capLoc]? = some (.i64 cap)) :
    evalInstrs mod oracle fuel fnRet lbls (emitSliceCheck idxLoc lenLoc capLoc) stk locs st = .trap ∨
    (idx.toNat + len.toNat ≤ cap.toNat ∧
      evalInstrs mod oracle fuel fnRet lbls (emitSliceCheck idxLoc lenLoc capLoc) stk locs st =
        .normal stk locs st) := by
  simp only [emitSliceCheck, evalInstrs, stepInstrs, stepInstr, hi, hc]
  by_cases h1 : cap < idx
  · left
    simp only [h1, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
      ↓reduceIte]
  · have hle1 : idx.toNat ≤ cap.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.mpr h1; omega
    have hsub : (cap - idx).toNat = cap.toNat - idx.toNat := u64_sub_toNat_of_le hle1
    simp only [h1, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
      beq_self_eq_true, Bool.and_true, List.nil_append, hl, hc, hi]
    by_cases h2 : cap - idx < len
    · left
      simp only [h2, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
        ↓reduceIte]
    · have hle2 : len.toNat ≤ cap.toNat - idx.toNat := by
        have := mt UInt64.lt_iff_toNat_lt.mpr h2; omega
      right; refine ⟨by omega, ?_⟩
      simp only [h2, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, List.length_nil, List.reverse_nil, valsMatchTypes, beq_self_eq_true,
        Bool.and_true, List.nil_append]

theorem evalInstrs_emitWArrLen {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat) (fnRet : Nat) (lbls : List Nat)
    (w : L.WArr) (nloc : Nat) (hw : warrWf tab nloc w = true)
    (tierLoc : Nat) (tv : UInt64) (stk : List Val) (locs : Array Val)
    (htv : locs[tierLoc]? = some (.i64 tv)) :
    let arr : L.TieredArray := match w with | .plain a => ↑a | .tier a _ => L.tierA a tv
    evalInstrs mod oracle fuel fnRet lbls (emitWArrLen tab Lyt w tierLoc) stk locs st = .exhausted ∨
    evalInstrs mod oracle fuel fnRet lbls (emitWArrLen tab Lyt w tierLoc) stk locs st =
      .normal (.i64 (m.len64 arr) :: stk) locs st := by
  cases w with
  | plain a =>
    obtain ⟨len, _, hglen, _, ha64⟩ := hrel.arr64Rel ↑a hw
    right
    simp only [emitWArrLen, evalInstrs, stepInstrs, stepInstr, hglen, ha64.lenEq, L.Mem.len64]
  | tier a t =>
    simp only [warrWf, Bool.and_eq_true] at hw
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm (tab.adj64 a hw.1).1
    simp only [emitWArrLen, evalInstrs, stepInstrs, stepInstr, htv, mod_fnLen64t hm hj0,
      hm.typesEq, WasmLayout.mkFnLen64t, typeSection_tyI64ToI64, List.length_singleton,
      popN_push1, List.reverse_cons, List.reverse_nil, List.nil_append, valsMatchTypes, Val.ty,
      beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rcases evalCall_fnLen64t hm hrel oracle fuel hw.1 tv with he | hok
    · left; rw [he]
    · right; rw [hok]; rfl

theorem evalInstrs_emitBSrcLen {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat) (fnRet : Nat) (lbls : List Nat)
    (s : L.BSrc) (hs : bsrcWf tab s = true) (stk : List Val) (locs : Array Val) :
    evalInstrs mod oracle fuel fnRet lbls (emitBSrcLen tab Lyt s) stk locs st =
      .normal (.i64 (UInt64.ofNat (m.src8 s).size) :: stk) locs st := by
  cases s with
  | arr a =>
    obtain ⟨len, _, hglen, _, ha8⟩ := hrel.arr8Rel a hs
    simp only [emitBSrcLen, evalInstrs, stepInstrs, stepInstr, hglen, ha8.lenEq, L.Mem.src8]
  | rom d =>
    simp only [emitBSrcLen, evalInstrs, stepInstrs, stepInstr, L.Mem.src8, List.size_toArray]

end ConAguaWasm.Compiler
