import ConAguaWasm.Compiler.DriverInit

/-!
# End-to-End Driver Soundness Proofs (`ConAguaWasm.Compiler.DriverProof`)

Proves simulation soundness for every exported WebAssembly 3.0 driver entry point,
quantified over ALL Wasm interpreter fuels and ALL non-deterministic `GrowOracle`s:
- `evalCall_fnCopyInFromSol`: copies solution bytes from `mem_sol` to `mem_in` (`cmpInCfg`).
- `evalCall_fnCopyHdrfFromOut` & `evalInstrs_emitSeqMem0`: builds `seqMem0Cfg`.
- `evalCall_caStart`: sequential single-file checker (`ca_start`).
- `evalCall_caStartC`: sequential `--compare` checker (`ca_start_c`).
- `evalCall_caStartA`: parallel single-file Phase A (`ca_start_a`).
- `evalCall_caCheckB`: parallel worker Phase B (`ca_check_b`) preserving `WorkerInv`
  and proving read-only preservation of frozen arrays via `gFrozenRO = 1`.
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-! ## Helper: `fnCopyInFromSol` -/

private theorem evalLoop_copyInFromSol (mod : Module) (oracle : GrowOracle)
    (inMem solMemIdx : Nat) (bS : ByteArray) (solMem : MemInst)
    (hne : inMem ≠ solMemIdx)
    (hSolA8 : Arr8Rel bS.data (UInt64.ofNat bS.size) solMem)
    (hSolLenLt : bS.size ≤ maxByteLen) :
    let body : List Instr := [
      .local_get 1, .local_get 0, .i64_ge_u, .br_if 1,
      .local_get 1,
      .local_get 1,
      .i32_load8_u { align := 0, memIdx := solMemIdx, offset := 0 },
      .i32_store8 { align := 0, memIdx := inMem, offset := 0 },
      .local_get 1, .i64_const 1, .i64_add, .local_set 1,
      .br 0
    ]
    ∀ (fuel : Nat) (k : Nat) (hk : k ≤ bS.size) (inMem0 : MemInst) (st : Store) (loc2 loc3 : Val),
      st.mems[solMemIdx]? = some solMem →
      st.mems[inMem]? = some inMem0 →
      inMem0.Wf → inMem0.is64 = true → (hFit : bS.size ≤ inMem0.data.size) →
      (∀ i (hi : i < k), inMem0.data[i]'(by omega) = bS.data[i]'(Nat.lt_of_lt_of_le hi hk)) →
      let locs : Array Val := #[.i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat k), loc2, loc3]
      evalInstr mod oracle fuel 0 [0, 0] (.loop .empty body) [] locs st = .exhausted ∨
      evalInstr mod oracle fuel 0 [0, 0] (.loop .empty body) [] locs st = .trap ∨
      ∃ locs' st' inMem',
        evalInstr mod oracle fuel 0 [0, 0] (.loop .empty body) [] locs st = .br 0 [] locs' st' ∧
        st'.globals = st.globals ∧ st'.tables = st.tables ∧ st'.mems.size = st.mems.size ∧
        st'.mems[inMem]? = some inMem' ∧
        (∀ j, j ≠ inMem → st'.mems[j]? = st.mems[j]?) ∧
        inMem'.pages = inMem0.pages ∧ inMem'.max = inMem0.max ∧
        inMem'.is64 = true ∧
        inMem'.Wf ∧ bS.size ≤ inMem'.data.size ∧
        ∀ i (hi : i < bS.size) (h : i < inMem'.data.size), inMem'.data[i]'h = bS.data[i]'hi := by
  intro body fuel
  induction fuel with
  | zero =>
    intro k hk inMem0 st loc2 loc3 hSol hIn hWf hInIs64 hFit hPre locs
    have hmb : maxByteLen = 2 ^ 34 := rfl
    have hk64 : (UInt64.ofNat k).toNat = k := u64_ofNat_toNat_of_lt (by omega)
    have hlen64 : (UInt64.ofNat bS.size).toNat = bS.size := u64_ofNat_toNat_of_lt (by omega)
    by_cases hdone : bS.size ≤ k
    · have hge : UInt64.ofNat bS.size ≤ UInt64.ofNat k := by rw [UInt64.le_iff_toNat_le, hk64, hlen64]; exact hdone
      have hev : evalInstr mod oracle 0 0 [0, 0] (.loop .empty body) [] locs st = .br 0 [] locs st := by
        simp only [evalInstr, stepInstr, stepInstrs, BlockType.results, List.length_nil, body, locs]
        simp [hge, boolToI32_true, popN]
      right; right
      refine ⟨locs, st, inMem0, hev, rfl, rfl, rfl, hIn, fun _ _ => rfl, rfl, rfl, hInIs64, hWf, hFit, fun i hi _ => ?_⟩
      exact hPre i (by omega)
    · have hlt : k < bS.size := by omega
      have hnge : ¬ (UInt64.ofNat bS.size ≤ UInt64.ofNat k) := by rw [UInt64.le_iff_toNat_le, hk64, hlen64]; omega
      let bVal := bS.data[k]'hlt
      have hSolByte : readU8 solMem.data k = some bVal := by
        rw [readU8_eq_some (Nat.lt_of_lt_of_le hlt hSolA8.fit)]
        exact congrArg some (hSolA8.bytes k hlt)
      have hInLt : inMem < st.mems.size := (Array.getElem?_eq_some_iff.mp hIn).1
      have hInGet' : st.mems[inMem]'hInLt = inMem0 := (Array.getElem?_eq_some_iff.mp hIn).2
      let inMem1 : MemInst := { inMem0 with data := inMem0.data.set k bVal (by omega) }
      let st1 : Store := { st with mems := st.mems.set inMem inMem1 hInLt }
      have hWr : writeU8 inMem0.data k bVal = some inMem1.data := writeU8_eq_some _ (by omega)
      have hu8 : bVal.toUInt32.toUInt8 = bVal := by
        apply UInt8.toNat_inj.mp; simp [UInt32.toUInt8]
      have hkSucc : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, hk64, show (1 : UInt64).toNat = 1 by decide,
          u64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      left
      rw [evalInstr_loop_empty]
      have hloc0 : locs[0]? = some (.i64 (UInt64.ofNat bS.size)) := rfl
      have hloc1 : locs[1]? = some (.i64 (UInt64.ofNat k)) := rfl
      have hbodySplit : body =
          [.local_get 1, .local_get 0, .i64_ge_u, .br_if 1,
           .local_get 1, .local_get 1,
           .i32_load8_u { align := 0, memIdx := solMemIdx, offset := 0 },
           .i32_store8 { align := 0, memIdx := inMem, offset := 0 }] ++
          [.local_get 1, .i64_const 1, .i64_add, .local_set 1, .br 0] := rfl
      have hbody1 : evalInstrs mod oracle 0 0 [0, 0, 0]
          [.local_get 1, .local_get 0, .i64_ge_u, .br_if 1,
           .local_get 1, .local_get 1,
           .i32_load8_u { align := 0, memIdx := solMemIdx, offset := 0 },
           .i32_store8 { align := 0, memIdx := inMem, offset := 0 }] [] locs st =
          .normal [] locs st1 := by
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc1]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc0]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hnge, decide_false, boolToI32_false]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc1]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc1]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hSol, memAddrNat, hSolA8.is64, ↓reduceIte, hk64, Nat.add_zero, hSolByte]
        rw [evalInstrs_singleton]; simp only [evalInstr, stepInstr, hInLt, ↓reduceDIte, hInGet', memAddrNat, hInIs64, ↓reduceIte, hk64, Nat.add_zero, hu8, hWr, st1, inMem1]
      have hbody2 : evalInstrs mod oracle 0 0 [0, 0, 0]
          [.local_get 1, .i64_const 1, .i64_add, .local_set 1, .br 0] [] locs st1 =
          .br 0 [] #[.i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat (k + 1)), loc2, loc3] st1 := by
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc1]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hkSucc]
        rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle 0 0 [0, 0, 0] [] locs st1 hloc1]
        dsimp only []
        rw [evalInstrs_singleton]; simp only [evalInstr, stepInstr, popN]; rfl
      have hbody : evalInstrs mod oracle 0 0 [0, 0, 0] body [] locs st =
          .br 0 [] #[.i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat (k + 1)), loc2, loc3] st1 := by
        rw [hbodySplit, evalInstrs_append, hbody1]; exact hbody2
      rw [hbody]; rfl
  | succ fuel ih =>
    intro k hk inMem0 st loc2 loc3 hSol hIn hWf hInIs64 hFit hPre locs
    have hmb : maxByteLen = 2 ^ 34 := rfl
    have hk64 : (UInt64.ofNat k).toNat = k := u64_ofNat_toNat_of_lt (by omega)
    have hlen64 : (UInt64.ofNat bS.size).toNat = bS.size := u64_ofNat_toNat_of_lt (by omega)
    by_cases hdone : bS.size ≤ k
    · have hge : UInt64.ofNat bS.size ≤ UInt64.ofNat k := by rw [UInt64.le_iff_toNat_le, hk64, hlen64]; exact hdone
      have hev : evalInstr mod oracle (fuel + 1) 0 [0, 0] (.loop .empty body) [] locs st = .br 0 [] locs st := by
        simp only [evalInstr, stepInstr, stepInstrs, BlockType.results, List.length_nil, body, locs]
        simp [hge, boolToI32_true, popN]
      right; right
      refine ⟨locs, st, inMem0, hev, rfl, rfl, rfl, hIn, fun _ _ => rfl, rfl, rfl, hInIs64, hWf, hFit, fun i hi _ => ?_⟩
      exact hPre i (by omega)
    · have hlt : k < bS.size := by omega
      have hnge : ¬ (UInt64.ofNat bS.size ≤ UInt64.ofNat k) := by rw [UInt64.le_iff_toNat_le, hk64, hlen64]; omega
      let bVal := bS.data[k]'hlt
      have hSolByte : readU8 solMem.data k = some bVal := by
        rw [readU8_eq_some (Nat.lt_of_lt_of_le hlt hSolA8.fit)]
        exact congrArg some (hSolA8.bytes k hlt)
      have hInLt : inMem < st.mems.size := (Array.getElem?_eq_some_iff.mp hIn).1
      have hInGet' : st.mems[inMem]'hInLt = inMem0 := (Array.getElem?_eq_some_iff.mp hIn).2
      let inMem1 : MemInst := { inMem0 with data := inMem0.data.set k bVal (by omega) }
      let st1 : Store := { st with mems := st.mems.set inMem inMem1 hInLt }
      have hWr : writeU8 inMem0.data k bVal = some inMem1.data := writeU8_eq_some _ (by omega)
      have hu8 : bVal.toUInt32.toUInt8 = bVal := by
        apply UInt8.toNat_inj.mp; simp [UInt32.toUInt8]
      have hkSucc : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, hk64, show (1 : UInt64).toNat = 1 by decide,
          u64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [evalInstr_loop_empty]
      have hloc0 : locs[0]? = some (.i64 (UInt64.ofNat bS.size)) := rfl
      have hloc1 : locs[1]? = some (.i64 (UInt64.ofNat k)) := rfl
      have hbodySplit : body =
          [.local_get 1, .local_get 0, .i64_ge_u, .br_if 1,
           .local_get 1, .local_get 1,
           .i32_load8_u { align := 0, memIdx := solMemIdx, offset := 0 },
           .i32_store8 { align := 0, memIdx := inMem, offset := 0 }] ++
          [.local_get 1, .i64_const 1, .i64_add, .local_set 1, .br 0] := rfl
      have hbody1 : evalInstrs mod oracle (fuel + 1) 0 [0, 0, 0]
          [.local_get 1, .local_get 0, .i64_ge_u, .br_if 1,
           .local_get 1, .local_get 1,
           .i32_load8_u { align := 0, memIdx := solMemIdx, offset := 0 },
           .i32_store8 { align := 0, memIdx := inMem, offset := 0 }] [] locs st =
          .normal [] locs st1 := by
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc1]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc0]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hnge, decide_false, boolToI32_false]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc1]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc1]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hSol, memAddrNat, hSolA8.is64, ↓reduceIte, hk64, Nat.add_zero, hSolByte]
        rw [evalInstrs_singleton]; simp only [evalInstr, stepInstr, hInLt, ↓reduceDIte, hInGet', memAddrNat, hInIs64, ↓reduceIte, hk64, Nat.add_zero, hu8, hWr, st1, inMem1]
      have hbody2 : evalInstrs mod oracle (fuel + 1) 0 [0, 0, 0]
          [.local_get 1, .i64_const 1, .i64_add, .local_set 1, .br 0] [] locs st1 =
          .br 0 [] #[.i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat (k + 1)), loc2, loc3] st1 := by
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc1]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hkSucc]
        rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle (fuel + 1) 0 [0, 0, 0] [] locs st1 hloc1]
        dsimp only []
        rw [evalInstrs_singleton]; simp only [evalInstr, stepInstr, popN]; rfl
      have hbody : evalInstrs mod oracle (fuel + 1) 0 [0, 0, 0] body [] locs st =
          .br 0 [] #[.i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat (k + 1)), loc2, loc3] st1 := by
        rw [hbodySplit, evalInstrs_append, hbody1]; exact hbody2
      rw [hbody]; dsimp only []
      have hSol1 : st1.mems[solMemIdx]? = some solMem := by
        rw [Array.getElem?_set_ne hInLt hne]; exact hSol
      have hIn1 : st1.mems[inMem]? = some inMem1 := Array.getElem?_set_self hInLt
      have hWf1 : inMem1.Wf := ⟨by simp [inMem1, hWf.1], hWf.2.1, hWf.2.2⟩
      have hInIs64_1 : inMem1.is64 = true := hInIs64
      have hFit1 : bS.size ≤ inMem1.data.size := by simp [inMem1, hFit]
      have hPre1 : ∀ i (hi : i < k + 1),
          inMem1.data[i]'(by simp [inMem1]; omega) = bS.data[i]'(Nat.lt_of_lt_of_le hi (show k + 1 ≤ bS.data.size from by change k + 1 ≤ bS.size; omega)) := by
        intro i hi
        by_cases hik : i = k
        · subst hik; simp [inMem1, bVal]
        · simp only [inMem1]; rw [Array.getElem_set_ne (h := by omega)]; exact hPre i (by omega)
      have hEqLoop : evalLoop mod oracle (fuel + 1) .empty body 0 [0, 0]
            #[.i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat (k + 1)), loc2, loc3] st1 =
          evalInstr mod oracle fuel 0 [0, 0] (.loop .empty body) []
            #[.i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat (k + 1)), loc2, loc3] st1 := rfl
      rw [hEqLoop]
      rcases ih (k + 1) (by omega) inMem1 st1 loc2 loc3 hSol1 hIn1 hWf1 hInIs64_1 hFit1 hPre1 with
        he | ht | ⟨locs', st', inMem', hloop, hgl', htb', hmsz', hIn', hOth', hpg', hmax', his64', hWf', hFit', hAll'⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right
        refine ⟨locs', st', inMem', by rw [hloop], hgl', htb', by simpa [st1] using hmsz', hIn', ?_, hpg', hmax', his64', hWf', hFit', hAll'⟩
        intro j hj
        rw [hOth' j hj]
        exact Array.getElem?_set_ne hInLt (Ne.symm hj)

private theorem evalCall_void_body (mod : Module) (oracle : GrowOracle) (wf fnIdx : Nat)
    (fn : Func) (args : List Val) (params : List ValType) (st : Store)
    (hfn : mod.funcs[fnIdx]? = some fn)
    (hty : mod.types[fn.typeIdx]? = some { params := params, results := [] })
    (hmatch : valsMatchTypes args params = true) :
    let locs := (args ++ fn.flatLocals.map ValType.defaultVal).toArray
    evalCall mod oracle (wf + 1) fnIdx args st =
      match evalInstrs mod oracle wf 0 [0] fn.body [] locs st with
      | .normal [] _ st' => .ok [] st'
      | .br 0 [] _ st' => .ok [] st'
      | .ret [] st' => .ok [] st'
      | .exhausted => .exhausted
      | _ => .trap := by
  intro locs
  simp only [evalCall, hfn, hty, hmatch, ↓reduceIte, List.length_nil]
  dsimp only [evalInstrs]
  cases stepInstrs mod oracle (evalLoop mod oracle wf) (evalCall mod oracle wf) 0 [0] fn.body [] locs st with
  | normal stk _ _ => cases stk <;> simp [valsMatchTypes]
  | br d vs _ _ => cases d with | zero => cases vs <;> simp [valsMatchTypes] | succ _ => rfl
  | ret vs _ => cases vs <;> simp [valsMatchTypes]
  | trap => rfl
  | exhausted => rfl

theorem evalCall_fnCopyInFromSol {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {frozenRO : Bool} (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (oracle : GrowOracle) (fuel : Nat) (bS : ByteArray) (m : L.Mem) (st : Store)
    (hrel : MemRel tab (driverLayout tab p cfg) frozenRO m st)
    (hSol : ∃ solMem, st.mems[(driverLayout tab p cfg).memSol]? = some solMem ∧
      Arr8Rel bS.data (UInt64.ofNat bS.size) solMem) :
    let Lyt := driverLayout tab p cfg
    let mod := compileCheckerModule tab fnTree p cfg
    evalCall mod oracle fuel Lyt.fnCopyInFromSol [.i64 (UInt64.ofNat bS.size)] st = .exhausted ∨
    evalCall mod oracle fuel Lyt.fnCopyInFromSol [.i64 (UInt64.ofNat bS.size)] st = .trap ∨
    ∃ st',
      evalCall mod oracle fuel Lyt.fnCopyInFromSol [.i64 (UInt64.ofNat bS.size)] st = .ok [] st' ∧
      MemRel tab Lyt frozenRO (cmpInCfg cfg m bS) st' ∧
      st'.mems[Lyt.memSol]? = st.mems[Lyt.memSol]? ∧
      st'.mems[Lyt.memBuf]? = st.mems[Lyt.memBuf]? := by
  intro Lyt mod
  cases fuel with
  | zero => exact Or.inl rfl
  | succ wf =>
    have hpm : ProgModWf tab Lyt fnTree p mod := compileCheckerModule_progModWf (cfg := cfg) hp hcfg
    have hm := hpm.toModuleWfFor
    have hrel : MemRel tab Lyt frozenRO m st := hrel
    obtain ⟨checkIdx, _, hfind, _, _, _⟩ := hcfg.checkIdx
    obtain ⟨solMem, hSolGet, hSolA8⟩ := hSol
    have hSolGet : st.mems[Lyt.memSol]? = some solMem := hSolGet
    obtain ⟨inLen0, inMem0, hInGLen, hInGet, hInA8⟩ := hrel.arr8Rel cfg.inArr hcfg.inDom
    have hInLt := tab.pos8_lt hcfg.inDom
    have hnb := hm.nbEq; have hnw := hm.nwEq; have hng := hm.ngEq
    have hmb : maxByteLen = 2 ^ 34 := rfl
    have hps : pageSize = 65536 := rfl
    have hcp : capPages = 262144 := rfl
    have hmp64 : maxPages64 = 2 ^ 48 := rfl
    have hInIs64 : inMem0.is64 = true := hInA8.is64
    have hmpOf : maxPagesOf inMem0.is64 = maxPages64 := by rw [hInIs64]; rfl
    have hbSLt : bS.size ≤ maxByteLen := hSolA8.lenLt
    have hmaxp : 1 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    let fn := Driver.mkFnCopyInFromSol tab Lyt cfg
    have hfnGet : mod.funcs[Lyt.fnCopyInFromSol]? = some fn := mod_fnCopyInFromSol tab fnTree p cfg hfind
    have hty : mod.types[fn.typeIdx]? = some { params := [.i64], results := [] } := by
      rw [hm.typesEq]; exact typeSection_tyVoid Lyt hmaxp
    have hmatch : valsMatchTypes [.i64 (UInt64.ofNat bS.size)] [.i64] = true := rfl
    let locs0 : Array Val := #[.i64 (UInt64.ofNat bS.size), .i64 0, .i64 0, .i64 0]
    have hflat : (([Val.i64 (UInt64.ofNat bS.size)] ++ fn.flatLocals.map ValType.defaultVal).toArray : Array Val) = locs0 := rfl
    rw [evalCall_void_body mod oracle wf Lyt.fnCopyInFromSol fn [.i64 (UInt64.ofNat bS.size)] [.i64] st hfnGet hty hmatch, hflat]
    -- Compute needPages and curPages
    let needPages : Nat := (bS.size + 65535) / 65536
    have hneedLe : needPages ≤ capPages := by simp only [needPages]; omega
    have hneedCalc : (UInt64.ofNat bS.size + 65535) >>> 16 = UInt64.ofNat needPages := by
      apply UInt64.toNat_inj.mp
      have hb64 : (UInt64.ofNat bS.size).toNat = bS.size := u64_ofNat_toNat_of_lt (by omega)
      have hadd : (UInt64.ofNat bS.size + 65535).toNat = bS.size + 65535 := by
        rw [UInt64.toNat_add, hb64, show (65535 : UInt64).toNat = 65535 by decide, Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_shiftRight, hadd, show (16 : UInt64).toNat = 16 by decide,
        show 16 % 64 = 16 by decide, Nat.shiftRight_eq_div_pow, u64_ofNat_toNat_of_lt (by omega)]
    have hcur64 : (UInt64.ofNat inMem0.pages).toNat = inMem0.pages := by
      have := hInA8.memWf.2.1; rw [hmpOf] at this; exact u64_ofNat_toNat_of_lt (by omega)
    have hneed64 : (UInt64.ofNat needPages).toNat = needPages := u64_ofNat_toNat_of_lt (by omega)
    let locs1 : Array Val := #[.i64 (UInt64.ofNat bS.size), .i64 0, .i64 (UInt64.ofNat needPages), .i64 (UInt64.ofNat inMem0.pages)]
    -- Step through prefix + optional memory.grow
    have hgrow : ∃ (r : Outcome),
        evalInstrs mod oracle wf 0 [0] (fn.body.take 11) [] locs0 st = r ∧
        (r = .trap ∨ ∃ st1 inMem1, r = .normal [] locs1 st1 ∧
          st1.globals = st.globals ∧ st1.tables = st.tables ∧ st1.mems.size = st.mems.size ∧
          st1.mems[Lyt.memByte (tab.pos8 cfg.inArr)]? = some inMem1 ∧
          (∀ j, j ≠ Lyt.memByte (tab.pos8 cfg.inArr) → st1.mems[j]? = st.mems[j]?) ∧
          inMem1.is64 = true ∧ inMem1.Wf ∧ bS.size ≤ inMem1.data.size) := by
      have hpre10 : evalInstrs mod oracle wf 0 [0] (fn.body.take 10) [] locs0 st =
          .normal [.i32 (if decide (UInt64.ofNat inMem0.pages < UInt64.ofNat needPages) then 1 else 0)] locs1 st := by
        simp [fn, Driver.mkFnCopyInFromSol, List.take, evalInstrs, stepInstrs, stepInstr,
          locs0, locs1, hInGet, hInIs64, hneedCalc, boolToI32, Val.ty]
      have htake11 : fn.body.take 11 = fn.body.take 10 ++
          [.if_ .empty [
            .local_get 2, .local_get 3, .i64_sub, .memory_grow (Lyt.memByte (tab.pos8 cfg.inArr)),
            .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq, .if_ .empty [.unreachable] []] []] := rfl
      rw [htake11, evalInstrs_append, hpre10]; dsimp only []
      by_cases hltP : inMem0.pages < needPages
      · have hlt64 : UInt64.ofNat inMem0.pages < UInt64.ofNat needPages := by
          rw [UInt64.lt_iff_toNat_lt, hcur64, hneed64]; exact hltP
        simp only [hlt64, decide_true, ↓reduceIte, evalInstrs_singleton]
        rw [evalInstr_if_empty_true]
        let delta := needPages - inMem0.pages
        have hsub64 : UInt64.ofNat needPages - UInt64.ofNat inMem0.pages = UInt64.ofNat delta := by
          apply UInt64.toNat_inj.mp
          rw [u64_sub_toNat_of_le (by rw [hcur64, hneed64]; omega),
            hneed64, hcur64, u64_ofNat_toNat_of_lt (by omega)]
        have hInLtSz : Lyt.memByte (tab.pos8 cfg.inArr) < st.mems.size := (Array.getElem?_eq_some_iff.mp hInGet).1
        have hInGet' : st.mems[Lyt.memByte (tab.pos8 cfg.inArr)]'hInLtSz = inMem0 := (Array.getElem?_eq_some_iff.mp hInGet).2
        have hdelta64 : (UInt64.ofNat delta).toNat = delta := u64_ofNat_toNat_of_lt (by omega)
        have hloc2 : locs1[2]? = some (.i64 (UInt64.ofNat needPages)) := rfl
        have hloc3 : locs1[3]? = some (.i64 (UInt64.ofNat inMem0.pages)) := rfl
        cases hok : (oracle st.growCount (Lyt.memByte (tab.pos8 cfg.inArr)) delta &&
            decide (inMem0.pages + delta ≤ maxPages64) &&
            decide (inMem0.pages + delta ≤ inMem0.max.getD maxPages64)) with
        | false =>
          refine ⟨.trap, ?_, Or.inl rfl⟩
          simp [evalInstrs, stepInstrs, stepInstr, hloc2, hloc3, hsub64, hInLtSz, hInGet',
            hInIs64, memAddrNat, maxPagesOf, hdelta64, hok, boolToI32_true]
        | true =>
          have hpg0Ne : (UInt64.ofNat inMem0.pages == 0xFFFFFFFFFFFFFFFF) = false := by
            apply beq_false_of_ne; intro heq
            have := congrArg UInt64.toNat heq
            rw [hcur64, show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 18446744073709551615 by decide] at this
            have := hInA8.memWf.2.1; rw [hmpOf] at this; omega
          have hwf1 : MemInst.Wf { inMem0 with
              pages := inMem0.pages + delta
              data := inMem0.data ++ Array.replicate (delta * pageSize) 0 } := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            refine ⟨by simp [hInA8.memWf.1, Nat.add_mul], by simpa [hmpOf] using hok.1.2, fun mx hmx => ?_⟩
            dsimp at hmx; have h1 := hok.2; rw [hmx] at h1; exact h1
          have hfit1 : bS.size ≤ (inMem0.data ++ Array.replicate (delta * pageSize) 0).size := by
            rw [hwf1.1, hps]; simp only [delta, needPages]; omega
          let st1 := { st with
            mems := st.mems.set (Lyt.memByte (tab.pos8 cfg.inArr))
              { inMem0 with pages := inMem0.pages + delta, data := inMem0.data ++ Array.replicate (delta * pageSize) 0 } hInLtSz
            growCount := st.growCount + 1 }
          refine ⟨.normal [] locs1 st1, ?_, Or.inr ⟨st1, _, rfl, rfl, rfl, by simp [st1],
            Array.getElem?_set_self hInLtSz, fun j hj => Array.getElem?_set_ne hInLtSz (Ne.symm hj), hInIs64, hwf1, hfit1⟩⟩
          have hpreGrow : evalInstrs mod oracle wf 0 [0, 0]
              [.local_get 2, .local_get 3, .i64_sub, .memory_grow (Lyt.memByte (tab.pos8 cfg.inArr)),
               .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq] [] locs1 st =
              .normal [.i32 0] locs1 st1 := by
            simp [evalInstrs, stepInstrs, stepInstr, hloc2, hloc3, hsub64, hInLtSz, hInGet',
              hInIs64, memAddrNat, maxPagesOf, hdelta64, hok, hpg0Ne, boolToI32_false, st1]
          have hgsplit : ([.local_get 2, .local_get 3, .i64_sub, .memory_grow (Lyt.memByte (tab.pos8 cfg.inArr)),
              .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq, .if_ .empty [.unreachable] []] : List Instr) =
              [.local_get 2, .local_get 3, .i64_sub, .memory_grow (Lyt.memByte (tab.pos8 cfg.inArr)),
               .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq] ++ [.if_ .empty [.unreachable] []] := rfl
          rw [hgsplit, evalInstrs_append, hpreGrow]; dsimp only []
          rw [evalInstrs_singleton, evalInstr_if_empty_false, evalInstrs_nil]
      · have hnlt64 : ¬ (UInt64.ofNat inMem0.pages < UInt64.ofNat needPages) := by
          rw [UInt64.lt_iff_toNat_lt, hcur64, hneed64]; omega
        simp only [hnlt64, decide_false, Bool.false_eq_true, ↓reduceIte, evalInstrs_singleton]
        refine ⟨.normal [] locs1 st, ?_, Or.inr ⟨st, inMem0, rfl, rfl, rfl, rfl, hInGet, fun _ _ => rfl, hInIs64, hInA8.memWf, ?_⟩⟩
        · rw [evalInstr_if_empty_false, evalInstrs_nil]
        · rw [hInA8.memWf.1, hps]; simp only [needPages] at hltP; omega
    have hsplit : fn.body = fn.body.take 11 ++
        [.local_get 0, .global_set (Lyt.gLen (tab.pos8 cfg.inArr)), .i64_const 0, .local_set 1,
         .block .empty [.loop .empty [
           .local_get 1, .local_get 0, .i64_ge_u, .br_if 1,
           .local_get 1, .local_get 1,
           .i32_load8_u { align := 0, memIdx := Lyt.memSol, offset := 0 },
           .i32_store8 { align := 0, memIdx := Lyt.memByte (tab.pos8 cfg.inArr), offset := 0 },
           .local_get 1, .i64_const 1, .i64_add, .local_set 1, .br 0]]] := rfl
    rw [hsplit, evalInstrs_append]
    obtain ⟨r, hr, htr | ⟨st1, inMem1, rfl, hgl1, htb1, hmsz1, hIn1, hOth1, hInIs64_1, hWf1, hFit1⟩⟩ := hgrow
    · rw [hr, htr]; exact Or.inr (Or.inl rfl)
    · rw [hr]; dsimp only []
      have hgInLt : Lyt.gLen (tab.pos8 cfg.inArr) < Lyt.totalGlobals := by
        simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
      have hInGLen1 : st1.globals[Lyt.gLen (tab.pos8 cfg.inArr)]? = some (.i64 inLen0) := by
        rw [hgl1]; exact hInGLen
      have hltG1 := (Array.getElem?_eq_some_iff.mp hInGLen1).1
      let st2 := { st1 with globals := st1.globals.set (Lyt.gLen (tab.pos8 cfg.inArr)) (.i64 (UInt64.ofNat bS.size)) hltG1 }
      have hsetGL : evalInstrs mod oracle wf 0 [0]
          [.local_get 0, .global_set (Lyt.gLen (tab.pos8 cfg.inArr)), .i64_const 0, .local_set 1] [] locs1 st1 =
          .normal [] locs1 st2 := by
        have hloc0 : locs1[0]? = some (.i64 (UInt64.ofNat bS.size)) := rfl
        have hloc1 : locs1[1]? = some (.i64 0) := rfl
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc0]
        rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wf 0 [0] [] locs1 st1 hgInLt hInGLen1]
        dsimp only []
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle wf 0 [0] [] locs1 st2 hloc1]
        rfl
      have hsplit2 : ([.local_get 0, .global_set (Lyt.gLen (tab.pos8 cfg.inArr)), .i64_const 0, .local_set 1,
         .block .empty [.loop .empty [
           .local_get 1, .local_get 0, .i64_ge_u, .br_if 1,
           .local_get 1, .local_get 1,
           .i32_load8_u { align := 0, memIdx := Lyt.memSol, offset := 0 },
           .i32_store8 { align := 0, memIdx := Lyt.memByte (tab.pos8 cfg.inArr), offset := 0 },
           .local_get 1, .i64_const 1, .i64_add, .local_set 1, .br 0]]] : List Instr) =
         [.local_get 0, .global_set (Lyt.gLen (tab.pos8 cfg.inArr)), .i64_const 0, .local_set 1] ++
         [.block .empty [.loop .empty [
           .local_get 1, .local_get 0, .i64_ge_u, .br_if 1,
           .local_get 1, .local_get 1,
           .i32_load8_u { align := 0, memIdx := Lyt.memSol, offset := 0 },
           .i32_store8 { align := 0, memIdx := Lyt.memByte (tab.pos8 cfg.inArr), offset := 0 },
           .local_get 1, .i64_const 1, .i64_add, .local_set 1, .br 0]]] := rfl
      rw [hsplit2, evalInstrs_append, hsetGL]; dsimp only []
      rw [evalInstrs_singleton, evalInstr_block_empty, evalInstrs_singleton]
      have hneSol : Lyt.memByte (tab.pos8 cfg.inArr) ≠ Lyt.memSol := by
        simp [WasmLayout.memByte, WasmLayout.memSol]; omega
      have hSol2 : st2.mems[Lyt.memSol]? = some solMem := by
        dsimp only [st2]; rw [hOth1 _ (Ne.symm hneSol)]; exact hSolGet
      rcases evalLoop_copyInFromSol mod oracle (Lyt.memByte (tab.pos8 cfg.inArr)) Lyt.memSol bS solMem
          hneSol hSolA8 hbSLt wf 0 (Nat.zero_le _) inMem1 st2 (.i64 (UInt64.ofNat needPages)) (.i64 (UInt64.ofNat inMem0.pages))
          hSol2 hIn1 hWf1 hInIs64_1 hFit1 (fun _ hi => nomatch hi) with
        he | ht | ⟨locs', st', inMem', hloop, hgl', htb', hmsz', hIn', hOth', _, _, his64', hWf', hFit', hAll'⟩
      · rw [show locs1 = #[.i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat 0), .i64 (UInt64.ofNat needPages), .i64 (UInt64.ofNat inMem0.pages)] from rfl, he]; exact Or.inl rfl
      · rw [show locs1 = #[.i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat 0), .i64 (UInt64.ofNat needPages), .i64 (UInt64.ofNat inMem0.pages)] from rfl, ht]; exact Or.inr (Or.inl rfl)
      · rw [show locs1 = #[.i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat 0), .i64 (UInt64.ofNat needPages), .i64 (UInt64.ofNat inMem0.pages)] from rfl, hloop]; dsimp only []
        right; right
        have hmemOth : ∀ j, j ≠ Lyt.memByte (tab.pos8 cfg.inArr) → st'.mems[j]? = st.mems[j]? := fun j hj => by
          rw [hOth' j hj]; dsimp only [st2]; exact hOth1 j hj
        have hglOth : ∀ g, g ≠ Lyt.gLen (tab.pos8 cfg.inArr) → st'.globals[g]? = st.globals[g]? := fun g hg => by
          rw [hgl']; dsimp only [st2]; rw [Array.getElem?_set_ne hltG1 (Ne.symm hg), hgl1]
        refine ⟨st', rfl, ?_, hmemOth Lyt.memSol (Ne.symm hneSol),
          hmemOth Lyt.memBuf (by simp [WasmLayout.memByte, WasmLayout.memBuf]; omega)⟩
        refine {
          memsSize := by rw [hmsz']; dsimp only [st2]; rw [hmsz1, hrel.memsSize]
          globsSize := by rw [hgl']; simp [st2, hgl1, hrel.globsSize]
          statusVal := by rw [hglOth _ (by simp [WasmLayout.gStatus, WasmLayout.gLen]; omega)]; exact hrel.statusVal
          frozenROVal := by rw [hglOth _ (by simp [WasmLayout.gFrozenRO, WasmLayout.gLen]; omega)]; exact hrel.frozenROVal
          errcodeTy := by rw [hglOth _ (by simp [WasmLayout.gErrcode, WasmLayout.gLen]; omega)]; exact hrel.errcodeTy
          fuelTy := by rw [hglOth _ (by simp [WasmLayout.gFuel, WasmLayout.gLen]; omega)]; exact hrel.fuelTy
          resTy := fun i hi => by rw [hglOth _ (by simp [WasmLayout.gRes, WasmLayout.gLen]; omega)]; exact hrel.resTy i hi
          globsRel := fun g hg => by rw [hglOth _ (by simp [WasmLayout.gVar, WasmLayout.gLen]; omega)]; exact hrel.globsRel g hg
          arr8Rel := fun a ha => by
            by_cases haIn : a = cfg.inArr
            · subst haIn
              refine ⟨UInt64.ofNat bS.size, inMem', ?_, hIn', ?_⟩
              · rw [hgl']; exact Array.getElem?_set_self hltG1
              · refine ⟨hWf', his64', by simpa [cmpInCfg, L.Mem.arr8] using hbSLt,
                  by simp [cmpInCfg, L.Mem.arr8],
                  by simpa [cmpInCfg, L.Mem.arr8] using hFit', ?_⟩
                intro i hi
                have hi' : i < bS.size := by simpa [cmpInCfg, L.Mem.arr8] using hi
                simpa [cmpInCfg, L.Mem.arr8] using hAll' i hi' (Nat.lt_of_lt_of_le hi' hFit')
            · have hpNe := tab.pos8_ne ha hcfg.inDom haIn
              obtain ⟨len, mem, hgl, hgm, ha8⟩ := hrel.arr8Rel a ha
              refine ⟨len, mem, ?_, ?_, by simpa [cmpInCfg, L.Mem.arr8, haIn] using ha8⟩
              · rw [hglOth _ (by simp [WasmLayout.gLen]; omega)]; exact hgl
              · rw [hmemOth _ (by simp [WasmLayout.memByte]; omega)]; exact hgm
          arr64Rel := fun s hs => by
            have ⟨hsGe, _⟩ := tab.pos64_lt hs
            obtain ⟨len, mem, hgl, hgm, ha64⟩ := hrel.arr64Rel s hs
            refine ⟨len, mem, ?_, ?_, ha64⟩
            · rw [hglOth _ (by simp [WasmLayout.gLen]; omega)]; exact hgl
            · rw [hmemOth _ (by simp [WasmLayout.memByte]; omega)]; exact hgm
          romRel := by rw [hmemOth _ (by simp [WasmLayout.memByte, WasmLayout.memRom]; omega)]; exact hrel.romRel
          extraGlobsTy := ⟨
            by rw [hglOth _ (by simp [WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hrel.extraGlobsTy.1,
            by rw [hglOth _ (by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hrel.extraGlobsTy.2.1,
            by rw [hglOth _ (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hrel.extraGlobsTy.2.2⟩
          trampWf := {
            stackMem := by rw [hmemOth _ (by simp [WasmLayout.memByte, WasmLayout.memStack]; omega)]; exact hrel.trampWf.stackMem
            trampGlobs := fun g hg1 hg2 => by
              rw [hglOth g (by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gLen] at hg1 ⊢; omega)]
              exact hrel.trampWf.trampGlobs g hg1 hg2
            tablesEq := by rw [htb']; dsimp only [st2]; rw [htb1]; exact hrel.trampWf.tablesEq
          }
        }

/-! ## Helper: `fnCopyHdrfFromOut` & `emitSeqMem0` -/

private theorem evalLoop_copyHdrfFromOut {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hm : ModuleWfFor tab Lyt mod) (hcfg : DriverCfgWf tab fnTree p cfg)
    (oracle : GrowOracle) (mSrc : L.Mem) (hOutSz : cfg.hdrHw ≤ (mSrc.arr64 cfg.outArr).size) :
    let outW := wordIdx tab ↑cfg.outArr
    let hdrfW := wordIdx tab ↑cfg.hdrfArr
    let body : List Instr := [
      .local_get 0, .i64_const (UInt64.ofNat cfg.hdrHw), .i64_ge_u, .br_if 1,
      .local_get 0,
      .local_get 0, .call (Lyt.fnLd64 outW),
      .call (Lyt.fnSt64 hdrfW),
      .local_get 0, .i64_const 1, .i64_add, .local_set 0,
      .br 0
    ]
    ∀ (fuel : Nat) (k : Nat) (hk : k ≤ cfg.hdrHw) (m : L.Mem) (st : Store),
      MemRel tab Lyt false m st →
      m.arr64 cfg.outArr = mSrc.arr64 cfg.outArr →
      (hSz : (m.arr64 cfg.hdrfArr).size = cfg.hdrHw) →
      (∀ i (hi : i < k), (m.arr64 cfg.hdrfArr)[i]'(by omega) = (mSrc.arr64 cfg.outArr)[i]'(by omega)) →
      evalInstr mod oracle fuel 0 [0, 0] (.loop .empty body) [] #[.i64 (UInt64.ofNat k)] st = .exhausted ∨
      evalInstr mod oracle fuel 0 [0, 0] (.loop .empty body) [] #[.i64 (UInt64.ofNat k)] st = .trap ∨
      ∃ locs' st' m',
        evalInstr mod oracle fuel 0 [0, 0] (.loop .empty body) [] #[.i64 (UInt64.ofNat k)] st = .br 0 [] locs' st' ∧
        MemRel tab Lyt false m' st' ∧
        LFrame tab Lyt false m m' st st' ∧
        m'.bytes = m.bytes ∧ m'.glob = m.glob ∧
        (∀ s, s ≠ ↑cfg.hdrfArr → m'.words s = m.words s) ∧
        m'.arr64 cfg.hdrfArr = (mSrc.arr64 cfg.outArr).extract 0 cfg.hdrHw := by
  intro outW hdrfW body fuel
  have hOutW : outW < Lyt.nw := wordIdx_lt hm hcfg.outDom
  have hHdrfW : hdrfW < Lyt.nw := wordIdx_lt hm hcfg.hdrfDom
  have hcap : capWords = 2 ^ 31 := rfl
  have hhwLe := hcfg.hdrHwLe
  have hNe : (↑cfg.hdrfArr : L.TieredArray) ≠ ↑cfg.outArr := by
    intro h; exact hcfg.outNeHdrf (L.TieredArray.t0_inj.mp h.symm)
  induction fuel with
  | zero =>
    intro k hk m st hrel hOutEq hHdrfSz hPre
    have hk64 : (UInt64.ofNat k).toNat = k := u64_ofNat_toNat_of_lt (by omega)
    have hhw64 : (UInt64.ofNat cfg.hdrHw).toNat = cfg.hdrHw := u64_ofNat_toNat_of_lt (by omega)
    by_cases hdone : cfg.hdrHw ≤ k
    · have hge : UInt64.ofNat cfg.hdrHw ≤ UInt64.ofNat k := by rw [UInt64.le_iff_toNat_le, hk64, hhw64]; exact hdone
      have hev : evalInstr mod oracle 0 0 [0, 0] (.loop .empty body) [] #[.i64 (UInt64.ofNat k)] st =
          .br 0 [] #[.i64 (UInt64.ofNat k)] st := by
        simp only [evalInstr, stepInstr, stepInstrs, BlockType.results, body]
        simp [hge, boolToI32_true, popN]
      right; right
      refine ⟨#[.i64 (UInt64.ofNat k)], st, m, hev, hrel, LFrame.refl .., rfl, rfl, fun _ _ => rfl, ?_⟩
      apply Array.ext (by simp [Array.size_extract]; omega)
      intro i hi1 hi2
      rw [hPre i (by omega)]; simp [Array.getElem_extract]
    · have hnge : ¬ (UInt64.ofNat cfg.hdrHw ≤ UInt64.ofNat k) := by rw [UInt64.le_iff_toNat_le, hk64, hhw64]; omega
      left
      rw [evalInstr_loop_empty]
      have hprefix : evalInstrs mod oracle 0 0 [0, 0, 0]
          [.local_get 0, .i64_const (UInt64.ofNat cfg.hdrHw), .i64_ge_u, .br_if 1, .local_get 0, .local_get 0]
          [] #[.i64 (UInt64.ofNat k)] st =
          .normal [.i64 (UInt64.ofNat k), .i64 (UInt64.ofNat k)] #[.i64 (UInt64.ofNat k)] st := by
        simp [evalInstrs, stepInstrs, stepInstr, hnge, boolToI32_false]
      have hsplit : body =
          [.local_get 0, .i64_const (UInt64.ofNat cfg.hdrHw), .i64_ge_u, .br_if 1, .local_get 0, .local_get 0] ++
          [.call (Lyt.fnLd64 outW), .call (Lyt.fnSt64 hdrfW),
           .local_get 0, .i64_const 1, .i64_add, .local_set 0, .br 0] := rfl
      rw [hsplit, evalInstrs_append, hprefix]; dsimp only []
      rw [evalInstrs_cons]
      have hld0 : evalInstr mod oracle 0 0 [0, 0, 0] (.call (Lyt.fnLd64 outW))
          [.i64 (UInt64.ofNat k), .i64 (UInt64.ofNat k)] #[.i64 (UInt64.ofNat k)] st = .exhausted := by
        simp only [evalInstr, stepInstr, mod_fnLd64 hm hOutW, hm.typesEq, WasmLayout.mkFnLd64,
          typeSection_tyI64ToI64, List.length_singleton, popN_push1, List.reverse_cons,
          List.reverse_nil, List.nil_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self,
          ↓reduceIte, evalCall]
      rw [hld0]
  | succ fuel ih =>
    intro k hk m st hrel hOutEq hHdrfSz hPre
    have hk64 : (UInt64.ofNat k).toNat = k := u64_ofNat_toNat_of_lt (by omega)
    have hhw64 : (UInt64.ofNat cfg.hdrHw).toNat = cfg.hdrHw := u64_ofNat_toNat_of_lt (by omega)
    by_cases hdone : cfg.hdrHw ≤ k
    · have hge : UInt64.ofNat cfg.hdrHw ≤ UInt64.ofNat k := by rw [UInt64.le_iff_toNat_le, hk64, hhw64]; exact hdone
      have hev : evalInstr mod oracle (fuel + 1) 0 [0, 0] (.loop .empty body) [] #[.i64 (UInt64.ofNat k)] st =
          .br 0 [] #[.i64 (UInt64.ofNat k)] st := by
        simp only [evalInstr, stepInstr, stepInstrs, BlockType.results, body]
        simp [hge, boolToI32_true, popN]
      right; right
      refine ⟨#[.i64 (UInt64.ofNat k)], st, m, hev, hrel, LFrame.refl .., rfl, rfl, fun _ _ => rfl, ?_⟩
      apply Array.ext (by simp [Array.size_extract]; omega)
      intro i hi1 hi2
      rw [hPre i (by omega)]; simp [Array.getElem_extract]
    · have hlt : k < cfg.hdrHw := by omega
      have hnge : ¬ (UInt64.ofNat cfg.hdrHw ≤ UInt64.ofNat k) := by rw [UInt64.le_iff_toNat_le, hk64, hhw64]; omega
      rw [evalInstr_loop_empty]
      have hprefix : evalInstrs mod oracle (fuel + 1) 0 [0, 0, 0]
          [.local_get 0, .i64_const (UInt64.ofNat cfg.hdrHw), .i64_ge_u, .br_if 1, .local_get 0, .local_get 0]
          [] #[.i64 (UInt64.ofNat k)] st =
          .normal [.i64 (UInt64.ofNat k), .i64 (UInt64.ofNat k)] #[.i64 (UInt64.ofNat k)] st := by
        simp [evalInstrs, stepInstrs, stepInstr, hnge, boolToI32_false]
      have hsplit : body =
          [.local_get 0, .i64_const (UInt64.ofNat cfg.hdrHw), .i64_ge_u, .br_if 1, .local_get 0, .local_get 0] ++
          [.call (Lyt.fnLd64 outW), .call (Lyt.fnSt64 hdrfW),
           .local_get 0, .i64_const 1, .i64_add, .local_set 0, .br 0] := rfl
      rw [hsplit, evalInstrs_append, hprefix]; dsimp only []
      rw [evalInstrs_cons]
      have hldStep : evalInstr mod oracle (fuel + 1) 0 [0, 0, 0] (.call (Lyt.fnLd64 outW))
          [.i64 (UInt64.ofNat k), .i64 (UInt64.ofNat k)] #[.i64 (UInt64.ofNat k)] st =
          match evalCall mod oracle (fuel + 1) (Lyt.fnLd64 outW) [.i64 (UInt64.ofNat k)] st with
          | .ok res st' => .normal (res.reverse ++ [.i64 (UInt64.ofNat k)]) #[.i64 (UInt64.ofNat k)] st'
          | .trap => .trap | .exhausted => .exhausted := by
        simp only [evalInstr, stepInstr, mod_fnLd64 hm hOutW, hm.typesEq, WasmLayout.mkFnLd64,
          typeSection_tyI64ToI64, List.length_singleton, popN_push1, List.reverse_cons,
          List.reverse_nil, List.nil_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rfl
      rw [hldStep]
      rcases evalCall_fnLd64 hm hrel oracle (fuel + 1) hcfg.outDom (UInt64.ofNat k) with
        he | ht | ⟨hltOut, hldOk⟩
      · left; rw [he]
      · right; left; rw [ht]
      · rw [hldOk]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        let v := (m.arr64 cfg.outArr)[(UInt64.ofNat k).toNat]'hltOut
        have hvEq : v = (mSrc.arr64 cfg.outArr)[k]'(by omega) := by
          simp only [v, hk64, hOutEq]
        rw [evalInstrs_cons]
        have hstTy : Lyt.typeSection[Lyt.tyVoid 2]? = some { params := [.i64, .i64], results := [] } := by
          simpa using typeSection_tyVoid Lyt (k := 2) (by have := hm.maxParamsGe; omega)
        have hstStep : evalInstr mod oracle (fuel + 1) 0 [0, 0, 0] (.call (Lyt.fnSt64 hdrfW))
            [.i64 v, .i64 (UInt64.ofNat k)] #[.i64 (UInt64.ofNat k)] st =
            match evalCall mod oracle (fuel + 1) (Lyt.fnSt64 hdrfW) [.i64 (UInt64.ofNat k), .i64 v] st with
            | .ok res st' => .normal res.reverse #[.i64 (UInt64.ofNat k)] st'
            | .trap => .trap | .exhausted => .exhausted := by
          simp only [evalInstr, stepInstr, mod_fnSt64 hm hHdrfW, hm.typesEq, WasmLayout.mkFnSt64,
            hstTy, show [ValType.i64, ValType.i64].length = 2 from rfl, popN_push2,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.append_nil]
          rfl
        rw [hstStep]
        rcases evalCall_fnSt64 hm hrel oracle (fuel + 1) hcfg.hdrfDom (UInt64.ofNat k) v with
          he | ht | ⟨st1, hstOk, hltHdrf, _, hrel1, hfr1, _⟩
        · left; rw [he]
        · right; left; rw [ht]
        · rw [hstOk]; dsimp only [List.reverse_nil]
          have hkSucc : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_add, hk64, show (1 : UInt64).toNat = 1 by decide,
              u64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have htail : evalInstrs mod oracle (fuel + 1) 0 [0, 0, 0]
              [.local_get 0, .i64_const 1, .i64_add, .local_set 0, .br 0] [] #[.i64 (UInt64.ofNat k)] st1 =
              .br 0 [] #[.i64 (UInt64.ofNat (k + 1))] st1 := by
            have hloc0 : (#[Val.i64 (UInt64.ofNat k)])[0]? = some (.i64 (UInt64.ofNat k)) := rfl
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc0]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hkSucc]
            rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle (fuel + 1) 0 [0, 0, 0] [] #[.i64 (UInt64.ofNat k)] st1 hloc0]
            dsimp only []
            rw [evalInstrs_singleton]; simp only [evalInstr, stepInstr, popN]; rfl
          rw [htail]; dsimp only []
          let m1 := m.set64 cfg.hdrfArr (UInt64.ofNat k) v
          have hOut1 : m1.arr64 cfg.outArr = mSrc.arr64 cfg.outArr := by
            simp only [m1, L.Mem.set64, L.Mem.arr64, hNe.symm, ↓reduceIte]; exact hOutEq
          have hSz1 : (m1.arr64 cfg.hdrfArr).size = cfg.hdrHw := by
            simp only [m1, L.Mem.set64, L.Mem.arr64, ↓reduceIte, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
            exact hHdrfSz
          have hPre1 : ∀ i (hi : i < k + 1),
              (m1.arr64 cfg.hdrfArr)[i]'(by omega) = (mSrc.arr64 cfg.outArr)[i]'(by omega) := by
            intro i hi
            simp only [m1, L.Mem.set64, L.Mem.arr64, ↓reduceIte, Array.set!_eq_setIfInBounds]
            have hkLtSz : (UInt64.ofNat k).toNat < (m.words ↑cfg.hdrfArr).size := by
              rw [hk64]; exact Nat.lt_of_lt_of_le hlt (by simpa [L.Mem.arr64] using Nat.le_of_eq hHdrfSz.symm)
            simp only [Array.setIfInBounds, hkLtSz, ↓reduceDIte]
            by_cases hik : i = k
            · subst hik
              have h1 : ((m.words ↑cfg.hdrfArr).set (UInt64.ofNat i).toNat v hkLtSz)[i]'(by simp; omega) =
                  ((m.words ↑cfg.hdrfArr).set (UInt64.ofNat i).toNat v hkLtSz)[(UInt64.ofNat i).toNat]'(by simp; exact hkLtSz) := by
                congr 1; exact hk64.symm
              rw [h1, Array.getElem_set_self]; exact hvEq
            · rw [Array.getElem_set_ne (h := by rw [hk64]; omega)]; exact hPre i (by omega)
          have hEqLoop : evalLoop mod oracle (fuel + 1) .empty body 0 [0, 0] #[.i64 (UInt64.ofNat (k + 1))] st1 =
              evalInstr mod oracle fuel 0 [0, 0] (.loop .empty body) [] #[.i64 (UInt64.ofNat (k + 1))] st1 := rfl
          rw [hEqLoop]
          rcases ih (k + 1) (by omega) m1 st1 hrel1 hOut1 hSz1 hPre1 with
            he | ht | ⟨locs', st', m', hloop, hrel', hfr', hby', hgl', hoth', hfin'⟩
          · left; rw [he]
          · right; left; rw [ht]
          · right; right
            refine ⟨locs', st', m', by rw [hloop], hrel', hfr1.trans hfr', hby', hgl', ?_, hfin'⟩
            intro s hs
            rw [hoth' s hs]; simp [m1, L.Mem.set64, hs]

theorem evalCall_fnCopyHdrfFromOut {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {frozenRO : Bool} (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (oracle : GrowOracle) (fuel : Nat) (m : L.Mem) (st : Store)
    (hrel : MemRel tab (driverLayout tab p cfg) frozenRO m st)
    (hOutSz : cfg.hdrHw ≤ (m.arr64 cfg.outArr).size) :
    let Lyt := driverLayout tab p cfg
    let mod := compileCheckerModule tab fnTree p cfg
    evalCall mod oracle fuel Lyt.fnCopyHdrfFromOut [] st = .exhausted ∨
    evalCall mod oracle fuel Lyt.fnCopyHdrfFromOut [] st = .trap ∨
    ∃ st',
      evalCall mod oracle fuel Lyt.fnCopyHdrfFromOut [] st = .ok [] st' ∧
      MemRel tab Lyt false
        { m with words := fun s => if s = ↑cfg.hdrfArr then (m.arr64 cfg.outArr).extract 0 cfg.hdrHw else m.words s } st' ∧
      st'.mems[Lyt.memSol]? = st.mems[Lyt.memSol]? ∧
      st'.mems[Lyt.memBuf]? = st.mems[Lyt.memBuf]? := by
  intro Lyt mod
  cases fuel with
  | zero => exact Or.inl rfl
  | succ wf =>
    have hpm : ProgModWf tab Lyt fnTree p mod := compileCheckerModule_progModWf (cfg := cfg) hp hcfg
    have hm := hpm.toModuleWfFor
    have hrel : MemRel tab Lyt frozenRO m st := hrel
    obtain ⟨checkIdx, _, hfind, _, _, _⟩ := hcfg.checkIdx
    let fn := Driver.mkFnCopyHdrfFromOut tab Lyt cfg
    have hfnGet : mod.funcs[Lyt.fnCopyHdrfFromOut]? = some fn := mod_fnCopyHdrfFromOut tab fnTree p cfg hfind
    have hty : mod.types[fn.typeIdx]? = some { params := [], results := [] } := by
      rw [hm.typesEq]; exact typeSection_tyVoid Lyt (Nat.zero_le _)
    have hflat : ((([] : List Val) ++ fn.flatLocals.map ValType.defaultVal).toArray : Array Val) = #[.i64 0] := rfl
    rw [evalCall_void_body mod oracle wf Lyt.fnCopyHdrfFromOut fn [] [] st hfnGet hty rfl, hflat]
    have hnb := hm.nbEq; have hnw := hm.nwEq; have hng := hm.ngEq
    have ⟨hHdrfGe, hHdrfLt⟩ := tab.pos64_lt (s := ↑cfg.hdrfArr) hcfg.hdrfDom
    obtain ⟨hdrfLen0, hdrfMem0, hHdrfGLen, hHdrfGet, hHdrfA64⟩ := hrel.arr64Rel ↑cfg.hdrfArr hcfg.hdrfDom
    have hfroLt : Lyt.gFrozenRO < Lyt.totalGlobals := by
      simp [WasmLayout.gFrozenRO, WasmLayout.totalGlobals, WasmLayout.gSolLen]
    have hglenLt : Lyt.gLen (tab.pos64 ↑cfg.hdrfArr) < Lyt.totalGlobals := by
      simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
    have hltF := (Array.getElem?_eq_some_iff.mp hrel.frozenROVal).1
    let st1 := { st with globals := st.globals.set Lyt.gFrozenRO (.i32 0) hltF }
    have hHdrfGLen1 : st1.globals[Lyt.gLen (tab.pos64 ↑cfg.hdrfArr)]? = some (.i64 hdrfLen0) := by
      dsimp only [st1]; rw [Array.getElem?_set_ne hltF (by simp [WasmLayout.gFrozenRO, WasmLayout.gLen]; omega)]; exact hHdrfGLen
    have hltH := (Array.getElem?_eq_some_iff.mp hHdrfGLen1).1
    let st2 := { st1 with globals := st1.globals.set (Lyt.gLen (tab.pos64 ↑cfg.hdrfArr)) (.i64 (UInt64.ofNat cfg.hdrHw)) hltH }
    obtain ⟨arr0, hArr0Sz, hArr0Rel⟩ := Arr64Rel.resizeTo hHdrfA64.memWf hHdrfA64.is64 hHdrfA64.maxEq hHdrfA64.pagesLe hcfg.hdrHwLe
    let m0 : L.Mem := { m with words := fun s => if s = ↑cfg.hdrfArr then arr0 else m.words s }
    have hglOth : ∀ g, g ≠ Lyt.gFrozenRO → g ≠ Lyt.gLen (tab.pos64 ↑cfg.hdrfArr) → st2.globals[g]? = st.globals[g]? := by
      intro g h1 h2
      dsimp only [st2, st1]
      rw [Array.getElem?_set_ne hltH (Ne.symm h2), Array.getElem?_set_ne hltF (Ne.symm h1)]
    have hrel2 : MemRel tab Lyt false m0 st2 := {
      memsSize := hrel.memsSize
      globsSize := by simp [st2, st1, hrel.globsSize]
      statusVal := by rw [hglOth _ (by simp [WasmLayout.gStatus, WasmLayout.gFrozenRO]) (by simp [WasmLayout.gStatus, WasmLayout.gLen]; omega)]; exact hrel.statusVal
      frozenROVal := by
        dsimp only [st2]
        rw [Array.getElem?_set_ne hltH (by simp [WasmLayout.gFrozenRO, WasmLayout.gLen]; omega)]
        simp [st1, Array.getElem?_set_self hltF]
      errcodeTy := by rw [hglOth _ (by simp [WasmLayout.gErrcode, WasmLayout.gFrozenRO]) (by simp [WasmLayout.gErrcode, WasmLayout.gLen]; omega)]; exact hrel.errcodeTy
      fuelTy := by rw [hglOth _ (by simp [WasmLayout.gFuel, WasmLayout.gFrozenRO]) (by simp [WasmLayout.gFuel, WasmLayout.gLen]; omega)]; exact hrel.fuelTy
      resTy := fun i hi => by rw [hglOth _ (by simp [WasmLayout.gRes, WasmLayout.gFrozenRO]; omega) (by simp [WasmLayout.gRes, WasmLayout.gLen]; omega)]; exact hrel.resTy i hi
      globsRel := fun g hg => by rw [hglOth _ (by simp [WasmLayout.gVar, WasmLayout.gFrozenRO]; omega) (by simp [WasmLayout.gVar, WasmLayout.gLen]; omega)]; exact hrel.globsRel g hg
      arr8Rel := fun a ha => by
        have := tab.pos8_lt ha
        obtain ⟨len, mem, hgl, hgm, ha8⟩ := hrel.arr8Rel a ha
        refine ⟨len, mem, ?_, hgm, ha8⟩
        rw [hglOth _ (by simp [WasmLayout.gLen, WasmLayout.gFrozenRO]; omega) (by simp [WasmLayout.gLen]; omega)]; exact hgl
      arr64Rel := fun s hs => by
        by_cases hsh : s = ↑cfg.hdrfArr
        · subst hsh
          refine ⟨UInt64.ofNat cfg.hdrHw, hdrfMem0, Array.getElem?_set_self hltH, hHdrfGet, by simpa [m0, L.Mem.arr64] using hArr0Rel⟩
        · have hpNe := tab.pos64_ne hs hcfg.hdrfDom hsh
          obtain ⟨len, mem, hgl, hgm, ha64⟩ := hrel.arr64Rel s hs
          refine ⟨len, mem, ?_, hgm, by simpa [m0, L.Mem.arr64, hsh] using ha64⟩
          rw [hglOth _ (by simp [WasmLayout.gLen, WasmLayout.gFrozenRO]; omega) (by simp [WasmLayout.gLen]; omega)]; exact hgl
      romRel := hrel.romRel
      extraGlobsTy := ⟨
        by rw [hglOth _ (by simp [WasmLayout.gSolLen, WasmLayout.gFrozenRO]; omega) (by simp [WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hrel.extraGlobsTy.1,
        by rw [hglOth _ (by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gFrozenRO]) (by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hrel.extraGlobsTy.2.1,
        by rw [hglOth _ (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gFrozenRO]) (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hrel.extraGlobsTy.2.2⟩
      trampWf := {
        stackMem := hrel.trampWf.stackMem
        trampGlobs := fun g hg1 hg2 => by
          rw [hglOth g
            (by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gFrozenRO] at hg1 ⊢; omega)
            (by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gLen] at hg1 ⊢; omega)]
          exact hrel.trampWf.trampGlobs g hg1 hg2
        tablesEq := hrel.trampWf.tablesEq
      }
    }
    have hpre : evalInstrs mod oracle wf 0 [0]
        [.i32_const 0, .global_set Lyt.gFrozenRO,
         .i64_const (UInt64.ofNat cfg.hdrHw), .global_set (Lyt.gLen (tab.pos64 ↑cfg.hdrfArr)),
         .i64_const 0, .local_set 0] [] #[.i64 0] st = .normal [] #[.i64 0] st2 := by
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons, evalInstr_global_set_i32 hm oracle wf 0 [0] [] #[.i64 0] st hfroLt hrel.frozenROVal]
      dsimp only []
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wf 0 [0] [] #[.i64 0] st1 hglenLt hHdrfGLen1]
      dsimp only []
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle wf 0 [0] [] #[.i64 0] st2 rfl]
      rfl
    have hbodySplit : fn.body =
        [.i32_const 0, .global_set Lyt.gFrozenRO,
         .i64_const (UInt64.ofNat cfg.hdrHw), .global_set (Lyt.gLen (tab.pos64 ↑cfg.hdrfArr)),
         .i64_const 0, .local_set 0] ++
        [.block .empty [.loop .empty [
          .local_get 0, .i64_const (UInt64.ofNat cfg.hdrHw), .i64_ge_u, .br_if 1,
          .local_get 0, .local_get 0, .call (Lyt.fnLd64 (wordIdx tab ↑cfg.outArr)),
          .call (Lyt.fnSt64 (wordIdx tab ↑cfg.hdrfArr)),
          .local_get 0, .i64_const 1, .i64_add, .local_set 0, .br 0]]] := rfl
    rw [hbodySplit, evalInstrs_append, hpre]; dsimp only []
    rw [evalInstrs_singleton, evalInstr_block_empty, evalInstrs_singleton]
    have hNeOutHdrf : (↑cfg.outArr : L.TieredArray) ≠ ↑cfg.hdrfArr := fun h => hcfg.outNeHdrf (L.TieredArray.t0_inj.mp h)
    have hm0Out : m0.arr64 cfg.outArr = m.arr64 cfg.outArr := by simp [m0, L.Mem.arr64, hNeOutHdrf]
    have hm0HdrfSz : (m0.arr64 cfg.hdrfArr).size = cfg.hdrHw := by simpa [m0, L.Mem.arr64] using hArr0Sz
    rcases evalLoop_copyHdrfFromOut hm hcfg oracle m hOutSz wf 0 (Nat.zero_le _) m0 st2 hrel2 hm0Out hm0HdrfSz (fun _ hi => nomatch hi) with
      he | ht | ⟨locs', st', m', hloop, hrel', hfr', hby', hgl', hoth', hfin'⟩
    · rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, he]; exact Or.inl rfl
    · rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, ht]; exact Or.inr (Or.inl rfl)
    · rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, hloop]; dsimp only []
      have hmEq : m' = { m with words := fun s => if s = ↑cfg.hdrfArr then (m.arr64 cfg.outArr).extract 0 cfg.hdrHw else m.words s } := by
        cases m' with
        | mk bs ws gl =>
          dsimp only at hby' hgl' hoth' hfin'
          simp only [m0] at hby' hgl'
          subst hby'; subst hgl'
          congr 1; funext s
          by_cases hs : s = ↑cfg.hdrfArr
          · subst hs; simpa [L.Mem.arr64] using hfin'
          · simp only [hs, ↓reduceIte]; rw [hoth' s hs]; simp [m0, hs]
      rw [hmEq] at hrel'
      exact Or.inr (Or.inr ⟨st', rfl, hrel', hfr'.extraMemsEq.2.1, hfr'.extraMemsEq.2.2⟩)

theorem evalInstrs_emitSeqMem0 {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {frozenRO : Bool} (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat) (m : L.Mem) (locs : Array Val) (st : Store)
    (hrel : MemRel tab (driverLayout tab p cfg) frozenRO m st)
    (hOutSz : cfg.hdrHw ≤ (m.arr64 cfg.outArr).size) :
    let Lyt := driverLayout tab p cfg
    let mod := compileCheckerModule tab fnTree p cfg
    evalInstrs mod oracle fuel fnRet lbls (Driver.emitSeqMem0 tab Lyt cfg) [] locs st = .exhausted ∨
    evalInstrs mod oracle fuel fnRet lbls (Driver.emitSeqMem0 tab Lyt cfg) [] locs st = .trap ∨
    ∃ st',
      evalInstrs mod oracle fuel fnRet lbls (Driver.emitSeqMem0 tab Lyt cfg) [] locs st = .normal [] locs st' ∧
      MemRel tab Lyt false (seqMem0Cfg cfg m) st' := by
  intro Lyt mod
  have hpm : ProgModWf tab Lyt fnTree p mod := compileCheckerModule_progModWf (cfg := cfg) hp hcfg
  have hm := hpm.toModuleWfFor
  have hrel : MemRel tab Lyt frozenRO m st := hrel
  obtain ⟨checkIdx, _, hfind, _, _, _⟩ := hcfg.checkIdx
  have hnb := hm.nbEq; have hnw := hm.nwEq; have hng := hm.ngEq
  simp only [Driver.emitSeqMem0]
  rw [evalInstrs_append, evalInstrs_append, evalInstrs_singleton]
  have hfnDef : mod.funcs[Lyt.fnCopyHdrfFromOut]? = some (Driver.mkFnCopyHdrfFromOut tab Lyt cfg) :=
    mod_fnCopyHdrfFromOut tab fnTree p cfg hfind
  have hcallStep : evalInstr mod oracle fuel fnRet lbls (.call Lyt.fnCopyHdrfFromOut) [] locs st =
      match evalCall mod oracle fuel Lyt.fnCopyHdrfFromOut [] st with
      | .ok res st' => .normal res.reverse locs st'
      | .trap => .trap | .exhausted => .exhausted := by
    simp only [evalInstr, stepInstr, hfnDef, hm.typesEq,
      Driver.mkFnCopyHdrfFromOut, typeSection_tyVoid Lyt (Nat.zero_le _),
      popN, List.length_nil, Nat.le_refl, ↓reduceIte, List.take_nil, List.drop_nil,
      List.reverse_nil, List.replicate_zero, valsMatchTypes, List.append_nil]; rfl
  rw [hcallStep]
  rcases evalCall_fnCopyHdrfFromOut hp hcfg oracle fuel m st hrel hOutSz with
    he | ht | ⟨st1, hok1, hrel1, _, _⟩
  · left; rw [he]
  · right; left; rw [ht]
  · rw [hok1]; dsimp only [List.reverse_nil]
    let m1 : L.Mem := { m with words := fun s => if s = ↑cfg.hdrfArr then (m.arr64 cfg.outArr).extract 0 cfg.hdrHw else m.words s }
    have hrel1 : MemRel tab Lyt false m1 st1 := hrel1
    obtain ⟨st2, hev2, hm2, htb2, hgsz2, hzero2, hoth2⟩ :=
      evalInstrs_zeroByteLens hm oracle fuel fnRet lbls locs tab.nb (by omega) st1 hrel1.globsSize
        (fun q hq => by
          have ⟨_, ha, hp8⟩ := tab.dom8_wAt hq
          obtain ⟨len, _, hgl, _, _⟩ := hrel1.arr8Rel _ ha
          rw [hp8] at hgl; exact ⟨len, hgl⟩)
    rw [hev2]; dsimp only []
    have ⟨hOutGe, hOutLt⟩ := tab.pos64_lt (s := ↑cfg.outArr) hcfg.outDom
    have ⟨hCtlfGe, hCtlfLt⟩ := tab.pos64_lt (s := ↑cfg.ctlfArr) hcfg.ctlfDom
    have hOutNeCtlfPos : tab.pos64 ↑cfg.outArr ≠ tab.pos64 ↑cfg.ctlfArr :=
      tab.pos64_ne hcfg.outDom hcfg.ctlfDom (fun h => hcfg.outNeCtlf (L.TieredArray.t0_inj.mp h))
    have hgOutLt : Lyt.gLen (tab.pos64 ↑cfg.outArr) < Lyt.totalGlobals := by
      simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
    have hgCtlfLt : Lyt.gLen (tab.pos64 ↑cfg.ctlfArr) < Lyt.totalGlobals := by
      simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
    obtain ⟨outLen1, outMem1, hOutGL1, hOutGet1, hOutA64_1⟩ := hrel1.arr64Rel ↑cfg.outArr hcfg.outDom
    obtain ⟨ctlfLen1, ctlfMem1, hCtlfGL1, hCtlfGet1, hCtlfA64_1⟩ := hrel1.arr64Rel ↑cfg.ctlfArr hcfg.ctlfDom
    have hOutGL2 : st2.globals[Lyt.gLen (tab.pos64 ↑cfg.outArr)]? = some (.i64 outLen1) := by
      rw [hoth2 _ (fun q hq => by simp [WasmLayout.gLen]; omega)]; exact hOutGL1
    have hltO := (Array.getElem?_eq_some_iff.mp hOutGL2).1
    let st3 := { st2 with globals := st2.globals.set (Lyt.gLen (tab.pos64 ↑cfg.outArr)) (.i64 0) hltO }
    have hCtlfGL3 : st3.globals[Lyt.gLen (tab.pos64 ↑cfg.ctlfArr)]? = some (.i64 ctlfLen1) := by
      dsimp only [st3]
      rw [Array.getElem?_set_ne hltO (by simp [WasmLayout.gLen]; omega),
          hoth2 _ (fun q hq => by simp [WasmLayout.gLen]; omega)]
      exact hCtlfGL1
    have hltC := (Array.getElem?_eq_some_iff.mp hCtlfGL3).1
    let st4 := { st3 with globals := st3.globals.set (Lyt.gLen (tab.pos64 ↑cfg.ctlfArr)) (.i64 0) hltC }
    have htail : evalInstrs mod oracle fuel fnRet lbls
        [.i64_const 0, .global_set (Lyt.gLen (tab.pos64 ↑cfg.outArr)),
         .i64_const 0, .global_set (Lyt.gLen (tab.pos64 ↑cfg.ctlfArr))] [] locs st2 =
        .normal [] locs st4 := by
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle fuel fnRet lbls [] locs st2 hgOutLt hOutGL2]
      dsimp only []
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_singleton, evalInstr_global_set_i64 hm oracle fuel fnRet lbls [] locs st3 hgCtlfLt hCtlfGL3]
    rw [htail]
    have hglOth : ∀ g, (∀ q < tab.nb, g ≠ Lyt.gLen q) →
        g ≠ Lyt.gLen (tab.pos64 ↑cfg.outArr) → g ≠ Lyt.gLen (tab.pos64 ↑cfg.ctlfArr) →
        st4.globals[g]? = st1.globals[g]? := fun g h1 h2 h3 => by
      dsimp only [st4, st3]
      rw [Array.getElem?_set_ne hltC (Ne.symm h3), Array.getElem?_set_ne hltO (Ne.symm h2), hoth2 g h1]
    right; right
    refine ⟨st4, rfl, ?_⟩
    refine {
      memsSize := by dsimp [st4, st3]; rw [hm2, hrel1.memsSize]
      globsSize := by simp [st4, st3, hgsz2, hrel1.globsSize]
      statusVal := by rw [hglOth _ (fun _ _ => by simp [WasmLayout.gStatus, WasmLayout.gLen]; omega) (by simp [WasmLayout.gStatus, WasmLayout.gLen]; omega) (by simp [WasmLayout.gStatus, WasmLayout.gLen]; omega)]; exact hrel1.statusVal
      frozenROVal := by rw [hglOth _ (fun _ _ => by simp [WasmLayout.gFrozenRO, WasmLayout.gLen]; omega) (by simp [WasmLayout.gFrozenRO, WasmLayout.gLen]; omega) (by simp [WasmLayout.gFrozenRO, WasmLayout.gLen]; omega)]; exact hrel1.frozenROVal
      errcodeTy := by rw [hglOth _ (fun _ _ => by simp [WasmLayout.gErrcode, WasmLayout.gLen]; omega) (by simp [WasmLayout.gErrcode, WasmLayout.gLen]; omega) (by simp [WasmLayout.gErrcode, WasmLayout.gLen]; omega)]; exact hrel1.errcodeTy
      fuelTy := by rw [hglOth _ (fun _ _ => by simp [WasmLayout.gFuel, WasmLayout.gLen]; omega) (by simp [WasmLayout.gFuel, WasmLayout.gLen]; omega) (by simp [WasmLayout.gFuel, WasmLayout.gLen]; omega)]; exact hrel1.fuelTy
      resTy := fun i hi => by rw [hglOth _ (fun _ _ => by simp [WasmLayout.gRes, WasmLayout.gLen]; omega) (by simp [WasmLayout.gRes, WasmLayout.gLen]; omega) (by simp [WasmLayout.gRes, WasmLayout.gLen]; omega)]; exact hrel1.resTy i hi
      globsRel := fun g hg => by rw [hglOth _ (fun _ _ => by simp [WasmLayout.gVar, WasmLayout.gLen]; omega) (by simp [WasmLayout.gVar, WasmLayout.gLen]; omega) (by simp [WasmLayout.gVar, WasmLayout.gLen]; omega)]; exact hrel1.globsRel g hg
      arr8Rel := fun a ha => by
        have haLt := tab.pos8_lt ha
        obtain ⟨_, mem, _, hgm, ha8⟩ := hrel1.arr8Rel a ha
        refine ⟨0, mem, ?_, by dsimp [st4, st3]; rw [hm2]; exact hgm, Arr8Rel.empty ha8.memWf ha8.is64⟩
        dsimp only [st4, st3]
        rw [Array.getElem?_set_ne hltC (by simp [WasmLayout.gLen]; omega),
            Array.getElem?_set_ne hltO (by simp [WasmLayout.gLen]; omega)]
        exact hzero2 (tab.pos8 a) haLt
      arr64Rel := fun s hs => by
        have ⟨hsGe, hsLt⟩ := tab.pos64_lt hs
        by_cases hso : s = ↑cfg.outArr
        · subst hso
          refine ⟨0, outMem1, ?_, by dsimp [st4, st3]; rw [hm2]; exact hOutGet1, ?_⟩
          · dsimp only [st4]; rw [Array.getElem?_set_ne hltC (by simp [WasmLayout.gLen]; omega)]
            exact Array.getElem?_set_self hltO
          · simpa [seqMem0Cfg, L.Mem.arr64] using Arr64Rel.empty hOutA64_1.memWf hOutA64_1.is64 hOutA64_1.maxEq hOutA64_1.pagesLe
        · by_cases hsc : s = ↑cfg.ctlfArr
          · subst hsc
            refine ⟨0, ctlfMem1, Array.getElem?_set_self hltC, by dsimp [st4, st3]; rw [hm2]; exact hCtlfGet1, ?_⟩
            simpa [seqMem0Cfg, L.Mem.arr64] using Arr64Rel.empty hCtlfA64_1.memWf hCtlfA64_1.is64 hCtlfA64_1.maxEq hCtlfA64_1.pagesLe
          · have hpO := tab.pos64_ne hs hcfg.outDom hso
            have hpC := tab.pos64_ne hs hcfg.ctlfDom hsc
            obtain ⟨len, mem, hgl, hgm, ha64⟩ := hrel1.arr64Rel s hs
            refine ⟨len, mem, ?_, by dsimp [st4, st3]; rw [hm2]; exact hgm, ?_⟩
            · rw [hglOth _ (fun q hq => by simp [WasmLayout.gLen]; omega) (by simp [WasmLayout.gLen]; omega) (by simp [WasmLayout.gLen]; omega)]; exact hgl
            · simpa [seqMem0Cfg, L.Mem.arr64, hso, hsc, m1] using ha64
      romRel := by dsimp [st4, st3]; rw [hm2]; exact hrel1.romRel
      extraGlobsTy := ⟨
        by rw [hglOth _ (fun _ _ => by simp [WasmLayout.gSolLen, WasmLayout.gLen]; omega) (by simp [WasmLayout.gSolLen, WasmLayout.gLen]; omega) (by simp [WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hrel1.extraGlobsTy.1,
        by rw [hglOth _ (fun _ _ => by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gLen]; omega) (by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gLen]; omega) (by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hrel1.extraGlobsTy.2.1,
        by rw [hglOth _ (fun _ _ => by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gLen]; omega) (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gLen]; omega) (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hrel1.extraGlobsTy.2.2⟩
      trampWf := {
        stackMem := by dsimp [st4, st3]; rw [hm2]; exact hrel1.trampWf.stackMem
        trampGlobs := fun g hg1 hg2 => by
          rw [hglOth g
            (fun q hq => by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gLen] at hg1 ⊢; omega)
            (by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gLen] at hg1 ⊢; omega)
            (by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gLen] at hg1 ⊢; omega)]
          exact hrel1.trampWf.trampGlobs g hg1 hg2
        tablesEq := by dsimp [st4, st3]; rw [htb2]; exact hrel1.trampWf.tablesEq
      }
    }

/-! ## Common return-extraction helper for `ca_start*` / `ca_check_b` -/

private theorem loadHostBytes_zero_len {st stN : Store} {idx : Nat} {bs : ByteArray}
    (hm0 : st.mems[idx]? = some { pages := 0, max := some capPages, is64 := true, data := #[] })
    (hld : loadHostBytes st idx bs = some stN) : bs.size ≤ maxByteLen := by
  simp only [loadHostBytes] at hld
  split at hld
  · rename_i hlt
    rw [Array.getElem?_eq_getElem hlt] at hm0
    have hEq : st.mems[idx]'hlt = { pages := 0, max := some capPages, is64 := true, data := #[] } := Option.some.inj hm0
    simp only [hEq, Option.getD_some] at hld
    split at hld
    · rename_i hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.zero_max, pageSize, capPages, maxPagesOf, maxPages64, maxByteLen] at hok ⊢
      have h2 := hok.2
      omega
    · cases hld
  · cases hld

private theorem evalCall_i64_body (mod : Module) (oracle : GrowOracle) (wf fnIdx : Nat)
    (fn : Func) (args : List Val) (params : List ValType) (st : Store)
    (hfn : mod.funcs[fnIdx]? = some fn)
    (hty : mod.types[fn.typeIdx]? = some { params := params, results := [.i64] })
    (hmatch : valsMatchTypes args params = true) :
    let locs := (args ++ fn.flatLocals.map ValType.defaultVal).toArray
    evalCall mod oracle (wf + 1) fnIdx args st =
      match evalInstrs mod oracle wf 1 [1] fn.body [] locs st with
      | .normal [.i64 v] _ st' => .ok [.i64 v] st'
      | .br 0 [.i64 v] _ st' => .ok [.i64 v] st'
      | .ret [.i64 v] st' => .ok [.i64 v] st'
      | .exhausted => .exhausted
      | _ => .trap := by
  intro locs
  simp only [evalCall, hfn, hty, hmatch, ↓reduceIte, List.length_singleton]
  dsimp only [evalInstrs]
  cases stepInstrs mod oracle (evalLoop mod oracle wf) (evalCall mod oracle wf) 1 [1] fn.body [] locs st with
  | normal stk _ _ =>
    cases stk with
    | nil => rfl
    | cons v tl => cases tl with | nil => cases v <;> rfl | cons _ _ => simp
  | br d vs _ _ =>
    cases d with
    | succ _ => rfl
    | zero =>
      cases vs with
      | nil => rfl
      | cons v tl => cases tl with | nil => cases v <;> rfl | cons _ _ => simp
  | ret vs _ =>
    cases vs with
    | nil => rfl
    | cons v tl => cases tl with | nil => cases v <;> rfl | cons _ _ => simp
  | trap => rfl
  | exhausted => rfl

private theorem gRes0_headD {Lyt : WasmLayout} {st : Store} {rs : List L.Word}
    (h1 : 1 ≤ Lyt.nres)
    (hres : ∀ i < Lyt.nres, st.globals[Lyt.gRes i]? = some (.i64 (rs.getD i 0))) :
    st.globals[Lyt.gRes 0]? = some (.i64 (rs.headD 0)) := by
  have h := hres 0 (by omega)
  cases rs <;> simpa [List.getD, List.headD] using h

private theorem status_ne_of_eq {st : Store} {g : Nat} {a b : UInt32}
    (h1 : st.globals[g]? = some (.i32 a)) (h2 : st.globals[g]? = some (.i32 b)) (hne : a ≠ b) : False := by
  rw [h1] at h2; cases h2; exact hne rfl

private theorem setStatus1_ne {st : Store} {Lyt : WasmLayout} {hlt : Lyt.gStatus < st.globals.size} {v : UInt32}
    (h : ({ st with globals := st.globals.set Lyt.gStatus (.i32 1) hlt }).globals[Lyt.gStatus]? = some (.i32 v))
    (hne : v ≠ 1) : False := by
  rw [Array.getElem?_set_self hlt] at h; cases h; exact hne rfl

private theorem callResult_ok_i64_inj {v1 v2 : UInt64} {st1 st2 : Store}
    (h : CallResult.ok [.i64 v1] st1 = .ok [.i64 v2] st2) : v1 = v2 ∧ st1 = st2 := by
  cases h; exact ⟨rfl, rfl⟩

/-! ## Entry 1: `ca_start` (sequential single-file checker) -/

set_option maxHeartbeats 400000 in
theorem evalCall_caStart {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (hnres : 1 ≤ tab.nres)
    (oracle : GrowOracle) (fuel : Nat) (b pb : ByteArray) (st0 st1 st2 st' : Store) (res : L.Word)
    (hinst : instantiate (compileCheckerModule tab fnTree p cfg) = some st0)
    (hloadB : loadHostBytes st0 ((driverLayout tab p cfg).memByte (tab.pos8 cfg.inArr)) b = some st1)
    (hloadPb : loadHostBytes st1 ((driverLayout tab p cfg).memByte (tab.pos8 cfg.pbArr)) pb = some st2)
    (hcall : invokeExport (compileCheckerModule tab fnTree p cfg) oracle fuel "ca_start"
      [.i64 (UInt64.ofNat b.size), .i64 (UInt64.ofNat pb.size)] st2 = .ok [.i64 res] st') :
    let Lyt := driverLayout tab p cfg
    b.size ≤ maxByteLen ∧ pb.size ≤ maxByteLen ∧
    (st'.globals[Lyt.gStatus]? = some (.i32 0) →
      ∃ rs₁ m₁ rs₂ m₂,
        L.run p (L.abiFuel - 1) cfg.checkFn [] ((loadMemCfg cfg b pb (fun _ => capWords)).setG cfg.modeGlob 3) = .ok (rs₁, m₁) ∧
        highBit.toNat ≤ (rs₁.headD 0).toNat ∧
        (m₁.arr64 cfg.outArr).size = capWords ∧
        L.run p (L.abiFuel - 1) cfg.checkFn []
          (seqNextCfg cfg (seqMem0Cfg cfg m₁) 2 0 (rs₁.headD 0 - highBit)) = .ok (rs₂, m₂) ∧
        rs₂.headD 0 = res) ∧
    (st'.globals[Lyt.gStatus]? = some (.i32 2) →
      st'.globals[Lyt.gErrcode]? = some (.i64 res) ∧
      ((∃ e, L.run p (L.abiFuel - 1) cfg.checkFn [] ((loadMemCfg cfg b pb (fun _ => capWords)).setG cfg.modeGlob 3) = .error e ∧
          e ≠ .outOfFuel ∧ e.code = res) ∨
       (∃ rs₁ m₁ e,
          L.run p (L.abiFuel - 1) cfg.checkFn [] ((loadMemCfg cfg b pb (fun _ => capWords)).setG cfg.modeGlob 3) = .ok (rs₁, m₁) ∧
          highBit.toNat ≤ (rs₁.headD 0).toNat ∧
          (m₁.arr64 cfg.outArr).size = capWords ∧
          L.run p (L.abiFuel - 1) cfg.checkFn []
            (seqNextCfg cfg (seqMem0Cfg cfg m₁) 2 0 (rs₁.headD 0 - highBit)) = .error e ∧
          e ≠ .outOfFuel ∧ e.code = res))) := by
  intro Lyt
  let mod := compileCheckerModule tab fnTree p cfg
  have hpm : ProgModWf tab Lyt fnTree p mod := compileCheckerModule_progModWf (cfg := cfg) hp hcfg
  have hm := hpm.toModuleWfFor
  obtain ⟨checkIdx, checkFd, hfind, hget, hlook, hnp⟩ := hcfg.checkIdx
  obtain ⟨st0', hinst', hspec0⟩ := instantiate_compileCheckerModule (cfg := cfg) hp
  rw [hinst'] at hinst; cases hinst
  have hspec0 : InitStoreSpec tab Lyt st0 := hspec0
  have hInLt := tab.pos8_lt hcfg.inDom
  have hPbLt := tab.pos8_lt hcfg.pbDom
  have hInNePb := tab.pos8_ne hcfg.inDom hcfg.pbDom hcfg.inNePb
  have hnb := hm.nbEq; have hnw := hm.nwEq
  simp only [WasmLayout.memByte] at hloadB hloadPb
  have hbLen : b.size ≤ maxByteLen :=
    loadHostBytes_zero_len (hspec0.arrMems (tab.pos8 cfg.inArr) (by omega)) hloadB
  obtain ⟨st1', inMem, hloadB', hmsz1, hgl1, hInGet1, hOth1, _, hInMax1, hInPg1, hInFit1, hInA8⟩ :=
    loadHostBytes_spec (hspec0.arrMems (tab.pos8 cfg.inArr) (by omega))
      ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩ rfl rfl (Nat.zero_le _) hbLen
  rw [hloadB'] at hloadB; cases hloadB
  have hPb0 : st1.mems[tab.pos8 cfg.pbArr]? = some { pages := 0, max := some capPages, is64 := true, data := #[] } := by
    rw [hOth1 _ (by omega)]
    exact hspec0.arrMems (tab.pos8 cfg.pbArr) (by omega)
  have hpbLen : pb.size ≤ maxByteLen := loadHostBytes_zero_len hPb0 hloadPb
  obtain ⟨st2', pbMem, hloadPb', hmsz2, hgl2, hPbGet2, hOth2, _, hPbMax2, hPbPg2, hPbFit2, hPbA8⟩ :=
    loadHostBytes_spec hPb0 ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩ rfl rfl (Nat.zero_le _) hpbLen
  rw [hloadPb'] at hloadPb; cases hloadPb
  refine ⟨hbLen, hpbLen, ?_⟩
  simp only [invokeExport, findExportFunc_caStart] at hcall
  cases fuel with
  | zero => simp [evalCall] at hcall
  | succ wf =>
    have hfnGet := mod_fnCaStart tab fnTree p cfg hfind
    have hty : mod.types[(Driver.mkFnCaStart tab Lyt cfg checkIdx).typeIdx]? =
        some { params := [.i64, .i64], results := [.i64] } := by
      rw [hm.typesEq]; exact typeSection_tyI64I64ToI64 Lyt
    rw [evalCall_i64_body mod oracle wf Lyt.fnCaStart _ _ _ st2 hfnGet hty rfl] at hcall
    let locs0 : Array Val := #[.i64 (UInt64.ofNat b.size), .i64 (UInt64.ofNat pb.size), .i64 0]
    have hlocsEq : (([Val.i64 (UInt64.ofNat b.size), Val.i64 (UInt64.ofNat pb.size)] ++
        (Driver.mkFnCaStart tab Lyt cfg checkIdx).flatLocals.map ValType.defaultVal).toArray : Array Val) = locs0 := rfl
    rw [hlocsEq] at hcall
    simp only [Driver.mkFnCaStart] at hcall
    repeat' rw [evalInstrs_append] at hcall
    obtain ⟨stInit, hevInit, _, hrelInit⟩ :=
      evalInstrs_emitInitLoadMem hm hcfg oracle wf [1] 0 1 b pb locs0 st2 rfl rfl
        (by rw [hmsz2, hmsz1, hspec0.memsSize]) (by rw [hgl2, hgl1, hspec0.globsSize])
        ⟨inMem, by rw [hOth2 _ (by simp [WasmLayout.memByte]; omega)]; exact hInGet1, hInPg1, hInFit1, hInA8⟩
        ⟨pbMem, hPbGet2, hPbPg2, hPbFit2, hPbA8⟩
        (fun q hq h1 h2 => by
          rw [hOth2 _ (by omega), hOth1 _ (by omega)]
          exact hspec0.arrMems q hq)
        (by rw [hOth2 _ (by simp [WasmLayout.memRom]; omega),
                hOth1 _ (by simp [WasmLayout.memRom]; omega)]; exact hspec0.romRel)
        (by rw [hgl2, hgl1]; exact hspec0.g0) (by rw [hgl2, hgl1]; exact hspec0.g1)
        (fun i hi1 hi2 => by rw [hgl2, hgl1]; exact hspec0.gI64 i hi1 hi2)
        (loadHostBytes_trampWf hloadPb' (by simp [WasmLayout.memStack]; omega)
          (loadHostBytes_trampWf hloadB' (by simp [WasmLayout.memStack]; omega) hspec0.trampWf))
    rw [hevInit] at hcall; dsimp only [] at hcall
    -- Mode 3 run
    rcases evalInstrs_emitRunCheck hpm hcfg oracle wf 1 [1] hget hlook hnp 3 _ locs0 stInit hrelInit with
      he | ht | ⟨stM3, hevM3, hpostM3⟩
    · rw [he] at hcall; cases hcall
    · rw [ht] at hcall; cases hcall
    · rw [hevM3] at hcall; dsimp only [] at hcall
      rcases hpostM3 with hs1 | ⟨hs2, e, k, herr, hrun3, hne, hcode⟩ | ⟨hs0, rs₁, m₁, hrun3, hrel1, hfr1, hres1⟩
      · rw [evalInstrs_emitCheckStatusRet_exhausted mod oracle wf [1] locs0 stM3 hs1] at hcall
        dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
        exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs1 h (by decide)),
               fun h2 => absurd h2 (fun h => status_ne_of_eq hs1 h (by decide))⟩
      · rw [evalInstrs_emitCheckStatusRet_abort mod oracle wf [1] locs0 stM3 hs2 herr] at hcall
        dsimp only [] at hcall; have ⟨hkEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hkEq; subst hstEq
        exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs2 h (by decide)),
               fun _ => ⟨herr, Or.inl ⟨e, hrun3, hne, hcode⟩⟩⟩
      · rw [evalInstrs_emitCheckStatusRet_ok mod oracle wf [1] locs0 stM3 hs0] at hcall
        dsimp only [] at hcall
        have hr1Get : stM3.globals[Lyt.gRes 0]? = some (.i64 (rs₁.headD 0)) := gRes0_headD (by rw [hm.nresEq]; exact hnres) hres1
        have hOutSz1 : (m₁.arr64 cfg.outArr).size = capWords := by
          obtain ⟨len, _, hgl, _, ha64⟩ := hrel1.arr64Rel ↑cfg.outArr hcfg.outDom
          obtain ⟨len0, _, hgl0, _, ha64_0⟩ := hrelInit.arr64Rel ↑cfg.outArr hcfg.outDom
          have hpos := tab.pos64_lt (s := ↑cfg.outArr) hcfg.outDom
          have heqLen := hfr1.lensEq (tab.pos64 ↑cfg.outArr) (by omega)
          rw [hgl, hgl0] at heqLen
          have h2 : len = len0 := Val.i64.inj (Option.some.inj heqLen)
          have := ha64.lenLt; have hcap : capWords = 2 ^ 31 := rfl
          have hsz1 : (UInt64.ofNat (m₁.arr64 cfg.outArr).size).toNat = (UInt64.ofNat capWords).toNat := by
            rw [← ha64.lenEq, h2, ha64_0.lenEq]; simp [loadMemCfg, L.Mem.arr64]
          rw [u64_ofNat_toNat_of_lt (by omega), u64_ofNat_toNat_of_lt (by omega)] at hsz1; exact hsz1
        -- Check `r1 < highBit`
        let r1 := rs₁.headD 0
        let locs1 : Array Val := #[.i64 (UInt64.ofNat b.size), .i64 (UInt64.ofNat pb.size), .i64 r1]
        have hchkPre : evalInstrs mod oracle wf 1 [1]
            [.global_get (Lyt.gRes 0), .local_tee 2, .i64_const highBit, .i64_lt_u] [] locs0 stM3 =
            .normal [.i32 (if decide (r1 < highBit) then 1 else 0)] locs1 stM3 := by
          have htee : evalInstr mod oracle wf 1 [1] (.local_tee 2) [.i64 r1] locs0 stM3 =
              .normal [.i64 r1] locs1 stM3 := rfl
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hr1Get]
          rw [evalInstrs_cons, htee]; dsimp only []
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_singleton]; simp only [evalInstr, stepInstr, boolToI32]
        have hchkSplit : ([.global_get (Lyt.gRes 0), .local_tee 2, .i64_const highBit, .i64_lt_u,
            .if_ .empty (Driver.emitDeclineRet Lyt) []] : List Instr) =
            [.global_get (Lyt.gRes 0), .local_tee 2, .i64_const highBit, .i64_lt_u] ++
            [.if_ .empty (Driver.emitDeclineRet Lyt) []] := rfl
        rw [hchkSplit, evalInstrs_append, hchkPre] at hcall; dsimp only [] at hcall
        by_cases hltH : r1 < highBit
        · simp only [hltH, decide_true, ↓reduceIte, evalInstrs_singleton, evalInstr_if_empty_true] at hcall
          rw [evalInstrs_emitDeclineRet hm oracle wf (0 :: [1]) locs1 stM3 hrel1.globsSize hrel1.statusVal] at hcall
          dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
          exact ⟨fun h0 => False.elim (setStatus1_ne h0 (by decide)), fun h2 => False.elim (setStatus1_ne h2 (by decide))⟩
        · have hgeH : highBit.toNat ≤ r1.toNat := by
            have := mt UInt64.lt_iff_toNat_lt.mpr hltH; omega
          simp only [hltH, decide_false, Bool.false_eq_true, ↓reduceIte, evalInstrs_singleton,
            evalInstr_if_empty_false, evalInstrs_nil] at hcall
          -- emitSeqMem0
          rcases evalInstrs_emitSeqMem0 hp hcfg oracle wf 1 [1] m₁ locs1 stM3 hrel1 (by rw [hOutSz1]; exact hcfg.hdrHwLe) with
            he | ht | ⟨stSeq, hevSeq, hrelSeq⟩
          · rw [he] at hcall; cases hcall
          · rw [ht] at hcall; cases hcall
          · rw [hevSeq] at hcall; dsimp only [] at hcall
            -- set PLO := 0, PHI := r1 - highBit
            have hng := hm.ngEq
            have hrelSeq : MemRel tab Lyt false (seqMem0Cfg cfg m₁) stSeq := hrelSeq
            have hPloGLt : Lyt.gVar cfg.ploGlob.id < Lyt.totalGlobals := by
              have := hcfg.ploLt; simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
            have hPhiGLt : Lyt.gVar cfg.phiGlob.id < Lyt.totalGlobals := by
              have := hcfg.phiLt; simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
            have hPloGet := hrelSeq.globsRel cfg.ploGlob hcfg.ploLt
            have hltPlo := (Array.getElem?_eq_some_iff.mp hPloGet).1
            let stP1 := { stSeq with globals := stSeq.globals.set (Lyt.gVar cfg.ploGlob.id) (.i64 0) hltPlo }
            have hrelP1 : MemRel tab Lyt false ((seqMem0Cfg cfg m₁).setG cfg.ploGlob 0) stP1 :=
              (hrelSeq.setGVar hm hcfg.ploLt hltPlo 0).1
            have hPhiGet := hrelP1.globsRel cfg.phiGlob hcfg.phiLt
            have hltPhi := (Array.getElem?_eq_some_iff.mp hPhiGet).1
            let stP2 := { stP1 with globals := stP1.globals.set (Lyt.gVar cfg.phiGlob.id) (.i64 (r1 - highBit)) hltPhi }
            have hrelP2 : MemRel tab Lyt false (((seqMem0Cfg cfg m₁).setG cfg.ploGlob 0).setG cfg.phiGlob (r1 - highBit)) stP2 :=
              (hrelP1.setGVar hm hcfg.phiLt hltPhi (r1 - highBit)).1
            have hsetPP : evalInstrs mod oracle wf 1 [1]
                [.i64_const 0, .global_set (Lyt.gVar cfg.ploGlob.id),
                 .local_get 2, .i64_const highBit, .i64_sub, .global_set (Lyt.gVar cfg.phiGlob.id)] [] locs1 stSeq =
                .normal [] locs1 stP2 := by
              have hloc2 : locs1[2]? = some (.i64 r1) := rfl
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wf 1 [1] [] locs1 stSeq hPloGLt hPloGet]
              dsimp only []
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc2]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_singleton, evalInstr_global_set_i64 hm oracle wf 1 [1] [] locs1 stP1 hPhiGLt hPhiGet]
            rw [hsetPP] at hcall; dsimp only [] at hcall
            -- Mode 2 run
            rcases evalInstrs_emitRunCheck hpm hcfg oracle wf 1 [1] hget hlook hnp 2 _ locs1 stP2 hrelP2 with
              he | ht | ⟨stM2, hevM2, hpostM2⟩
            · rw [he] at hcall; cases hcall
            · rw [ht] at hcall; cases hcall
            · rw [hevM2] at hcall; dsimp only [] at hcall
              rcases hpostM2 with hs1' | ⟨hs2', e2, k2, herr2, hrun2, hne2, hcode2⟩ | ⟨hs0', rs₂, m₂, hrun2, _, _, hres2⟩
              · rw [evalInstrs_emitCheckStatusRet_exhausted mod oracle wf [1] locs1 stM2 hs1'] at hcall
                dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
                exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs1' h (by decide)),
                       fun h2 => absurd h2 (fun h => status_ne_of_eq hs1' h (by decide))⟩
              · rw [evalInstrs_emitCheckStatusRet_abort mod oracle wf [1] locs1 stM2 hs2' herr2] at hcall
                dsimp only [] at hcall; have ⟨hkEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hkEq; subst hstEq
                exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs2' h (by decide)),
                       fun _ => ⟨herr2, Or.inr ⟨rs₁, m₁, e2, hrun3, hgeH, hOutSz1, hrun2, hne2, hcode2⟩⟩⟩
              · rw [evalInstrs_emitCheckStatusRet_ok mod oracle wf [1] locs1 stM2 hs0'] at hcall
                dsimp only [] at hcall
                have hr2Get : stM2.globals[(driverLayout tab p cfg).gRes 0]? = some (.i64 (rs₂.headD 0)) := gRes0_headD (by rw [hm.nresEq]; exact hnres) hres2
                simp only [evalInstr, stepInstr, hr2Get] at hcall
                have ⟨hrEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hrEq; subst hstEq
                exact ⟨fun _ => ⟨rs₁, m₁, rs₂, m₂, hrun3, hgeH, hOutSz1, hrun2, rfl⟩,
                       fun h2 => absurd h2 (fun h => status_ne_of_eq hs0' h (by decide))⟩

/-! ## Entry 2: `ca_start_c` (sequential `--compare` checker) -/

set_option maxHeartbeats 800000 in
theorem evalCall_caStartC {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (hnres : 1 ≤ tab.nres)
    (oracle : GrowOracle) (fuel : Nat) (bC bS pb : ByteArray) (st0 st1 st2 st3 st' : Store) (res : L.Word)
    (hinst : instantiate (compileCheckerModule tab fnTree p cfg) = some st0)
    (hloadC : loadHostBytes st0 ((driverLayout tab p cfg).memByte (tab.pos8 cfg.inArr)) bC = some st1)
    (hloadS : loadHostBytes st1 (driverLayout tab p cfg).memSol bS = some st2)
    (hloadPb : loadHostBytes st2 ((driverLayout tab p cfg).memByte (tab.pos8 cfg.pbArr)) pb = some st3)
    (hcall : invokeExport (compileCheckerModule tab fnTree p cfg) oracle fuel "ca_start_c"
      [.i64 (UInt64.ofNat bC.size), .i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat pb.size)] st3 = .ok [.i64 res] st') :
    let Lyt := driverLayout tab p cfg
    let run := fun m => L.run p (L.abiFuel - 1) cfg.checkFn [] m
    let m4_0 := (loadMemCfg cfg bC pb (fun _ => capWords)).setG cfg.modeGlob 4
    bC.size ≤ maxByteLen ∧ bS.size ≤ maxByteLen ∧ pb.size ≤ maxByteLen ∧
    (st'.globals[Lyt.gStatus]? = some (.i32 0) →
      ∃ rs4 m4 rs5 m5 rs6 m6 rs8 m8 rs9 m9,
        run m4_0 = .ok (rs4, m4) ∧ highBit.toNat ≤ (rs4.headD 0).toNat ∧
        run ((cmpInCfg cfg m4 bS).setG cfg.modeGlob 5) = .ok (rs5, m5) ∧ highBit.toNat ≤ (rs5.headD 0).toNat ∧
        run (m5.setG cfg.modeGlob 6) = .ok (rs6, m6) ∧ highBit.toNat ≤ (rs6.headD 0).toNat ∧
        run (seqNextCfg cfg (seqMem0Cfg cfg m6) 8 0 (rs5.headD 0 - highBit)) = .ok (rs8, m8) ∧
        rs8.headD 0 = acceptWord ∧
        run (seqNextCfg cfg m8 9 0 (rs6.headD 0 - highBit)) = .ok (rs9, m9) ∧
        rs9.headD 0 = res) ∧
    (st'.globals[Lyt.gStatus]? = some (.i32 2) →
      st'.globals[Lyt.gErrcode]? = some (.i64 res) ∧
      ((∃ e, run m4_0 = .error e ∧ e ≠ .outOfFuel ∧ e.code = res) ∨
       (∃ rs4 m4, run m4_0 = .ok (rs4, m4) ∧ highBit.toNat ≤ (rs4.headD 0).toNat ∧
         ((∃ e, run ((cmpInCfg cfg m4 bS).setG cfg.modeGlob 5) = .error e ∧ e ≠ .outOfFuel ∧ e.code = res) ∨
          (∃ rs5 m5, run ((cmpInCfg cfg m4 bS).setG cfg.modeGlob 5) = .ok (rs5, m5) ∧ highBit.toNat ≤ (rs5.headD 0).toNat ∧
            ((∃ e, run (m5.setG cfg.modeGlob 6) = .error e ∧ e ≠ .outOfFuel ∧ e.code = res) ∨
             (∃ rs6 m6, run (m5.setG cfg.modeGlob 6) = .ok (rs6, m6) ∧ highBit.toNat ≤ (rs6.headD 0).toNat ∧
               ((∃ e, run (seqNextCfg cfg (seqMem0Cfg cfg m6) 8 0 (rs5.headD 0 - highBit)) = .error e ∧ e ≠ .outOfFuel ∧ e.code = res) ∨
                (∃ rs8 m8 e, run (seqNextCfg cfg (seqMem0Cfg cfg m6) 8 0 (rs5.headD 0 - highBit)) = .ok (rs8, m8) ∧
                  rs8.headD 0 = acceptWord ∧
                  run (seqNextCfg cfg m8 9 0 (rs6.headD 0 - highBit)) = .error e ∧ e ≠ .outOfFuel ∧ e.code = res))))))))) := by
  intro Lyt run m4_0
  let mod := compileCheckerModule tab fnTree p cfg
  have hpm : ProgModWf tab Lyt fnTree p mod := compileCheckerModule_progModWf (cfg := cfg) hp hcfg
  have hm := hpm.toModuleWfFor
  obtain ⟨checkIdx, checkFd, hfind, hget, hlook, hnp⟩ := hcfg.checkIdx
  obtain ⟨st0', hinst', hspec0⟩ := instantiate_compileCheckerModule (cfg := cfg) hp
  rw [hinst'] at hinst; cases hinst
  have hspec0 : InitStoreSpec tab Lyt st0 := hspec0
  have hInLt := tab.pos8_lt hcfg.inDom
  have hPbLt := tab.pos8_lt hcfg.pbDom
  have hInNePb := tab.pos8_ne hcfg.inDom hcfg.pbDom hcfg.inNePb
  have hnb := hm.nbEq; have hnw := hm.nwEq; have hng := hm.ngEq
  simp only [WasmLayout.memByte] at hloadC hloadPb
  have hbCLen := loadHostBytes_zero_len (hspec0.arrMems (tab.pos8 cfg.inArr) (by omega)) hloadC
  obtain ⟨st1', inMem, hloadC', hmsz1, hgl1, hInGet1, hOth1, _, _, hInPg1, hInFit1, hInA8⟩ :=
    loadHostBytes_spec (hspec0.arrMems (tab.pos8 cfg.inArr) (by omega))
      ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩ rfl rfl (Nat.zero_le _) hbCLen
  rw [hloadC'] at hloadC; cases hloadC
  have hSol0 : st1.mems[Lyt.memSol]? = some { pages := 0, max := some capPages, is64 := true, data := #[] } := by
    rw [hOth1 _ (by simp [WasmLayout.memSol]; omega)]; exact hspec0.solMem
  have hbSLen := loadHostBytes_zero_len hSol0 hloadS
  obtain ⟨st2', solMem, hloadS', hmsz2, hgl2, hSolGet2, hOth2, _, _, hSolPg2, hSolFit2, hSolA8⟩ :=
    loadHostBytes_spec hSol0 ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩ rfl rfl (Nat.zero_le _) hbSLen
  rw [hloadS'] at hloadS; cases hloadS
  have hPb0 : st2.mems[tab.pos8 cfg.pbArr]? = some { pages := 0, max := some capPages, is64 := true, data := #[] } := by
    rw [hOth2 _ (by simp [WasmLayout.memSol]; omega),
        hOth1 _ (by omega)]
    exact hspec0.arrMems (tab.pos8 cfg.pbArr) (by omega)
  have hpbLen := loadHostBytes_zero_len hPb0 hloadPb
  obtain ⟨st3', pbMem, hloadPb', hmsz3, hgl3, hPbGet3, hOth3, _, _, hPbPg3, hPbFit3, hPbA8⟩ :=
    loadHostBytes_spec hPb0 ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩ rfl rfl (Nat.zero_le _) hpbLen
  rw [hloadPb'] at hloadPb; cases hloadPb
  refine ⟨hbCLen, hbSLen, hpbLen, ?_⟩
  simp only [invokeExport, findExportFunc_caStartC] at hcall
  cases fuel with
  | zero => simp [evalCall] at hcall
  | succ wf =>
    have hfnGet := mod_fnCaStartC tab fnTree p cfg hfind
    have hty : mod.types[(Driver.mkFnCaStartC tab Lyt cfg checkIdx).typeIdx]? =
        some { params := [.i64, .i64, .i64], results := [.i64] } := by
      rw [hm.typesEq]; exact typeSection_tyI64I64I64ToI64 Lyt
    rw [evalCall_i64_body mod oracle wf Lyt.fnCaStartC _ _ _ st3 hfnGet hty rfl] at hcall
    let locs0 : Array Val := #[.i64 (UInt64.ofNat bC.size), .i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat pb.size), .i64 0, .i64 0]
    have hlocsEq : (([Val.i64 (UInt64.ofNat bC.size), Val.i64 (UInt64.ofNat bS.size), Val.i64 (UInt64.ofNat pb.size)] ++
        (Driver.mkFnCaStartC tab Lyt cfg checkIdx).flatLocals.map ValType.defaultVal).toArray : Array Val) = locs0 := rfl
    rw [hlocsEq] at hcall
    simp only [Driver.mkFnCaStartC] at hcall
    repeat' rw [evalInstrs_append] at hcall
    have hSolGet3 : st3.mems[Lyt.memSol]? = some solMem := by
      rw [hOth3 _ (by simp [WasmLayout.memSol]; omega)]; exact hSolGet2
    rw [evalInstrs_emitCheckHostByteBuf_ok Lyt mod oracle wf [1] Lyt.memSol 1 bS.size solMem locs0 st3
      rfl hSolGet3 hSolA8.is64 hbSLen hSolPg2 hSolFit2] at hcall
    dsimp only [] at hcall
    obtain ⟨stInit, hevInit, hInitMems, hrelInit⟩ :=
      evalInstrs_emitInitLoadMem hm hcfg oracle wf [1] 0 2 bC pb locs0 st3 rfl rfl
        (by rw [hmsz3, hmsz2, hmsz1, hspec0.memsSize]) (by rw [hgl3, hgl2, hgl1, hspec0.globsSize])
        ⟨inMem, by rw [hOth3 _ (by simp [WasmLayout.memByte]; omega), hOth2 _ (by simp [WasmLayout.memByte, WasmLayout.memSol]; omega)]; exact hInGet1,
          hInPg1, hInFit1, hInA8⟩
        ⟨pbMem, hPbGet3, hPbPg3, hPbFit3, hPbA8⟩
        (fun q hq h1 h2 => by
          rw [hOth3 _ (by omega), hOth2 _ (by simp [WasmLayout.memSol]; omega),
              hOth1 _ (by omega)]
          exact hspec0.arrMems q hq)
        (by rw [hOth3 _ (by simp [WasmLayout.memRom]; omega),
                hOth2 _ (by simp [WasmLayout.memSol, WasmLayout.memRom]),
                hOth1 _ (by simp [WasmLayout.memRom]; omega)]; exact hspec0.romRel)
        (by rw [hgl3, hgl2, hgl1]; exact hspec0.g0) (by rw [hgl3, hgl2, hgl1]; exact hspec0.g1)
        (fun i hi1 hi2 => by rw [hgl3, hgl2, hgl1]; exact hspec0.gI64 i hi1 hi2)
        (loadHostBytes_trampWf hloadPb' (by simp [WasmLayout.memStack]; omega)
          (loadHostBytes_trampWf hloadS' (by simp [WasmLayout.memSol, WasmLayout.memStack])
            (loadHostBytes_trampWf hloadC' (by simp [WasmLayout.memStack]; omega) hspec0.trampWf)))
    rw [hevInit] at hcall; dsimp only [] at hcall
    have hng := hm.ngEq
    have hOutSzOfFrame : ∀ {mA mA' mB : L.Mem} {stA stB : Store},
        MemRel tab Lyt false mA stA → MemRel tab Lyt false mB stB →
        LFrame tab Lyt false mA' mB stA stB →
        (mA.arr64 cfg.outArr).size = capWords → (mB.arr64 cfg.outArr).size = capWords := by
      intro mA mA' mB stA stB hA hB hF hSzA
      obtain ⟨lA, _, hglA, _, haA⟩ := hA.arr64Rel ↑cfg.outArr hcfg.outDom
      obtain ⟨lB, _, hglB, _, haB⟩ := hB.arr64Rel ↑cfg.outArr hcfg.outDom
      have hpos := tab.pos64_lt (s := ↑cfg.outArr) hcfg.outDom
      have heq := hF.lensEq (tab.pos64 ↑cfg.outArr) (by omega)
      rw [hglB, hglA] at heq
      have h2 : lB = lA := Val.i64.inj (Option.some.inj heq)
      have := haB.lenLt; have hcap : capWords = 2 ^ 31 := rfl
      have h3 : (UInt64.ofNat (mB.arr64 cfg.outArr).size).toNat = (UInt64.ofNat capWords).toNat := by
        rw [← haB.lenEq, h2, haA.lenEq, hSzA]
      rw [u64_ofNat_toNat_of_lt (by omega), u64_ofNat_toNat_of_lt (by omega)] at h3; exact h3
    -- Mode 4
    rcases evalInstrs_emitRunCheck hpm hcfg oracle wf 1 [1] hget hlook hnp 4 _ locs0 stInit hrelInit with
      he | ht | ⟨stM4, hevM4, hpostM4⟩
    · rw [he] at hcall; cases hcall
    · rw [ht] at hcall; cases hcall
    · rw [hevM4] at hcall; dsimp only [] at hcall
      rcases hpostM4 with hs1 | ⟨hs2, e4, k4, herr4, hrun4, hne4, hcode4⟩ | ⟨hs0, rs4, m4, hrun4, hrel4, hfr4, hres4⟩
      · rw [evalInstrs_emitCheckStatusRet_exhausted mod oracle wf [1] locs0 stM4 hs1] at hcall
        dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
        exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs1 h (by decide)),
               fun h2 => absurd h2 (fun h => status_ne_of_eq hs1 h (by decide))⟩
      · rw [evalInstrs_emitCheckStatusRet_abort mod oracle wf [1] locs0 stM4 hs2 herr4] at hcall
        dsimp only [] at hcall; have ⟨hkEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hkEq; subst hstEq
        exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs2 h (by decide)),
               fun _ => ⟨herr4, Or.inl ⟨e4, hrun4, hne4, hcode4⟩⟩⟩
      · rw [evalInstrs_emitCheckStatusRet_ok mod oracle wf [1] locs0 stM4 hs0] at hcall
        dsimp only [] at hcall
        have hOutSz4 : (m4.arr64 cfg.outArr).size = capWords :=
          hOutSzOfFrame hrelInit hrel4 hfr4 (by simp [loadMemCfg, L.Mem.arr64])
        have hr4Get : stM4.globals[Lyt.gRes 0]? = some (.i64 (rs4.headD 0)) := gRes0_headD (by rw [hm.nresEq]; exact hnres) hres4
        have hchk4 : evalInstrs mod oracle wf 1 [1] [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u] [] locs0 stM4 =
            .normal [.i32 (if decide (rs4.headD 0 < highBit) then 1 else 0)] locs0 stM4 := by
          simp [evalInstrs, stepInstrs, stepInstr, hr4Get, boolToI32]
        have hs4Split : ([.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
            .if_ .empty (Driver.emitDeclineRet Lyt) [], .local_get 1, .call Lyt.fnCopyInFromSol] : List Instr) =
            [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u] ++
            [.if_ .empty (Driver.emitDeclineRet Lyt) [], .local_get 1, .call Lyt.fnCopyInFromSol] := rfl
        rw [hs4Split, evalInstrs_append, hchk4] at hcall; dsimp only [] at hcall
        by_cases hlt4 : rs4.headD 0 < highBit
        · rw [evalInstrs_cons] at hcall
          simp only [hlt4, decide_true, ↓reduceIte, evalInstr_if_empty_true] at hcall
          rw [evalInstrs_emitDeclineRet hm oracle wf (0 :: [1]) locs0 stM4 hrel4.globsSize hrel4.statusVal] at hcall
          dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
          exact ⟨fun h0 => False.elim (setStatus1_ne h0 (by decide)), fun h2 => False.elim (setStatus1_ne h2 (by decide))⟩
        · have hge4 : highBit.toNat ≤ (rs4.headD 0).toNat := by
            have := mt UInt64.lt_iff_toNat_lt.mpr hlt4; omega
          have hloc1_0 : locs0[1]? = some (.i64 (UInt64.ofNat bS.size)) := rfl
          rw [evalInstrs_cons] at hcall
          simp only [hlt4, decide_false, Bool.false_eq_true, ↓reduceIte, evalInstr_if_empty_false, evalInstrs_nil] at hcall
          rw [evalInstrs_cons] at hcall; simp only [evalInstr, stepInstr, hloc1_0] at hcall
          rw [evalInstrs_singleton] at hcall
          have hcopyFn : mod.funcs[Lyt.fnCopyInFromSol]? = some (Driver.mkFnCopyInFromSol tab Lyt cfg) :=
            mod_fnCopyInFromSol tab fnTree p cfg hfind
          have hcopyTy : Lyt.typeSection[Lyt.tyVoid 1]? = some { params := [.i64], results := [] } :=
            typeSection_tyVoid Lyt (k := 1) (by have := hm.maxParamsGe; omega)
          have hcopyStep : evalInstr mod oracle wf 1 [1] (.call Lyt.fnCopyInFromSol)
              [.i64 (UInt64.ofNat bS.size)] locs0 stM4 =
              match evalCall mod oracle wf Lyt.fnCopyInFromSol [.i64 (UInt64.ofNat bS.size)] stM4 with
              | .ok res st' => .normal res.reverse locs0 st'
              | .trap => .trap | .exhausted => .exhausted := by
            simp only [evalInstr, stepInstr, hcopyFn, hm.typesEq,
              Driver.mkFnCopyInFromSol, hcopyTy, show [ValType.i64].length = 1 from rfl,
              popN_push1, List.reverse_cons, List.reverse_nil, List.nil_append,
              valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.append_nil]; rfl
          rw [hcopyStep] at hcall
          have hSolM4 : stM4.mems[Lyt.memSol]? = some solMem := by
            rw [hfr4.extraMemsEq.2.1, hInitMems]; exact hSolGet3
          rcases evalCall_fnCopyInFromSol hp hcfg oracle wf bS m4 stM4 hrel4 ⟨solMem, hSolM4, hSolA8⟩ with
            he | ht | ⟨stC4, hcopyOk, hrelC4, _, _⟩
          · rw [he] at hcall; cases hcall
          · rw [ht] at hcall; cases hcall
          · rw [hcopyOk] at hcall; dsimp only [List.reverse_nil] at hcall
            -- Mode 5
            rcases evalInstrs_emitRunCheck hpm hcfg oracle wf 1 [1] hget hlook hnp 5 _ locs0 stC4 hrelC4 with
              he | ht | ⟨stM5, hevM5, hpostM5⟩
            · rw [he] at hcall; cases hcall
            · rw [ht] at hcall; cases hcall
            · rw [hevM5] at hcall; dsimp only [] at hcall
              rcases hpostM5 with hs1 | ⟨hs2, e5, k5, herr5, hrun5, hne5, hcode5⟩ | ⟨hs0, rs5, m5, hrun5, hrel5, hfr5, hres5⟩
              · rw [evalInstrs_emitCheckStatusRet_exhausted mod oracle wf [1] locs0 stM5 hs1] at hcall
                dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
                exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs1 h (by decide)),
                       fun h2 => absurd h2 (fun h => status_ne_of_eq hs1 h (by decide))⟩
              · rw [evalInstrs_emitCheckStatusRet_abort mod oracle wf [1] locs0 stM5 hs2 herr5] at hcall
                dsimp only [] at hcall; have ⟨hkEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hkEq; subst hstEq
                exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs2 h (by decide)),
                       fun _ => ⟨herr5, Or.inr ⟨rs4, m4, hrun4, hge4, Or.inl ⟨e5, hrun5, hne5, hcode5⟩⟩⟩⟩
              · rw [evalInstrs_emitCheckStatusRet_ok mod oracle wf [1] locs0 stM5 hs0] at hcall
                dsimp only [] at hcall
                have hOutSz5 : (m5.arr64 cfg.outArr).size = capWords :=
                  hOutSzOfFrame hrelC4 hrel5 hfr5 (by simpa [cmpInCfg, L.Mem.arr64] using hOutSz4)
                have hr5Get : stM5.globals[Lyt.gRes 0]? = some (.i64 (rs5.headD 0)) := gRes0_headD (by rw [hm.nresEq]; exact hnres) hres5
                have hchk5 : evalInstrs mod oracle wf 1 [1] [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u] [] locs0 stM5 =
                    .normal [.i32 (if decide (rs5.headD 0 < highBit) then 1 else 0)] locs0 stM5 := by
                  simp [evalInstrs, stepInstrs, stepInstr, hr5Get, boolToI32]
                have hs5Split : ([.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
                    .if_ .empty (Driver.emitDeclineRet Lyt) [],
                    .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 3] : List Instr) =
                    [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u] ++
                    [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                     .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 3] := rfl
                rw [hs5Split, evalInstrs_append, hchk5] at hcall; dsimp only [] at hcall
                by_cases hlt5 : rs5.headD 0 < highBit
                · rw [evalInstrs_cons] at hcall
                  simp only [hlt5, decide_true, ↓reduceIte, evalInstr_if_empty_true] at hcall
                  rw [evalInstrs_emitDeclineRet hm oracle wf (0 :: [1]) locs0 stM5 hrel5.globsSize hrel5.statusVal] at hcall
                  dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
                  exact ⟨fun h0 => False.elim (setStatus1_ne h0 (by decide)), fun h2 => False.elim (setStatus1_ne h2 (by decide))⟩
                · have hge5 : highBit.toNat ≤ (rs5.headD 0).toNat := by
                    have := mt UInt64.lt_iff_toNat_lt.mpr hlt5; omega
                  let kS := rs5.headD 0 - highBit
                  let locs1 : Array Val := #[.i64 (UInt64.ofNat bC.size), .i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat pb.size), .i64 kS, .i64 0]
                  have hsetkS : evalInstrs mod oracle wf 1 [1]
                      [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                       .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 3]
                      [.i32 0] locs0 stM5 = .normal [] locs1 stM5 := by
                    have hloc3 : locs0[3]? = some (.i64 0) := rfl
                    rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
                    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hr5Get]
                    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                    rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle wf 1 [1] [] locs0 stM5 hloc3]; rfl
                  simp only [hlt5, decide_false, Bool.false_eq_true, ↓reduceIte] at hcall
                  rw [hsetkS] at hcall; dsimp only [] at hcall
                  -- Mode 6
                  rcases evalInstrs_emitRunCheck hpm hcfg oracle wf 1 [1] hget hlook hnp 6 _ locs1 stM5 hrel5 with
                    he | ht | ⟨stM6, hevM6, hpostM6⟩
                  · rw [he] at hcall; cases hcall
                  · rw [ht] at hcall; cases hcall
                  · rw [hevM6] at hcall; dsimp only [] at hcall
                    rcases hpostM6 with hs1 | ⟨hs2, e6, k6, herr6, hrun6, hne6, hcode6⟩ | ⟨hs0, rs6, m6, hrun6, hrel6, hfr6, hres6⟩
                    · rw [evalInstrs_emitCheckStatusRet_exhausted mod oracle wf [1] locs1 stM6 hs1] at hcall
                      dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
                      exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs1 h (by decide)),
                             fun h2 => absurd h2 (fun h => status_ne_of_eq hs1 h (by decide))⟩
                    · rw [evalInstrs_emitCheckStatusRet_abort mod oracle wf [1] locs1 stM6 hs2 herr6] at hcall
                      dsimp only [] at hcall; have ⟨hkEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hkEq; subst hstEq
                      exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs2 h (by decide)),
                             fun _ => ⟨herr6, Or.inr ⟨rs4, m4, hrun4, hge4, Or.inr ⟨rs5, m5, hrun5, hge5, Or.inl ⟨e6, hrun6, hne6, hcode6⟩⟩⟩⟩⟩
                    · rw [evalInstrs_emitCheckStatusRet_ok mod oracle wf [1] locs1 stM6 hs0] at hcall
                      dsimp only [] at hcall
                      have hOutSz6 : (m6.arr64 cfg.outArr).size = capWords :=
                        hOutSzOfFrame hrel5 hrel6 hfr6 hOutSz5
                      have hr6Get : stM6.globals[Lyt.gRes 0]? = some (.i64 (rs6.headD 0)) := gRes0_headD (by rw [hm.nresEq]; exact hnres) hres6
                      have hchk6 : evalInstrs mod oracle wf 1 [1] [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u] [] locs1 stM6 =
                          .normal [.i32 (if decide (rs6.headD 0 < highBit) then 1 else 0)] locs1 stM6 := by
                        simp [evalInstrs, stepInstrs, stepInstr, hr6Get, boolToI32]
                      have hs6Split : ([.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
                          .if_ .empty (Driver.emitDeclineRet Lyt) [],
                          .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 4] : List Instr) =
                          [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u] ++
                          [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                           .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 4] := rfl
                      rw [hs6Split, evalInstrs_append, hchk6] at hcall; dsimp only [] at hcall
                      by_cases hlt6 : rs6.headD 0 < highBit
                      · rw [evalInstrs_cons] at hcall
                        simp only [hlt6, decide_true, ↓reduceIte, evalInstr_if_empty_true] at hcall
                        rw [evalInstrs_emitDeclineRet hm oracle wf (0 :: [1]) locs1 stM6 hrel6.globsSize hrel6.statusVal] at hcall
                        dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
                        exact ⟨fun h0 => False.elim (setStatus1_ne h0 (by decide)), fun h2 => False.elim (setStatus1_ne h2 (by decide))⟩
                      · have hge6 : highBit.toNat ≤ (rs6.headD 0).toNat := by
                          have := mt UInt64.lt_iff_toNat_lt.mpr hlt6; omega
                        let kC := rs6.headD 0 - highBit
                        let locs2 : Array Val := #[.i64 (UInt64.ofNat bC.size), .i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat pb.size), .i64 kS, .i64 kC]
                        have hsetkC : evalInstrs mod oracle wf 1 [1]
                            [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                             .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 4]
                            [.i32 0] locs1 stM6 = .normal [] locs2 stM6 := by
                          have hloc4 : locs1[4]? = some (.i64 0) := rfl
                          rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
                          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hr6Get]
                          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                          rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle wf 1 [1] [] locs1 stM6 hloc4]; rfl
                        simp only [hlt6, decide_false, Bool.false_eq_true, ↓reduceIte] at hcall
                        rw [hsetkC] at hcall; dsimp only [] at hcall
                        -- emitSeqMem0
                        rcases evalInstrs_emitSeqMem0 hp hcfg oracle wf 1 [1] m6 locs2 stM6 hrel6 (by rw [hOutSz6]; exact hcfg.hdrHwLe) with
                          he | ht | ⟨stSeq, hevSeq, hrelSeq⟩
                        · rw [he] at hcall; cases hcall
                        · rw [ht] at hcall; cases hcall
                        · rw [hevSeq] at hcall; dsimp only [] at hcall
                          have hrelSeq : MemRel tab Lyt false (seqMem0Cfg cfg m6) stSeq := hrelSeq
                          have hPloGLt : Lyt.gVar cfg.ploGlob.id < Lyt.totalGlobals := by
                            have := hcfg.ploLt; simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
                          have hPhiGLt : Lyt.gVar cfg.phiGlob.id < Lyt.totalGlobals := by
                            have := hcfg.phiLt; simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
                          have hPloGet := hrelSeq.globsRel cfg.ploGlob hcfg.ploLt
                          have hltPlo := (Array.getElem?_eq_some_iff.mp hPloGet).1
                          let stP1 := { stSeq with globals := stSeq.globals.set (Lyt.gVar cfg.ploGlob.id) (.i64 0) hltPlo }
                          have hrelP1 : MemRel tab Lyt false ((seqMem0Cfg cfg m6).setG cfg.ploGlob 0) stP1 :=
                            (hrelSeq.setGVar hm hcfg.ploLt hltPlo 0).1
                          have hPhiGet := hrelP1.globsRel cfg.phiGlob hcfg.phiLt
                          have hltPhi := (Array.getElem?_eq_some_iff.mp hPhiGet).1
                          let stP2 := { stP1 with globals := stP1.globals.set (Lyt.gVar cfg.phiGlob.id) (.i64 kS) hltPhi }
                          have hrelP2 : MemRel tab Lyt false (((seqMem0Cfg cfg m6).setG cfg.ploGlob 0).setG cfg.phiGlob kS) stP2 :=
                            (hrelP1.setGVar hm hcfg.phiLt hltPhi kS).1
                          have hsetPP1 : evalInstrs mod oracle wf 1 [1]
                              [.i64_const 0, .global_set (Lyt.gVar cfg.ploGlob.id),
                               .local_get 3, .global_set (Lyt.gVar cfg.phiGlob.id)] [] locs2 stSeq =
                              .normal [] locs2 stP2 := by
                            have hloc3 : locs2[3]? = some (.i64 kS) := rfl
                            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                            rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wf 1 [1] [] locs2 stSeq hPloGLt hPloGet]
                            dsimp only []
                            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc3]
                            rw [evalInstrs_singleton, evalInstr_global_set_i64 hm oracle wf 1 [1] [] locs2 stP1 hPhiGLt hPhiGet]
                          rw [hsetPP1] at hcall; dsimp only [] at hcall
                          -- Mode 8
                          rcases evalInstrs_emitRunCheck hpm hcfg oracle wf 1 [1] hget hlook hnp 8 _ locs2 stP2 hrelP2 with
                            he | ht | ⟨stM8, hevM8, hpostM8⟩
                          · rw [he] at hcall; cases hcall
                          · rw [ht] at hcall; cases hcall
                          · rw [hevM8] at hcall; dsimp only [] at hcall
                            rcases hpostM8 with hs1 | ⟨hs2, e8, k8, herr8, hrun8, hne8, hcode8⟩ | ⟨hs0, rs8, m8, hrun8, hrel8, _, hres8⟩
                            · rw [evalInstrs_emitCheckStatusRet_exhausted mod oracle wf [1] locs2 stM8 hs1] at hcall
                              dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
                              exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs1 h (by decide)),
                                     fun h2 => absurd h2 (fun h => status_ne_of_eq hs1 h (by decide))⟩
                            · rw [evalInstrs_emitCheckStatusRet_abort mod oracle wf [1] locs2 stM8 hs2 herr8] at hcall
                              dsimp only [] at hcall; have ⟨hkEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hkEq; subst hstEq
                              exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs2 h (by decide)),
                                     fun _ => ⟨herr8, Or.inr ⟨rs4, m4, hrun4, hge4, Or.inr ⟨rs5, m5, hrun5, hge5,
                                       Or.inr ⟨rs6, m6, hrun6, hge6, Or.inl ⟨e8, hrun8, hne8, hcode8⟩⟩⟩⟩⟩⟩
                            · rw [evalInstrs_emitCheckStatusRet_ok mod oracle wf [1] locs2 stM8 hs0] at hcall
                              dsimp only [] at hcall
                              have hr8Get : stM8.globals[Lyt.gRes 0]? = some (.i64 (rs8.headD 0)) := gRes0_headD (by rw [hm.nresEq]; exact hnres) hres8
                              have hchk8 : evalInstrs mod oracle wf 1 [1]
                                  [.global_get (Lyt.gRes 0), .i64_const acceptWord, .i64_ne] [] locs2 stM8 =
                                  .normal [.i32 (if (rs8.headD 0 != acceptWord) then 1 else 0)] locs2 stM8 := by
                                simp [evalInstrs, stepInstrs, stepInstr, hr8Get, boolToI32]
                              have hs8Split : ([.global_get (Lyt.gRes 0), .i64_const acceptWord, .i64_ne,
                                  .if_ .empty (Driver.emitDeclineRet Lyt) [],
                                  .i64_const 0, .global_set (Lyt.gVar cfg.ploGlob.id),
                                  .local_get 4, .global_set (Lyt.gVar cfg.phiGlob.id)] : List Instr) =
                                  [.global_get (Lyt.gRes 0), .i64_const acceptWord, .i64_ne] ++
                                  [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                                   .i64_const 0, .global_set (Lyt.gVar cfg.ploGlob.id),
                                   .local_get 4, .global_set (Lyt.gVar cfg.phiGlob.id)] := rfl
                              rw [hs8Split, evalInstrs_append, hchk8] at hcall; dsimp only [] at hcall
                              by_cases hneAcc : rs8.headD 0 ≠ acceptWord
                              · rw [evalInstrs_cons] at hcall
                                simp only [bne_iff_ne.mpr hneAcc, ↓reduceIte, evalInstr_if_empty_true] at hcall
                                rw [evalInstrs_emitDeclineRet hm oracle wf (0 :: [1]) locs2 stM8 hrel8.globsSize hrel8.statusVal] at hcall
                                dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
                                exact ⟨fun h0 => False.elim (setStatus1_ne h0 (by decide)), fun h2 => False.elim (setStatus1_ne h2 (by decide))⟩
                              · have hacc8 : rs8.headD 0 = acceptWord := Decidable.byContradiction hneAcc
                                simp only [hacc8, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcall
                                have hrel8 : MemRel tab Lyt false m8 stM8 := hrel8
                                have hPloGet8 := hrel8.globsRel cfg.ploGlob hcfg.ploLt
                                have hltPlo8 := (Array.getElem?_eq_some_iff.mp hPloGet8).1
                                let stP3 := { stM8 with globals := stM8.globals.set (Lyt.gVar cfg.ploGlob.id) (.i64 0) hltPlo8 }
                                have hrelP3 : MemRel tab Lyt false (m8.setG cfg.ploGlob 0) stP3 :=
                                  (hrel8.setGVar hm hcfg.ploLt hltPlo8 0).1
                                have hPhiGet8 := hrelP3.globsRel cfg.phiGlob hcfg.phiLt
                                have hltPhi8 := (Array.getElem?_eq_some_iff.mp hPhiGet8).1
                                let stP4 := { stP3 with globals := stP3.globals.set (Lyt.gVar cfg.phiGlob.id) (.i64 kC) hltPhi8 }
                                have hrelP4 : MemRel tab Lyt false ((m8.setG cfg.ploGlob 0).setG cfg.phiGlob kC) stP4 :=
                                  (hrelP3.setGVar hm hcfg.phiLt hltPhi8 kC).1
                                have hsetPP2 : evalInstrs mod oracle wf 1 [1]
                                    [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                                     .i64_const 0, .global_set (Lyt.gVar cfg.ploGlob.id),
                                     .local_get 4, .global_set (Lyt.gVar cfg.phiGlob.id)] [.i32 0] locs2 stM8 =
                                    .normal [] locs2 stP4 := by
                                  have hloc4 : locs2[4]? = some (.i64 kC) := rfl
                                  rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
                                  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                                  rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wf 1 [1] [] locs2 stM8 hPloGLt hPloGet8]
                                  dsimp only []
                                  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4]
                                  rw [evalInstrs_singleton, evalInstr_global_set_i64 hm oracle wf 1 [1] [] locs2 stP3 hPhiGLt hPhiGet8]
                                rw [hsetPP2] at hcall; dsimp only [] at hcall
                                -- Mode 9
                                rcases evalInstrs_emitRunCheck hpm hcfg oracle wf 1 [1] hget hlook hnp 9 _ locs2 stP4 hrelP4 with
                                  he | ht | ⟨stM9, hevM9, hpostM9⟩
                                · rw [he] at hcall; cases hcall
                                · rw [ht] at hcall; cases hcall
                                · rw [hevM9] at hcall; dsimp only [] at hcall
                                  rcases hpostM9 with hs1 | ⟨hs2, e9, k9, herr9, hrun9, hne9, hcode9⟩ | ⟨hs0, rs9, m9, hrun9, _, _, hres9⟩
                                  · rw [evalInstrs_emitCheckStatusRet_exhausted mod oracle wf [1] locs2 stM9 hs1] at hcall
                                    dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
                                    exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs1 h (by decide)),
                                           fun h2 => absurd h2 (fun h => status_ne_of_eq hs1 h (by decide))⟩
                                  · rw [evalInstrs_emitCheckStatusRet_abort mod oracle wf [1] locs2 stM9 hs2 herr9] at hcall
                                    dsimp only [] at hcall; have ⟨hkEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hkEq; subst hstEq
                                    exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs2 h (by decide)),
                                           fun _ => ⟨herr9, Or.inr ⟨rs4, m4, hrun4, hge4, Or.inr ⟨rs5, m5, hrun5, hge5,
                                             Or.inr ⟨rs6, m6, hrun6, hge6, Or.inr ⟨rs8, m8, e9, hrun8, hacc8, hrun9, hne9, hcode9⟩⟩⟩⟩⟩⟩
                                  · rw [evalInstrs_emitCheckStatusRet_ok mod oracle wf [1] locs2 stM9 hs0] at hcall
                                    dsimp only [] at hcall
                                    have hr9Get : stM9.globals[(driverLayout tab p cfg).gRes 0]? = some (.i64 (rs9.headD 0)) := gRes0_headD (by rw [hm.nresEq]; exact hnres) hres9
                                    rw [evalInstrs_singleton] at hcall
                                    simp only [evalInstr, stepInstr, hr9Get] at hcall
                                    have ⟨hrEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hrEq; subst hstEq
                                    exact ⟨fun _ => ⟨rs4, m4, rs5, m5, rs6, m6, rs8, m8, rs9, m9,
                                        hrun4, hge4, hrun5, hge5, hrun6, hge6, hrun8, hacc8, hrun9, rfl⟩,
                                      fun h2 => absurd h2 (fun h => status_ne_of_eq hs0 h (by decide))⟩

/-! ## Entry 3: `ca_start_a` (parallel single-file Phase A) -/

theorem evalCall_caStartA {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (hnres : 1 ≤ tab.nres)
    (oracle : GrowOracle) (fuel : Nat) (b pb : ByteArray) (st0 st1 st2 st' : Store) (res : L.Word)
    (hinst : instantiate (compileCheckerModule tab fnTree p cfg) = some st0)
    (hloadB : loadHostBytes st0 ((driverLayout tab p cfg).memByte (tab.pos8 cfg.inArr)) b = some st1)
    (hloadPb : loadHostBytes st1 ((driverLayout tab p cfg).memByte (tab.pos8 cfg.pbArr)) pb = some st2)
    (hcall : invokeExport (compileCheckerModule tab fnTree p cfg) oracle fuel "ca_start_a"
      [.i64 (UInt64.ofNat b.size), .i64 (UInt64.ofNat pb.size)] st2 = .ok [.i64 res] st') :
    let Lyt := driverLayout tab p cfg
    b.size ≤ maxByteLen ∧ pb.size ≤ maxByteLen ∧
    (st'.globals[Lyt.gStatus]? = some (.i32 0) →
      ∃ rs₁ m₁,
        L.run p (L.abiFuel - 1) cfg.checkFn [] ((loadMemCfg cfg b pb (fun _ => capWords)).setG cfg.modeGlob 1) = .ok (rs₁, m₁) ∧
        rs₁.headD 0 = res ∧
        (∀ s, tab.dom64 s = true → (m₁.arr64 s).size = capWords) ∧
        MemRel tab Lyt false m₁ st') ∧
    (st'.globals[Lyt.gStatus]? = some (.i32 2) →
      st'.globals[Lyt.gErrcode]? = some (.i64 res) ∧
      ∃ e, L.run p (L.abiFuel - 1) cfg.checkFn [] ((loadMemCfg cfg b pb (fun _ => capWords)).setG cfg.modeGlob 1) = .error e ∧
        e ≠ .outOfFuel ∧ e.code = res) := by
  intro Lyt
  let mod := compileCheckerModule tab fnTree p cfg
  have hpm : ProgModWf tab Lyt fnTree p mod := compileCheckerModule_progModWf (cfg := cfg) hp hcfg
  have hm := hpm.toModuleWfFor
  obtain ⟨checkIdx, checkFd, hfind, hget, hlook, hnp⟩ := hcfg.checkIdx
  obtain ⟨st0', hinst', hspec0⟩ := instantiate_compileCheckerModule (cfg := cfg) hp
  rw [hinst'] at hinst; cases hinst
  have hspec0 : InitStoreSpec tab Lyt st0 := hspec0
  have hInLt := tab.pos8_lt hcfg.inDom
  have hPbLt := tab.pos8_lt hcfg.pbDom
  have hInNePb := tab.pos8_ne hcfg.inDom hcfg.pbDom hcfg.inNePb
  have hnb := hm.nbEq; have hnw := hm.nwEq
  simp only [WasmLayout.memByte] at hloadB hloadPb
  have hbLen : b.size ≤ maxByteLen :=
    loadHostBytes_zero_len (hspec0.arrMems (tab.pos8 cfg.inArr) (by omega)) hloadB
  obtain ⟨st1', inMem, hloadB', hmsz1, hgl1, hInGet1, hOth1, _, _, hInPg1, hInFit1, hInA8⟩ :=
    loadHostBytes_spec (hspec0.arrMems (tab.pos8 cfg.inArr) (by omega))
      ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩ rfl rfl (Nat.zero_le _) hbLen
  rw [hloadB'] at hloadB; cases hloadB
  have hPb0 : st1.mems[tab.pos8 cfg.pbArr]? = some { pages := 0, max := some capPages, is64 := true, data := #[] } := by
    rw [hOth1 _ (by omega)]
    exact hspec0.arrMems (tab.pos8 cfg.pbArr) (by omega)
  have hpbLen : pb.size ≤ maxByteLen := loadHostBytes_zero_len hPb0 hloadPb
  obtain ⟨st2', pbMem, hloadPb', hmsz2, hgl2, hPbGet2, hOth2, _, _, hPbPg2, hPbFit2, hPbA8⟩ :=
    loadHostBytes_spec hPb0 ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩ rfl rfl (Nat.zero_le _) hpbLen
  rw [hloadPb'] at hloadPb; cases hloadPb
  refine ⟨hbLen, hpbLen, ?_⟩
  simp only [invokeExport, findExportFunc_caStartA] at hcall
  cases fuel with
  | zero => simp [evalCall] at hcall
  | succ wf =>
    have hfnGet : mod.funcs[Lyt.fnCaStartA]? = some (Driver.mkFnCaStartA tab Lyt cfg checkIdx) :=
      mod_fnCaStartA tab fnTree p cfg hfind
    have hty : mod.types[(Driver.mkFnCaStartA tab Lyt cfg checkIdx).typeIdx]? =
        some { params := [.i64, .i64], results := [.i64] } := by
      rw [hm.typesEq]; exact typeSection_tyI64I64ToI64 Lyt
    rw [evalCall_i64_body mod oracle wf Lyt.fnCaStartA _ _ _ st2 hfnGet hty rfl] at hcall
    let locs0 : Array Val := #[.i64 (UInt64.ofNat b.size), .i64 (UInt64.ofNat pb.size)]
    have hlocsEq : (([Val.i64 (UInt64.ofNat b.size), Val.i64 (UInt64.ofNat pb.size)] ++
        (Driver.mkFnCaStartA tab Lyt cfg checkIdx).flatLocals.map ValType.defaultVal).toArray : Array Val) = locs0 := rfl
    rw [hlocsEq] at hcall
    simp only [Driver.mkFnCaStartA] at hcall
    repeat' rw [evalInstrs_append] at hcall
    obtain ⟨stInit, hevInit, _, hrelInit⟩ :=
      evalInstrs_emitInitLoadMem hm hcfg oracle wf [1] 0 1 b pb locs0 st2 rfl rfl
        (by rw [hmsz2, hmsz1, hspec0.memsSize]) (by rw [hgl2, hgl1, hspec0.globsSize])
        ⟨inMem, by rw [hOth2 _ (by simp [WasmLayout.memByte]; omega)]; exact hInGet1, hInPg1, hInFit1, hInA8⟩
        ⟨pbMem, hPbGet2, hPbPg2, hPbFit2, hPbA8⟩
        (fun q hq h1 h2 => by
          rw [hOth2 _ (by omega), hOth1 _ (by omega)]
          exact hspec0.arrMems q hq)
        (by rw [hOth2 _ (by simp [WasmLayout.memRom]; omega),
                hOth1 _ (by simp [WasmLayout.memRom]; omega)]; exact hspec0.romRel)
        (by rw [hgl2, hgl1]; exact hspec0.g0) (by rw [hgl2, hgl1]; exact hspec0.g1)
        (fun i hi1 hi2 => by rw [hgl2, hgl1]; exact hspec0.gI64 i hi1 hi2)
        (loadHostBytes_trampWf hloadPb' (by simp [WasmLayout.memStack]; omega)
          (loadHostBytes_trampWf hloadB' (by simp [WasmLayout.memStack]; omega) hspec0.trampWf))
    rw [hevInit] at hcall; dsimp only [] at hcall
    rcases evalInstrs_emitRunCheck hpm hcfg oracle wf 1 [1] hget hlook hnp 1 _ locs0 stInit hrelInit with
      he | ht | ⟨stM1, hevM1, hpostM1⟩
    · rw [he] at hcall; cases hcall
    · rw [ht] at hcall; cases hcall
    · rw [hevM1] at hcall; dsimp only [] at hcall
      rcases hpostM1 with hs1 | ⟨hs2, e1, k1, herr1, hrun1, hne1, hcode1⟩ | ⟨hs0, rs₁, m₁, hrun1, hrel1, hfr1, hres1⟩
      · rw [evalInstrs_emitCheckStatusRet_exhausted mod oracle wf [1] locs0 stM1 hs1] at hcall
        dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
        exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs1 h (by decide)),
               fun h2 => absurd h2 (fun h => status_ne_of_eq hs1 h (by decide))⟩
      · rw [evalInstrs_emitCheckStatusRet_abort mod oracle wf [1] locs0 stM1 hs2 herr1] at hcall
        dsimp only [] at hcall; have ⟨hkEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hkEq; subst hstEq
        exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs2 h (by decide)),
               fun _ => ⟨herr1, e1, hrun1, hne1, hcode1⟩⟩
      · rw [evalInstrs_emitCheckStatusRet_ok mod oracle wf [1] locs0 stM1 hs0] at hcall
        dsimp only [] at hcall
        have hr1Get : stM1.globals[Lyt.gRes 0]? = some (.i64 (rs₁.headD 0)) := gRes0_headD (by rw [hm.nresEq]; exact hnres) hres1
        rw [evalInstrs_singleton] at hcall
        simp only [evalInstr, stepInstr, hr1Get] at hcall
        have ⟨hrEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hrEq; subst hstEq
        refine ⟨fun _ => ⟨rs₁, m₁, hrun1, rfl, ?_, hrel1⟩,
          fun h2 => absurd h2 (fun h => status_ne_of_eq hs0 h (by decide))⟩
        intro s hs
        obtain ⟨l1, _, hgl1', _, ha1⟩ := hrel1.arr64Rel s hs
        obtain ⟨l0, _, hgl0', _, ha0⟩ := hrelInit.arr64Rel s hs
        have hpos := tab.pos64_lt hs
        have heq := hfr1.lensEq (tab.pos64 s) (by omega)
        rw [hgl1', hgl0'] at heq
        have h2 : l1 = l0 := Val.i64.inj (Option.some.inj heq)
        have := ha1.lenLt; have hcap : capWords = 2 ^ 31 := rfl
        have h3 : (UInt64.ofNat (m₁.arr64 s).size).toNat = (UInt64.ofNat capWords).toNat := by
          rw [← ha1.lenEq, h2, ha0.lenEq]; simp [loadMemCfg, L.Mem.arr64]
        rw [u64_ofNat_toNat_of_lt (by omega), u64_ofNat_toNat_of_lt (by omega)] at h3; exact h3

/-! ## Entry 4: `ca_check_b` (parallel worker Phase B with in-Wasm `gFrozenRO` guard) -/

/-- Fresh worker L memory before any `ca_check_b` call: owned arrays all zero of length `capWords`,
    all other arrays empty, all globals 0. -/
def freshWorkerMem (cfg : DriverConfig) : L.Mem where
  bytes _ := #[]
  words s := if cfg.ownedIds.contains s then Array.replicate capWords 0 else #[]
  glob _ := 0

/-- Worker store invariant across an arbitrary sequence of `ca_check_b` calls on buffer `B`. -/
structure WorkerInv (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig)
    (B : Array L.Word) (r : L.Mem) (loaded : Bool) (st : Store) : Prop where
  bufRel : ∃ bufMem, st.mems[Lyt.memBuf]? = some bufMem ∧ MemBufRel B bufMem
  state :
    if loaded then
      MemRel tab Lyt true r st ∧
      st.globals[Lyt.gBufPhase]? = some (.i64 1) ∧
      (∀ a, tab.dom8 a = true → r.arr8 a = #[]) ∧
      (∀ i (hi : i < cfg.frozenIds.length), r.arr64 cfg.frozenIds[i] = bufImgCfg B i) ∧
      (∀ s, tab.dom64 s = true → s ∉ cfg.frozenIds → s ∉ cfg.ownedIds → r.arr64 s = #[])
    else
      st.mems.size = Lyt.totalMems ∧
      st.globals.size = Lyt.totalGlobals ∧
      (∀ q < Lyt.nb + Lyt.nw, st.mems[q]? = some { pages := 0, max := some capPages, is64 := true, data := #[] }) ∧
      (∃ romMem, st.mems[Lyt.memRom]? = some romMem ∧ RomRel tab.rom romMem) ∧
      st.globals[0]? = some (.i32 0) ∧ st.globals[1]? = some (.i32 0) ∧
      (∀ i, 2 ≤ i → i < Lyt.totalGlobals → st.globals[i]? = some (.i64 0)) ∧
      TrampStoreWf Lyt st ∧
      r = freshWorkerMem cfg

/-- A freshly instantiated worker loaded with frozen buffer `B` satisfies `WorkerInv ... false`. -/
theorem workerInv_init {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) {B : Array L.Word} {bs : ByteArray} {st0 stW : Store}
    (hinst : instantiate (compileCheckerModule tab fnTree p cfg) = some st0)
    (hBlen : B.size ≤ capWords) (hbsSz : bs.size = 8 * B.size)
    (hbsW : ∀ i (hi : i < B.size), readU64LE bs.data (8 * i) = some B[i])
    (hload : loadHostBytes st0 (driverLayout tab p cfg).memBuf bs = some stW) :
    WorkerInv tab (driverLayout tab p cfg) cfg B (freshWorkerMem cfg) false stW := by
  let Lyt := driverLayout tab p cfg
  change WorkerInv tab Lyt cfg B (freshWorkerMem cfg) false stW
  obtain ⟨st0', hinst', hspec0⟩ := instantiate_compileCheckerModule (cfg := cfg) hp
  rw [hinst'] at hinst; cases hinst
  have hspec0 : InitStoreSpec tab Lyt st0 := hspec0
  obtain ⟨stW', bufMem, hload', hmsz, hgl, hbufGet, hoth, hbufRel⟩ :=
    loadHostBytes_memBufRel hspec0.bufMem ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩
      rfl rfl (Nat.zero_le _) hBlen hbsSz hbsW
  rw [hload'] at hload; cases hload
  refine ⟨⟨bufMem, hbufGet, hbufRel⟩, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨by rw [hmsz, hspec0.memsSize], by rw [hgl, hspec0.globsSize],
    fun q hq => by rw [hoth q (by simp [WasmLayout.memBuf]; omega)]; exact hspec0.arrMems q hq,
    by rw [hoth Lyt.memRom (by simp [WasmLayout.memRom, WasmLayout.memBuf])]; exact hspec0.romRel,
    by rw [hgl]; exact hspec0.g0, by rw [hgl]; exact hspec0.g1,
    fun i hi1 hi2 => by rw [hgl]; exact hspec0.gI64 i hi1 hi2,
    loadHostBytes_trampWf hload' (by simp [WasmLayout.memBuf, WasmLayout.memStack]) hspec0.trampWf, trivial⟩

private theorem evalInstrs_setOwnedLens {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat)
    (locs : Array Val) :
    ∀ (xs : List L.TieredArray), (∀ a ∈ xs, tab.dom64 a = true) → ∀ (st : Store),
      st.globals.size = Lyt.totalGlobals →
      (∀ a ∈ xs, ∃ v, st.globals[Lyt.gLen (tab.pos64 a)]? = some (.i64 v)) →
      ∃ st',
        evalInstrs mod oracle fuel fnRet lbls
          (xs.flatMap fun a => [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))])
          [] locs st = .normal [] locs st' ∧
        st'.mems = st.mems ∧ st'.tables = st.tables ∧ st'.globals.size = st.globals.size ∧
        (∀ a ∈ xs, st'.globals[Lyt.gLen (tab.pos64 a)]? = some (.i64 (UInt64.ofNat capWords))) ∧
        (∀ g, (∀ a ∈ xs, g ≠ Lyt.gLen (tab.pos64 a)) → st'.globals[g]? = st.globals[g]?)
  | [], _, st, _, _ => ⟨st, rfl, rfl, rfl, rfl, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | a :: xs, hdom, st, hgsz, hty => by
    have haDom := hdom a List.mem_cons_self
    have ⟨_, haLt⟩ := tab.pos64_lt haDom
    have hnb := hm.nbEq; have hnw := hm.nwEq
    have hgaLt : Lyt.gLen (tab.pos64 a) < Lyt.totalGlobals := by
      simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
    obtain ⟨va, hva⟩ := hty a List.mem_cons_self
    have hltA := (Array.getElem?_eq_some_iff.mp hva).1
    let st1 := { st with globals := st.globals.set (Lyt.gLen (tab.pos64 a)) (.i64 (UInt64.ofNat capWords)) hltA }
    simp only [List.flatMap_cons]
    rw [evalInstrs_append]
    have hstep1 : evalInstrs mod oracle fuel fnRet lbls
        [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))] [] locs st =
        .normal [] locs st1 := by
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_singleton, evalInstr_global_set_i64 hm oracle fuel fnRet lbls [] locs st hgaLt hva]
    rw [hstep1]; dsimp only []
    obtain ⟨st', hev', hm', htb', hgsz', hset', hoth'⟩ :=
      evalInstrs_setOwnedLens hm oracle fuel fnRet lbls locs xs
        (fun x hx => hdom x (List.mem_cons_of_mem _ hx)) st1 (by simp [st1, hgsz])
        (fun x hx => by
          by_cases hxa : Lyt.gLen (tab.pos64 x) = Lyt.gLen (tab.pos64 a)
          · rw [hxa]; exact ⟨UInt64.ofNat capWords, Array.getElem?_set_self hltA⟩
          · rw [Array.getElem?_set_ne hltA (Ne.symm hxa)]; exact hty x (List.mem_cons_of_mem _ hx))
    refine ⟨st', hev', hm', htb', by simpa [st1] using hgsz', ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with hxa | htl
      · subst hxa
        by_cases hmem : ∃ y ∈ xs, Lyt.gLen (tab.pos64 x) = Lyt.gLen (tab.pos64 y)
        · obtain ⟨y, hy, heq⟩ := hmem; rw [heq]; exact hset' y hy
        · rw [hoth' _ (fun y hy h => hmem ⟨y, hy, h⟩)]; exact Array.getElem?_set_self hltA
      · exact hset' x htl
    · intro g hg
      rw [hoth' g (fun y hy => hg y (List.mem_cons_of_mem _ hy))]
      dsimp only [st1]
      exact Array.getElem?_set_ne hltA (Ne.symm (hg a List.mem_cons_self))

private theorem evalLoop_loadOneFrozen {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle)
    (B : Array L.Word) (bufMem : MemInst) (hBufRel : MemBufRel B bufMem)
    (a : L.TieredArray) (haDom : tab.dom64 a = true)
    (off len : Nat) (hRange : off + len ≤ B.size) (hLenCap : len ≤ capWords)
    (loc0 loc1 loc2 loc4 loc5 : Val) :
    let wIdx := wordIdx tab a
    let body : List Instr := [
      .local_get 8, .local_get 7, .i64_ge_u, .br_if 1,
      .local_get 8,
      .local_get 3, .local_get 6, .i64_add, .local_get 8, .i64_add,
      .i64_const 3, .i64_shl,
      .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 },
      .call (Lyt.fnSt64 wIdx),
      .local_get 8, .i64_const 1, .i64_add, .local_set 8,
      .br 0
    ]
    ∀ (fuel : Nat) (k : Nat) (hk : k ≤ len) (m : L.Mem) (st : Store),
      MemRel tab Lyt false m st →
      st.mems[Lyt.memBuf]? = some bufMem →
      (hSz : (m.arr64 a).size = len) →
      (∀ i (hi : i < k), (m.arr64 a)[i]'(by omega) = B[off + i]'(by omega)) →
      let locs : Array Val := #[loc0, loc1, loc2, .i64 0, loc4, loc5,
        .i64 (UInt64.ofNat off), .i64 (UInt64.ofNat len), .i64 (UInt64.ofNat k)]
      evalInstr mod oracle fuel 1 [0, 0, 1] (.loop .empty body) [] locs st = .exhausted ∨
      evalInstr mod oracle fuel 1 [0, 0, 1] (.loop .empty body) [] locs st = .trap ∨
      ∃ st' m',
        evalInstr mod oracle fuel 1 [0, 0, 1] (.loop .empty body) [] locs st =
          .br 0 [] #[loc0, loc1, loc2, .i64 0, loc4, loc5,
            .i64 (UInt64.ofNat off), .i64 (UInt64.ofNat len), .i64 (UInt64.ofNat len)] st' ∧
        MemRel tab Lyt false m' st' ∧
        LFrame tab Lyt false m m' st st' ∧
        m'.bytes = m.bytes ∧ m'.glob = m.glob ∧
        (∀ s, s ≠ a → m'.words s = m.words s) ∧
        m'.arr64 a = B.extract off (off + len) := by
  intro wIdx body fuel
  have hwIdx : wIdx < Lyt.nw := wordIdx_lt hm haDom
  have hcap : capWords = 2 ^ 31 := rfl
  have hBlen := hBufRel.lenLe
  induction fuel with
  | zero =>
    intro k hk m st hrel hBufGet hSz hPre locs
    have hk64 : (UInt64.ofNat k).toNat = k := u64_ofNat_toNat_of_lt (by omega)
    have hlen64 : (UInt64.ofNat len).toNat = len := u64_ofNat_toNat_of_lt (by omega)
    by_cases hdone : len ≤ k
    · have hkEq : k = len := by omega
      have hge : UInt64.ofNat len ≤ UInt64.ofNat k := by rw [UInt64.le_iff_toNat_le, hk64, hlen64]; exact hdone
      have hev : evalInstr mod oracle 0 1 [0, 0, 1] (.loop .empty body) [] locs st = .br 0 [] locs st := by
        simp only [evalInstr, stepInstr, stepInstrs, BlockType.results, List.length_nil, body, locs]
        simp [hge, boolToI32_true, popN]
      right; right
      refine ⟨st, m, by simpa [locs, hkEq] using hev, hrel, LFrame.refl .., rfl, rfl, fun _ _ => rfl, ?_⟩
      apply Array.ext (by simp [Array.size_extract]; omega)
      intro i hi1 hi2; rw [hPre i (by omega)]; simp [Array.getElem_extract]
    · have hlt : k < len := by omega
      have hnge : ¬ (UInt64.ofNat len ≤ UInt64.ofNat k) := by rw [UInt64.le_iff_toNat_le, hk64, hlen64]; omega
      have haddr' : ((off + k) % 18446744073709551616) <<< 3 % 18446744073709551616 = 8 * (off + k) := by
        rw [Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
      have hword : readU64LE bufMem.data (8 * (off + k)) = some (B[off + k]'(by omega)) :=
        hBufRel.words (off + k) (by omega)
      let v := B[off + k]'(by omega)
      left
      rw [evalInstr_loop_empty]
      have hpre : evalInstrs mod oracle 0 1 [0, 0, 0, 1]
          [.local_get 8, .local_get 7, .i64_ge_u, .br_if 1, .local_get 8,
           .local_get 3, .local_get 6, .i64_add, .local_get 8, .i64_add,
           .i64_const 3, .i64_shl,
           .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }] [] locs st =
          .normal [.i64 v, .i64 (UInt64.ofNat k)] locs st := by
        simp [evalInstrs, stepInstrs, stepInstr, locs, hnge, boolToI32_false, hBufGet, memAddrNat, hBufRel.is64, haddr', hword, v]
      have hsplit : body =
          [.local_get 8, .local_get 7, .i64_ge_u, .br_if 1, .local_get 8,
           .local_get 3, .local_get 6, .i64_add, .local_get 8, .i64_add,
           .i64_const 3, .i64_shl,
           .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }] ++
          [.call (Lyt.fnSt64 wIdx), .local_get 8, .i64_const 1, .i64_add, .local_set 8, .br 0] := rfl
      rw [hsplit, evalInstrs_append, hpre]; dsimp only []
      rw [evalInstrs_cons]
      have hstTy : Lyt.typeSection[Lyt.tyVoid 2]? = some { params := [.i64, .i64], results := [] } := by
        simpa using typeSection_tyVoid Lyt (k := 2) (by have := hm.maxParamsGe; omega)
      have hst0 : evalInstr mod oracle 0 1 [0, 0, 0, 1] (.call (Lyt.fnSt64 wIdx))
          [.i64 v, .i64 (UInt64.ofNat k)] locs st = .exhausted := by
        simp only [evalInstr, stepInstr, mod_fnSt64 hm hwIdx, hm.typesEq, WasmLayout.mkFnSt64,
          hstTy, show [ValType.i64, ValType.i64].length = 2 from rfl, popN_push2,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte, evalCall]
      rw [hst0]
  | succ fuel ih =>
    intro k hk m st hrel hBufGet hSz hPre locs
    have hk64 : (UInt64.ofNat k).toNat = k := u64_ofNat_toNat_of_lt (by omega)
    have hlen64 : (UInt64.ofNat len).toNat = len := u64_ofNat_toNat_of_lt (by omega)
    by_cases hdone : len ≤ k
    · have hkEq : k = len := by omega
      have hge : UInt64.ofNat len ≤ UInt64.ofNat k := by rw [UInt64.le_iff_toNat_le, hk64, hlen64]; exact hdone
      have hev : evalInstr mod oracle (fuel + 1) 1 [0, 0, 1] (.loop .empty body) [] locs st = .br 0 [] locs st := by
        simp only [evalInstr, stepInstr, stepInstrs, BlockType.results, List.length_nil, body, locs]
        simp [hge, boolToI32_true, popN]
      right; right
      refine ⟨st, m, by simpa [locs, hkEq] using hev, hrel, LFrame.refl .., rfl, rfl, fun _ _ => rfl, ?_⟩
      apply Array.ext (by simp [Array.size_extract]; omega)
      intro i hi1 hi2; rw [hPre i (by omega)]; simp [Array.getElem_extract]
    · have hlt : k < len := by omega
      have hnge : ¬ (UInt64.ofNat len ≤ UInt64.ofNat k) := by rw [UInt64.le_iff_toNat_le, hk64, hlen64]; omega
      have haddr' : ((off + k) % 18446744073709551616) <<< 3 % 18446744073709551616 = 8 * (off + k) := by
        rw [Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
      have hword : readU64LE bufMem.data (8 * (off + k)) = some (B[off + k]'(by omega)) :=
        hBufRel.words (off + k) (by omega)
      let v := B[off + k]'(by omega)
      rw [evalInstr_loop_empty]
      have hpre : evalInstrs mod oracle (fuel + 1) 1 [0, 0, 0, 1]
          [.local_get 8, .local_get 7, .i64_ge_u, .br_if 1, .local_get 8,
           .local_get 3, .local_get 6, .i64_add, .local_get 8, .i64_add,
           .i64_const 3, .i64_shl,
           .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }] [] locs st =
          .normal [.i64 v, .i64 (UInt64.ofNat k)] locs st := by
        simp [evalInstrs, stepInstrs, stepInstr, locs, hnge, boolToI32_false, hBufGet, memAddrNat, hBufRel.is64, haddr', hword, v]
      have hsplit : body =
          [.local_get 8, .local_get 7, .i64_ge_u, .br_if 1, .local_get 8,
           .local_get 3, .local_get 6, .i64_add, .local_get 8, .i64_add,
           .i64_const 3, .i64_shl,
           .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }] ++
          [.call (Lyt.fnSt64 wIdx), .local_get 8, .i64_const 1, .i64_add, .local_set 8, .br 0] := rfl
      rw [hsplit, evalInstrs_append, hpre]; dsimp only []
      rw [evalInstrs_cons]
      have hstTy : Lyt.typeSection[Lyt.tyVoid 2]? = some { params := [.i64, .i64], results := [] } := by
        simpa using typeSection_tyVoid Lyt (k := 2) (by have := hm.maxParamsGe; omega)
      have hstStep : evalInstr mod oracle (fuel + 1) 1 [0, 0, 0, 1] (.call (Lyt.fnSt64 wIdx))
          [.i64 v, .i64 (UInt64.ofNat k)] locs st =
          match evalCall mod oracle (fuel + 1) (Lyt.fnSt64 wIdx) [.i64 (UInt64.ofNat k), .i64 v] st with
          | .ok res st' => .normal res.reverse locs st'
          | .trap => .trap | .exhausted => .exhausted := by
        simp only [evalInstr, stepInstr, mod_fnSt64 hm hwIdx, hm.typesEq, WasmLayout.mkFnSt64,
          hstTy, show [ValType.i64, ValType.i64].length = 2 from rfl, popN_push2,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.append_nil]; rfl
      rw [hstStep]
      rcases evalCall_fnSt64 hm hrel oracle (fuel + 1) haDom (UInt64.ofNat k) v with
        he | ht | ⟨st1, hstOk, hltA, _, hrel1, hfr1, _⟩
      · left; rw [he]
      · right; left; rw [ht]
      · rw [hstOk]; dsimp only [List.reverse_nil]
        have hkSucc : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, hk64, show (1 : UInt64).toNat = 1 by decide,
            u64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        let locsNext : Array Val := #[loc0, loc1, loc2, .i64 0, loc4, loc5,
          .i64 (UInt64.ofNat off), .i64 (UInt64.ofNat len), .i64 (UInt64.ofNat (k + 1))]
        have htail : evalInstrs mod oracle (fuel + 1) 1 [0, 0, 0, 1]
            [.local_get 8, .i64_const 1, .i64_add, .local_set 8, .br 0] [] locs st1 =
            .br 0 [] locsNext st1 := by
          have hloc8 : locs[8]? = some (.i64 (UInt64.ofNat k)) := rfl
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc8]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hkSucc]
          rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle (fuel + 1) 1 [0, 0, 0, 1] [] locs st1 hloc8]
          dsimp only []
          rw [evalInstrs_singleton]; simp only [evalInstr, stepInstr, popN]; rfl
        rw [htail]; dsimp only []
        let m1 := m.set64 a (UInt64.ofNat k) v
        have hBuf1 : st1.mems[Lyt.memBuf]? = some bufMem := by rw [hfr1.extraMemsEq.2.2]; exact hBufGet
        have hSz1 : (m1.arr64 a).size = len := by
          simp only [m1, L.Mem.set64, L.Mem.arr64, ↓reduceIte, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
          exact hSz
        have hPre1 : ∀ i (hi : i < k + 1), (m1.arr64 a)[i]'(by omega) = B[off + i]'(by omega) := by
          intro i hi
          simp only [m1, L.Mem.set64, L.Mem.arr64, ↓reduceIte, Array.set!_eq_setIfInBounds]
          have hkLtSz : (UInt64.ofNat k).toNat < (m.words a).size := by
            rw [hk64]; exact Nat.lt_of_lt_of_le hlt (by simpa [L.Mem.arr64] using Nat.le_of_eq hSz.symm)
          simp only [Array.setIfInBounds, hkLtSz, ↓reduceDIte]
          by_cases hik : i = k
          · subst hik
            have h1 : ((m.words a).set (UInt64.ofNat i).toNat v hkLtSz)[i]'(by simp; omega) =
                ((m.words a).set (UInt64.ofNat i).toNat v hkLtSz)[(UInt64.ofNat i).toNat]'(by simp; exact hkLtSz) := by
              congr 1; exact hk64.symm
            rw [h1, Array.getElem_set_self]
          · rw [Array.getElem_set_ne (h := by rw [hk64]; omega)]; exact hPre i (by omega)
        rw [← hsplit]
        have hEqLoop : evalLoop mod oracle (fuel + 1) .empty body 1 [0, 0, 1] locsNext st1 =
            evalInstr mod oracle fuel 1 [0, 0, 1] (.loop .empty body) [] locsNext st1 := rfl
        rw [hEqLoop]
        rcases ih (k + 1) (by omega) m1 st1 hrel1 hBuf1 hSz1 hPre1 with
          he | ht | ⟨st', m', hloop, hrel', hfr', hby', hgl', hoth', hfin'⟩
        · left; rw [he]
        · right; left; rw [ht]
        · right; right
          refine ⟨st', m', by rw [hloop], hrel', hfr1.trans hfr', hby', hgl', ?_, hfin'⟩
          intro s hs; rw [hoth' s hs]; simp [m1, L.Mem.set64, hs]

private theorem evalInstrs_emitLoadOneFrozen {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel : Nat)
    (B : Array L.Word) (bufMem : MemInst) (hBufRel : MemBufRel B bufMem)
    (i : Nat) (a : L.TieredArray) (haDom : tab.dom64 a = true)
    (hiHdr : 9 + 2 * i < B.size) (m : L.Mem) (st : Store)
    (loc0 loc1 loc2 loc4 : Val) (loc6 loc7 loc8 : UInt64)
    (hrel : MemRel tab Lyt false m st)
    (hBufGet : st.mems[Lyt.memBuf]? = some bufMem) :
    let locs : Array Val := #[loc0, loc1, loc2, .i64 0, loc4, .i64 (UInt64.ofNat B.size), .i64 loc6, .i64 loc7, .i64 loc8]
    evalInstrs mod oracle fuel 1 [0, 1] (Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) [] locs st = .exhausted ∨
    evalInstrs mod oracle fuel 1 [0, 1] (Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) [] locs st = .trap ∨
    (∃ stD, evalInstrs mod oracle fuel 1 [0, 1] (Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) [] locs st = .ret [.i64 0] stD ∧
      stD.globals[Lyt.gStatus]? = some (.i32 1)) ∨
    ∃ st' m' l6' l7' l8',
      evalInstrs mod oracle fuel 1 [0, 1] (Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) [] locs st =
        .normal [] #[loc0, loc1, loc2, .i64 0, loc4, .i64 (UInt64.ofNat B.size), .i64 l6', .i64 l7', .i64 l8'] st' ∧
      MemRel tab Lyt false m' st' ∧
      st'.mems[Lyt.memBuf]? = some bufMem ∧
      st'.globals[Lyt.gBufPhase]? = st.globals[Lyt.gBufPhase]? ∧
      m'.bytes = m.bytes ∧ m'.glob = m.glob ∧
      (∀ s, s ≠ a → m'.words s = m.words s) ∧
      m'.arr64 a = bufImgCfg B i := by
  intro locs
  have hcap : capWords = 2 ^ 31 := rfl
  have hBlen := hBufRel.lenLe
  have h8lt : 8 + 2 * i < B.size := by omega
  have h9lt : 9 + 2 * i < B.size := hiHdr
  have hOffAddr : (((0 : UInt64) + UInt64.ofNat (8 + 2 * i)) <<< 3).toNat = 8 * (8 + 2 * i) := by
    rw [UInt64.zero_add]
    have h1 : (UInt64.ofNat (8 + 2 * i)).toNat < capWords := by rw [u64_ofNat_toNat_of_lt (by omega)]; omega
    have := u64_shl3 h1; rwa [u64_ofNat_toNat_of_lt (by omega)] at this
  have hLenAddr : (((0 : UInt64) + UInt64.ofNat (9 + 2 * i)) <<< 3).toNat = 8 * (9 + 2 * i) := by
    rw [UInt64.zero_add]
    have h1 : (UInt64.ofNat (9 + 2 * i)).toNat < capWords := by rw [u64_ofNat_toNat_of_lt (by omega)]; omega
    have := u64_shl3 h1; rwa [u64_ofNat_toNat_of_lt (by omega)] at this
  let offW := B[8 + 2 * i]'h8lt
  let lenW := B[9 + 2 * i]'h9lt
  have hOffRd := hBufRel.words (8 + 2 * i) h8lt
  have hLenRd := hBufRel.words (9 + 2 * i) h9lt
  let locsMid : Array Val := #[loc0, loc1, loc2, .i64 0, loc4, .i64 (UInt64.ofNat B.size), .i64 offW, .i64 loc7, .i64 loc8]
  let locs1 : Array Val := #[loc0, loc1, loc2, .i64 0, loc4, .i64 (UInt64.ofNat B.size), .i64 offW, .i64 lenW, .i64 loc8]
  have hload2 : evalInstrs mod oracle fuel 1 [0, 1]
      [.local_get 3, .i64_const (UInt64.ofNat (8 + 2 * i)), .i64_add, .i64_const 3, .i64_shl,
       .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .local_set 6,
       .local_get 3, .i64_const (UInt64.ofNat (9 + 2 * i)), .i64_add, .i64_const 3, .i64_shl,
       .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .local_set 7] [] locs st =
      .normal [] locs1 st := by
    have hloc3 : locs[3]? = some (.i64 0) := rfl
    have hloc6 : locs[6]? = some (.i64 loc6) := rfl
    have hloc3m : locsMid[3]? = some (.i64 0) := rfl
    have hloc7m : locsMid[7]? = some (.i64 loc7) := rfl
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc3]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hBufGet, memAddrNat, hBufRel.is64, ↓reduceIte, Nat.add_zero, hOffAddr, hOffRd]
    rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle fuel 1 [0, 1] [] locs st hloc6]
    dsimp only []
    have hset6 : locs.set 6 (.i64 offW) (by simp [locs]) = locsMid := rfl
    rw [hset6]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc3m]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hBufGet, memAddrNat, hBufRel.is64, ↓reduceIte, Nat.add_zero, hLenAddr, hLenRd]
    rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle fuel 1 [0, 1] [] locsMid st hloc7m]
    rfl
  have hsplit1 : Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8 =
      [.local_get 3, .i64_const (UInt64.ofNat (8 + 2 * i)), .i64_add, .i64_const 3, .i64_shl,
       .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .local_set 6,
       .local_get 3, .i64_const (UInt64.ofNat (9 + 2 * i)), .i64_add, .i64_const 3, .i64_shl,
       .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .local_set 7] ++
      [.local_get 6, .local_get 5, .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
       .local_get 7, .local_get 5, .local_get 6, .i64_sub, .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
       .local_get 7, .i64_const (UInt64.ofNat capWords), .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
       .local_get 7, .global_set (Lyt.gLen (tab.pos64 a)), .i64_const 0, .local_set 8,
       .block .empty [.loop .empty [
         .local_get 8, .local_get 7, .i64_ge_u, .br_if 1, .local_get 8,
         .local_get 3, .local_get 6, .i64_add, .local_get 8, .i64_add,
         .i64_const 3, .i64_shl,
         .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 },
         .call (Lyt.fnSt64 (wordIdx tab a)),
         .local_get 8, .i64_const 1, .i64_add, .local_set 8, .br 0]]] := rfl
  rw [hsplit1, evalInstrs_append, hload2]; dsimp only []
  have hBsz64 : (UInt64.ofNat B.size).toNat = B.size := u64_ofNat_toNat_of_lt (by omega)
  have hCap64 : (UInt64.ofNat capWords).toNat = capWords := u64_ofNat_toNat_of_lt (by omega)
  have hloc5_1 : locs1[5]? = some (.i64 (UInt64.ofNat B.size)) := rfl
  have hloc6_1 : locs1[6]? = some (.i64 offW) := rfl
  have hloc7_1 : locs1[7]? = some (.i64 lenW) := rfl
  have hloc8_1 : locs1[8]? = some (.i64 loc8) := rfl
  -- Guard 1: off > B.size
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc6_1]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc5_1]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
  by_cases hg1 : UInt64.ofNat B.size < offW
  · rw [evalInstrs_cons]
    simp only [hg1, decide_true, boolToI32_true, evalInstr_if_empty_true]
    rw [evalInstrs_emitDeclineRet hm oracle fuel (0 :: 0 :: [1]) locs1 st hrel.globsSize hrel.statusVal]
    right; right; left
    exact ⟨_, rfl, Array.getElem?_set_self (Array.getElem?_eq_some_iff.mp hrel.statusVal).1⟩
  · have hoffLe : offW.toNat ≤ B.size := by have := mt UInt64.lt_iff_toNat_lt.mpr hg1; rw [hBsz64] at this; omega
    rw [evalInstrs_cons]
    simp only [hg1, decide_false, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil]
    -- Guard 2: len > B.size - off
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc7_1]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc5_1]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc6_1]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    by_cases hg2 : UInt64.ofNat B.size - offW < lenW
    · rw [evalInstrs_cons]
      simp only [hg2, decide_true, boolToI32_true, evalInstr_if_empty_true]
      rw [evalInstrs_emitDeclineRet hm oracle fuel (0 :: 0 :: [1]) locs1 st hrel.globsSize hrel.statusVal]
      right; right; left
      exact ⟨_, rfl, Array.getElem?_set_self (Array.getElem?_eq_some_iff.mp hrel.statusVal).1⟩
    · have hsubToNat : (UInt64.ofNat B.size - offW).toNat = B.size - offW.toNat := by
        rw [u64_sub_toNat_of_le (by rw [hBsz64]; exact hoffLe), hBsz64]
      have hRange : offW.toNat + lenW.toNat ≤ B.size := by
        have := mt UInt64.lt_iff_toNat_lt.mpr hg2; rw [hsubToNat] at this; omega
      rw [evalInstrs_cons]
      simp only [hg2, decide_false, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil]
      -- Guard 3: len > capWords
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc7_1]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      have hLenCap : lenW.toNat ≤ capWords := by omega
      have hng3 : ¬ (UInt64.ofNat capWords < lenW) := by rw [UInt64.lt_iff_toNat_lt, hCap64]; omega
      rw [evalInstrs_cons]
      simp only [hng3, decide_false, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil]
      -- Set gLen (pos64 a) := lenW, local 8 := 0
      have ⟨haGe, haLt⟩ := tab.pos64_lt haDom
      have hnb := hm.nbEq; have hnw := hm.nwEq; have hng := hm.ngEq
      have hgaLt : Lyt.gLen (tab.pos64 a) < Lyt.totalGlobals := by
        simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
      obtain ⟨oldLen, aMem, haGLen, haGet, haA64⟩ := hrel.arr64Rel a haDom
      have hltA := (Array.getElem?_eq_some_iff.mp haGLen).1
      let st1 := { st with globals := st.globals.set (Lyt.gLen (tab.pos64 a)) (.i64 lenW) hltA }
      let locs2 : Array Val := #[loc0, loc1, loc2, .i64 0, loc4, .i64 (UInt64.ofNat B.size),
        .i64 (UInt64.ofNat offW.toNat), .i64 (UInt64.ofNat lenW.toNat), .i64 (UInt64.ofNat 0)]
      have hoffEq : UInt64.ofNat offW.toNat = offW := UInt64.ofNat_toNat
      have hlenEq : UInt64.ofNat lenW.toNat = lenW := UInt64.ofNat_toNat
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc7_1]
      rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle fuel 1 [0, 1] [] locs1 st hgaLt haGLen]
      dsimp only []
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle fuel 1 [0, 1] [] locs1 st1 hloc8_1]
      dsimp only []
      have hlocs2Eq : locs1.set 8 (.i64 0) (by simp [locs1]) = locs2 := by
        simp [locs1, locs2, hoffEq, hlenEq]
      rw [hlocs2Eq]
      obtain ⟨arr0, hArr0Sz, hArr0Rel⟩ := Arr64Rel.resizeTo haA64.memWf haA64.is64 haA64.maxEq haA64.pagesLe hLenCap
      let m0 : L.Mem := { m with words := fun s => if s = a then arr0 else m.words s }
      have hrel1 : MemRel tab Lyt false m0 st1 := {
        memsSize := hrel.memsSize
        globsSize := by simp [st1, hrel.globsSize]
        statusVal := by dsimp [st1]; rw [Array.getElem?_set_ne hltA (by simp [WasmLayout.gStatus, WasmLayout.gLen])]; exact hrel.statusVal
        frozenROVal := by dsimp [st1]; rw [Array.getElem?_set_ne hltA (by simp [WasmLayout.gFrozenRO, WasmLayout.gLen]; omega)]; exact hrel.frozenROVal
        errcodeTy := by dsimp [st1]; rw [Array.getElem?_set_ne hltA (by simp [WasmLayout.gErrcode, WasmLayout.gLen]; omega)]; exact hrel.errcodeTy
        fuelTy := by dsimp [st1]; rw [Array.getElem?_set_ne hltA (by simp [WasmLayout.gFuel, WasmLayout.gLen]; omega)]; exact hrel.fuelTy
        resTy := fun j hj => by dsimp [st1]; rw [Array.getElem?_set_ne hltA (by simp [WasmLayout.gRes, WasmLayout.gLen]; omega)]; exact hrel.resTy j hj
        globsRel := fun g hg => by dsimp [st1]; rw [Array.getElem?_set_ne hltA (by simp [WasmLayout.gVar, WasmLayout.gLen]; omega)]; exact hrel.globsRel g hg
        arr8Rel := fun b hb => by
          have := tab.pos8_lt hb
          obtain ⟨l, mem, hgl, hgm, ha8⟩ := hrel.arr8Rel b hb
          refine ⟨l, mem, ?_, hgm, ha8⟩
          dsimp [st1]; rw [Array.getElem?_set_ne hltA (by simp [WasmLayout.gLen]; omega)]; exact hgl
        arr64Rel := fun s hs => by
          by_cases hsa : s = a
          · subst hsa
            refine ⟨lenW, aMem, Array.getElem?_set_self hltA, haGet, ?_⟩
            rw [← hlenEq]; simpa [m0, L.Mem.arr64] using hArr0Rel
          · have hpNe := tab.pos64_ne hs haDom hsa
            obtain ⟨l, mem, hgl, hgm, ha64⟩ := hrel.arr64Rel s hs
            refine ⟨l, mem, ?_, hgm, by simpa [m0, L.Mem.arr64, hsa] using ha64⟩
            dsimp [st1]; rw [Array.getElem?_set_ne hltA (by simp [WasmLayout.gLen]; omega)]; exact hgl
        romRel := hrel.romRel
        extraGlobsTy := ⟨
          by dsimp [st1]; rw [Array.getElem?_set_ne hltA (by simp [WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hrel.extraGlobsTy.1,
          by dsimp [st1]; rw [Array.getElem?_set_ne hltA (by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hrel.extraGlobsTy.2.1,
          by dsimp [st1]; rw [Array.getElem?_set_ne hltA (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hrel.extraGlobsTy.2.2⟩
        trampWf := hrel.trampWf.of_setGlob_lt hltA _ (by simp [WasmLayout.gLen, WasmLayout.gFP, WasmLayout.gSolLen]; omega)
      }
      rw [evalInstrs_singleton, evalInstr_block_empty, evalInstrs_singleton]
      rcases evalLoop_loadOneFrozen hm oracle B bufMem hBufRel a haDom offW.toNat lenW.toNat hRange hLenCap
          loc0 loc1 loc2 loc4 (.i64 (UInt64.ofNat B.size)) fuel 0 (Nat.zero_le _) m0 st1 hrel1 hBufGet
          (by simpa [m0, L.Mem.arr64] using hArr0Sz) (fun _ hi => nomatch hi) with
        he | ht | ⟨st', m', hloop, hrel', hfr', hby', hgl', hoth', hfin'⟩
      · left; rw [he]
      · right; left; rw [ht]
      · rw [hloop]; dsimp only []
        right; right; right
        have hBufImg : B.extract offW.toNat (offW.toNat + lenW.toNat) = bufImgCfg B i := by
          dsimp only [bufImgCfg, bufEntryCfg, offW, lenW]; simp [Array.getD, h8lt, h9lt]
        have hbpEq : st'.globals[Lyt.gBufPhase]? = st.globals[Lyt.gBufPhase]? := by
          rw [hfr'.extraGlobsEq.2.2]; dsimp [st1]
          exact Array.getElem?_set_ne hltA (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gLen]; omega)
        exact ⟨st', m', UInt64.ofNat offW.toNat, UInt64.ofNat lenW.toNat, UInt64.ofNat lenW.toNat,
          rfl, hrel',
          by rw [hfr'.extraMemsEq.2.2]; exact hBufGet, hbpEq, hby', hgl',
          fun s hs => by rw [hoth' s hs]; simp [m0, hs], by rwa [hBufImg] at hfin'⟩

private theorem evalInstrs_loadAllFrozen {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel : Nat)
    (B : Array L.Word) (bufMem : MemInst) (hBufRel : MemBufRel B bufMem)
    (loc0 loc1 loc2 loc4 : Val) :
    ∀ (xs : List L.TieredArray) (idx0 : Nat),
      (∀ a ∈ xs, tab.dom64 a = true) →
      xs.Nodup →
      8 + 2 * (idx0 + xs.length) ≤ B.size →
      ∀ (m : L.Mem) (st : Store) (l6 l7 l8 : UInt64),
      MemRel tab Lyt false m st →
      st.mems[Lyt.memBuf]? = some bufMem →
      let locs : Array Val := #[loc0, loc1, loc2, .i64 0, loc4, .i64 (UInt64.ofNat B.size), .i64 l6, .i64 l7, .i64 l8]
      let instrs := (xs.zipIdx idx0).flatMap fun (a, i) => Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8
      evalInstrs mod oracle fuel 1 [0, 1] instrs [] locs st = .exhausted ∨
      evalInstrs mod oracle fuel 1 [0, 1] instrs [] locs st = .trap ∨
      (∃ stD, evalInstrs mod oracle fuel 1 [0, 1] instrs [] locs st = .ret [.i64 0] stD ∧
        stD.globals[Lyt.gStatus]? = some (.i32 1)) ∨
      ∃ st' m' l6' l7' l8',
        evalInstrs mod oracle fuel 1 [0, 1] instrs [] locs st =
          .normal [] #[loc0, loc1, loc2, .i64 0, loc4, .i64 (UInt64.ofNat B.size), .i64 l6', .i64 l7', .i64 l8'] st' ∧
        MemRel tab Lyt false m' st' ∧
        st'.mems[Lyt.memBuf]? = some bufMem ∧
        st'.globals[Lyt.gBufPhase]? = st.globals[Lyt.gBufPhase]? ∧
        m'.bytes = m.bytes ∧ m'.glob = m.glob ∧
        (∀ s, s ∉ xs → m'.words s = m.words s) ∧
        (∀ k (hk : k < xs.length), m'.arr64 xs[k] = bufImgCfg B (idx0 + k))
  | [], idx0, _, _, _, m, st, l6, l7, l8, hrel, hBufGet =>
    Or.inr (Or.inr (Or.inr ⟨st, m, l6, l7, l8, rfl, hrel, hBufGet, rfl, rfl, rfl, fun _ _ => rfl, fun _ hk => nomatch hk⟩))
  | a :: xs, idx0, hdom, hnodup, hhdr, m, st, l6, l7, l8, hrel, hBufGet => by
    intro locs instrs
    have ⟨haNotIn, hxsNodup⟩ := List.nodup_cons.mp hnodup
    have haDom := hdom a List.mem_cons_self
    have hxsDom : ∀ x ∈ xs, tab.dom64 x = true := fun x hx => hdom x (List.mem_cons_of_mem _ hx)
    have hsplit : instrs = Driver.emitLoadOneFrozen tab Lyt idx0 a 3 5 6 7 8 ++
        ((xs.zipIdx (idx0 + 1)).flatMap fun (x, i) => Driver.emitLoadOneFrozen tab Lyt i x 3 5 6 7 8) := by
      simp [instrs, List.zipIdx_cons, List.flatMap_cons]
    rw [hsplit, evalInstrs_append]
    rcases evalInstrs_emitLoadOneFrozen hm oracle fuel B bufMem hBufRel idx0 a haDom
        (by simp only [List.length_cons] at hhdr; omega) m st loc0 loc1 loc2 loc4 l6 l7 l8 hrel hBufGet with
      he | ht | ⟨stD, hretD, hstD⟩ | ⟨st1, m1, l6', l7', l8', hev1, hrel1, hBuf1, hbp1, hby1, hgl1, hoth1, ha1⟩
    · left; rw [he]
    · right; left; rw [ht]
    · right; right; left; rw [hretD]; exact ⟨stD, rfl, hstD⟩
    · rw [hev1]; dsimp only []
      rcases evalInstrs_loadAllFrozen hm oracle fuel B bufMem hBufRel loc0 loc1 loc2 loc4
          xs (idx0 + 1) hxsDom hxsNodup (by simp only [List.length_cons] at hhdr; omega)
          m1 st1 l6' l7' l8' hrel1 hBuf1 with
        he2 | ht2 | ⟨stD2, hretD2, hstD2⟩ | ⟨st2, m2, l6'', l7'', l8'', hev2, hrel2, hBuf2, hbp2, hby2, hgl2, hoth2, hxs2⟩
      · left; exact he2
      · right; left; exact ht2
      · right; right; left; exact ⟨stD2, hretD2, hstD2⟩
      · right; right; right
        refine ⟨st2, m2, l6'', l7'', l8'', hev2, hrel2, hBuf2, hbp2.trans hbp1, hby2.trans hby1, hgl2.trans hgl1, ?_, ?_⟩
        · intro s hs
          have hsNe : s ≠ a := fun h => hs (h ▸ List.mem_cons_self)
          have hsNot : s ∉ xs := fun h => hs (List.mem_cons_of_mem _ h)
          rw [hoth2 s hsNot, hoth1 s hsNe]
        · intro k hk
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero, Nat.add_zero]
            have := hoth2 a haNotIn
            simpa [L.Mem.arr64, this] using ha1
          | succ k =>
            simp only [List.getElem_cons_succ]
            have h1 := hxs2 k (by simp only [List.length_cons] at hk; omega)
            rwa [show idx0 + 1 + k = idx0 + (k + 1) by omega] at h1

set_option maxHeartbeats 2400000 in
/-- End-to-end simulation for one `ca_check_b(B.size, j)` worker call in single-file mode (`B.getD 5 0 = 0`).
    Handles both the first call (`loaded = false`, loading all frozen arrays from `mem_buf`)
    and subsequent calls (`loaded = true`, reusing the already-loaded frozen arrays),
    enforcing the in-Wasm read-only guard `gFrozenRO = 1` throughout `check`. -/
theorem evalCall_caCheckB {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (hnres : 0 < tab.nres) (oracle : GrowOracle) (wf : Nat)
    (B : Array L.Word) (r : L.Mem) (loaded : Bool) (j : UInt64) (st st' : Store) (res : UInt64)
    (hinv : WorkerInv tab (driverLayout tab p cfg) cfg B r loaded st)
    (hB5 : B.getD 5 0 = 0)
    (hcall : invokeExport (compileCheckerModule tab fnTree p cfg) oracle wf "ca_check_b"
        [.i64 (UInt64.ofNat B.size), .i64 j] st = .ok [.i64 res] st') :
    let Lyt := driverLayout tab p cfg
    (st'.globals[Lyt.gStatus]? = some (.i32 0) →
      ∃ rs r',
        L.run p (L.abiFuel - 1) cfg.checkFn [] (bufMemCfg cfg B r j) = .ok (rs, r') ∧
        rs.headD 0 = res ∧
        (∀ i (hi : i < cfg.frozenIds.length), r'.arr64 cfg.frozenIds[i] = bufImgCfg B i) ∧
        WorkerInv tab Lyt cfg B r' true st') ∧
    (st'.globals[Lyt.gStatus]? = some (.i32 2) →
      st'.globals[Lyt.gErrcode]? = some (.i64 res) ∧
      ∃ e,
        L.run p (L.abiFuel - 1) cfg.checkFn [] (bufMemCfg cfg B r j) = .error e ∧
        e ≠ .outOfFuel ∧ e.code = res) := by
  intro Lyt
  let mod := compileCheckerModule tab fnTree p cfg
  have hpm : ProgModWf tab Lyt fnTree p mod := compileCheckerModule_progModWf (cfg := cfg) hp hcfg
  have hm := hpm.toModuleWfFor
  have hinv : WorkerInv tab Lyt cfg B r loaded st := hinv
  obtain ⟨checkIdx, checkFd, hfind, hget, hlook, hnp⟩ := hcfg.checkIdx
  have hnb := hm.nbEq; have hnw := hm.nwEq; have hnresEq := hm.nresEq; have hng := hm.ngEq
  have hcap : capWords = 2 ^ 31 := rfl
  obtain ⟨bufMem, hBufGet, hBufRel⟩ := hinv.bufRel
  have hBlen := hBufRel.lenLe
  -- Extract common store facts from `hinv.state` for both `loaded = false` and `loaded = true`
  have hgsz0 : st.globals.size = Lyt.totalGlobals := by
    have hs := hinv.state; cases loaded <;> simp at hs
    · exact hs.2.1
    · exact hs.1.globsSize
  have hst0Val : st.globals[Lyt.gStatus]? = some (.i32 0) := by
    have hs := hinv.state; cases loaded <;> simp at hs
    · simpa [WasmLayout.gStatus] using hs.2.2.2.2.1
    · exact hs.1.statusVal
  have hbpVal : st.globals[Lyt.gBufPhase]? = some (.i64 (if loaded then 1 else 0)) := by
    have hs := hinv.state; cases loaded <;> simp at hs
    · apply hs.2.2.2.2.2.2.1
      · simp [WasmLayout.gBufPhase, WasmLayout.gSolLen]
      · simp [WasmLayout.gBufPhase, WasmLayout.totalGlobals]
    · exact hs.2.1
  -- Unfold `invokeExport` to `evalCall` on `fnCaCheckB`
  simp only [invokeExport, findExportFunc_caCheckB tab fnTree p cfg] at hcall
  cases wf with
  | zero => simp [evalCall] at hcall
  | succ wf =>
    have hfnDef : mod.funcs[Lyt.fnCaCheckB]? = some (Driver.mkFnCaCheckB tab Lyt cfg checkIdx) :=
      mod_fnCaCheckB tab fnTree p cfg hfind
    have htyDef : mod.types[(Driver.mkFnCaCheckB tab Lyt cfg checkIdx).typeIdx]? =
        some { params := [.i64, .i64], results := [.i64] } := by
      rw [hm.typesEq]; exact typeSection_tyI64I64ToI64 Lyt
    let fn := Driver.mkFnCaCheckB tab Lyt cfg checkIdx
    let locs0 : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0]
    have hflat : (([Val.i64 (UInt64.ofNat B.size), Val.i64 j] ++ fn.flatLocals.map ValType.defaultVal).toArray : Array Val) = locs0 := rfl
    rw [evalCall_i64_body mod oracle wf Lyt.fnCaCheckB fn [.i64 (UInt64.ofNat B.size), .i64 j] [.i64, .i64] st hfnDef htyDef rfl, hflat] at hcall
    -- Evaluate prologue guards & phase check
    let hdrMinWords := 8 + 2 * cfg.frozenIds.length
    have hBsz64 : (UInt64.ofNat B.size).toNat = B.size := u64_ofNat_toNat_of_lt (by omega)
    have hCap64 : (UInt64.ofNat capWords).toNat = capWords := u64_ofNat_toNat_of_lt (by omega)
    have hHdrMin64 : (UInt64.ofNat hdrMinWords).toNat = hdrMinWords :=
      u64_ofNat_toNat_of_lt (by have := hcfg.hdrMinLe; omega)
    have hng1 : ¬ (UInt64.ofNat capWords < UInt64.ofNat B.size) := by
      rw [UInt64.lt_iff_toNat_lt, hCap64, hBsz64]; omega
    have hPagesLe : bufMem.pages ≤ capPages := by
      have := hBufRel.memWf.2.2 capPages hBufRel.maxEq; exact this
    have hCapPg : capPages = 262144 := rfl
    have hMemLim : (UInt64.ofNat bufMem.pages <<< 13).toNat = bufMem.pages * 8192 := by
      have hp64 : (UInt64.ofNat bufMem.pages).toNat = bufMem.pages := u64_ofNat_toNat_of_lt (by omega)
      rw [UInt64.toNat_shiftLeft, hp64,
          show (13 : UInt64).toNat % 64 = 13 by decide]
      rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 13 = 8192 by decide, Nat.mod_eq_of_lt (by omega)]
    have hng2 : ¬ (UInt64.ofNat bufMem.pages <<< 13 < UInt64.ofNat B.size) := by
      rw [UInt64.lt_iff_toNat_lt, hMemLim, hBsz64]
      have hfit := hBufRel.fit; have hwf := hBufRel.memWf.1; have hps : pageSize = 65536 := rfl; omega
    -- Split fn.body into: prefix checks, init-phase0, load-frozen, run-check
    have hBodySplit : fn.body =
        [ .local_get 0, .i64_const (UInt64.ofNat capWords), .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 0, .memory_size Lyt.memBuf, .i64_const 13, .i64_shl, .i64_gt_u,
          .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 0, .i64_const (UInt64.ofNat hdrMinWords), .i64_lt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 1, .i64_const highBit, .i64_ge_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 1, .local_set 2, .i64_const 0, .local_set 3, .i64_const 1, .local_set 4,
          .local_get 2, .i64_const 16, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_ge_u,
          .if_ .empty [
            .i64_const 40, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_const 0, .i64_ne,
            .if_ .empty [
              .local_get 2, .i64_const 16, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_sub, .local_set 2,
              .i64_const 40, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .local_set 3,
              .i64_const 2, .local_set 4
            ] []
          ] [],
          .local_get 3, .local_get 0, .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 0, .local_get 3, .i64_sub, .local_tee 5, .i64_const (UInt64.ofNat hdrMinWords), .i64_lt_u,
          .if_ .empty (Driver.emitDeclineRet Lyt) [] ] ++
        [ .global_get Lyt.gBufPhase, .i64_eqz,
          .if_ .empty (
            ((List.range (tab.nb + tab.nw)).flatMap fun p => [.i64_const 0, .global_set (Lyt.gLen p)]) ++
            (cfg.ownedIds.flatMap fun a => [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))])
          ) [],
          .global_get Lyt.gBufPhase, .local_get 4, .i64_ne,
          .if_ .empty (
            [.i32_const 0, .global_set Lyt.gFrozenRO] ++
            (cfg.frozenIds.zipIdx.flatMap fun (a, i) => Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) ++
            [.local_get 4, .global_set Lyt.gBufPhase]
          ) [],
          .i32_const 1, .global_set Lyt.gFrozenRO,
          .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
          .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id) ] ++
        Driver.emitRunCheck Lyt cfg checkIdx 2 ++
        Driver.emitCheckStatusRet Lyt ++
        [.global_get (Lyt.gRes 0)] := rfl
    rw [hBodySplit, evalInstrs_append, evalInstrs_append, evalInstrs_append, evalInstrs_append] at hcall
    have hloc0_0 : locs0[0]? = some (.i64 (UInt64.ofNat B.size)) := rfl
    have hloc1_0 : locs0[1]? = some (.i64 j) := rfl
    have hloc2_0 : locs0[2]? = some (.i64 0) := rfl
    -- Guards 1 & 2 pass unconditionally (from `hng1`, `hng2`)
    have hG12 : evalInstrs mod oracle wf 1 [1]
        [ .local_get 0, .i64_const (UInt64.ofNat capWords), .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 0, .memory_size Lyt.memBuf, .i64_const 13, .i64_shl, .i64_gt_u,
          .if_ .empty (Driver.emitDeclineRet Lyt) [] ] [] locs0 st = .normal [] locs0 st := by
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc0_0]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hng1, decide_false, boolToI32_false]
      rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc0_0]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hBufGet, hBufRel.is64, ↓reduceIte]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hng2, decide_false, boolToI32_false]
      rw [evalInstrs_singleton, evalInstr_if_empty_false, evalInstrs_nil]
    have hProlSplit1 : ([ .local_get 0, .i64_const (UInt64.ofNat capWords), .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 0, .memory_size Lyt.memBuf, .i64_const 13, .i64_shl, .i64_gt_u,
          .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 0, .i64_const (UInt64.ofNat hdrMinWords), .i64_lt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 1, .i64_const highBit, .i64_ge_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 1, .local_set 2, .i64_const 0, .local_set 3, .i64_const 1, .local_set 4,
          .local_get 2, .i64_const 16, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_ge_u,
          .if_ .empty [
            .i64_const 40, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_const 0, .i64_ne,
            .if_ .empty [
              .local_get 2, .i64_const 16, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_sub, .local_set 2,
              .i64_const 40, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .local_set 3,
              .i64_const 2, .local_set 4
            ] []
          ] [],
          .local_get 3, .local_get 0, .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 0, .local_get 3, .i64_sub, .local_tee 5, .i64_const (UInt64.ofNat hdrMinWords), .i64_lt_u,
          .if_ .empty (Driver.emitDeclineRet Lyt) [] ] : List Instr) =
        [ .local_get 0, .i64_const (UInt64.ofNat capWords), .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 0, .memory_size Lyt.memBuf, .i64_const 13, .i64_shl, .i64_gt_u,
          .if_ .empty (Driver.emitDeclineRet Lyt) [] ] ++
        [ .local_get 0, .i64_const (UInt64.ofNat hdrMinWords), .i64_lt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 1, .i64_const highBit, .i64_ge_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 1, .local_set 2, .i64_const 0, .local_set 3, .i64_const 1, .local_set 4,
          .local_get 2, .i64_const 16, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_ge_u,
          .if_ .empty [
            .i64_const 40, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_const 0, .i64_ne,
            .if_ .empty [
              .local_get 2, .i64_const 16, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_sub, .local_set 2,
              .i64_const 40, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .local_set 3,
              .i64_const 2, .local_set 4
            ] []
          ] [],
          .local_get 3, .local_get 0, .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 0, .local_get 3, .i64_sub, .local_tee 5, .i64_const (UInt64.ofNat hdrMinWords), .i64_lt_u,
          .if_ .empty (Driver.emitDeclineRet Lyt) [] ] := rfl
    rw [hProlSplit1, evalInstrs_append, hG12] at hcall; dsimp only [] at hcall
    -- Check guard 3: B.size < hdrMinWords
    rw [evalInstrs_cons] at hcall; simp only [evalInstr, stepInstr, hloc0_0] at hcall
    rw [evalInstrs_cons] at hcall; simp only [evalInstr, stepInstr] at hcall
    rw [evalInstrs_cons] at hcall; simp only [evalInstr, stepInstr] at hcall
    by_cases hhdrLt : B.size < hdrMinWords
    · have hlt3 : UInt64.ofNat B.size < UInt64.ofNat hdrMinWords := by rw [UInt64.lt_iff_toNat_lt, hBsz64, hHdrMin64]; exact hhdrLt
      rw [evalInstrs_cons] at hcall
      simp only [hlt3, decide_true, boolToI32_true, evalInstr_if_empty_true] at hcall
      rw [evalInstrs_emitDeclineRet hm oracle wf (0 :: [1]) locs0 st hgsz0 hst0Val] at hcall
      dsimp only [] at hcall
      have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
      exact ⟨fun h0 => False.elim (setStatus1_ne h0 (by decide)), fun h2 => False.elim (setStatus1_ne h2 (by decide))⟩
    · have hhdrGe : hdrMinWords ≤ B.size := by omega
      have hng3 : ¬ (UInt64.ofNat B.size < UInt64.ofNat hdrMinWords) := by
        rw [UInt64.lt_iff_toNat_lt, hBsz64, hHdrMin64]; omega
      rw [evalInstrs_cons] at hcall
      simp only [hng3, decide_false, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil] at hcall
      -- Check guard 4: j ≥ highBit
      rw [evalInstrs_cons] at hcall; simp only [evalInstr, stepInstr, hloc1_0] at hcall
      rw [evalInstrs_cons] at hcall; simp only [evalInstr, stepInstr] at hcall
      rw [evalInstrs_cons] at hcall; simp only [evalInstr, stepInstr] at hcall
      by_cases hjGe : highBit ≤ j
      · rw [evalInstrs_cons] at hcall
        simp only [hjGe, decide_true, boolToI32_true, evalInstr_if_empty_true] at hcall
        rw [evalInstrs_emitDeclineRet hm oracle wf (0 :: [1]) locs0 st hgsz0 hst0Val] at hcall
        dsimp only [] at hcall
        have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
        exact ⟨fun h0 => False.elim (setStatus1_ne h0 (by decide)), fun h2 => False.elim (setStatus1_ne h2 (by decide))⟩
      · rw [evalInstrs_cons] at hcall
        simp only [hjGe, decide_false, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil] at hcall
        -- Prologue succeeds with local 2 = j, local 3 = 0, local 4 = 1, local 5 = B.size
        have hB2lt : 2 < B.size := by omega
        have hB5lt : 5 < B.size := by omega
        have hB2rd : readU64LE bufMem.data 16 = some (B[2]'hB2lt) := hBufRel.words 2 hB2lt
        have hB5val : B[5]'hB5lt = 0 := by simpa [Array.getD, hB5lt] using hB5
        have hB5rd : readU64LE bufMem.data 40 = some 0 := by
          have := hBufRel.words 5 hB5lt; rwa [hB5val] at this
        let locsA : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 j, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0]
        let locsB : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 j, .i64 0, .i64 1, .i64 0, .i64 0, .i64 0, .i64 0]
        let locs1 : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 j, .i64 0, .i64 1,
          .i64 (UInt64.ofNat B.size), .i64 0, .i64 0, .i64 0]
        have hng5 : ¬ (UInt64.ofNat B.size < 0) := by rw [UInt64.lt_iff_toNat_lt, hBsz64]; simp
        have hsub0 : UInt64.ofNat B.size - 0 = UInt64.ofNat B.size := UInt64.sub_zero _
        have hprolRest : evalInstrs mod oracle wf 1 [1]
            [ .local_get 1, .local_set 2, .i64_const 0, .local_set 3, .i64_const 1, .local_set 4,
              .local_get 2, .i64_const 16, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_ge_u,
              .if_ .empty [
                .i64_const 40, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_const 0, .i64_ne,
                .if_ .empty [
                  .local_get 2, .i64_const 16, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_sub, .local_set 2,
                  .i64_const 40, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .local_set 3,
                  .i64_const 2, .local_set 4
                ] []
              ] [],
              .local_get 3, .local_get 0, .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
              .local_get 0, .local_get 3, .i64_sub, .local_tee 5, .i64_const (UInt64.ofNat hdrMinWords), .i64_lt_u,
              .if_ .empty (Driver.emitDeclineRet Lyt) [] ] [] locs0 st =
            .normal [] locs1 st := by
          have hloc3A : locsA[3]? = some (.i64 0) := rfl
          have hloc4A : locsA[4]? = some (.i64 0) := rfl
          have hloc0B : locsB[0]? = some (.i64 (UInt64.ofNat B.size)) := rfl
          have hloc2B : locsB[2]? = some (.i64 j) := rfl
          have hloc3B : locsB[3]? = some (.i64 0) := rfl
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc1_0]
          rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle wf 1 [1] [] locs0 st hloc2_0]; dsimp only []
          have hsetA : locs0.set 2 (.i64 j) (by simp [locs0]) = locsA := rfl; rw [hsetA]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle wf 1 [1] [] locsA st hloc3A]; dsimp only []
          have hsetA3 : locsA.set 3 (.i64 0) (by simp [locsA]) = locsA := rfl; rw [hsetA3]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle wf 1 [1] [] locsA st hloc4A]; dsimp only []
          have hsetB : locsA.set 4 (.i64 1) (by simp [locsA]) = locsB := rfl; rw [hsetB]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc2B]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hBufGet, memAddrNat, hBufRel.is64, ↓reduceIte, show (16 : UInt64).toNat + 0 = 16 by decide, hB2rd]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          have hifPhase : evalInstr mod oracle wf 1 [1]
              (.if_ .empty [
                .i64_const 40, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_const 0, .i64_ne,
                .if_ .empty [
                  .local_get 2, .i64_const 16, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_sub, .local_set 2,
                  .i64_const 40, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .local_set 3,
                  .i64_const 2, .local_set 4
                ] []
              ] []) [boolToI32 (decide (B[2]'hB2lt ≤ j))] locsB st = .normal [] locsB st := by
            by_cases hcmp : B[2]'hB2lt ≤ j
            · simp only [hcmp, decide_true, boolToI32_true, evalInstr_if_empty_true]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hBufGet, memAddrNat, hBufRel.is64, ↓reduceIte, show (40 : UInt64).toNat + 0 = 40 by decide, hB5rd]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, bne_self_eq_false, boolToI32_false]
              rw [evalInstrs_singleton, evalInstr_if_empty_false, evalInstrs_nil]
            · simp only [hcmp, decide_false, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil]
          rw [evalInstrs_cons, hifPhase]; dsimp only []
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc3B]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc0B]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hng5, decide_false, boolToI32_false]
          rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc0B]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc3B]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hsub0]
          have htee5 : evalInstr mod oracle wf 1 [1] (.local_tee 5) [.i64 (UInt64.ofNat B.size)] locsB st =
              .normal [.i64 (UInt64.ofNat B.size)] locs1 st := rfl
          rw [evalInstrs_cons, htee5]; dsimp only []
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hng3, decide_false, boolToI32_false]
          rw [evalInstrs_singleton, evalInstr_if_empty_false, evalInstrs_nil]
        rw [hprolRest] at hcall; dsimp only [] at hcall
        -- Now evaluate the init/load/set-PLO-PHI block, producing `mMid` (= `(bufMemCfg cfg B r j).setG cfg.modeGlob (r.glob cfg.modeGlob)`) and `stMid`!
        let mPre : L.Mem := (bufMemCfg cfg B r j).setG cfg.modeGlob (r.glob cfg.modeGlob)
        have hMid : ∃ stMid locsMid,
            (evalInstrs mod oracle wf 1 [1]
              [ .global_get Lyt.gBufPhase, .i64_eqz,
                .if_ .empty (
                  ((List.range (tab.nb + tab.nw)).flatMap fun p => [.i64_const 0, .global_set (Lyt.gLen p)]) ++
                  (cfg.ownedIds.flatMap fun a => [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))])
                ) [],
                .global_get Lyt.gBufPhase, .local_get 4, .i64_ne,
                .if_ .empty (
                  [.i32_const 0, .global_set Lyt.gFrozenRO] ++
                  (cfg.frozenIds.zipIdx.flatMap fun (a, i) => Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) ++
                  [.local_get 4, .global_set Lyt.gBufPhase]
                ) [],
                .i32_const 1, .global_set Lyt.gFrozenRO,
                .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
                .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id) ]
              [] locs1 st = .exhausted) ∨
            (evalInstrs mod oracle wf 1 [1]
              [ .global_get Lyt.gBufPhase, .i64_eqz,
                .if_ .empty (
                  ((List.range (tab.nb + tab.nw)).flatMap fun p => [.i64_const 0, .global_set (Lyt.gLen p)]) ++
                  (cfg.ownedIds.flatMap fun a => [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))])
                ) [],
                .global_get Lyt.gBufPhase, .local_get 4, .i64_ne,
                .if_ .empty (
                  [.i32_const 0, .global_set Lyt.gFrozenRO] ++
                  (cfg.frozenIds.zipIdx.flatMap fun (a, i) => Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) ++
                  [.local_get 4, .global_set Lyt.gBufPhase]
                ) [],
                .i32_const 1, .global_set Lyt.gFrozenRO,
                .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
                .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id) ]
              [] locs1 st = .trap) ∨
            (evalInstrs mod oracle wf 1 [1]
              [ .global_get Lyt.gBufPhase, .i64_eqz,
                .if_ .empty (
                  ((List.range (tab.nb + tab.nw)).flatMap fun p => [.i64_const 0, .global_set (Lyt.gLen p)]) ++
                  (cfg.ownedIds.flatMap fun a => [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))])
                ) [],
                .global_get Lyt.gBufPhase, .local_get 4, .i64_ne,
                .if_ .empty (
                  [.i32_const 0, .global_set Lyt.gFrozenRO] ++
                  (cfg.frozenIds.zipIdx.flatMap fun (a, i) => Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) ++
                  [.local_get 4, .global_set Lyt.gBufPhase]
                ) [],
                .i32_const 1, .global_set Lyt.gFrozenRO,
                .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
                .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id) ]
              [] locs1 st = .ret [.i64 0] stMid ∧ stMid.globals[Lyt.gStatus]? = some (.i32 1)) ∨
            (evalInstrs mod oracle wf 1 [1]
              [ .global_get Lyt.gBufPhase, .i64_eqz,
                .if_ .empty (
                  ((List.range (tab.nb + tab.nw)).flatMap fun p => [.i64_const 0, .global_set (Lyt.gLen p)]) ++
                  (cfg.ownedIds.flatMap fun a => [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))])
                ) [],
                .global_get Lyt.gBufPhase, .local_get 4, .i64_ne,
                .if_ .empty (
                  [.i32_const 0, .global_set Lyt.gFrozenRO] ++
                  (cfg.frozenIds.zipIdx.flatMap fun (a, i) => Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) ++
                  [.local_get 4, .global_set Lyt.gBufPhase]
                ) [],
                .i32_const 1, .global_set Lyt.gFrozenRO,
                .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
                .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id) ]
              [] locs1 st = .normal [] locsMid stMid ∧
              MemRel tab Lyt true mPre stMid ∧
              stMid.mems[Lyt.memBuf]? = some bufMem ∧
              stMid.globals[Lyt.gBufPhase]? = some (.i64 1)) := by
          -- Common tail helper: given `mA`, `stA` with `MemRel tab Lyt fro mA stA`, `stA.mems[memBuf]? = some bufMem`,
          -- `stA.globals[gBufPhase]? = some (.i64 1)`, and `mA` agreeing with `mPre` on bytes/words/non-plo-phi globals,
          -- execute `[.i32_const 1, .global_set gFrozenRO, .local_get 2, .global_set gPlo, .local_get 2, .i64_const 1, .i64_add, .global_set gPhi]`.
          have hFinish : ∀ (fro : Bool) (mA : L.Mem) (stA : Store) (l6' l7' l8' : UInt64),
              let locsA : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 j, .i64 0, .i64 1,
                .i64 (UInt64.ofNat B.size), .i64 l6', .i64 l7', .i64 l8']
              MemRel tab Lyt fro mA stA →
              stA.mems[Lyt.memBuf]? = some bufMem →
              stA.globals[Lyt.gBufPhase]? = some (.i64 1) →
              (∀ a, tab.dom8 a = true → mA.arr8 a = #[]) →
              (∀ i (hi : i < cfg.frozenIds.length), mA.arr64 cfg.frozenIds[i] = bufImgCfg B i) →
              (∀ a ∈ cfg.ownedIds, mA.arr64 a = r.arr64 a) →
              (∀ s, tab.dom64 s = true → s ∉ cfg.frozenIds → s ∉ cfg.ownedIds → mA.arr64 s = #[]) →
              (∀ g : L.GVar, g.id < tab.ng → g ≠ cfg.ploGlob → g ≠ cfg.phiGlob → mA.glob g = r.glob g) →
              ∃ stF,
                evalInstrs mod oracle wf 1 [1]
                  [.i32_const 1, .global_set Lyt.gFrozenRO,
                   .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
                   .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id)]
                  [] locsA stA = .normal [] locsA stF ∧
                MemRel tab Lyt true mPre stF ∧
                stF.mems[Lyt.memBuf]? = some bufMem ∧
                stF.globals[Lyt.gBufPhase]? = some (.i64 1) := by
            intro fro mA stA l6' l7' l8' locsA hrelA hBufA hbpA hbyA hfrzA hownA hothA hglA
            have hfroLt : Lyt.gFrozenRO < Lyt.totalGlobals := by
              simp [WasmLayout.gFrozenRO, WasmLayout.totalGlobals, WasmLayout.gSolLen]
            have hploLt : Lyt.gVar cfg.ploGlob.id < Lyt.totalGlobals := by
              have := hcfg.ploLt; simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
            have hphiLt : Lyt.gVar cfg.phiGlob.id < Lyt.totalGlobals := by
              have := hcfg.phiLt; simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
            have hPloNePhi : cfg.ploGlob.id ≠ cfg.phiGlob.id := fun h => hcfg.ploNePhi (by
              rcases hp' : cfg.ploGlob with ⟨pi⟩; rcases hq' : cfg.phiGlob with ⟨qi⟩; simp [hp', hq'] at h; subst h; rfl)
            have hltF := (Array.getElem?_eq_some_iff.mp hrelA.frozenROVal).1
            let st1 := { stA with globals := stA.globals.set Lyt.gFrozenRO (.i32 1) hltF }
            have hPlo1 : st1.globals[Lyt.gVar cfg.ploGlob.id]? = some (.i64 (mA.glob cfg.ploGlob)) := by
              dsimp [st1]; rw [Array.getElem?_set_ne hltF (by simp [WasmLayout.gFrozenRO, WasmLayout.gVar]; omega)]
              exact hrelA.globsRel cfg.ploGlob hcfg.ploLt
            have hltP := (Array.getElem?_eq_some_iff.mp hPlo1).1
            let st2 := { st1 with globals := st1.globals.set (Lyt.gVar cfg.ploGlob.id) (.i64 j) hltP }
            have hPhi2 : st2.globals[Lyt.gVar cfg.phiGlob.id]? = some (.i64 (mA.glob cfg.phiGlob)) := by
              dsimp [st2, st1]
              rw [Array.getElem?_set_ne hltP (by simp [WasmLayout.gVar]; omega),
                  Array.getElem?_set_ne hltF (by simp [WasmLayout.gFrozenRO, WasmLayout.gVar]; omega)]
              exact hrelA.globsRel cfg.phiGlob hcfg.phiLt
            have hltQ := (Array.getElem?_eq_some_iff.mp hPhi2).1
            let stF := { st2 with globals := st2.globals.set (Lyt.gVar cfg.phiGlob.id) (.i64 (j + 1)) hltQ }
            have hloc2_A : locsA[2]? = some (.i64 j) := rfl
            have hevF : evalInstrs mod oracle wf 1 [1]
                [.i32_const 1, .global_set Lyt.gFrozenRO,
                 .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
                 .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id)]
                [] locsA stA = .normal [] locsA stF := by
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons, evalInstr_global_set_i32 hm oracle wf 1 [1] [] locsA stA hfroLt hrelA.frozenROVal]
              dsimp only []
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc2_A]
              rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wf 1 [1] [] locsA st1 hploLt hPlo1]
              dsimp only []
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc2_A]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_singleton, evalInstr_global_set_i64 hm oracle wf 1 [1] [] locsA st2 hphiLt hPhi2]
            have hglOth : ∀ g, g ≠ Lyt.gFrozenRO → g ≠ Lyt.gVar cfg.ploGlob.id → g ≠ Lyt.gVar cfg.phiGlob.id →
                stF.globals[g]? = stA.globals[g]? := by
              intro g h1 h2 h3; dsimp [stF, st2, st1]
              rw [Array.getElem?_set_ne hltQ (Ne.symm h3), Array.getElem?_set_ne hltP (Ne.symm h2),
                  Array.getElem?_set_ne hltF (Ne.symm h1)]
            -- Helper: relate `bufMemCfg.words s` to `mA.words s` for every `s` with `tab.dom64 s = true`
            have hWordsEq : ∀ s, tab.dom64 s = true → (bufMemCfg cfg B r j).arr64 s = mA.arr64 s := by
              intro s hs
              simp only [bufMemCfg, L.Mem.arr64]
              cases hidx : cfg.frozenIds.idxOf? s with
              | some i =>
                obtain ⟨hiLt, hiEq, _⟩ := List.idxOf?_eq_some_iff.mp hidx
                have := hfrzA i hiLt; rw [hiEq] at this; exact this.symm
              | none =>
                have hsNotF : s ∉ cfg.frozenIds := List.idxOf?_eq_none_iff.mp hidx
                by_cases hsO : s ∈ cfg.ownedIds
                · simp only [List.contains_eq_mem, decide_eq_true hsO, ↓reduceIte]; exact (hownA s hsO).symm
                · simp only [List.contains_eq_mem, decide_eq_false hsO, Bool.false_eq_true, ↓reduceIte]
                  exact (hothA s hs hsNotF hsO).symm
            have hng := hm.ngEq; have := hcfg.ploLt; have := hcfg.phiLt
            refine ⟨stF, hevF, ?_, hBufA, ?_⟩
            · exact {
                memsSize := hrelA.memsSize
                globsSize := by simp [stF, st2, st1, hrelA.globsSize]
                statusVal := by
                  rw [hglOth _ (by simp [WasmLayout.gStatus, WasmLayout.gFrozenRO])
                    (by simp [WasmLayout.gStatus, WasmLayout.gVar]; omega) (by simp [WasmLayout.gStatus, WasmLayout.gVar]; omega)]
                  exact hrelA.statusVal
                frozenROVal := by
                  dsimp [stF, st2]
                  rw [Array.getElem?_set_ne hltQ (by simp [WasmLayout.gFrozenRO, WasmLayout.gVar]; omega),
                      Array.getElem?_set_ne hltP (by simp [WasmLayout.gFrozenRO, WasmLayout.gVar]; omega)]
                  exact Array.getElem?_set_self hltF
                errcodeTy := by
                  rw [hglOth _ (by simp [WasmLayout.gErrcode, WasmLayout.gFrozenRO])
                    (by simp [WasmLayout.gErrcode, WasmLayout.gVar]; omega) (by simp [WasmLayout.gErrcode, WasmLayout.gVar]; omega)]
                  exact hrelA.errcodeTy
                fuelTy := by
                  rw [hglOth _ (by simp [WasmLayout.gFuel, WasmLayout.gFrozenRO])
                    (by simp [WasmLayout.gFuel, WasmLayout.gVar]; omega) (by simp [WasmLayout.gFuel, WasmLayout.gVar]; omega)]
                  exact hrelA.fuelTy
                resTy := fun k hk => by
                  rw [hglOth _ (by simp [WasmLayout.gRes, WasmLayout.gFrozenRO]; omega)
                    (by simp [WasmLayout.gRes, WasmLayout.gVar]; omega) (by simp [WasmLayout.gRes, WasmLayout.gVar]; omega)]
                  exact hrelA.resTy k hk
                globsRel := fun g hg => by
                  by_cases hgp : g = cfg.ploGlob
                  · subst hgp
                    have hneM : cfg.ploGlob ≠ cfg.modeGlob := Ne.symm hcfg.modeNePlo
                    simp only [mPre, L.Mem.setG, bufMemCfg, hneM, ↓reduceIte]
                    dsimp [stF]
                    rw [Array.getElem?_set_ne hltQ (by simp [WasmLayout.gVar]; omega)]
                    exact Array.getElem?_set_self hltP
                  · by_cases hgq : g = cfg.phiGlob
                    · subst hgq
                      have hneM : cfg.phiGlob ≠ cfg.modeGlob := Ne.symm hcfg.modeNePhi
                      simp only [mPre, L.Mem.setG, bufMemCfg, hneM, hgp, ↓reduceIte]
                      exact Array.getElem?_set_self hltQ
                    · have hneP : g.id ≠ cfg.ploGlob.id := fun h => hgp (by
                        rcases g with ⟨gi⟩; rcases hgp' : cfg.ploGlob with ⟨pi⟩; simp [hgp'] at h; subst h; rfl)
                      have hneQ : g.id ≠ cfg.phiGlob.id := fun h => hgq (by
                        rcases g with ⟨gi⟩; rcases hgq' : cfg.phiGlob with ⟨qi⟩; simp [hgq'] at h; subst h; rfl)
                      have hmg : mPre.glob g = r.glob g := by
                        by_cases hgm : g = cfg.modeGlob
                        · subst hgm; simp [mPre, L.Mem.setG]
                        · simp [mPre, L.Mem.setG, bufMemCfg, hgm, hgp, hgq]
                      rw [hmg, hglOth _ (by simp [WasmLayout.gVar, WasmLayout.gFrozenRO]; omega)
                        (by simp [WasmLayout.gVar]; omega) (by simp [WasmLayout.gVar]; omega),
                        ← hglA g hg hgp hgq]
                      exact hrelA.globsRel g hg
                arr8Rel := fun a ha => by
                  obtain ⟨l, mem, hgl, hgm, ha8⟩ := hrelA.arr8Rel a ha
                  refine ⟨l, mem, ?_, hgm, by rw [show mPre.arr8 a = mA.arr8 a by rw [hbyA a ha]; rfl]; exact ha8⟩
                  rw [hglOth _ (by simp [WasmLayout.gLen, WasmLayout.gFrozenRO]; omega)
                    (by simp [WasmLayout.gLen, WasmLayout.gVar]; omega) (by simp [WasmLayout.gLen, WasmLayout.gVar]; omega)]
                  exact hgl
                arr64Rel := fun s hs => by
                  obtain ⟨l, mem, hgl, hgm, ha64⟩ := hrelA.arr64Rel s hs
                  refine ⟨l, mem, ?_, hgm, by rw [show mPre.arr64 s = (bufMemCfg cfg B r j).arr64 s from rfl, hWordsEq s hs]; exact ha64⟩
                  rw [hglOth _ (by simp [WasmLayout.gLen, WasmLayout.gFrozenRO]; omega)
                    (by simp [WasmLayout.gLen, WasmLayout.gVar]; omega) (by simp [WasmLayout.gLen, WasmLayout.gVar]; omega)]
                  exact hgl
                romRel := hrelA.romRel
                extraGlobsTy := by
                  exact ⟨
                    by rw [hglOth _ (by simp [WasmLayout.gSolLen, WasmLayout.gFrozenRO]; omega)
                        (by simp [WasmLayout.gSolLen, WasmLayout.gVar]; omega) (by simp [WasmLayout.gSolLen, WasmLayout.gVar]; omega)]
                       exact hrelA.extraGlobsTy.1,
                    by rw [hglOth _ (by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gFrozenRO])
                        (by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gVar]; omega) (by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gVar]; omega)]
                       exact hrelA.extraGlobsTy.2.1,
                    by rw [hglOth _ (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gFrozenRO])
                        (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gVar]; omega) (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gVar]; omega)]
                       exact hrelA.extraGlobsTy.2.2⟩
                trampWf := {
                  stackMem := hrelA.trampWf.stackMem
                  trampGlobs := fun g hg1 hg2 => by
                    have hng := hm.ngEq; have := hcfg.ploLt; have := hcfg.phiLt
                    rw [hglOth g
                      (by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gFrozenRO] at hg1 ⊢; omega)
                      (by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gVar] at hg1 ⊢; omega)
                      (by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gVar] at hg1 ⊢; omega)]
                    exact hrelA.trampWf.trampGlobs g hg1 hg2
                  tablesEq := hrelA.trampWf.tablesEq
                }
              }
            · have hng := hm.ngEq; have := hcfg.ploLt; have := hcfg.phiLt
              rw [hglOth _ (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gFrozenRO])
                (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gVar]; omega)
                (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gVar]; omega)]
              exact hbpA
          have hloc4_1 : locs1[4]? = some (.i64 1) := rfl
          cases loaded with
          | true =>
            have hs := hinv.state
            simp only [↓reduceIte] at hs
            obtain ⟨hrelT, hbpT, hbyT, hfrzT, hothT⟩ := hs
            obtain ⟨stF, hevF, hrelF, hBufF, hbpF⟩ := hFinish true r st 0 0 0 hrelT hBufGet hbpT
              hbyT hfrzT (fun _ _ => rfl) hothT (fun _ _ _ _ => rfl)
            refine ⟨stF, locs1, Or.inr (Or.inr (Or.inr ⟨?_, hrelF, hBufF, hbpF⟩))⟩
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hbpT]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr,
              show ((1 : UInt64) == 0) = false by decide, boolToI32_false]
            rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hbpT]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4_1]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, bne_self_eq_false, boolToI32_false]
            rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
            exact hevF
          | false =>
            have hs := hinv.state
            simp only [Bool.false_eq_true, ↓reduceIte] at hs
            obtain ⟨hmsz, hgsz, harrMems, hromRel, hg0, hg1, hgI64, hTramp, hrEq⟩ := hs
            have hnb := hm.nbEq; have hnw := hm.nwEq; have hng := hm.ngEq; have hnresEq := hm.nresEq
            have hbp0 : st.globals[Lyt.gBufPhase]? = some (.i64 0) :=
              hgI64 Lyt.gBufPhase (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen])
                (by simp [WasmLayout.gBufPhase, WasmLayout.totalGlobals])
            -- Step 1: `gBufPhase == 0` branch runs zeroByteLens + setOwnedLens
            obtain ⟨stZ, hevZ, hmZ, htbZ, hgszZ, hzeroZ, hothZ⟩ :=
              evalInstrs_zeroByteLens hm oracle wf 1 [0, 1] locs1 (tab.nb + tab.nw) (by omega) st hgsz
                (fun q hq => ⟨0, hgI64 (Lyt.gLen q) (by simp [WasmLayout.gLen]; omega)
                  (by simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega)⟩)
            obtain ⟨stO, hevO, hmO, htbO, hgszO, hownO, hothO⟩ :=
              evalInstrs_setOwnedLens hm oracle wf 1 [0, 1] locs1 cfg.ownedIds hcfg.ownedDom stZ (by rw [hgszZ, hgsz])
                (fun a ha => by
                  have ⟨_, hlt⟩ := tab.pos64_lt (hcfg.ownedDom a ha)
                  exact ⟨0, hzeroZ (tab.pos64 a) hlt⟩)
            -- Build `MemRel tab Lyt false (freshWorkerMem cfg) stO`
            have hglO_nonLen : ∀ g, (∀ q < tab.nb + tab.nw, g ≠ Lyt.gLen q) → stO.globals[g]? = st.globals[g]? := by
              intro g hg
              rw [hothO g (fun a ha => hg (tab.pos64 a) (tab.pos64_lt (hcfg.ownedDom a ha)).2), hothZ g hg]
            have hrelO : MemRel tab Lyt false (freshWorkerMem cfg) stO := {
              memsSize := by rw [hmO, hmZ, hmsz]
              globsSize := by rw [hgszO, hgszZ, hgsz]
              statusVal := by rw [hglO_nonLen _ (fun q _ => by simp [WasmLayout.gStatus, WasmLayout.gLen]; omega)]; exact hg0
              frozenROVal := by rw [hglO_nonLen _ (fun q _ => by simp [WasmLayout.gFrozenRO, WasmLayout.gLen]; omega)]; exact hg1
              errcodeTy := ⟨0, by rw [hglO_nonLen _ (fun q _ => by simp [WasmLayout.gErrcode, WasmLayout.gLen]; omega)]; exact hgI64 Lyt.gErrcode (by simp [WasmLayout.gErrcode]) (by simp [WasmLayout.gErrcode, WasmLayout.totalGlobals, WasmLayout.gSolLen])⟩
              fuelTy := ⟨0, by rw [hglO_nonLen _ (fun q _ => by simp [WasmLayout.gFuel, WasmLayout.gLen]; omega)]; exact hgI64 Lyt.gFuel (by simp [WasmLayout.gFuel]) (by simp [WasmLayout.gFuel, WasmLayout.totalGlobals, WasmLayout.gSolLen])⟩
              resTy := fun k hk => ⟨0, by rw [hglO_nonLen _ (fun q _ => by simp [WasmLayout.gRes, WasmLayout.gLen]; omega)]; exact hgI64 (Lyt.gRes k) (by simp [WasmLayout.gRes]; omega) (by simp [WasmLayout.gRes, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega)⟩
              globsRel := fun g hg => by
                rw [hglO_nonLen _ (fun q _ => by simp [WasmLayout.gVar, WasmLayout.gLen]; omega)]
                exact hgI64 (Lyt.gVar g.id) (by simp [WasmLayout.gVar]; omega) (by simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega)
              arr8Rel := fun a ha => by
                have hp8 := tab.pos8_lt ha
                refine ⟨0, { pages := 0, max := some capPages, is64 := true, data := #[] }, ?_, by rw [hmO, hmZ]; exact harrMems (Lyt.memByte (tab.pos8 a)) (by simp [WasmLayout.memByte]; omega), ?_⟩
                · rw [hothO _ (fun x hx => by have ⟨hge, _⟩ := tab.pos64_lt (hcfg.ownedDom x hx); simp [WasmLayout.gLen]; omega)]
                  exact hzeroZ (tab.pos8 a) (by omega)
                · exact {
                    memWf := ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩
                    is64 := rfl
                    lenLt := by simp [freshWorkerMem, L.Mem.arr8, maxByteLen]
                    lenEq := rfl
                    fit := by simp [freshWorkerMem, L.Mem.arr8]
                    bytes := fun _ hi => nomatch hi
                  }
              arr64Rel := fun s hs => by
                have ⟨hge, hlt⟩ := tab.pos64_lt hs
                by_cases hsO : s ∈ cfg.ownedIds
                · refine ⟨UInt64.ofNat capWords, { pages := 0, max := some capPages, is64 := true, data := #[] },
                    hownO s hsO, by rw [hmO, hmZ]; exact harrMems _ (by omega), ?_⟩
                  simpa [freshWorkerMem, L.Mem.arr64, List.contains_eq_mem, hsO] using
                    Arr64Rel.initZero capWords (Nat.le_refl _)
                · refine ⟨0, { pages := 0, max := some capPages, is64 := true, data := #[] }, ?_, by rw [hmO, hmZ]; exact harrMems _ (by omega), ?_⟩
                  · rw [hothO _ (fun x hx => by
                      have hne : s ≠ x := fun h => hsO (h ▸ hx)
                      have := tab.pos64_ne hs (hcfg.ownedDom x hx) hne
                      simp [WasmLayout.gLen]; omega)]
                    exact hzeroZ (tab.pos64 s) hlt
                  · simpa [freshWorkerMem, L.Mem.arr64, List.contains_eq_mem, hsO] using
                      Arr64Rel.initZero 0 (Nat.zero_le _)
              romRel := by rw [hmO, hmZ]; exact hromRel
              extraGlobsTy := ⟨
                ⟨0, by rw [hglO_nonLen _ (fun q hq => by simp [WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hgI64 Lyt.gSolLen (by simp [WasmLayout.gSolLen]; omega) (by simp [WasmLayout.gSolLen, WasmLayout.totalGlobals])⟩,
                ⟨0, by rw [hglO_nonLen _ (fun q hq => by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hgI64 Lyt.gBufLen (by simp [WasmLayout.gBufLen, WasmLayout.gSolLen]; omega) (by simp [WasmLayout.gBufLen, WasmLayout.totalGlobals])⟩,
                ⟨0, by rw [hglO_nonLen _ (fun q hq => by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hbp0⟩⟩
              trampWf := {
                stackMem := by rw [hmO, hmZ]; exact hTramp.stackMem
                trampGlobs := fun g hg1 hg2 => by
                  rw [hglO_nonLen g (fun q hq => by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gLen] at hg1 ⊢; omega)]
                  exact hTramp.trampGlobs g hg1 hg2
                tablesEq := by rw [htbO, htbZ]; exact hTramp.tablesEq
              }
            }
            have hbpO : stO.globals[Lyt.gBufPhase]? = some (.i64 0) := by
              rw [hglO_nonLen _ (fun q hq => by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hbp0
            have hBufO : stO.mems[Lyt.memBuf]? = some bufMem := by rw [hmO, hmZ]; exact hBufGet
            have hfroLt : Lyt.gFrozenRO < Lyt.totalGlobals := by
              simp [WasmLayout.gFrozenRO, WasmLayout.totalGlobals, WasmLayout.gSolLen]
            have hltF0 := (Array.getElem?_eq_some_iff.mp hrelO.frozenROVal).1
            have hsetFroEq : { stO with globals := stO.globals.set Lyt.gFrozenRO (.i32 0) hltF0 } = stO := by
              cases stO with
              | mk ms gs tb gc =>
                simp only [Store.mk.injEq, true_and, and_true]
                apply Array.ext (by simp)
                intro k hk1 hk2
                by_cases hkf : k = Lyt.gFrozenRO
                · subst hkf; simp only [Array.getElem_set_self]
                  have := hrelO.frozenROVal; rw [Array.getElem?_eq_getElem hk2] at this; injection this with h; exact h.symm
                · rw [Array.getElem_set_ne (h := Ne.symm hkf)]
            have hstep1 : evalInstrs mod oracle wf 1 [1]
                [ .global_get Lyt.gBufPhase, .i64_eqz,
                  .if_ .empty (
                    ((List.range (tab.nb + tab.nw)).flatMap fun p => [.i64_const 0, .global_set (Lyt.gLen p)]) ++
                    (cfg.ownedIds.flatMap fun a => [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))])
                  ) [] ] [] locs1 st = .normal [] locs1 stO := by
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hbp0]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, beq_self_eq_true, boolToI32_true]
              rw [evalInstrs_singleton, evalInstr_if_empty_true, evalInstrs_append, hevZ]; dsimp only []
              rw [hevO]
            have hstep2pre : evalInstrs mod oracle wf 1 [0, 1]
                [.i32_const 0, .global_set Lyt.gFrozenRO] [] locs1 stO = .normal [] locs1 stO := by
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_singleton, evalInstr_global_set_i32 hm oracle wf 1 [0, 1] [] locs1 stO hfroLt hrelO.frozenROVal, hsetFroEq]
            -- Step 2: `gBufPhase ≠ 1` branch loads all frozen arrays via `evalInstrs_loadAllFrozen`
            have hsplitM :
                ([ .global_get Lyt.gBufPhase, .i64_eqz,
                   .if_ .empty (
                     ((List.range (tab.nb + tab.nw)).flatMap fun p => [.i64_const 0, .global_set (Lyt.gLen p)]) ++
                     (cfg.ownedIds.flatMap fun a => [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))])
                   ) [],
                   .global_get Lyt.gBufPhase, .local_get 4, .i64_ne,
                   .if_ .empty (
                     [.i32_const 0, .global_set Lyt.gFrozenRO] ++
                     (cfg.frozenIds.zipIdx.flatMap fun (a, i) => Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) ++
                     [.local_get 4, .global_set Lyt.gBufPhase]
                   ) [],
                   .i32_const 1, .global_set Lyt.gFrozenRO,
                   .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
                   .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id) ] : List Instr) =
                [ .global_get Lyt.gBufPhase, .i64_eqz,
                  .if_ .empty (
                    ((List.range (tab.nb + tab.nw)).flatMap fun p => [.i64_const 0, .global_set (Lyt.gLen p)]) ++
                    (cfg.ownedIds.flatMap fun a => [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))])
                  ) [] ] ++
                [ .global_get Lyt.gBufPhase, .local_get 4, .i64_ne,
                  .if_ .empty (
                    [.i32_const 0, .global_set Lyt.gFrozenRO] ++
                    (cfg.frozenIds.zipIdx.flatMap fun (a, i) => Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) ++
                    [.local_get 4, .global_set Lyt.gBufPhase]
                  ) [] ] ++
                [ .i32_const 1, .global_set Lyt.gFrozenRO,
                  .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
                  .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id) ] := rfl
            rcases evalInstrs_loadAllFrozen hm oracle wf B bufMem hBufRel
                (.i64 (UInt64.ofNat B.size)) (.i64 j) (.i64 j) (.i64 1)
                cfg.frozenIds 0 hcfg.frozenDom hcfg.frozenNodup (by simpa [hdrMinWords] using hhdrGe)
                (freshWorkerMem cfg) stO 0 0 0 hrelO hBufO with
              heL | htL | ⟨stDL, hretDL, hstDL⟩ | ⟨stL, mL, l6', l7', l8', hevL, hrelL, hBufL, hbpL, hbyL, hglL, hothL, hfrzL⟩
            · refine ⟨stO, locs1, Or.inl ?_⟩
              rw [hsplitM, evalInstrs_append, evalInstrs_append, hstep1]; dsimp only []
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hbpO]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4_1]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, show ((0 : UInt64) != 1) = true by decide, boolToI32_true]
              rw [evalInstrs_singleton, evalInstr_if_empty_true, evalInstrs_append, evalInstrs_append, hstep2pre]
              dsimp only []; rw [heL]
            · refine ⟨stO, locs1, Or.inr (Or.inl ?_)⟩
              rw [hsplitM, evalInstrs_append, evalInstrs_append, hstep1]; dsimp only []
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hbpO]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4_1]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, show ((0 : UInt64) != 1) = true by decide, boolToI32_true]
              rw [evalInstrs_singleton, evalInstr_if_empty_true, evalInstrs_append, evalInstrs_append, hstep2pre]
              dsimp only []; rw [htL]
            · refine ⟨stDL, locs1, Or.inr (Or.inr (Or.inl ⟨?_, hstDL⟩))⟩
              rw [hsplitM, evalInstrs_append, evalInstrs_append, hstep1]; dsimp only []
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hbpO]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4_1]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, show ((0 : UInt64) != 1) = true by decide, boolToI32_true]
              rw [evalInstrs_singleton, evalInstr_if_empty_true, evalInstrs_append, evalInstrs_append, hstep2pre]
              dsimp only []; rw [hretDL]
            · -- Set `gBufPhase := 1` then run `hFinish`
              have hbpL0 : stL.globals[Lyt.gBufPhase]? = some (.i64 0) := hbpL.trans hbpO
              have hgbpLt : Lyt.gBufPhase < Lyt.totalGlobals := by simp [WasmLayout.gBufPhase, WasmLayout.totalGlobals]
              have hltBP := (Array.getElem?_eq_some_iff.mp hbpL0).1
              let stP := { stL with globals := stL.globals.set Lyt.gBufPhase (.i64 1) hltBP }
              let locsL : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 j, .i64 0, .i64 1,
                .i64 (UInt64.ofNat B.size), .i64 l6', .i64 l7', .i64 l8']
              have hloc4_L : locsL[4]? = some (.i64 1) := rfl
              have hstepBP : evalInstrs mod oracle wf 1 [0, 1] [.local_get 4, .global_set Lyt.gBufPhase] [] locsL stL =
                  .normal [] locsL stP := by
                rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4_L]
                rw [evalInstrs_singleton, evalInstr_global_set_i64 hm oracle wf 1 [0, 1] [] locsL stL hgbpLt hbpL0]
              have hrelP : MemRel tab Lyt false mL stP := {
                memsSize := hrelL.memsSize
                globsSize := by simp [stP, hrelL.globsSize]
                statusVal := by dsimp [stP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gStatus, WasmLayout.gBufPhase, WasmLayout.gSolLen])]; exact hrelL.statusVal
                frozenROVal := by dsimp [stP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gFrozenRO, WasmLayout.gBufPhase, WasmLayout.gSolLen])]; exact hrelL.frozenROVal
                errcodeTy := by dsimp [stP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gErrcode, WasmLayout.gBufPhase, WasmLayout.gSolLen])]; exact hrelL.errcodeTy
                fuelTy := by dsimp [stP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gFuel, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)]; exact hrelL.fuelTy
                resTy := fun k hk => by dsimp [stP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gRes, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)]; exact hrelL.resTy k hk
                globsRel := fun g hg => by dsimp [stP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gVar, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)]; exact hrelL.globsRel g hg
                arr8Rel := fun a ha => by
                  have := tab.pos8_lt ha
                  obtain ⟨l, mem, hgl, hgm, ha8⟩ := hrelL.arr8Rel a ha
                  refine ⟨l, mem, ?_, hgm, ha8⟩
                  dsimp [stP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gLen, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)]; exact hgl
                arr64Rel := fun s hs => by
                  have ⟨_, _⟩ := tab.pos64_lt hs
                  obtain ⟨l, mem, hgl, hgm, ha64⟩ := hrelL.arr64Rel s hs
                  refine ⟨l, mem, ?_, hgm, ha64⟩
                  dsimp [stP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gLen, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)]; exact hgl
                romRel := hrelL.romRel
                extraGlobsTy := ⟨
                  by dsimp [stP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gSolLen, WasmLayout.gBufPhase])]; exact hrelL.extraGlobsTy.1,
                  by dsimp [stP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gBufLen, WasmLayout.gBufPhase, WasmLayout.gSolLen])]; exact hrelL.extraGlobsTy.2.1,
                  ⟨1, Array.getElem?_set_self hltBP⟩⟩
                trampWf := hrelL.trampWf.of_setGlob_lt hltBP _ (by simp [WasmLayout.gBufPhase, WasmLayout.gFP])
              }
              obtain ⟨stF, hevF, hrelF, hBufF, hbpF⟩ := hFinish false mL stP l6' l7' l8' hrelP hBufL (Array.getElem?_set_self hltBP)
                (fun a _ => by simp [L.Mem.arr8, hbyL, freshWorkerMem])
                (fun i hi => by simpa using hfrzL i hi)
                (fun a ha => by
                  have haNotF := hcfg.ownedDisj a ha
                  simp only [L.Mem.arr64, hothL a haNotF, hrEq])
                (fun s _ hsF hsO => by
                  simp [L.Mem.arr64, hothL s hsF, freshWorkerMem, List.contains_eq_mem, hsO])
                (fun g _ _ _ => by simp [hglL, hrEq])
              refine ⟨stF, locsL, Or.inr (Or.inr (Or.inr ⟨?_, hrelF, hBufF, hbpF⟩))⟩
              rw [hsplitM, evalInstrs_append, evalInstrs_append, hstep1]; dsimp only []
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hbpO]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4_1]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, show ((0 : UInt64) != 1) = true by decide, boolToI32_true]
              rw [evalInstrs_singleton, evalInstr_if_empty_true, evalInstrs_append, evalInstrs_append, hstep2pre]
              dsimp only []; rw [hevL]; dsimp only []; rw [hstepBP]; dsimp only []
              exact hevF
        -- Dispatch on `hMid`
        obtain ⟨stMid, locsMid, hM⟩ := hMid
        rcases hM with heM | htM | ⟨hretM, hstM⟩ | ⟨hevM, hrelM, hBufM, hbpM⟩
        · rw [heM] at hcall; cases hcall
        · rw [htM] at hcall; cases hcall
        · rw [hretM] at hcall; dsimp only [] at hcall
          have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
          exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hstM h (by decide)),
                 fun h2 => absurd h2 (fun h => status_ne_of_eq hstM h (by decide))⟩
        · rw [hevM] at hcall; dsimp only [] at hcall
          -- Now run `emitRunCheck 2` with `frozenRO = true`!
          have hRunEq : mPre.setG cfg.modeGlob 2 = bufMemCfg cfg B r j := by
            simp only [mPre, L.Mem.setG, bufMemCfg]
            congr 1; funext g
            by_cases hgm : g = cfg.modeGlob
            · subst hgm
              have hneP : cfg.modeGlob ≠ cfg.ploGlob := hcfg.modeNePlo
              have hneQ : cfg.modeGlob ≠ cfg.phiGlob := hcfg.modeNePhi
              simp [hneP, hneQ]
            · simp [hgm]
          rcases evalInstrs_emitRunCheck hpm hcfg oracle wf 1 [1] hget hlook hnp 2 _ locsMid stMid hrelM with
            he2 | ht2 | ⟨stM2, hevM2, hpostM2⟩
          · rw [he2] at hcall; cases hcall
          · rw [ht2] at hcall; cases hcall
          · rw [hevM2] at hcall; dsimp only [] at hcall
            rcases hpostM2 with hs1 | ⟨hs2, e2, k2, herr2, hrun2, hne2, hcode2⟩ | ⟨hs0, rs₂, r', hrun2, hrel2, hfr2, hres2⟩
            · rw [evalInstrs_emitCheckStatusRet_exhausted mod oracle wf [1] locsMid stM2 hs1] at hcall
              dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
              exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs1 h (by decide)),
                     fun h2 => absurd h2 (fun h => status_ne_of_eq hs1 h (by decide))⟩
            · rw [evalInstrs_emitCheckStatusRet_abort mod oracle wf [1] locsMid stM2 hs2 herr2] at hcall
              dsimp only [] at hcall
              have ⟨hkEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hkEq; subst hstEq
              rw [hRunEq] at hrun2
              exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq hs2 h (by decide)),
                     fun _ => ⟨herr2, e2, hrun2, hne2, hcode2⟩⟩
            · rw [evalInstrs_emitCheckStatusRet_ok mod oracle wf [1] locsMid stM2 hs0] at hcall
              dsimp only [] at hcall
              have hr2Get : stM2.globals[Lyt.gRes 0]? = some (.i64 (rs₂.headD 0)) :=
                gRes0_headD (by rw [hm.nresEq]; exact hnres) hres2
              rw [evalInstrs_singleton] at hcall
              simp only [evalInstr, stepInstr, hr2Get] at hcall
              have ⟨hrEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hrEq; subst hstEq
              rw [hRunEq] at hrun2 hfr2
              have hFrzKept : ∀ i (hi : i < cfg.frozenIds.length), r'.arr64 cfg.frozenIds[i] = bufImgCfg B i := by
                intro i hi
                have haDom := hcfg.frozenDom cfg.frozenIds[i] (List.getElem_mem hi)
                have hfw : wordIdx tab cfg.frozenIds[i] ∈ Lyt.frozenW := by
                  show wordIdx tab cfg.frozenIds[i] ∈ cfg.frozenIds.map (fun a => wordIdx tab a)
                  exact List.mem_map.mpr ⟨cfg.frozenIds[i], List.getElem_mem hi, rfl⟩
                have hkept := (hfr2.frozenKept rfl).2 cfg.frozenIds[i] haDom hfw
                have hidxOf : cfg.frozenIds.idxOf? cfg.frozenIds[i] = some i :=
                  List.idxOf?_eq_some_iff.mpr ⟨hi, rfl, fun k hk hkeq =>
                    List.pairwise_iff_getElem.mp hcfg.frozenNodup k i (by omega) hi hk hkeq⟩
                simpa [bufMemCfg, L.Mem.arr64, hidxOf] using hkept
              have hInv' : WorkerInv tab Lyt cfg B r' true stM2 := {
                bufRel := ⟨bufMem, by rw [hfr2.extraMemsEq.2.2]; exact hBufM, hBufRel⟩
                state := by
                  simp only [↓reduceIte]
                  refine ⟨hrel2, by rw [hfr2.extraGlobsEq.2.2]; exact hbpM, ?_, hFrzKept, ?_⟩
                  · intro a ha
                    have hp8 := tab.pos8_lt ha
                    obtain ⟨l2, _, hgl2, _, ha8_2⟩ := hrel2.arr8Rel a ha
                    obtain ⟨l1, _, hgl1, _, ha8_1⟩ := hrelM.arr8Rel a ha
                    have hle := hfr2.lensEq (tab.pos8 a) (by omega)
                    rw [hgl2, hgl1] at hle; have h2 : l2 = l1 := Val.i64.inj (Option.some.inj hle)
                    have hsz0 : (r'.arr8 a).size = 0 := by
                      have h3 : (UInt64.ofNat (r'.arr8 a).size).toNat = 0 := by
                        rw [← ha8_2.lenEq, h2, ha8_1.lenEq]; simp [mPre, L.Mem.setG, bufMemCfg, L.Mem.arr8]
                      have := ha8_2.lenLt; have : maxByteLen = 2 ^ 34 := rfl
                      rwa [u64_ofNat_toNat_of_lt (by omega)] at h3
                    exact Array.eq_empty_of_size_eq_zero hsz0
                  · intro s hs hsF hsO
                    have ⟨_, hlt⟩ := tab.pos64_lt hs
                    obtain ⟨l2, _, hgl2, _, ha64_2⟩ := hrel2.arr64Rel s hs
                    obtain ⟨l1, _, hgl1, _, ha64_1⟩ := hrelM.arr64Rel s hs
                    have hle := hfr2.lensEq (tab.pos64 s) (by omega)
                    rw [hgl2, hgl1] at hle; have h2 : l2 = l1 := Val.i64.inj (Option.some.inj hle)
                    have hidxNone : cfg.frozenIds.idxOf? s = none := List.idxOf?_eq_none_iff.mpr hsF
                    have hsz0 : (r'.arr64 s).size = 0 := by
                      have h3 : (UInt64.ofNat (r'.arr64 s).size).toNat = 0 := by
                        rw [← ha64_2.lenEq, h2, ha64_1.lenEq]
                        simp [mPre, L.Mem.setG, bufMemCfg, L.Mem.arr64, hidxNone, List.contains_eq_mem, hsO]
                      have := ha64_2.lenLt
                      rwa [u64_ofNat_toNat_of_lt (by omega)] at h3
                    exact Array.eq_empty_of_size_eq_zero hsz0
              }
              exact ⟨fun _ => ⟨rs₂, r', hrun2, rfl, hFrzKept, hInv'⟩,
                     fun h2 => absurd h2 (fun h => status_ne_of_eq hs0 h (by decide))⟩

/-! ## Multi-call worker execution chains for pooled parallel threads -/

/-- One Wasm worker instance executing a list of job indices `js` sequentially via `ca_check_b`,
    returning `acceptVal` with `status = 0` on every job. -/
inductive WasmWorkerRuns (mod : Module) (Lyt : WasmLayout) (B : Array L.Word)
    (acceptVal : UInt64) : List UInt64 → Store → Prop
  | nil (st : Store) : WasmWorkerRuns mod Lyt B acceptVal [] st
  | cons (j : UInt64) (js : List UInt64) (oracle : GrowOracle) (wf : Nat) (st st' : Store) :
      invokeExport mod oracle wf "ca_check_b" [.i64 (UInt64.ofNat B.size), .i64 j] st =
        .ok [.i64 acceptVal] st' →
      st'.globals[Lyt.gStatus]? = some (.i32 0) →
      WasmWorkerRuns mod Lyt B acceptVal js st' →
      WasmWorkerRuns mod Lyt B acceptVal (j :: js) st

/-- One Wasm worker instance succeeding on `pre` and then aborting on job `j` with error code `k`. -/
inductive WasmWorkerFails (mod : Module) (Lyt : WasmLayout) (B : Array L.Word)
    (acceptVal : UInt64) : List UInt64 → UInt64 → UInt64 → Store → Prop
  | here (j k : UInt64) (oracle : GrowOracle) (wf : Nat) (st st' : Store) :
      invokeExport mod oracle wf "ca_check_b" [.i64 (UInt64.ofNat B.size), .i64 j] st =
        .ok [.i64 k] st' →
      st'.globals[Lyt.gStatus]? = some (.i32 2) →
      WasmWorkerFails mod Lyt B acceptVal [] j k st
  | step (j0 : UInt64) (pre : List UInt64) (j k : UInt64) (oracle : GrowOracle) (wf : Nat) (st st' : Store) :
      invokeExport mod oracle wf "ca_check_b" [.i64 (UInt64.ofNat B.size), .i64 j0] st =
        .ok [.i64 acceptVal] st' →
      st'.globals[Lyt.gStatus]? = some (.i32 0) →
      WasmWorkerFails mod Lyt B acceptVal pre j k st' →
      WasmWorkerFails mod Lyt B acceptVal (j0 :: pre) j k st

/-- Inductive simulation of `WasmWorkerRuns`: every job in `js` succeeds under `L.run`
    carrying the persistent worker memory `r` across calls. -/
theorem wasmWorkerRuns_sim {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (hnres : 0 < tab.nres) {B : Array L.Word} {acceptVal : UInt64}
    (hB5 : B.getD 5 0 = 0) :
    ∀ {js : List UInt64} {r : L.Mem} {loaded : Bool} {st : Store},
      WorkerInv tab (driverLayout tab p cfg) cfg B r loaded st →
      WasmWorkerRuns (compileCheckerModule tab fnTree p cfg) (driverLayout tab p cfg) B acceptVal js st →
      ∃ r',
        (∀ (P : List UInt64 → L.Mem → L.Mem → Prop),
          (∀ m, P [] m m) →
          (∀ j js m m' m'' rs,
            L.run p (L.abiFuel - 1) cfg.checkFn [] (bufMemCfg cfg B m j) = .ok (rs, m') →
            rs.headD 0 = acceptVal →
            (∀ i (hi : i < cfg.frozenIds.length), m'.arr64 cfg.frozenIds[i] = bufImgCfg B i) →
            P js m' m'' → P (j :: js) m m'') →
          P js r r') := by
  intro js r loaded st hinv hruns
  induction hruns generalizing r loaded with
  | nil st => exact ⟨r, fun P hnil _ => hnil r⟩
  | cons j js oracle wf st st' hcall hs0 _ ih =>
    obtain ⟨rs, r1, hrun1, hres1, hfrz1, hinv1⟩ :=
      (evalCall_caCheckB hp hcfg hnres oracle wf B r loaded j st st' acceptVal hinv hB5 hcall).1 hs0
    obtain ⟨r', hP⟩ := ih hinv1
    exact ⟨r', fun P hnil hcons => hcons j js r r1 r' rs hrun1 hres1 hfrz1 (hP P hnil hcons)⟩

/-- Inductive simulation of `WasmWorkerFails`: all jobs in `pre` succeed and the final job `j`
    aborts with non-`outOfFuel` error code `k`. -/
theorem wasmWorkerFails_sim {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (hnres : 0 < tab.nres) {B : Array L.Word} {acceptVal : UInt64}
    (hB5 : B.getD 5 0 = 0) :
    ∀ {pre : List UInt64} {j k : UInt64} {r : L.Mem} {loaded : Bool} {st : Store},
      WorkerInv tab (driverLayout tab p cfg) cfg B r loaded st →
      WasmWorkerFails (compileCheckerModule tab fnTree p cfg) (driverLayout tab p cfg) B acceptVal pre j k st →
      ∀ (P : List UInt64 → L.Mem → Prop),
        (∀ m e,
          L.run p (L.abiFuel - 1) cfg.checkFn [] (bufMemCfg cfg B m j) = .error e →
          e ≠ .outOfFuel → e.code = k → P [] m) →
        (∀ j0 js m m' rs,
          L.run p (L.abiFuel - 1) cfg.checkFn [] (bufMemCfg cfg B m j0) = .ok (rs, m') →
          rs.headD 0 = acceptVal →
          (∀ i (hi : i < cfg.frozenIds.length), m'.arr64 cfg.frozenIds[i] = bufImgCfg B i) →
          P js m' → P (j0 :: js) m) →
        P pre r := by
  intro pre j k r loaded st hinv hfail
  induction hfail generalizing r loaded with
  | here j k oracle wf st st' hcall hs2 =>
    intro P hbase _
    obtain ⟨_, e, hrun, hne, hcode⟩ :=
      (evalCall_caCheckB hp hcfg hnres oracle wf B r loaded j st st' k hinv hB5 hcall).2 hs2
    exact hbase r e hrun hne hcode
  | step j0 pre j k oracle wf st st' hcall hs0 _ ih =>
    intro P hbase hstep
    obtain ⟨rs, r1, hrun1, hres1, hfrz1, hinv1⟩ :=
      (evalCall_caCheckB hp hcfg hnres oracle wf B r loaded j0 st st' acceptVal hinv hB5 hcall).1 hs0
    exact hstep j0 pre r r1 rs hrun1 hres1 hfrz1 (ih hinv1 P hbase hstep)

end ConAguaWasm.Compiler
