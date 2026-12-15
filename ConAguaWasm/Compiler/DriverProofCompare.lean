import ConAguaWasm.Compiler.DriverProof

/-!
# Verified Driver Simulation for Parallel `--compare` (`ca_start_ac` and 2-Phase `ca_check_b`)

Proves end-to-end backward simulation for the parallel `--compare` protocol:
1. `evalCall_caStartAC`: Phase A (`ca_start_ac`) running mode `4` (challenge) →
   `copyInFromSol` → mode `5` (solution) → mode `7` (challenge index + 2-phase freeze
   buffer `B` in `OUT`) → overflow guard `kS + kC < 2^63` → returning `2^63 + kS + kC`.
2. `WorkerInv2` & `evalCall_caCheckB2`: isolated Phase B worker (`ca_check_b`) over a
   two-phase buffer `B` with header S at word `0` (`kS = B[2]`) and header C at word
   `LC = B[5] ≠ 0` (`BC = B.extract LC B.size`), supporting arbitrary transitions across
   `phase ∈ {0, 1, 2}` (including Phase 1 → Phase 2 reload on the same worker while
   preserving persistent worker memory `r` and enforcing `gFrozenRO = 1` during `check`).

ZERO `sorry`, ZERO `admit`, ZERO custom axioms, ZERO `native_decide`.
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-! ## Small private helpers (mirroring `DriverProof.lean`) -/

private theorem status_ne_of_eq' {st : Store} {Lyt : WasmLayout} {a b : UInt32}
    (h1 : st.globals[Lyt.gStatus]? = some (.i32 a))
    (h2 : st.globals[Lyt.gStatus]? = some (.i32 b))
    (hne : a ≠ b) : False := by
  rw [h1] at h2; cases h2; exact hne rfl

private theorem setStatus1_ne' {st : Store} {Lyt : WasmLayout} {hlt : Lyt.gStatus < st.globals.size}
    {v : UInt32} (h : ({ st with globals := st.globals.set Lyt.gStatus (.i32 1) hlt }).globals[Lyt.gStatus]? = some (.i32 v))
    (hne : (1 : UInt32) ≠ v) : False := by
  rw [Array.getElem?_set_self hlt] at h; cases h; exact hne rfl

private theorem gRes0_headD' {st : Store} {Lyt : WasmLayout} {rs : List L.Word}
    (hnres : 0 < Lyt.nres)
    (hres : ∀ j < Lyt.nres, st.globals[Lyt.gRes j]? = some (.i64 (rs.getD j 0))) :
    st.globals[Lyt.gRes 0]? = some (.i64 (rs.headD 0)) := by
  have h0 := hres 0 hnres
  cases rs with
  | nil => simpa using h0
  | cons x xs => simpa using h0

private theorem loadHostBytes_zero_len' {st st' : Store} {memIdx : Nat} {bs : ByteArray}
    (h0 : st.mems[memIdx]? = some { pages := 0, max := some capPages, is64 := true, data := #[] })
    (hload : loadHostBytes st memIdx bs = some st') :
    bs.size ≤ maxByteLen := by
  unfold loadHostBytes at hload
  have hlt : memIdx < st.mems.size := (Array.getElem?_eq_some_iff.mp h0).1
  have hget : st.mems[memIdx]'hlt = { pages := 0, max := some capPages, is64 := true, data := #[] } :=
    (Array.getElem?_eq_some_iff.mp h0).2
  simp only [hlt, ↓reduceDIte, hget] at hload
  split at hload
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.getD_some, Nat.zero_max] at hcond
    have hps : pageSize = 65536 := rfl
    have hcp : capPages = 262144 := rfl
    have hmb : maxByteLen = 2 ^ 34 := rfl
    rw [hps, hcp] at hcond; rw [hmb]
    omega
  · cases hload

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

private theorem callResult_ok_i64_inj {v1 v2 : UInt64} {st1 st2 : Store}
    (h : CallResult.ok [.i64 v1] st1 = .ok [.i64 v2] st2) : v1 = v2 ∧ st1 = st2 := by
  cases h; exact ⟨rfl, rfl⟩

private theorem evalInstrs_append_normal {mod : Module} {oracle : GrowOracle}
    {wf fnRet : Nat} {lbls : List Nat} {is1 is2 : List Instr}
    {stk stk1 : List Val} {locs locs1 : Array Val} {st st1 : Store}
    (h1 : evalInstrs mod oracle wf fnRet lbls is1 stk locs st = .normal stk1 locs1 st1) :
    evalInstrs mod oracle wf fnRet lbls (is1 ++ is2) stk locs st =
    evalInstrs mod oracle wf fnRet lbls is2 stk1 locs1 st1 := by
  rw [evalInstrs_append, h1]

private theorem evalInstrs_append_ret {mod : Module} {oracle : GrowOracle}
    {wf fnRet : Nat} {lbls : List Nat} {is1 is2 : List Instr}
    {stk : List Val} {locs : Array Val} {st st1 : Store} {vs : List Val}
    (h1 : evalInstrs mod oracle wf fnRet lbls is1 stk locs st = .ret vs st1) :
    evalInstrs mod oracle wf fnRet lbls (is1 ++ is2) stk locs st = .ret vs st1 := by
  rw [evalInstrs_append, h1]

private theorem evalInstrs_append_trap {mod : Module} {oracle : GrowOracle}
    {wf fnRet : Nat} {lbls : List Nat} {is1 is2 : List Instr}
    {stk : List Val} {locs : Array Val} {st : Store}
    (h1 : evalInstrs mod oracle wf fnRet lbls is1 stk locs st = .trap) :
    evalInstrs mod oracle wf fnRet lbls (is1 ++ is2) stk locs st = .trap := by
  rw [evalInstrs_append, h1]

private theorem evalInstrs_append_exhausted {mod : Module} {oracle : GrowOracle}
    {wf fnRet : Nat} {lbls : List Nat} {is1 is2 : List Instr}
    {stk : List Val} {locs : Array Val} {st : Store}
    (h1 : evalInstrs mod oracle wf fnRet lbls is1 stk locs st = .exhausted) :
    evalInstrs mod oracle wf fnRet lbls (is1 ++ is2) stk locs st = .exhausted := by
  rw [evalInstrs_append, h1]

private theorem evalInstrs_setOwnedLens' {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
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
      evalInstrs_setOwnedLens' hm oracle fuel fnRet lbls locs xs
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

/-! ## `evalCall_caStartAC`: Parallel `--compare` Phase A (`ca_start_ac`) -/

private theorem u64_add_lt_highBit {r5 r7 : UInt64}
    (_hge5 : highBit.toNat ≤ r5.toNat) (hge7 : highBit.toNat ≤ r7.toNat)
    (hovf : ¬ (highBit - (r7 - highBit) ≤ r5 - highBit)) :
    (r5 - highBit).toNat + (r7 - highBit).toNat < 2 ^ 63 := by
  have hhb : highBit.toNat = 2 ^ 63 := by decide
  have hkC_le : (r7 - highBit).toNat ≤ highBit.toNat := by
    have := UInt64.toNat_lt r7
    have hsub := u64_sub_toNat_of_le hge7
    omega
  have hsubHC : (highBit - (r7 - highBit)).toNat = highBit.toNat - (r7 - highBit).toNat :=
    u64_sub_toNat_of_le hkC_le
  have hlt : (r5 - highBit).toNat < (highBit - (r7 - highBit)).toNat := by
    have := mt UInt64.le_iff_toNat_le.mpr hovf; omega
  omega

set_option maxHeartbeats 800000 in
theorem evalCall_caStartAC {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (hnres : 1 ≤ tab.nres)
    (oracle : GrowOracle) (fuel : Nat) (bC bS pb : ByteArray) (st0 st1 st2 st3 st' : Store) (res : L.Word)
    (hinst : instantiate (compileCheckerModule tab fnTree p cfg) = some st0)
    (hloadC : loadHostBytes st0 ((driverLayout tab p cfg).memByte (tab.pos8 cfg.inArr)) bC = some st1)
    (hloadS : loadHostBytes st1 (driverLayout tab p cfg).memSol bS = some st2)
    (hloadPb : loadHostBytes st2 ((driverLayout tab p cfg).memByte (tab.pos8 cfg.pbArr)) pb = some st3)
    (hcall : invokeExport (compileCheckerModule tab fnTree p cfg) oracle fuel "ca_start_ac"
      [.i64 (UInt64.ofNat bC.size), .i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat pb.size)] st3 = .ok [.i64 res] st') :
    let Lyt := driverLayout tab p cfg
    let run := fun m => L.run p (L.abiFuel - 1) cfg.checkFn [] m
    let m4_0 := (loadMemCfg cfg bC pb (fun _ => capWords)).setG cfg.modeGlob 4
    bC.size ≤ maxByteLen ∧ bS.size ≤ maxByteLen ∧ pb.size ≤ maxByteLen ∧
    (st'.globals[Lyt.gStatus]? = some (.i32 0) →
      ∃ rs4 m4 rs5 m5 rs7 m7,
        run m4_0 = .ok (rs4, m4) ∧ highBit.toNat ≤ (rs4.headD 0).toNat ∧
        run ((cmpInCfg cfg m4 bS).setG cfg.modeGlob 5) = .ok (rs5, m5) ∧ highBit.toNat ≤ (rs5.headD 0).toNat ∧
        run (m5.setG cfg.modeGlob 7) = .ok (rs7, m7) ∧ highBit.toNat ≤ (rs7.headD 0).toNat ∧
        (rs5.headD 0 - highBit).toNat + (rs7.headD 0 - highBit).toNat < 2 ^ 63 ∧
        res = highBit + (rs5.headD 0 - highBit) + (rs7.headD 0 - highBit) ∧
        (∀ s, tab.dom64 s = true → (m7.arr64 s).size = capWords) ∧
        MemRel tab Lyt false m7 st') ∧
    (st'.globals[Lyt.gStatus]? = some (.i32 2) →
      st'.globals[Lyt.gErrcode]? = some (.i64 res) ∧
      ((∃ e, run m4_0 = .error e ∧ e ≠ .outOfFuel ∧ e.code = res) ∨
       (∃ rs4 m4, run m4_0 = .ok (rs4, m4) ∧ highBit.toNat ≤ (rs4.headD 0).toNat ∧
         ((∃ e, run ((cmpInCfg cfg m4 bS).setG cfg.modeGlob 5) = .error e ∧ e ≠ .outOfFuel ∧ e.code = res) ∨
          (∃ rs5 m5, run ((cmpInCfg cfg m4 bS).setG cfg.modeGlob 5) = .ok (rs5, m5) ∧ highBit.toNat ≤ (rs5.headD 0).toNat ∧
            ∃ e, run (m5.setG cfg.modeGlob 7) = .error e ∧ e ≠ .outOfFuel ∧ e.code = res))))) := by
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
  have hbCLen := loadHostBytes_zero_len' (hspec0.arrMems (tab.pos8 cfg.inArr) (by omega)) hloadC
  obtain ⟨st1', inMem, hloadC', hmsz1, hgl1, hInGet1, hOth1, _, _, hInPg1, hInFit1, hInA8⟩ :=
    loadHostBytes_spec (hspec0.arrMems (tab.pos8 cfg.inArr) (by omega))
      ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩ rfl rfl (Nat.zero_le _) hbCLen
  rw [hloadC'] at hloadC; cases hloadC
  have hSol0 : st1.mems[Lyt.memSol]? = some { pages := 0, max := some capPages, is64 := true, data := #[] } := by
    rw [hOth1 _ (by simp [WasmLayout.memSol]; omega)]; exact hspec0.solMem
  have hbSLen := loadHostBytes_zero_len' hSol0 hloadS
  obtain ⟨st2', solMem, hloadS', hmsz2, hgl2, hSolGet2, hOth2, _, _, hSolPg2, hSolFit2, hSolA8⟩ :=
    loadHostBytes_spec hSol0 ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩ rfl rfl (Nat.zero_le _) hbSLen
  rw [hloadS'] at hloadS; cases hloadS
  have hPb0 : st2.mems[tab.pos8 cfg.pbArr]? = some { pages := 0, max := some capPages, is64 := true, data := #[] } := by
    rw [hOth2 _ (by simp [WasmLayout.memSol]; omega), hOth1 _ (by omega)]
    exact hspec0.arrMems (tab.pos8 cfg.pbArr) (by omega)
  have hpbLen := loadHostBytes_zero_len' hPb0 hloadPb
  obtain ⟨st3', pbMem, hloadPb', hmsz3, hgl3, hPbGet3, hOth3, _, _, hPbPg3, hPbFit3, hPbA8⟩ :=
    loadHostBytes_spec hPb0 ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩ rfl rfl (Nat.zero_le _) hpbLen
  rw [hloadPb'] at hloadPb; cases hloadPb
  refine ⟨hbCLen, hbSLen, hpbLen, ?_⟩
  simp only [invokeExport, findExportFunc_caStartAC] at hcall
  cases fuel with
  | zero => simp [evalCall] at hcall
  | succ wf =>
    have hfnGet := mod_fnCaStartAC tab fnTree p cfg hfind
    have hty : mod.types[(Driver.mkFnCaStartAC tab Lyt cfg checkIdx).typeIdx]? =
        some { params := [.i64, .i64, .i64], results := [.i64] } := by
      rw [hm.typesEq]; exact typeSection_tyI64I64I64ToI64 Lyt
    rw [evalCall_i64_body mod oracle wf Lyt.fnCaStartAC _ _ _ st3 hfnGet hty rfl] at hcall
    let locs0 : Array Val := #[.i64 (UInt64.ofNat bC.size), .i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat pb.size), .i64 0, .i64 0]
    have hlocsEq : (([Val.i64 (UInt64.ofNat bC.size), Val.i64 (UInt64.ofNat bS.size), Val.i64 (UInt64.ofNat pb.size)] ++
        (Driver.mkFnCaStartAC tab Lyt cfg checkIdx).flatLocals.map ValType.defaultVal).toArray : Array Val) = locs0 := rfl
    rw [hlocsEq] at hcall
    simp only [Driver.mkFnCaStartAC, List.append_assoc] at hcall
    have hSolGet3 : st3.mems[Lyt.memSol]? = some solMem := by
      rw [hOth3 _ (by simp [WasmLayout.memSol]; omega)]; exact hSolGet2
    rw [evalInstrs_append_normal
      (evalInstrs_emitCheckHostByteBuf_ok Lyt mod oracle wf [1] Lyt.memSol 1 bS.size solMem locs0 st3
        rfl hSolGet3 hSolA8.is64 hbSLen hSolPg2 hSolFit2)] at hcall
    obtain ⟨stInit, hevInit, hInitMems, hrelInit⟩ :=
      evalInstrs_emitInitLoadMem hm hcfg oracle wf [1] 0 2 bC pb locs0 st3 rfl rfl
        (by rw [hmsz3, hmsz2, hmsz1, hspec0.memsSize]) (by rw [hgl3, hgl2, hgl1, hspec0.globsSize])
        ⟨inMem, by rw [hOth3 _ (by simp [WasmLayout.memByte]; omega), hOth2 _ (by simp [WasmLayout.memByte, WasmLayout.memSol]; omega)]; exact hInGet1,
          hInPg1, hInFit1, hInA8⟩
        ⟨pbMem, hPbGet3, hPbPg3, hPbFit3, hPbA8⟩
        (fun q hq h1 h2 => by
          rw [hOth3 _ (by omega), hOth2 _ (by simp [WasmLayout.memSol]; omega), hOth1 _ (by omega)]
          exact hspec0.arrMems q hq)
        (by rw [hOth3 _ (by simp [WasmLayout.memRom]; omega),
                hOth2 _ (by simp [WasmLayout.memSol, WasmLayout.memRom]),
                hOth1 _ (by simp [WasmLayout.memRom]; omega)]; exact hspec0.romRel)
        (by rw [hgl3, hgl2, hgl1]; exact hspec0.g0) (by rw [hgl3, hgl2, hgl1]; exact hspec0.g1)
        (fun i hi1 hi2 => by rw [hgl3, hgl2, hgl1]; exact hspec0.gI64 i hi1 hi2)
        (loadHostBytes_trampWf hloadPb' (by simp [WasmLayout.memStack]; omega)
          (loadHostBytes_trampWf hloadS' (by simp [WasmLayout.memSol, WasmLayout.memStack])
            (loadHostBytes_trampWf hloadC' (by simp [WasmLayout.memStack]; omega) hspec0.trampWf)))
    rw [evalInstrs_append_normal hevInit] at hcall
    have hSzOfFrame : ∀ {mA mA' mB : L.Mem} {stA stB : Store},
        MemRel tab Lyt false mA stA → MemRel tab Lyt false mB stB →
        LFrame tab Lyt false mA' mB stA stB →
        (∀ s, tab.dom64 s = true → (mA.arr64 s).size = capWords) →
        (∀ s, tab.dom64 s = true → (mB.arr64 s).size = capWords) := by
      intro mA mA' mB stA stB hA hB hF hSzA s hs
      obtain ⟨lA, _, hglA, _, haA⟩ := hA.arr64Rel s hs
      obtain ⟨lB, _, hglB, _, haB⟩ := hB.arr64Rel s hs
      have hpos := tab.pos64_lt hs
      have heq := hF.lensEq (tab.pos64 s) (by omega)
      rw [hglB, hglA] at heq
      have h2 : lB = lA := Val.i64.inj (Option.some.inj heq)
      have := haB.lenLt; have hcap : capWords = 2 ^ 31 := rfl
      have h3 : (UInt64.ofNat (mB.arr64 s).size).toNat = (UInt64.ofNat capWords).toNat := by
        rw [← haB.lenEq, h2, haA.lenEq, hSzA s hs]
      rw [u64_ofNat_toNat_of_lt (by omega), u64_ofNat_toNat_of_lt (by omega)] at h3; exact h3
    -- Mode 4
    rcases evalInstrs_emitRunCheck hpm hcfg oracle wf 1 [1] hget hlook hnp 4 _ locs0 stInit hrelInit with
      he | ht | ⟨stM4, hevM4, hpostM4⟩
    · rw [evalInstrs_append_exhausted he] at hcall; cases hcall
    · rw [evalInstrs_append_trap ht] at hcall; cases hcall
    · rw [evalInstrs_append_normal hevM4] at hcall
      rcases hpostM4 with hs1 | ⟨hs2, e4, k4, herr4, hrun4, hne4, hcode4⟩ | ⟨hs0, rs4, m4, hrun4, hrel4, hfr4, hres4⟩
      · rw [evalInstrs_append_ret (evalInstrs_emitCheckStatusRet_exhausted mod oracle wf [1] locs0 stM4 hs1)] at hcall
        dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
        exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq' hs1 h (by decide)),
               fun h2 => absurd h2 (fun h => status_ne_of_eq' hs1 h (by decide))⟩
      · rw [evalInstrs_append_ret (evalInstrs_emitCheckStatusRet_abort mod oracle wf [1] locs0 stM4 hs2 herr4)] at hcall
        dsimp only [] at hcall; have ⟨hkEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hkEq; subst hstEq
        exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq' hs2 h (by decide)),
               fun _ => ⟨herr4, Or.inl ⟨e4, hrun4, hne4, hcode4⟩⟩⟩
      · rw [evalInstrs_append_normal (evalInstrs_emitCheckStatusRet_ok mod oracle wf [1] locs0 stM4 hs0)] at hcall
        have hSz4 : ∀ s, tab.dom64 s = true → (m4.arr64 s).size = capWords :=
          hSzOfFrame hrelInit hrel4 hfr4 (fun _ _ => by simp [loadMemCfg, L.Mem.arr64])
        have hr4Get : stM4.globals[Lyt.gRes 0]? = some (.i64 (rs4.headD 0)) :=
          gRes0_headD' (by rw [hm.nresEq]; exact hnres) hres4
        have hchk4 : evalInstrs mod oracle wf 1 [1] [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u] [] locs0 stM4 =
            .normal [.i32 (if decide (rs4.headD 0 < highBit) then 1 else 0)] locs0 stM4 := by
          simp [evalInstrs, stepInstrs, stepInstr, hr4Get, boolToI32]
        by_cases hlt4 : rs4.headD 0 < highBit
        · have hdec4 : evalInstrs mod oracle wf 1 [1]
              [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
               .if_ .empty (Driver.emitDeclineRet Lyt) [], .local_get 1, .call Lyt.fnCopyInFromSol] [] locs0 stM4 =
              .ret [.i64 0] { stM4 with globals := stM4.globals.set Lyt.gStatus (.i32 1) (Array.getElem?_eq_some_iff.mp hrel4.statusVal).1 } := by
            have hs4Split : ([.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
                .if_ .empty (Driver.emitDeclineRet Lyt) [], .local_get 1, .call Lyt.fnCopyInFromSol] : List Instr) =
                [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u] ++
                [.if_ .empty (Driver.emitDeclineRet Lyt) [], .local_get 1, .call Lyt.fnCopyInFromSol] := rfl
            rw [hs4Split, evalInstrs_append_normal hchk4, evalInstrs_cons]
            simp only [hlt4, decide_true, ↓reduceIte, evalInstr_if_empty_true]
            rw [evalInstrs_emitDeclineRet hm oracle wf (0 :: [1]) locs0 stM4 hrel4.globsSize hrel4.statusVal]
          rw [evalInstrs_append_ret hdec4] at hcall
          dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
          exact ⟨fun h0 => False.elim (setStatus1_ne' h0 (by decide)), fun h2 => False.elim (setStatus1_ne' h2 (by decide))⟩
        · have hge4 : highBit.toNat ≤ (rs4.headD 0).toNat := by
            have := mt UInt64.lt_iff_toNat_lt.mpr hlt4; omega
          have hloc1_0 : locs0[1]? = some (.i64 (UInt64.ofNat bS.size)) := rfl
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
          have hSolM4 : stM4.mems[Lyt.memSol]? = some solMem := by
            rw [hfr4.extraMemsEq.2.1, hInitMems]; exact hSolGet3
          have hstep4Tail : evalInstrs mod oracle wf 1 [1]
              [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
               .if_ .empty (Driver.emitDeclineRet Lyt) [], .local_get 1, .call Lyt.fnCopyInFromSol] [] locs0 stM4 =
              match evalCall mod oracle wf Lyt.fnCopyInFromSol [.i64 (UInt64.ofNat bS.size)] stM4 with
              | .ok res st' => .normal res.reverse locs0 st'
              | .trap => .trap | .exhausted => .exhausted := by
            have hs4Split : ([.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
                .if_ .empty (Driver.emitDeclineRet Lyt) [], .local_get 1, .call Lyt.fnCopyInFromSol] : List Instr) =
                [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u] ++
                [.if_ .empty (Driver.emitDeclineRet Lyt) [], .local_get 1, .call Lyt.fnCopyInFromSol] := rfl
            rw [hs4Split, evalInstrs_append_normal hchk4, evalInstrs_cons]
            simp only [hlt4, decide_false, Bool.false_eq_true, ↓reduceIte, evalInstr_if_empty_false, evalInstrs_nil]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc1_0]
            rw [evalInstrs_singleton, hcopyStep]
          rcases evalCall_fnCopyInFromSol hp hcfg oracle wf bS m4 stM4 hrel4 ⟨solMem, hSolM4, hSolA8⟩ with
            he | ht | ⟨stC4, hcopyOk, hrelC4, _, _⟩
          · rw [he] at hstep4Tail; rw [evalInstrs_append_exhausted hstep4Tail] at hcall; cases hcall
          · rw [ht] at hstep4Tail; rw [evalInstrs_append_trap hstep4Tail] at hcall; cases hcall
          · rw [hcopyOk] at hstep4Tail; dsimp only [List.reverse_nil] at hstep4Tail
            rw [evalInstrs_append_normal hstep4Tail] at hcall
            -- Mode 5
            rcases evalInstrs_emitRunCheck hpm hcfg oracle wf 1 [1] hget hlook hnp 5 _ locs0 stC4 hrelC4 with
              he | ht | ⟨stM5, hevM5, hpostM5⟩
            · rw [evalInstrs_append_exhausted he] at hcall; cases hcall
            · rw [evalInstrs_append_trap ht] at hcall; cases hcall
            · rw [evalInstrs_append_normal hevM5] at hcall
              rcases hpostM5 with hs1 | ⟨hs2, e5, k5, herr5, hrun5, hne5, hcode5⟩ | ⟨hs0, rs5, m5, hrun5, hrel5, hfr5, hres5⟩
              · rw [evalInstrs_append_ret (evalInstrs_emitCheckStatusRet_exhausted mod oracle wf [1] locs0 stM5 hs1)] at hcall
                dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
                exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq' hs1 h (by decide)),
                       fun h2 => absurd h2 (fun h => status_ne_of_eq' hs1 h (by decide))⟩
              · rw [evalInstrs_append_ret (evalInstrs_emitCheckStatusRet_abort mod oracle wf [1] locs0 stM5 hs2 herr5)] at hcall
                dsimp only [] at hcall; have ⟨hkEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hkEq; subst hstEq
                exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq' hs2 h (by decide)),
                       fun _ => ⟨herr5, Or.inr ⟨rs4, m4, hrun4, hge4, Or.inl ⟨e5, hrun5, hne5, hcode5⟩⟩⟩⟩
              · rw [evalInstrs_append_normal (evalInstrs_emitCheckStatusRet_ok mod oracle wf [1] locs0 stM5 hs0)] at hcall
                have hSz5 : ∀ s, tab.dom64 s = true → (m5.arr64 s).size = capWords :=
                  hSzOfFrame hrelC4 hrel5 hfr5 (fun s hs => by simpa [cmpInCfg, L.Mem.arr64] using hSz4 s hs)
                have hr5Get : stM5.globals[Lyt.gRes 0]? = some (.i64 (rs5.headD 0)) :=
                  gRes0_headD' (by rw [hm.nresEq]; exact hnres) hres5
                have hchk5 : evalInstrs mod oracle wf 1 [1] [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u] [] locs0 stM5 =
                    .normal [.i32 (if decide (rs5.headD 0 < highBit) then 1 else 0)] locs0 stM5 := by
                  simp [evalInstrs, stepInstrs, stepInstr, hr5Get, boolToI32]
                by_cases hlt5 : rs5.headD 0 < highBit
                · have hdec5 : evalInstrs mod oracle wf 1 [1]
                      [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
                       .if_ .empty (Driver.emitDeclineRet Lyt) [],
                       .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 3] [] locs0 stM5 =
                      .ret [.i64 0] { stM5 with globals := stM5.globals.set Lyt.gStatus (.i32 1) (Array.getElem?_eq_some_iff.mp hrel5.statusVal).1 } := by
                    have hs5Split : ([.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
                        .if_ .empty (Driver.emitDeclineRet Lyt) [],
                        .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 3] : List Instr) =
                        [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u] ++
                        [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                         .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 3] := rfl
                    rw [hs5Split, evalInstrs_append_normal hchk5, evalInstrs_cons]
                    simp only [hlt5, decide_true, ↓reduceIte, evalInstr_if_empty_true]
                    rw [evalInstrs_emitDeclineRet hm oracle wf (0 :: [1]) locs0 stM5 hrel5.globsSize hrel5.statusVal]
                  rw [evalInstrs_append_ret hdec5] at hcall
                  dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
                  exact ⟨fun h0 => False.elim (setStatus1_ne' h0 (by decide)), fun h2 => False.elim (setStatus1_ne' h2 (by decide))⟩
                · have hge5 : highBit.toNat ≤ (rs5.headD 0).toNat := by
                    have := mt UInt64.lt_iff_toNat_lt.mpr hlt5; omega
                  let kS := rs5.headD 0 - highBit
                  let locs1 : Array Val := #[.i64 (UInt64.ofNat bC.size), .i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat pb.size), .i64 kS, .i64 0]
                  have hset3 : evalInstrs mod oracle wf 1 [1]
                      [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
                       .if_ .empty (Driver.emitDeclineRet Lyt) [],
                       .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 3] [] locs0 stM5 =
                      .normal [] locs1 stM5 := by
                    have hs5Split : ([.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
                        .if_ .empty (Driver.emitDeclineRet Lyt) [],
                        .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 3] : List Instr) =
                        [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u] ++
                        [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                         .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 3] := rfl
                    have hloc3_0 : locs0[3]? = some (.i64 0) := rfl
                    rw [hs5Split, evalInstrs_append_normal hchk5, evalInstrs_cons]
                    simp only [hlt5, decide_false, Bool.false_eq_true, ↓reduceIte, evalInstr_if_empty_false, evalInstrs_nil]
                    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hr5Get]
                    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                    rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle wf 1 [1] [] locs0 stM5 hloc3_0]
                    rfl
                  rw [evalInstrs_append_normal hset3] at hcall
                  -- Mode 7
                  rcases evalInstrs_emitRunCheck hpm hcfg oracle wf 1 [1] hget hlook hnp 7 _ locs1 stM5 hrel5 with
                    he | ht | ⟨stM7, hevM7, hpostM7⟩
                  · rw [evalInstrs_append_exhausted he] at hcall; cases hcall
                  · rw [evalInstrs_append_trap ht] at hcall; cases hcall
                  · rw [evalInstrs_append_normal hevM7] at hcall
                    rcases hpostM7 with hs1 | ⟨hs2, e7, k7, herr7, hrun7, hne7, hcode7⟩ | ⟨hs0, rs7, m7, hrun7, hrel7, hfr7, hres7⟩
                    · rw [evalInstrs_append_ret (evalInstrs_emitCheckStatusRet_exhausted mod oracle wf [1] locs1 stM7 hs1)] at hcall
                      dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
                      exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq' hs1 h (by decide)),
                             fun h2 => absurd h2 (fun h => status_ne_of_eq' hs1 h (by decide))⟩
                    · rw [evalInstrs_append_ret (evalInstrs_emitCheckStatusRet_abort mod oracle wf [1] locs1 stM7 hs2 herr7)] at hcall
                      dsimp only [] at hcall; have ⟨hkEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hkEq; subst hstEq
                      exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq' hs2 h (by decide)),
                             fun _ => ⟨herr7, Or.inr ⟨rs4, m4, hrun4, hge4, Or.inr ⟨rs5, m5, hrun5, hge5, e7, hrun7, hne7, hcode7⟩⟩⟩⟩
                    · rw [evalInstrs_append_normal (evalInstrs_emitCheckStatusRet_ok mod oracle wf [1] locs1 stM7 hs0)] at hcall
                      have hSz7 : ∀ s, tab.dom64 s = true → (m7.arr64 s).size = capWords :=
                        hSzOfFrame hrel5 hrel7 hfr7 hSz5
                      have hr7Get : stM7.globals[Lyt.gRes 0]? = some (.i64 (rs7.headD 0)) :=
                        gRes0_headD' (by rw [hm.nresEq]; exact hnres) hres7
                      have hchk7 : evalInstrs mod oracle wf 1 [1] [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u] [] locs1 stM7 =
                          .normal [.i32 (if decide (rs7.headD 0 < highBit) then 1 else 0)] locs1 stM7 := by
                        simp [evalInstrs, stepInstrs, stepInstr, hr7Get, boolToI32]
                      have hs7Split : ([.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
                          .if_ .empty (Driver.emitDeclineRet Lyt) [],
                          .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 4,
                          .local_get 3, .i64_const highBit, .local_get 4, .i64_sub, .i64_ge_u,
                          .if_ .empty (Driver.emitDeclineRet Lyt) [],
                          .i64_const highBit, .local_get 3, .i64_add, .local_get 4, .i64_add] : List Instr) =
                          [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u] ++
                          [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                           .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 4,
                           .local_get 3, .i64_const highBit, .local_get 4, .i64_sub, .i64_ge_u,
                           .if_ .empty (Driver.emitDeclineRet Lyt) [],
                           .i64_const highBit, .local_get 3, .i64_add, .local_get 4, .i64_add] := rfl
                      rw [hs7Split, evalInstrs_append_normal hchk7] at hcall
                      by_cases hlt7 : rs7.headD 0 < highBit
                      · have hdec7 : evalInstrs mod oracle wf 1 [1]
                            [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                             .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 4,
                             .local_get 3, .i64_const highBit, .local_get 4, .i64_sub, .i64_ge_u,
                             .if_ .empty (Driver.emitDeclineRet Lyt) [],
                             .i64_const highBit, .local_get 3, .i64_add, .local_get 4, .i64_add]
                            [.i32 (if decide (rs7.headD 0 < highBit) then 1 else 0)] locs1 stM7 =
                            .ret [.i64 0] { stM7 with globals := stM7.globals.set Lyt.gStatus (.i32 1) (Array.getElem?_eq_some_iff.mp hrel7.statusVal).1 } := by
                          rw [evalInstrs_cons]
                          simp only [hlt7, decide_true, ↓reduceIte, evalInstr_if_empty_true]
                          rw [evalInstrs_emitDeclineRet hm oracle wf (0 :: [1]) locs1 stM7 hrel7.globsSize hrel7.statusVal]
                        rw [hdec7] at hcall; dsimp only [] at hcall
                        have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
                        exact ⟨fun h0 => False.elim (setStatus1_ne' h0 (by decide)), fun h2 => False.elim (setStatus1_ne' h2 (by decide))⟩
                      · have hge7 : highBit.toNat ≤ (rs7.headD 0).toNat := by
                          have := mt UInt64.lt_iff_toNat_lt.mpr hlt7; omega
                        let kC := rs7.headD 0 - highBit
                        let locs2 : Array Val := #[.i64 (UInt64.ofNat bC.size), .i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat pb.size), .i64 kS, .i64 kC]
                        have hset4 : evalInstrs mod oracle wf 1 [1]
                            [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                             .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 4,
                             .local_get 3, .i64_const highBit, .local_get 4, .i64_sub, .i64_ge_u]
                            [.i32 (if decide (rs7.headD 0 < highBit) then 1 else 0)] locs1 stM7 =
                            .normal [.i32 (if decide (highBit - kC ≤ kS) then 1 else 0)] locs2 stM7 := by
                          have hloc4_1 : locs1[4]? = some (.i64 0) := rfl
                          have hloc3_2 : locs2[3]? = some (.i64 kS) := rfl
                          have hloc4_2 : locs2[4]? = some (.i64 kC) := rfl
                          rw [evalInstrs_cons]
                          simp only [hlt7, decide_false, Bool.false_eq_true, ↓reduceIte, evalInstr_if_empty_false, evalInstrs_nil]
                          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hr7Get]
                          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                          rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle wf 1 [1] [] locs1 stM7 hloc4_1]
                          dsimp only []
                          have hset4eq : locs1.set 4 (.i64 kC) (by simp [locs1]) = locs2 := rfl
                          rw [hset4eq]
                          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc3_2]
                          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4_2]
                          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                          rw [evalInstrs_singleton]; simp only [evalInstr, stepInstr, boolToI32]
                        have hs8Split : ([.if_ .empty (Driver.emitDeclineRet Lyt) [],
                            .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 4,
                            .local_get 3, .i64_const highBit, .local_get 4, .i64_sub, .i64_ge_u,
                            .if_ .empty (Driver.emitDeclineRet Lyt) [],
                            .i64_const highBit, .local_get 3, .i64_add, .local_get 4, .i64_add] : List Instr) =
                            [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                             .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 4,
                             .local_get 3, .i64_const highBit, .local_get 4, .i64_sub, .i64_ge_u] ++
                            [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                             .i64_const highBit, .local_get 3, .i64_add, .local_get 4, .i64_add] := rfl
                        rw [hs8Split, evalInstrs_append_normal hset4] at hcall
                        by_cases hovf : highBit - kC ≤ kS
                        · have hdecOvf : evalInstrs mod oracle wf 1 [1]
                              [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                               .i64_const highBit, .local_get 3, .i64_add, .local_get 4, .i64_add]
                              [.i32 (if decide (highBit - kC ≤ kS) then 1 else 0)] locs2 stM7 =
                              .ret [.i64 0] { stM7 with globals := stM7.globals.set Lyt.gStatus (.i32 1) (Array.getElem?_eq_some_iff.mp hrel7.statusVal).1 } := by
                            rw [evalInstrs_cons]
                            simp only [hovf, decide_true, ↓reduceIte, evalInstr_if_empty_true]
                            rw [evalInstrs_emitDeclineRet hm oracle wf (0 :: [1]) locs2 stM7 hrel7.globsSize hrel7.statusVal]
                          rw [hdecOvf] at hcall; dsimp only [] at hcall
                          have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
                          exact ⟨fun h0 => False.elim (setStatus1_ne' h0 (by decide)), fun h2 => False.elim (setStatus1_ne' h2 (by decide))⟩
                        · have hnoOvf : kS.toNat + kC.toNat < 2 ^ 63 :=
                            u64_add_lt_highBit hge5 hge7 hovf
                          have hretFin : evalInstrs mod oracle wf 1 [1]
                              [.if_ .empty (Driver.emitDeclineRet Lyt) [],
                               .i64_const highBit, .local_get 3, .i64_add, .local_get 4, .i64_add]
                              [.i32 (if decide (highBit - kC ≤ kS) then 1 else 0)] locs2 stM7 =
                              .normal [.i64 (highBit + kS + kC)] locs2 stM7 := by
                            have hloc3_2 : locs2[3]? = some (.i64 kS) := rfl
                            have hloc4_2 : locs2[4]? = some (.i64 kC) := rfl
                            rw [evalInstrs_cons]
                            simp only [hovf, decide_false, Bool.false_eq_true, ↓reduceIte, evalInstr_if_empty_false, evalInstrs_nil]
                            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc3_2]
                            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
                            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4_2]
                            rw [evalInstrs_singleton]; simp only [evalInstr, stepInstr]
                          rw [hretFin] at hcall; dsimp only [] at hcall
                          have ⟨hresEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hresEq; subst hstEq
                          exact ⟨fun _ => ⟨rs4, m4, rs5, m5, rs7, m7, hrun4, hge4, hrun5, hge5, hrun7, hge7, hnoOvf, rfl, hSz7, hrel7⟩,
                                 fun h2 => absurd h2 (fun h => status_ne_of_eq' hs0 h (by decide))⟩

/-! ## Two-phase `WorkerInv2` and offset-parameterized frozen loader -/

/-- Persistent worker invariant for two-phase parallel `--compare` buffers (`B[5] ≠ 0`, `B[5] ≤ B.size`):
    - `phase = 0`: freshly instantiated worker (`gBufPhase = 0`, `r = freshWorkerMem cfg`).
    - `phase = 1`: loaded Phase 1 (header S at offset `0`, `gBufPhase = 1`, `gFrozenRO = 1`).
    - `phase = 2`: loaded Phase 2 (header C at offset `B[5]`, `gBufPhase = 2`, `gFrozenRO = 1`). -/
structure WorkerInv2 (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig)
    (B : Array L.Word) (r : L.Mem) (phase : Nat) (st : Store) : Prop where
  bufRel : ∃ bufMem, st.mems[Lyt.memBuf]? = some bufMem ∧ MemBufRel B bufMem
  phaseLe : phase ≤ 2
  state :
    if phase = 0 then
      st.mems.size = Lyt.totalMems ∧
      st.globals.size = Lyt.totalGlobals ∧
      (∀ q < Lyt.nb + Lyt.nw, st.mems[q]? = some { pages := 0, max := some capPages, is64 := true, data := #[] }) ∧
      (∃ romMem, st.mems[Lyt.memRom]? = some romMem ∧ RomRel tab.rom romMem) ∧
      st.globals[Lyt.gStatus]? = some (.i32 0) ∧
      st.globals[Lyt.gFrozenRO]? = some (.i32 0) ∧
      (∀ i, 2 ≤ i → i < Lyt.totalGlobals → st.globals[i]? = some (.i64 0)) ∧
      TrampStoreWf Lyt st ∧
      r = freshWorkerMem cfg
    else
      let Bcur := if phase = 1 then B else B.extract (B.getD 5 0).toNat B.size
      MemRel tab Lyt true r st ∧
      st.globals[Lyt.gBufPhase]? = some (.i64 (UInt64.ofNat phase)) ∧
      (∀ a, tab.dom8 a = true → r.arr8 a = #[]) ∧
      (∀ i (hi : i < cfg.frozenIds.length), r.arr64 cfg.frozenIds[i] = bufImgCfg Bcur i) ∧
      (∀ s, tab.dom64 s = true → s ∉ cfg.frozenIds → s ∉ cfg.ownedIds → r.arr64 s = #[])

theorem workerInv2_init {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) {B : Array L.Word} {bs : ByteArray} {st0 st1 : Store}
    (hinst : instantiate (compileCheckerModule tab fnTree p cfg) = some st0)
    (hBlen : B.size ≤ capWords) (hbsSz : bs.size = 8 * B.size)
    (hbsW : ∀ i (hi : i < B.size), readU64LE bs.data (8 * i) = some B[i])
    (hload : loadHostBytes st0 (driverLayout tab p cfg).memBuf bs = some st1) :
    WorkerInv2 tab (driverLayout tab p cfg) cfg B (freshWorkerMem cfg) 0 st1 := by
  let Lyt := driverLayout tab p cfg
  change WorkerInv2 tab Lyt cfg B (freshWorkerMem cfg) 0 st1
  obtain ⟨st0', hinst', hspec0⟩ := instantiate_compileCheckerModule (cfg := cfg) hp
  rw [hinst'] at hinst; cases hinst
  have hspec0 : InitStoreSpec tab Lyt st0 := hspec0
  obtain ⟨st1', bufMem, hload', hmsz, hgl, hbuf, hoth, hbufRel⟩ :=
    loadHostBytes_memBufRel hspec0.bufMem ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩
      rfl rfl (Nat.zero_le _) hBlen hbsSz hbsW
  rw [hload'] at hload; cases hload
  refine ⟨⟨bufMem, hbuf, hbufRel⟩, by decide, ?_⟩
  simp only [↓reduceIte]
  refine ⟨by rw [hmsz, hspec0.memsSize], by rw [hgl, hspec0.globsSize],
    fun q hq => by rw [hoth q (by simp [WasmLayout.memBuf]; omega)]; exact hspec0.arrMems q hq,
    by rw [hoth Lyt.memRom (by simp [WasmLayout.memRom, WasmLayout.memBuf])]; exact hspec0.romRel,
    by rw [hgl]; exact hspec0.g0, by rw [hgl]; exact hspec0.g1,
    fun i hi1 hi2 => by rw [hgl]; exact hspec0.gI64 i hi1 hi2,
    loadHostBytes_trampWf hload' (by simp [WasmLayout.memBuf, WasmLayout.memStack]) hspec0.trampWf, trivial⟩

private theorem evalLoop_loadOneFrozenOff {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle)
    (B : Array L.Word) (bufMem : MemInst) (hBufRel : MemBufRel B bufMem)
    (a : L.TieredArray) (haDom : tab.dom64 a = true)
    (baseOff off len : Nat) (hRange : baseOff + off + len ≤ B.size) (hLenCap : len ≤ capWords)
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
      (∀ i (hi : i < k), (m.arr64 a)[i]'(by omega) = B[baseOff + off + i]'(by omega)) →
      let locs : Array Val := #[loc0, loc1, loc2, .i64 (UInt64.ofNat baseOff), loc4, loc5,
        .i64 (UInt64.ofNat off), .i64 (UInt64.ofNat len), .i64 (UInt64.ofNat k)]
      evalInstr mod oracle fuel 1 [0, 0, 1] (.loop .empty body) [] locs st = .exhausted ∨
      evalInstr mod oracle fuel 1 [0, 0, 1] (.loop .empty body) [] locs st = .trap ∨
      ∃ st' m',
        evalInstr mod oracle fuel 1 [0, 0, 1] (.loop .empty body) [] locs st =
          .br 0 [] #[loc0, loc1, loc2, .i64 (UInt64.ofNat baseOff), loc4, loc5,
            .i64 (UInt64.ofNat off), .i64 (UInt64.ofNat len), .i64 (UInt64.ofNat len)] st' ∧
        MemRel tab Lyt false m' st' ∧
        LFrame tab Lyt false m m' st st' ∧
        m'.bytes = m.bytes ∧ m'.glob = m.glob ∧
        (∀ s, s ≠ a → m'.words s = m.words s) ∧
        m'.arr64 a = B.extract (baseOff + off) (baseOff + off + len) := by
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
      have haddr' : ((baseOff + off + k) % 18446744073709551616) <<< 3 % 18446744073709551616 = 8 * (baseOff + off + k) := by
        rw [Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
      have hword : readU64LE bufMem.data (8 * (baseOff + off + k)) = some (B[baseOff + off + k]'(by omega)) :=
        hBufRel.words (baseOff + off + k) (by omega)
      let v := B[baseOff + off + k]'(by omega)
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
      have haddr' : ((baseOff + off + k) % 18446744073709551616) <<< 3 % 18446744073709551616 = 8 * (baseOff + off + k) := by
        rw [Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
      have hword : readU64LE bufMem.data (8 * (baseOff + off + k)) = some (B[baseOff + off + k]'(by omega)) :=
        hBufRel.words (baseOff + off + k) (by omega)
      let v := B[baseOff + off + k]'(by omega)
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
        he | ht | ⟨st1, hstOk, _, _, hrel1, hfr1, _⟩
      · left; rw [he]
      · right; left; rw [ht]
      · rw [hstOk]; dsimp only [List.reverse_nil]
        have hkSucc : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, hk64, show (1 : UInt64).toNat = 1 by decide,
            u64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        let locsNext : Array Val := #[loc0, loc1, loc2, .i64 (UInt64.ofNat baseOff), loc4, loc5,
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
        have hPre1 : ∀ i (hi : i < k + 1), (m1.arr64 a)[i]'(by omega) = B[baseOff + off + i]'(by omega) := by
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
          he2 | ht2 | ⟨st', m', hloop', hrel', hfr', hby', hgl', hoth', hfin'⟩
        · left; rw [he2]
        · right; left; rw [ht2]
        · right; right
          refine ⟨st', m', by rw [hloop'], hrel', hfr1.trans hfr', hby', hgl', ?_, hfin'⟩
          intro s hs; rw [hoth' s hs]; simp [m1, L.Mem.set64, hs]

private theorem evalInstrs_emitLoadOneFrozenOff {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel : Nat)
    (B : Array L.Word) (bufMem : MemInst) (hBufRel : MemBufRel B bufMem)
    (baseOff : Nat) (hBaseLe : baseOff ≤ B.size)
    (i : Nat) (a : L.TieredArray) (haDom : tab.dom64 a = true)
    (hiHdr : baseOff + 9 + 2 * i < B.size)
    (m : L.Mem) (st : Store) (loc0 loc1 loc2 loc4 : Val) (loc6 loc7 loc8 : UInt64)
    (hrel : MemRel tab Lyt false m st) (hBufGet : st.mems[Lyt.memBuf]? = some bufMem) :
    let subLen := B.size - baseOff
    let locs : Array Val := #[loc0, loc1, loc2, .i64 (UInt64.ofNat baseOff), loc4,
      .i64 (UInt64.ofNat subLen), .i64 loc6, .i64 loc7, .i64 loc8]
    evalInstrs mod oracle fuel 1 [0, 1] (Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) [] locs st = .exhausted ∨
    evalInstrs mod oracle fuel 1 [0, 1] (Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) [] locs st = .trap ∨
    (∃ stD, evalInstrs mod oracle fuel 1 [0, 1] (Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) [] locs st = .ret [.i64 0] stD ∧
      stD.globals[Lyt.gStatus]? = some (.i32 1)) ∨
    ∃ st' m' l6' l7' l8',
      evalInstrs mod oracle fuel 1 [0, 1] (Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) [] locs st =
        .normal [] #[loc0, loc1, loc2, .i64 (UInt64.ofNat baseOff), loc4,
          .i64 (UInt64.ofNat subLen), .i64 l6', .i64 l7', .i64 l8'] st' ∧
      MemRel tab Lyt false m' st' ∧
      st'.mems[Lyt.memBuf]? = some bufMem ∧
      st'.globals[Lyt.gBufPhase]? = st.globals[Lyt.gBufPhase]? ∧
      m'.bytes = m.bytes ∧ m'.glob = m.glob ∧
      (∀ s, s ≠ a → m'.words s = m.words s) ∧
      m'.arr64 a = bufImgCfg (B.extract baseOff B.size) i := by
  intro subLen locs
  have hcap : capWords = 2 ^ 31 := rfl
  have hBlen := hBufRel.lenLe
  have h8lt : baseOff + (8 + 2 * i) < B.size := by omega
  have h9lt : baseOff + (9 + 2 * i) < B.size := by omega
  have hOffAddr : ((UInt64.ofNat baseOff + UInt64.ofNat (8 + 2 * i)) <<< 3).toNat = 8 * (baseOff + (8 + 2 * i)) := by
    have hsum : (UInt64.ofNat baseOff + UInt64.ofNat (8 + 2 * i)).toNat = baseOff + (8 + 2 * i) := by
      rw [UInt64.toNat_add, u64_ofNat_toNat_of_lt (by omega), u64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [u64_shl3 (by rw [hsum]; omega), hsum]
  have hLenAddr : ((UInt64.ofNat baseOff + UInt64.ofNat (9 + 2 * i)) <<< 3).toNat = 8 * (baseOff + (9 + 2 * i)) := by
    have hsum : (UInt64.ofNat baseOff + UInt64.ofNat (9 + 2 * i)).toNat = baseOff + (9 + 2 * i) := by
      rw [UInt64.toNat_add, u64_ofNat_toNat_of_lt (by omega), u64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [u64_shl3 (by rw [hsum]; omega), hsum]
  let offW := B[baseOff + (8 + 2 * i)]'h8lt
  let lenW := B[baseOff + (9 + 2 * i)]'h9lt
  have hOffRd := hBufRel.words (baseOff + (8 + 2 * i)) h8lt
  have hLenRd := hBufRel.words (baseOff + (9 + 2 * i)) h9lt
  let locsMid : Array Val := #[loc0, loc1, loc2, .i64 (UInt64.ofNat baseOff), loc4,
    .i64 (UInt64.ofNat subLen), .i64 offW, .i64 loc7, .i64 loc8]
  let locs1 : Array Val := #[loc0, loc1, loc2, .i64 (UInt64.ofNat baseOff), loc4,
    .i64 (UInt64.ofNat subLen), .i64 offW, .i64 lenW, .i64 loc8]
  have hload2 : evalInstrs mod oracle fuel 1 [0, 1]
      [.local_get 3, .i64_const (UInt64.ofNat (8 + 2 * i)), .i64_add, .i64_const 3, .i64_shl,
       .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .local_set 6,
       .local_get 3, .i64_const (UInt64.ofNat (9 + 2 * i)), .i64_add, .i64_const 3, .i64_shl,
       .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .local_set 7] [] locs st =
      .normal [] locs1 st := by
    have hloc3 : locs[3]? = some (.i64 (UInt64.ofNat baseOff)) := rfl
    have hloc6 : locs[6]? = some (.i64 loc6) := rfl
    have hloc3m : locsMid[3]? = some (.i64 (UInt64.ofNat baseOff)) := rfl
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
  have hSub64 : (UInt64.ofNat subLen).toNat = subLen := u64_ofNat_toNat_of_lt (by omega)
  have hCap64 : (UInt64.ofNat capWords).toNat = capWords := u64_ofNat_toNat_of_lt (by omega)
  have hloc5_1 : locs1[5]? = some (.i64 (UInt64.ofNat subLen)) := rfl
  have hloc6_1 : locs1[6]? = some (.i64 offW) := rfl
  have hloc7_1 : locs1[7]? = some (.i64 lenW) := rfl
  have hloc8_1 : locs1[8]? = some (.i64 loc8) := rfl
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc6_1]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc5_1]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
  by_cases hg1 : UInt64.ofNat subLen < offW
  · rw [evalInstrs_cons]
    simp only [hg1, decide_true, boolToI32_true, evalInstr_if_empty_true]
    rw [evalInstrs_emitDeclineRet hm oracle fuel (0 :: 0 :: [1]) locs1 st hrel.globsSize hrel.statusVal]
    right; right; left
    exact ⟨_, rfl, Array.getElem?_set_self (Array.getElem?_eq_some_iff.mp hrel.statusVal).1⟩
  · have hoffLe : offW.toNat ≤ subLen := by have := mt UInt64.lt_iff_toNat_lt.mpr hg1; rw [hSub64] at this; omega
    rw [evalInstrs_cons]
    simp only [hg1, decide_false, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc7_1]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc5_1]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc6_1]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    by_cases hg2 : UInt64.ofNat subLen - offW < lenW
    · rw [evalInstrs_cons]
      simp only [hg2, decide_true, boolToI32_true, evalInstr_if_empty_true]
      rw [evalInstrs_emitDeclineRet hm oracle fuel (0 :: 0 :: [1]) locs1 st hrel.globsSize hrel.statusVal]
      right; right; left
      exact ⟨_, rfl, Array.getElem?_set_self (Array.getElem?_eq_some_iff.mp hrel.statusVal).1⟩
    · have hsubToNat : (UInt64.ofNat subLen - offW).toNat = subLen - offW.toNat := by
        rw [u64_sub_toNat_of_le (by rw [hSub64]; exact hoffLe), hSub64]
      have hRangeSub : offW.toNat + lenW.toNat ≤ subLen := by
        have := mt UInt64.lt_iff_toNat_lt.mpr hg2; rw [hsubToNat] at this; omega
      have hRange : baseOff + offW.toNat + lenW.toNat ≤ B.size := by omega
      rw [evalInstrs_cons]
      simp only [hg2, decide_false, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc7_1]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      have hLenCap : lenW.toNat ≤ capWords := by omega
      have hng3 : ¬ (UInt64.ofNat capWords < lenW) := by rw [UInt64.lt_iff_toNat_lt, hCap64]; omega
      rw [evalInstrs_cons]
      simp only [hng3, decide_false, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil]
      have ⟨haGe, haLt⟩ := tab.pos64_lt haDom
      have hnb := hm.nbEq; have hnw := hm.nwEq; have hng := hm.ngEq
      have hgaLt : Lyt.gLen (tab.pos64 a) < Lyt.totalGlobals := by
        simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
      obtain ⟨oldLen, aMem, haGLen, haGet, haA64⟩ := hrel.arr64Rel a haDom
      have hltA := (Array.getElem?_eq_some_iff.mp haGLen).1
      let st1 := { st with globals := st.globals.set (Lyt.gLen (tab.pos64 a)) (.i64 lenW) hltA }
      let locs2 : Array Val := #[loc0, loc1, loc2, .i64 (UInt64.ofNat baseOff), loc4,
        .i64 (UInt64.ofNat subLen), .i64 (UInt64.ofNat offW.toNat), .i64 (UInt64.ofNat lenW.toNat), .i64 (UInt64.ofNat 0)]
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
        trampWf := {
          stackMem := hrel.trampWf.stackMem
          trampGlobs := fun g hg1 hg2 => by
            dsimp [st1]
            rw [Array.getElem?_set_ne hltA (by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gLen] at hg1 ⊢; omega)]
            exact hrel.trampWf.trampGlobs g hg1 hg2
          tablesEq := hrel.trampWf.tablesEq
        }
      }
      rw [evalInstrs_singleton, evalInstr_block_empty, evalInstrs_singleton]
      rcases evalLoop_loadOneFrozenOff hm oracle B bufMem hBufRel a haDom baseOff offW.toNat lenW.toNat hRange hLenCap
          loc0 loc1 loc2 loc4 (.i64 (UInt64.ofNat subLen)) fuel 0 (Nat.zero_le _) m0 st1 hrel1 hBufGet
          (by simpa [m0, L.Mem.arr64] using hArr0Sz) (fun _ hi => nomatch hi) with
        he | ht | ⟨st', m', hloop, hrel', hfr', hby', hgl', hoth', hfin'⟩
      · left; rw [he]
      · right; left; rw [ht]
      · rw [hloop]; dsimp only []
        right; right; right
        have hBufImg : B.extract (baseOff + offW.toNat) (baseOff + offW.toNat + lenW.toNat) =
            bufImgCfg (B.extract baseOff B.size) i := by
          dsimp only [bufImgCfg, bufEntryCfg]
          have hSubSz : (B.extract baseOff B.size).size = B.size - baseOff := by simp [Array.size_extract]
          have h8sub : 8 + 2 * i < (B.extract baseOff B.size).size := by omega
          have h9sub : 9 + 2 * i < (B.extract baseOff B.size).size := by omega
          have hget8 : (B.extract baseOff B.size).getD (8 + 2 * i) 0 = offW := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h8sub, Option.getD_some, Array.getElem_extract]
          have hget9 : (B.extract baseOff B.size).getD (9 + 2 * i) 0 = lenW := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h9sub, Option.getD_some, Array.getElem_extract]
          rw [hget8, hget9]
          apply Array.ext
          · simp [Array.size_extract]; omega
          · intro k hk1 hk2
            simp only [Array.getElem_extract]
            congr 1; omega
        have hbpEq : st'.globals[Lyt.gBufPhase]? = st.globals[Lyt.gBufPhase]? := by
          rw [hfr'.extraGlobsEq.2.2]; dsimp [st1]
          exact Array.getElem?_set_ne hltA (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gLen]; omega)
        exact ⟨st', m', UInt64.ofNat offW.toNat, UInt64.ofNat lenW.toNat, UInt64.ofNat lenW.toNat,
          rfl, hrel',
          by rw [hfr'.extraMemsEq.2.2]; exact hBufGet, hbpEq, hby', hgl',
          fun s hs => by rw [hoth' s hs]; simp [m0, hs], by rwa [hBufImg] at hfin'⟩

private theorem evalInstrs_loadAllFrozenOff {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel : Nat)
    (B : Array L.Word) (bufMem : MemInst) (hBufRel : MemBufRel B bufMem)
    (baseOff : Nat) (hBaseLe : baseOff ≤ B.size)
    (loc0 loc1 loc2 loc4 : Val) :
    ∀ (xs : List L.TieredArray) (idx0 : Nat),
      (∀ a ∈ xs, tab.dom64 a = true) →
      xs.Nodup →
      baseOff + (8 + 2 * (idx0 + xs.length)) ≤ B.size →
      ∀ (m : L.Mem) (st : Store) (l6 l7 l8 : UInt64),
      MemRel tab Lyt false m st →
      st.mems[Lyt.memBuf]? = some bufMem →
      let subLen := B.size - baseOff
      let locs : Array Val := #[loc0, loc1, loc2, .i64 (UInt64.ofNat baseOff), loc4,
        .i64 (UInt64.ofNat subLen), .i64 l6, .i64 l7, .i64 l8]
      let instrs := (xs.zipIdx idx0).flatMap fun (a, i) => Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8
      evalInstrs mod oracle fuel 1 [0, 1] instrs [] locs st = .exhausted ∨
      evalInstrs mod oracle fuel 1 [0, 1] instrs [] locs st = .trap ∨
      (∃ stD, evalInstrs mod oracle fuel 1 [0, 1] instrs [] locs st = .ret [.i64 0] stD ∧
        stD.globals[Lyt.gStatus]? = some (.i32 1)) ∨
      ∃ st' m' l6' l7' l8',
        evalInstrs mod oracle fuel 1 [0, 1] instrs [] locs st =
          .normal [] #[loc0, loc1, loc2, .i64 (UInt64.ofNat baseOff), loc4,
            .i64 (UInt64.ofNat subLen), .i64 l6', .i64 l7', .i64 l8'] st' ∧
        MemRel tab Lyt false m' st' ∧
        st'.mems[Lyt.memBuf]? = some bufMem ∧
        st'.globals[Lyt.gBufPhase]? = st.globals[Lyt.gBufPhase]? ∧
        m'.bytes = m.bytes ∧ m'.glob = m.glob ∧
        (∀ s, s ∉ xs → m'.words s = m.words s) ∧
        (∀ k (hk : k < xs.length), m'.arr64 xs[k] = bufImgCfg (B.extract baseOff B.size) (idx0 + k))
  | [], idx0, _, _, _, m, st, l6, l7, l8, hrel, hBufGet =>
    Or.inr (Or.inr (Or.inr ⟨st, m, l6, l7, l8, rfl, hrel, hBufGet, rfl, rfl, rfl, fun _ _ => rfl, fun _ hk => nomatch hk⟩))
  | a :: xs, idx0, hdom, hnodup, hhdr, m, st, l6, l7, l8, hrel, hBufGet => by
    intro subLen locs instrs
    have ⟨haNotIn, hxsNodup⟩ := List.nodup_cons.mp hnodup
    have haDom := hdom a List.mem_cons_self
    have hxsDom : ∀ x ∈ xs, tab.dom64 x = true := fun x hx => hdom x (List.mem_cons_of_mem _ hx)
    have hsplit : instrs = Driver.emitLoadOneFrozen tab Lyt idx0 a 3 5 6 7 8 ++
        ((xs.zipIdx (idx0 + 1)).flatMap fun (x, i) => Driver.emitLoadOneFrozen tab Lyt i x 3 5 6 7 8) := by
      simp [instrs, List.zipIdx_cons, List.flatMap_cons]
    rw [hsplit, evalInstrs_append]
    rcases evalInstrs_emitLoadOneFrozenOff hm oracle fuel B bufMem hBufRel baseOff hBaseLe idx0 a haDom
        (by simp only [List.length_cons] at hhdr; omega) m st loc0 loc1 loc2 loc4 l6 l7 l8 hrel hBufGet with
      he | ht | ⟨stD, hretD, hstD⟩ | ⟨st1, m1, l6', l7', l8', hev1, hrel1, hBuf1, hbp1, hby1, hgl1, hoth1, ha1⟩
    · left; rw [he]
    · right; left; rw [ht]
    · right; right; left; rw [hretD]; exact ⟨stD, rfl, hstD⟩
    · rw [hev1]; dsimp only []
      rcases evalInstrs_loadAllFrozenOff hm oracle fuel B bufMem hBufRel baseOff hBaseLe loc0 loc1 loc2 loc4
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

/-! ## `evalCall_caCheckB2`: Two-Phase Worker Simulation (`ca_check_b`) -/

private theorem caCheckB2_finish {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (hcfg : DriverCfgWf tab fnTree p cfg)
    (oracle : GrowOracle) (wf : Nat)
    (B : Array L.Word) (bufMem : MemInst) (r : L.Mem) (j : UInt64)
    (baseOff targetPhase : Nat) (targetBuf : Array L.Word) (targetJ : UInt64)
    (fro : Bool) (mA : L.Mem) (stA : Store) (l6' l7' l8' : UInt64)
    (hrelA : MemRel tab Lyt fro mA stA)
    (hBufA : stA.mems[Lyt.memBuf]? = some bufMem)
    (hbpA : stA.globals[Lyt.gBufPhase]? = some (.i64 (UInt64.ofNat targetPhase)))
    (hbyA : ∀ a, tab.dom8 a = true → mA.arr8 a = #[])
    (hfrzA : ∀ i (hi : i < cfg.frozenIds.length), mA.arr64 cfg.frozenIds[i] = bufImgCfg targetBuf i)
    (hownA : ∀ a ∈ cfg.ownedIds, mA.arr64 a = r.arr64 a)
    (hothA : ∀ s, tab.dom64 s = true → s ∉ cfg.frozenIds → s ∉ cfg.ownedIds → mA.arr64 s = #[])
    (hglA : ∀ g : L.GVar, g.id < tab.ng → g ≠ cfg.ploGlob → g ≠ cfg.phiGlob → mA.glob g = r.glob g) :
    let subLen := B.size - baseOff
    let locsA : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 targetJ,
      .i64 (UInt64.ofNat baseOff), .i64 (UInt64.ofNat targetPhase),
      .i64 (UInt64.ofNat subLen), .i64 l6', .i64 l7', .i64 l8']
    let mPre : L.Mem := (bufMemCfg cfg targetBuf r targetJ).setG cfg.modeGlob (r.glob cfg.modeGlob)
    ∃ stF,
      evalInstrs mod oracle wf 1 [1]
        [.i32_const 1, .global_set Lyt.gFrozenRO,
         .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
         .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id)]
        [] locsA stA = .normal [] locsA stF ∧
      MemRel tab Lyt true mPre stF ∧
      stF.mems[Lyt.memBuf]? = some bufMem ∧
      stF.globals[Lyt.gBufPhase]? = some (.i64 (UInt64.ofNat targetPhase)) := by
  intro subLen locsA mPre
  have hfroLt : Lyt.gFrozenRO < Lyt.totalGlobals := by
    simp [WasmLayout.gFrozenRO, WasmLayout.totalGlobals, WasmLayout.gSolLen]
  have hploLt : Lyt.gVar cfg.ploGlob.id < Lyt.totalGlobals := by
    have := hm.ngEq; have := hcfg.ploLt; simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
  have hphiLt : Lyt.gVar cfg.phiGlob.id < Lyt.totalGlobals := by
    have := hm.ngEq; have := hcfg.phiLt; simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
  have hPloNePhi : cfg.ploGlob.id ≠ cfg.phiGlob.id := fun h => hcfg.ploNePhi (by
    rcases hp' : cfg.ploGlob with ⟨pi⟩; rcases hq' : cfg.phiGlob with ⟨qi⟩; simp [hp', hq'] at h; subst h; rfl)
  have hltF := (Array.getElem?_eq_some_iff.mp hrelA.frozenROVal).1
  let st1 := { stA with globals := stA.globals.set Lyt.gFrozenRO (.i32 1) hltF }
  have hPlo1 : st1.globals[Lyt.gVar cfg.ploGlob.id]? = some (.i64 (mA.glob cfg.ploGlob)) := by
    dsimp [st1]; rw [Array.getElem?_set_ne hltF (by simp [WasmLayout.gFrozenRO, WasmLayout.gVar]; omega)]
    exact hrelA.globsRel cfg.ploGlob hcfg.ploLt
  have hltP := (Array.getElem?_eq_some_iff.mp hPlo1).1
  let st2 := { st1 with globals := st1.globals.set (Lyt.gVar cfg.ploGlob.id) (.i64 targetJ) hltP }
  have hPhi2 : st2.globals[Lyt.gVar cfg.phiGlob.id]? = some (.i64 (mA.glob cfg.phiGlob)) := by
    dsimp [st2, st1]
    rw [Array.getElem?_set_ne hltP (by simp [WasmLayout.gVar]; omega),
        Array.getElem?_set_ne hltF (by simp [WasmLayout.gFrozenRO, WasmLayout.gVar]; omega)]
    exact hrelA.globsRel cfg.phiGlob hcfg.phiLt
  have hltQ := (Array.getElem?_eq_some_iff.mp hPhi2).1
  let stF := { st2 with globals := st2.globals.set (Lyt.gVar cfg.phiGlob.id) (.i64 (targetJ + 1)) hltQ }
  have hloc2_A : locsA[2]? = some (.i64 targetJ) := rfl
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
  have hWordsEq : ∀ s, tab.dom64 s = true → (bufMemCfg cfg targetBuf r targetJ).arr64 s = mA.arr64 s := by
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
        refine ⟨l, mem, ?_, hgm, by rw [show mPre.arr64 s = (bufMemCfg cfg targetBuf r targetJ).arr64 s from rfl, hWordsEq s hs]; exact ha64⟩
        rw [hglOth _ (by simp [WasmLayout.gLen, WasmLayout.gFrozenRO]; omega)
          (by simp [WasmLayout.gLen, WasmLayout.gVar]; omega) (by simp [WasmLayout.gLen, WasmLayout.gVar]; omega)]
        exact hgl
      romRel := hrelA.romRel
      extraGlobsTy := ⟨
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
          have := hm.ngEq; have := hcfg.ploLt; have := hcfg.phiLt
          rw [hglOth g
            (by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gFrozenRO] at hg1 ⊢; omega)
            (by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gVar] at hg1 ⊢; omega)
            (by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gVar] at hg1 ⊢; omega)]
          exact hrelA.trampWf.trampGlobs g hg1 hg2
        tablesEq := hrelA.trampWf.tablesEq
      }
    }
  · rw [hglOth _ (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gFrozenRO])
      (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gVar]; omega)
      (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gVar]; omega)]
    exact hbpA

private theorem caCheckB2_reload {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (hcfg : DriverCfgWf tab fnTree p cfg)
    (oracle : GrowOracle) (wf : Nat)
    (B : Array L.Word) (bufMem : MemInst) (hBufRel : MemBufRel B bufMem) (r : L.Mem) (j : UInt64)
    (baseOff : Nat) (hBaseLe : baseOff ≤ B.size)
    (targetPhase : Nat) (targetBuf : Array L.Word) (hTargBufEq : B.extract baseOff B.size = targetBuf)
    (targetJ : UInt64) (hHdr : baseOff + (8 + 2 * (0 + cfg.frozenIds.length)) ≤ B.size)
    (fro0 : Bool) (m0 : L.Mem) (st0 : Store) (curPh : UInt64)
    (hrel0 : MemRel tab Lyt fro0 m0 st0)
    (hBuf0 : st0.mems[Lyt.memBuf]? = some bufMem)
    (hbp0 : st0.globals[Lyt.gBufPhase]? = some (.i64 curPh))
    (hnePh : curPh ≠ UInt64.ofNat targetPhase)
    (hby0 : ∀ a, tab.dom8 a = true → m0.arr8 a = #[])
    (hown0 : ∀ a ∈ cfg.ownedIds, m0.arr64 a = r.arr64 a)
    (hoth0 : ∀ s, tab.dom64 s = true → s ∉ cfg.frozenIds → s ∉ cfg.ownedIds → m0.arr64 s = #[])
    (hgl0 : ∀ g : L.GVar, g.id < tab.ng → g ≠ cfg.ploGlob → g ≠ cfg.phiGlob → m0.glob g = r.glob g) :
    let subLen := B.size - baseOff
    let locs1 : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 targetJ,
      .i64 (UInt64.ofNat baseOff), .i64 (UInt64.ofNat targetPhase), .i64 (UInt64.ofNat subLen), .i64 0, .i64 0, .i64 0]
    let mPre : L.Mem := (bufMemCfg cfg targetBuf r targetJ).setG cfg.modeGlob (r.glob cfg.modeGlob)
    let instrs : List Instr :=
      [ .global_get Lyt.gBufPhase, .local_get 4, .i64_ne,
        .if_ .empty (
          [.i32_const 0, .global_set Lyt.gFrozenRO] ++
          (cfg.frozenIds.zipIdx.flatMap fun (a, i) => Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) ++
          [.local_get 4, .global_set Lyt.gBufPhase]
        ) [],
        .i32_const 1, .global_set Lyt.gFrozenRO,
        .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
        .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id) ]
    ∃ stMid locsMid,
      evalInstrs mod oracle wf 1 [1] instrs [] locs1 st0 = .exhausted ∨
      evalInstrs mod oracle wf 1 [1] instrs [] locs1 st0 = .trap ∨
      (evalInstrs mod oracle wf 1 [1] instrs [] locs1 st0 = .ret [.i64 0] stMid ∧
        stMid.globals[Lyt.gStatus]? = some (.i32 1)) ∨
      (evalInstrs mod oracle wf 1 [1] instrs [] locs1 st0 = .normal [] locsMid stMid ∧
        MemRel tab Lyt true mPre stMid ∧
        stMid.mems[Lyt.memBuf]? = some bufMem ∧
        stMid.globals[Lyt.gBufPhase]? = some (.i64 (UInt64.ofNat targetPhase))) := by
  intro subLen locs1 mPre instrs
  have hfroLt : Lyt.gFrozenRO < Lyt.totalGlobals := by
    simp [WasmLayout.gFrozenRO, WasmLayout.totalGlobals, WasmLayout.gSolLen]
  have hbpLt : Lyt.gBufPhase < Lyt.totalGlobals := by
    simp [WasmLayout.gBufPhase, WasmLayout.totalGlobals]
  have hltF0 := (Array.getElem?_eq_some_iff.mp hrel0.frozenROVal).1
  let stUnl := { st0 with globals := st0.globals.set Lyt.gFrozenRO (.i32 0) hltF0 }
  have hrelUnl : MemRel tab Lyt false m0 stUnl := {
    memsSize := hrel0.memsSize
    globsSize := by simp [stUnl, hrel0.globsSize]
    statusVal := by dsimp [stUnl]; rw [Array.getElem?_set_ne hltF0 (by simp [WasmLayout.gStatus, WasmLayout.gFrozenRO])]; exact hrel0.statusVal
    frozenROVal := by dsimp [stUnl]; exact Array.getElem?_set_self hltF0
    errcodeTy := by dsimp [stUnl]; rw [Array.getElem?_set_ne hltF0 (by simp [WasmLayout.gErrcode, WasmLayout.gFrozenRO])]; exact hrel0.errcodeTy
    fuelTy := by dsimp [stUnl]; rw [Array.getElem?_set_ne hltF0 (by simp [WasmLayout.gFuel, WasmLayout.gFrozenRO])]; exact hrel0.fuelTy
    resTy := fun k hk => by dsimp [stUnl]; rw [Array.getElem?_set_ne hltF0 (by simp [WasmLayout.gRes, WasmLayout.gFrozenRO]; omega)]; exact hrel0.resTy k hk
    globsRel := fun g hg => by dsimp [stUnl]; rw [Array.getElem?_set_ne hltF0 (by simp [WasmLayout.gVar, WasmLayout.gFrozenRO]; omega)]; exact hrel0.globsRel g hg
    arr8Rel := fun a ha => by
      obtain ⟨l, mem, hgl, hgm, ha8⟩ := hrel0.arr8Rel a ha
      refine ⟨l, mem, ?_, hgm, ha8⟩
      dsimp [stUnl]; rw [Array.getElem?_set_ne hltF0 (by simp [WasmLayout.gLen, WasmLayout.gFrozenRO]; omega)]; exact hgl
    arr64Rel := fun s hs => by
      obtain ⟨l, mem, hgl, hgm, ha64⟩ := hrel0.arr64Rel s hs
      refine ⟨l, mem, ?_, hgm, ha64⟩
      dsimp [stUnl]; rw [Array.getElem?_set_ne hltF0 (by simp [WasmLayout.gLen, WasmLayout.gFrozenRO]; omega)]; exact hgl
    romRel := hrel0.romRel
    extraGlobsTy := ⟨
      by dsimp [stUnl]; rw [Array.getElem?_set_ne hltF0 (by simp [WasmLayout.gSolLen, WasmLayout.gFrozenRO]; omega)]; exact hrel0.extraGlobsTy.1,
      by dsimp [stUnl]; rw [Array.getElem?_set_ne hltF0 (by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gFrozenRO])]; exact hrel0.extraGlobsTy.2.1,
      by dsimp [stUnl]; rw [Array.getElem?_set_ne hltF0 (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gFrozenRO])]; exact hrel0.extraGlobsTy.2.2⟩
    trampWf := {
      stackMem := hrel0.trampWf.stackMem
      trampGlobs := fun g hg1 hg2 => by
        dsimp [stUnl]
        rw [Array.getElem?_set_ne hltF0 (by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gFrozenRO] at hg1 ⊢; omega)]
        exact hrel0.trampWf.trampGlobs g hg1 hg2
      tablesEq := hrel0.trampWf.tablesEq
    }
  }
  have hstepUnl : evalInstrs mod oracle wf 1 [0, 1]
      [.i32_const 0, .global_set Lyt.gFrozenRO] [] locs1 st0 = .normal [] locs1 stUnl := by
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_singleton, evalInstr_global_set_i32 hm oracle wf 1 [0, 1] [] locs1 st0 hfroLt hrel0.frozenROVal]
  have hloc4_1 : locs1[4]? = some (.i64 (UInt64.ofNat targetPhase)) := rfl
  have hneB : (curPh != UInt64.ofNat targetPhase) = true := bne_iff_ne.mpr hnePh
  have hsplitR : instrs =
      [ .global_get Lyt.gBufPhase, .local_get 4, .i64_ne,
        .if_ .empty (
          [.i32_const 0, .global_set Lyt.gFrozenRO] ++
          (cfg.frozenIds.zipIdx.flatMap fun (a, i) => Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) ++
          [.local_get 4, .global_set Lyt.gBufPhase]
        ) [] ] ++
      [ .i32_const 1, .global_set Lyt.gFrozenRO,
        .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
        .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id) ] := rfl
  rcases evalInstrs_loadAllFrozenOff hm oracle wf B bufMem hBufRel baseOff hBaseLe
      (.i64 (UInt64.ofNat B.size)) (.i64 j) (.i64 targetJ) (.i64 (UInt64.ofNat targetPhase))
      cfg.frozenIds 0 hcfg.frozenDom hcfg.frozenNodup hHdr m0 stUnl 0 0 0 hrelUnl hBuf0 with
    heL | htL | ⟨stDL, hretDL, hstDL⟩ | ⟨stL, mL, l6', l7', l8', hevL, hrelL, hBufL, hbpL, hbyL, hglL, hothL, hfrzL⟩
  · refine ⟨st0, locs1, Or.inl ?_⟩
    rw [hsplitR, evalInstrs_append]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hbp0]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4_1]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hneB, boolToI32_true]
    rw [evalInstrs_singleton, evalInstr_if_empty_true, evalInstrs_append, evalInstrs_append, hstepUnl]
    dsimp only []; rw [heL]
  · refine ⟨st0, locs1, Or.inr (Or.inl ?_)⟩
    rw [hsplitR, evalInstrs_append]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hbp0]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4_1]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hneB, boolToI32_true]
    rw [evalInstrs_singleton, evalInstr_if_empty_true, evalInstrs_append, evalInstrs_append, hstepUnl]
    dsimp only []; rw [htL]
  · refine ⟨stDL, locs1, Or.inr (Or.inr (Or.inl ⟨?_, hstDL⟩))⟩
    rw [hsplitR, evalInstrs_append]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hbp0]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4_1]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hneB, boolToI32_true]
    rw [evalInstrs_singleton, evalInstr_if_empty_true, evalInstrs_append, evalInstrs_append, hstepUnl]
    dsimp only []; rw [hretDL]
  · have hbpL' : stL.globals[Lyt.gBufPhase]? = some (.i64 curPh) := by
      rw [hbpL]; dsimp [stUnl]
      rw [Array.getElem?_set_ne hltF0 (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gFrozenRO])]
      exact hbp0
    have hltBP := (Array.getElem?_eq_some_iff.mp hbpL').1
    let stLP := { stL with globals := stL.globals.set Lyt.gBufPhase (.i64 (UInt64.ofNat targetPhase)) hltBP }
    let locsL : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 targetJ,
      .i64 (UInt64.ofNat baseOff), .i64 (UInt64.ofNat targetPhase),
      .i64 (UInt64.ofNat subLen), .i64 l6', .i64 l7', .i64 l8']
    have hloc4L : locsL[4]? = some (.i64 (UInt64.ofNat targetPhase)) := rfl
    have hsetBP : evalInstrs mod oracle wf 1 [0, 1]
        [.local_get 4, .global_set Lyt.gBufPhase] [] locsL stL = .normal [] locsL stLP := by
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4L]
      rw [evalInstrs_singleton, evalInstr_global_set_i64 hm oracle wf 1 [0, 1] [] locsL stL hbpLt hbpL']
    have hrelLP : MemRel tab Lyt false mL stLP := {
      memsSize := hrelL.memsSize
      globsSize := by simp [stLP, hrelL.globsSize]
      statusVal := by dsimp [stLP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gStatus, WasmLayout.gBufPhase, WasmLayout.gSolLen])]; exact hrelL.statusVal
      frozenROVal := by dsimp [stLP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gFrozenRO, WasmLayout.gBufPhase, WasmLayout.gSolLen])]; exact hrelL.frozenROVal
      errcodeTy := by dsimp [stLP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gErrcode, WasmLayout.gBufPhase, WasmLayout.gSolLen])]; exact hrelL.errcodeTy
      fuelTy := by dsimp [stLP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gFuel, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)]; exact hrelL.fuelTy
      resTy := fun k hk => by dsimp [stLP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gRes, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)]; exact hrelL.resTy k hk
      globsRel := fun g hg => by dsimp [stLP]; rw [Array.getElem?_set_ne hltBP (by have := hm.ngEq; simp [WasmLayout.gVar, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)]; exact hrelL.globsRel g hg
      arr8Rel := fun a ha => by
        have := tab.pos8_lt ha; have := hm.nbEq; have := hm.nwEq
        obtain ⟨l, mem, hgl, hgm, ha8⟩ := hrelL.arr8Rel a ha
        refine ⟨l, mem, ?_, hgm, ha8⟩
        dsimp [stLP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gLen, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)]; exact hgl
      arr64Rel := fun s hs => by
        have := tab.pos64_lt hs; have := hm.nbEq; have := hm.nwEq
        obtain ⟨l, mem, hgl, hgm, ha64⟩ := hrelL.arr64Rel s hs
        refine ⟨l, mem, ?_, hgm, ha64⟩
        dsimp [stLP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gLen, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)]; exact hgl
      romRel := hrelL.romRel
      extraGlobsTy := ⟨
        by dsimp [stLP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gSolLen, WasmLayout.gBufPhase])]; exact hrelL.extraGlobsTy.1,
        by dsimp [stLP]; rw [Array.getElem?_set_ne hltBP (by simp [WasmLayout.gBufLen, WasmLayout.gBufPhase, WasmLayout.gSolLen])]; exact hrelL.extraGlobsTy.2.1,
        ⟨UInt64.ofNat targetPhase, Array.getElem?_set_self hltBP⟩⟩
      trampWf := {
        stackMem := hrelL.trampWf.stackMem
        trampGlobs := fun g hg1 hg2 => by
          dsimp [stLP]
          rw [Array.getElem?_set_ne hltBP (by simp only [WasmLayout.gFP, WasmLayout.gBufPhase] at hg1 ⊢; omega)]
          exact hrelL.trampWf.trampGlobs g hg1 hg2
        tablesEq := hrelL.trampWf.tablesEq
      }
    }
    obtain ⟨stF, hevF, hrelF, hBufF, hbpF⟩ := caCheckB2_finish hm hcfg oracle wf B bufMem r j
      baseOff targetPhase targetBuf targetJ false mL stLP l6' l7' l8' hrelLP hBufL
      (Array.getElem?_set_self hltBP)
      (fun a ha => by rw [show mL.arr8 a = m0.arr8 a by simp [L.Mem.arr8, hbyL]]; exact hby0 a ha)
      (fun i hi => by have := hfrzL i hi; simpa [Nat.zero_add, hTargBufEq] using this)
      (fun a ha => by
        have hnotF : a ∉ cfg.frozenIds := hcfg.ownedDisj a ha
        rw [show mL.arr64 a = m0.arr64 a by simp [L.Mem.arr64, hothL a hnotF]]
        exact hown0 a ha)
      (fun s hs hnf hno => by
        rw [show mL.arr64 s = m0.arr64 s by simp [L.Mem.arr64, hothL s hnf]]
        exact hoth0 s hs hnf hno)
      (fun g hg hp' hq' => by rw [hglL]; exact hgl0 g hg hp' hq')
    refine ⟨stF, locsL, Or.inr (Or.inr (Or.inr ⟨?_, hrelF, hBufF, hbpF⟩))⟩
    rw [hsplitR, evalInstrs_append]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hbp0]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4_1]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hneB, boolToI32_true]
    rw [evalInstrs_singleton, evalInstr_if_empty_true, evalInstrs_append, evalInstrs_append, hstepUnl]
    dsimp only []; rw [hevL]; dsimp only []; rw [hsetBP]; dsimp only []
    exact hevF

set_option maxHeartbeats 800000 in
/-- End-to-end simulation for one `ca_check_b(B.size, j)` call over a two-phase `--compare`
    buffer (`B[5] ≠ 0`, `B[5] ≤ B.size`).
    - When `j < B[2]`, runs on header S (`B`, job `j`, phase `1`).
    - When `B[2] ≤ j`, switches to header C (`B.extract B[5] B.size`, job `j - B[2]`, phase `2`),
      reloading only the frozen arrays while preserving all worker-owned arrays and globals in `r`.
    Handles all `phase ∈ {0, 1, 2}` → `targetPhase ∈ {1, 2}` transitions! -/
theorem evalCall_caCheckB2 {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (hnres : 0 < tab.nres) (oracle : GrowOracle) (wf : Nat)
    (B : Array L.Word) (r : L.Mem) (phase : Nat) (j : UInt64) (st st' : Store) (res : UInt64)
    (hinv : WorkerInv2 tab (driverLayout tab p cfg) cfg B r phase st)
    (hB5Ne : B.getD 5 0 ≠ 0) (hB5Le : (B.getD 5 0).toNat ≤ B.size)
    (hcall : invokeExport (compileCheckerModule tab fnTree p cfg) oracle wf "ca_check_b"
        [.i64 (UInt64.ofNat B.size), .i64 j] st = .ok [.i64 res] st') :
    let Lyt := driverLayout tab p cfg
    let kS := B.getD 2 0
    let LC := (B.getD 5 0).toNat
    let targetPhase := if kS ≤ j then 2 else 1
    let targetBuf := if kS ≤ j then B.extract LC B.size else B
    let targetJ := if kS ≤ j then j - kS else j
    (st'.globals[Lyt.gStatus]? = some (.i32 0) →
      ∃ rs r',
        L.run p (L.abiFuel - 1) cfg.checkFn [] (bufMemCfg cfg targetBuf r targetJ) = .ok (rs, r') ∧
        rs.headD 0 = res ∧
        (∀ i (hi : i < cfg.frozenIds.length), r'.arr64 cfg.frozenIds[i] = bufImgCfg targetBuf i) ∧
        WorkerInv2 tab Lyt cfg B r' targetPhase st') ∧
    (st'.globals[Lyt.gStatus]? = some (.i32 2) →
      st'.globals[Lyt.gErrcode]? = some (.i64 res) ∧
      ∃ e, L.run p (L.abiFuel - 1) cfg.checkFn [] (bufMemCfg cfg targetBuf r targetJ) = .error e ∧
        e ≠ .outOfFuel ∧ e.code = res) := by
  intro Lyt kS LC targetPhase targetBuf targetJ
  let mod := compileCheckerModule tab fnTree p cfg
  change WorkerInv2 tab Lyt cfg B r phase st at hinv
  have hpm : ProgModWf tab Lyt fnTree p mod := compileCheckerModule_progModWf (cfg := cfg) hp hcfg
  have hm := hpm.toModuleWfFor
  obtain ⟨checkIdx, checkFd, hfind, hget, hlook, hnp⟩ := hcfg.checkIdx
  obtain ⟨bufMem, hBufGet, hBufRel⟩ := hinv.bufRel
  have hBlen := hBufRel.lenLe
  have hcap : capWords = 2 ^ 31 := rfl
  let hdrMinWords := 8 + 2 * cfg.frozenIds.length
  have hgsz0 : st.globals.size = Lyt.totalGlobals := by
    have hst := hinv.state
    by_cases hp0 : phase = 0
    · simp only [hp0, ↓reduceIte] at hst; exact hst.2.1
    · simp only [hp0, ↓reduceIte] at hst; exact hst.1.globsSize
  have hst0Val : st.globals[Lyt.gStatus]? = some (.i32 0) := by
    have hst := hinv.state
    by_cases hp0 : phase = 0
    · simp only [hp0, ↓reduceIte] at hst; exact hst.2.2.2.2.1
    · simp only [hp0, ↓reduceIte] at hst; exact hst.1.statusVal
  simp only [invokeExport, findExportFunc_caCheckB] at hcall
  cases wf with
  | zero => simp [evalCall] at hcall
  | succ wf =>
    have hfnGet : mod.funcs[Lyt.fnCaCheckB]? = some (Driver.mkFnCaCheckB tab Lyt cfg checkIdx) :=
      mod_fnCaCheckB tab fnTree p cfg hfind
    have hty : mod.types[(Driver.mkFnCaCheckB tab Lyt cfg checkIdx).typeIdx]? =
        some { params := [.i64, .i64], results := [.i64] } := by
      rw [hm.typesEq]; exact typeSection_tyI64I64ToI64 Lyt
    rw [evalCall_i64_body mod oracle wf Lyt.fnCaCheckB _ _ _ st hfnGet hty rfl] at hcall
    let locs0 : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0]
    have hlocsEq : (([Val.i64 (UInt64.ofNat B.size), Val.i64 j] ++
        (Driver.mkFnCaCheckB tab Lyt cfg checkIdx).flatLocals.map ValType.defaultVal).toArray : Array Val) = locs0 := rfl
    rw [hlocsEq] at hcall
    simp only [Driver.mkFnCaCheckB] at hcall
    repeat' rw [evalInstrs_append] at hcall
    have hBsz64 : (UInt64.ofNat B.size).toNat = B.size := u64_ofNat_toNat_of_lt (by omega)
    have hCap64 : (UInt64.ofNat capWords).toNat = capWords := u64_ofNat_toNat_of_lt (by omega)
    have hHdrMin64 : (UInt64.ofNat hdrMinWords).toNat = hdrMinWords :=
      u64_ofNat_toNat_of_lt (by have := hcfg.hdrMinLe; omega)
    have hshl13 : (UInt64.ofNat bufMem.pages <<< 13).toNat = bufMem.pages * 8192 := by
      have hpg := hBufRel.pagesLe
      have hcp : capPages = 262144 := rfl
      have h1 : (UInt64.ofNat bufMem.pages).toNat = bufMem.pages := u64_ofNat_toNat_of_lt (by omega)
      rw [UInt64.toNat_shiftLeft, h1, show (13 : UInt64).toNat % 64 = 13 by decide, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hng1 : ¬ (UInt64.ofNat capWords < UInt64.ofNat B.size) := by rw [UInt64.lt_iff_toNat_lt, hCap64, hBsz64]; omega
    have hng2 : ¬ (UInt64.ofNat bufMem.pages <<< 13 < UInt64.ofNat B.size) := by
      rw [UInt64.lt_iff_toNat_lt, hshl13, hBsz64]; have := hBufRel.fit; omega
    have hloc0_0 : locs0[0]? = some (.i64 (UInt64.ofNat B.size)) := rfl
    have hloc1_0 : locs0[1]? = some (.i64 j) := rfl
    have hloc2_0 : locs0[2]? = some (.i64 0) := rfl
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
    have hProlSplit1 :
        ([ .local_get 0, .i64_const (UInt64.ofNat capWords), .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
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
    have hBodySplit :
        ([ .local_get 0, .i64_const (UInt64.ofNat capWords), .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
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
          .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .global_get Lyt.gBufPhase, .i64_eqz,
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
          .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id) ] := rfl
    rw [hBodySplit, evalInstrs_append, hProlSplit1, evalInstrs_append, hG12] at hcall; dsimp only [] at hcall
    -- Guard 3: B.size < hdrMinWords
    rw [evalInstrs_cons] at hcall; simp only [evalInstr, stepInstr, hloc0_0] at hcall
    rw [evalInstrs_cons] at hcall; simp only [evalInstr, stepInstr] at hcall
    rw [evalInstrs_cons] at hcall; simp only [evalInstr, stepInstr] at hcall
    by_cases hhdrLt : B.size < hdrMinWords
    · have hlt3 : UInt64.ofNat B.size < UInt64.ofNat hdrMinWords := by rw [UInt64.lt_iff_toNat_lt, hBsz64, hHdrMin64]; exact hhdrLt
      rw [evalInstrs_cons] at hcall
      simp only [hlt3, decide_true, boolToI32_true, evalInstr_if_empty_true] at hcall
      rw [evalInstrs_emitDeclineRet hm oracle wf (0 :: [1]) locs0 st hgsz0 hst0Val] at hcall
      dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
      exact ⟨fun h0 => False.elim (setStatus1_ne' h0 (by decide)), fun h2 => False.elim (setStatus1_ne' h2 (by decide))⟩
    · have hhdrGe : hdrMinWords ≤ B.size := by omega
      have hng3 : ¬ (UInt64.ofNat B.size < UInt64.ofNat hdrMinWords) := by
        rw [UInt64.lt_iff_toNat_lt, hBsz64, hHdrMin64]; omega
      rw [evalInstrs_cons] at hcall
      simp only [hng3, decide_false, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil] at hcall
      -- Guard 4: j ≥ highBit
      rw [evalInstrs_cons] at hcall; simp only [evalInstr, stepInstr, hloc1_0] at hcall
      rw [evalInstrs_cons] at hcall; simp only [evalInstr, stepInstr] at hcall
      rw [evalInstrs_cons] at hcall; simp only [evalInstr, stepInstr] at hcall
      by_cases hjGe : highBit ≤ j
      · rw [evalInstrs_cons] at hcall
        simp only [hjGe, decide_true, boolToI32_true, evalInstr_if_empty_true] at hcall
        rw [evalInstrs_emitDeclineRet hm oracle wf (0 :: [1]) locs0 st hgsz0 hst0Val] at hcall
        dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
        exact ⟨fun h0 => False.elim (setStatus1_ne' h0 (by decide)), fun h2 => False.elim (setStatus1_ne' h2 (by decide))⟩
      · rw [evalInstrs_cons] at hcall
        simp only [hjGe, decide_false, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil] at hcall
        -- Now evaluate the phase prologue!
        have hB2lt : 2 < B.size := by omega
        have hB5lt : 5 < B.size := by omega
        have hB2eq : B[2]'hB2lt = kS := by simp [kS, hB2lt]
        have hB5eq : B[5]'hB5lt = B.getD 5 0 := by simp [hB5lt]
        have hB2rd : readU64LE bufMem.data 16 = some kS := by rw [← hB2eq]; exact hBufRel.words 2 hB2lt
        have hB5rd : readU64LE bufMem.data 40 = some (B.getD 5 0) := by rw [← hB5eq]; exact hBufRel.words 5 hB5lt
        let baseOff : Nat := if kS ≤ j then LC else 0
        have hBaseLe : baseOff ≤ B.size := by dsimp [baseOff]; split <;> omega
        let subLen : Nat := B.size - baseOff
        have hBaseOff64 : UInt64.ofNat baseOff = if kS ≤ j then B.getD 5 0 else 0 := by
          dsimp [baseOff, LC]; split
          · exact UInt64.ofNat_toNat
          · rfl
        have hBaseOffToNat : (UInt64.ofNat baseOff).toNat = baseOff := u64_ofNat_toNat_of_lt (by omega)
        have hSubEq : UInt64.ofNat B.size - UInt64.ofNat baseOff = UInt64.ofNat subLen := by
          apply UInt64.toNat_inj.mp
          rw [u64_sub_toNat_of_le (by rw [hBsz64, hBaseOffToNat]; exact hBaseLe), hBsz64, hBaseOffToNat,
            u64_ofNat_toNat_of_lt (by omega)]
        have hSub64 : (UInt64.ofNat subLen).toNat = subLen := u64_ofNat_toNat_of_lt (by omega)
        have hTargBufEq : B.extract baseOff B.size = targetBuf := by
          dsimp [baseOff, targetBuf]
          split
          · rfl
          · exact Array.ext (by simp) (fun _ _ _ => by simp)
        let locsA : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 j, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0]
        let locsB : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 j, .i64 0, .i64 1, .i64 0, .i64 0, .i64 0, .i64 0]
        let locsC : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 targetJ,
          .i64 (UInt64.ofNat baseOff), .i64 (UInt64.ofNat targetPhase), .i64 0, .i64 0, .i64 0, .i64 0]
        let locs1 : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 targetJ,
          .i64 (UInt64.ofNat baseOff), .i64 (UInt64.ofNat targetPhase), .i64 (UInt64.ofNat subLen), .i64 0, .i64 0, .i64 0]
        have hprolPre : evalInstrs mod oracle wf 1 [1]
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
              .local_get 0, .local_get 3, .i64_sub, .local_tee 5, .i64_const (UInt64.ofNat hdrMinWords), .i64_lt_u ]
            [] locs0 st =
            .normal [.i32 (if decide (UInt64.ofNat subLen < UInt64.ofNat hdrMinWords) then 1 else 0)] locs1 st := by
          have hloc3A : locsA[3]? = some (.i64 0) := rfl
          have hloc4A : locsA[4]? = some (.i64 0) := rfl
          have hloc2B : locsB[2]? = some (.i64 j) := rfl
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
              ] []) [boolToI32 (decide (kS ≤ j))] locsB st = .normal [] locsC st := by
            by_cases hcmp : kS ≤ j
            · have hB5bne : (B.getD 5 0 != 0) = true := bne_iff_ne.mpr hB5Ne
              simp only [hcmp, decide_true, boolToI32_true, evalInstr_if_empty_true]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hBufGet, memAddrNat, hBufRel.is64, ↓reduceIte, show (40 : UInt64).toNat + 0 = 40 by decide, hB5rd]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hB5bne, boolToI32_true]
              rw [evalInstrs_singleton, evalInstr_if_empty_true]
              let locsB1 : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 (j - kS), .i64 0, .i64 1, .i64 0, .i64 0, .i64 0, .i64 0]
              let locsB2 : Array Val := #[.i64 (UInt64.ofNat B.size), .i64 j, .i64 (j - kS), .i64 (B.getD 5 0), .i64 1, .i64 0, .i64 0, .i64 0, .i64 0]
              have hloc3B1 : locsB1[3]? = some (.i64 0) := rfl
              have hloc4B2 : locsB2[4]? = some (.i64 1) := rfl
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc2B]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hBufGet, memAddrNat, hBufRel.is64, ↓reduceIte, show (16 : UInt64).toNat + 0 = 16 by decide, hB2rd]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle wf 1 [0, 0, 1] [] locsB st hloc2B]; dsimp only []
              have hsetB1 : locsB.set 2 (.i64 (j - kS)) (by simp [locsB]) = locsB1 := rfl; rw [hsetB1]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hBufGet, memAddrNat, hBufRel.is64, ↓reduceIte, show (40 : UInt64).toNat + 0 = 40 by decide, hB5rd]
              rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle wf 1 [0, 0, 1] [] locsB1 st hloc3B1]; dsimp only []
              have hsetB2 : locsB1.set 3 (.i64 (B.getD 5 0)) (by simp [locsB1]) = locsB2 := rfl; rw [hsetB2]
              rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
              rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle wf 1 [0, 0, 1] [] locsB2 st hloc4B2]
              have hfinC : locsB2.set 4 (.i64 2) (by simp [locsB2]) = locsC := by
                simp only [locsB2, locsC, targetJ, targetPhase, hBaseOff64, hcmp, ↓reduceIte]; rfl
              rw [hfinC]
            · simp only [hcmp, decide_false, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil]
              have hfinC : locsB = locsC := by
                simp only [locsB, locsC, targetJ, targetPhase, hBaseOff64, hcmp, ↓reduceIte]; rfl
              rw [hfinC]
          rw [evalInstrs_cons, hifPhase]; dsimp only []
          have hloc0C : locsC[0]? = some (.i64 (UInt64.ofNat B.size)) := rfl
          have hloc3C : locsC[3]? = some (.i64 (UInt64.ofNat baseOff)) := rfl
          have hng5 : ¬ (UInt64.ofNat B.size < UInt64.ofNat baseOff) := by
            rw [UInt64.lt_iff_toNat_lt, hBsz64, hBaseOffToNat]; omega
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc3C]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc0C]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hng5, decide_false, boolToI32_false]
          rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc0C]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc3C]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hSubEq]
          have htee5 : evalInstr mod oracle wf 1 [1] (.local_tee 5) [.i64 (UInt64.ofNat subLen)] locsC st =
              .normal [.i64 (UInt64.ofNat subLen)] locs1 st := rfl
          rw [evalInstrs_cons, htee5]; dsimp only []
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_singleton]; simp only [evalInstr, stepInstr, boolToI32]
        have hProlSplit2 :
            ([ .local_get 1, .local_set 2, .i64_const 0, .local_set 3, .i64_const 1, .local_set 4,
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
              .local_get 0, .local_get 3, .i64_sub, .local_tee 5, .i64_const (UInt64.ofNat hdrMinWords), .i64_lt_u ] ++
            [.if_ .empty (Driver.emitDeclineRet Lyt) []] := rfl
        rw [hProlSplit2, evalInstrs_append, hprolPre] at hcall; dsimp only [] at hcall
        by_cases hSubLt : subLen < hdrMinWords
        · have hlt6 : UInt64.ofNat subLen < UInt64.ofNat hdrMinWords := by
            rw [UInt64.lt_iff_toNat_lt, hSub64, hHdrMin64]; exact hSubLt
          rw [evalInstrs_singleton] at hcall
          simp only [hlt6, decide_true, ↓reduceIte, evalInstr_if_empty_true] at hcall
          rw [evalInstrs_emitDeclineRet hm oracle wf (0 :: [1]) locs1 st hgsz0 hst0Val] at hcall
          dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
          exact ⟨fun h0 => False.elim (setStatus1_ne' h0 (by decide)), fun h2 => False.elim (setStatus1_ne' h2 (by decide))⟩
        · have hSubGe : hdrMinWords ≤ subLen := by omega
          have hng6 : ¬ (UInt64.ofNat subLen < UInt64.ofNat hdrMinWords) := by
            rw [UInt64.lt_iff_toNat_lt, hSub64, hHdrMin64]; omega
          rw [evalInstrs_singleton] at hcall
          simp only [hng6, decide_false, Bool.false_eq_true, ↓reduceIte, evalInstr_if_empty_false, evalInstrs_nil] at hcall
          -- Now evaluate the init/load/set-PLO-PHI block, producing `mPre` and `stMid`!
          let mPre : L.Mem := (bufMemCfg cfg targetBuf r targetJ).setG cfg.modeGlob (r.glob cfg.modeGlob)
          let bodyMid : List Instr :=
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
          have hMid : ∃ stMid locsMid,
              evalInstrs mod oracle wf 1 [1] bodyMid [] locs1 st = .exhausted ∨
              evalInstrs mod oracle wf 1 [1] bodyMid [] locs1 st = .trap ∨
              (evalInstrs mod oracle wf 1 [1] bodyMid [] locs1 st = .ret [.i64 0] stMid ∧
                stMid.globals[Lyt.gStatus]? = some (.i32 1)) ∨
              (evalInstrs mod oracle wf 1 [1] bodyMid [] locs1 st = .normal [] locsMid stMid ∧
                MemRel tab Lyt true mPre stMid ∧
                stMid.mems[Lyt.memBuf]? = some bufMem ∧
                stMid.globals[Lyt.gBufPhase]? = some (.i64 (UInt64.ofNat targetPhase))) := by
            have hloc4_1 : locs1[4]? = some (.i64 (UInt64.ofNat targetPhase)) := rfl
            have hsplit0 : bodyMid =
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
                  ) [],
                  .i32_const 1, .global_set Lyt.gFrozenRO,
                  .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
                  .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id) ] := rfl
            by_cases hp0 : phase = 0
            · have hs := hinv.state
              simp only [hp0, ↓reduceIte] at hs
              obtain ⟨hmsz, hgsz, harrMems, hromRel, hg0, hg1, hgI64, hTramp, hrEq⟩ := hs
              have hnb := hm.nbEq; have hnw := hm.nwEq; have hng := hm.ngEq; have hnresEq := hm.nresEq
              have hbp0 : st.globals[Lyt.gBufPhase]? = some (.i64 0) :=
                hgI64 Lyt.gBufPhase (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen])
                  (by simp [WasmLayout.gBufPhase, WasmLayout.totalGlobals])
              obtain ⟨stZ, hevZ, hmZ, htbZ, hgszZ, hzeroZ, hothZ⟩ :=
                evalInstrs_zeroByteLens hm oracle wf 1 [0, 1] locs1 (tab.nb + tab.nw) (by omega) st hgsz
                  (fun q hq => ⟨0, hgI64 (Lyt.gLen q) (by simp [WasmLayout.gLen]; omega)
                    (by simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega)⟩)
              obtain ⟨stO, hevO, hmO, htbO, hgszO, hownO, hothO⟩ :=
                evalInstrs_setOwnedLens' hm oracle wf 1 [0, 1] locs1 cfg.ownedIds hcfg.ownedDom stZ (by rw [hgszZ, hgsz])
                  (fun a ha => by
                    have ⟨_, hlt⟩ := tab.pos64_lt (hcfg.ownedDom a ha)
                    exact ⟨0, hzeroZ (tab.pos64 a) hlt⟩)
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
                  ⟨0, by rw [hglO_nonLen _ (fun q hq => by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gLen]; omega)]; exact hgI64 Lyt.gBufLen (by simp [WasmLayout.gBufLen, WasmLayout.gSolLen]; omega) (by simp [WasmLayout.gBufLen, WasmLayout.totalGlobals, WasmLayout.gSolLen])⟩,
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
              have h0neT : (0 : UInt64) ≠ UInt64.ofNat targetPhase := by
                dsimp [targetPhase]; split <;> decide
              obtain ⟨stMid, locsMid, hR⟩ := caCheckB2_reload hm hcfg oracle wf B bufMem hBufRel r j
                baseOff hBaseLe targetPhase targetBuf hTargBufEq targetJ (by dsimp [hdrMinWords, subLen] at hSubGe; omega)
                false (freshWorkerMem cfg) stO 0 hrelO hBufO hbpO h0neT
                (fun _ _ => rfl)
                (fun a _ => by rw [hrEq])
                (fun s _ _ hno => by simp [freshWorkerMem, L.Mem.arr64, List.contains_eq_mem, hno])
                (fun g _ _ _ => by rw [hrEq])
              refine ⟨stMid, locsMid, ?_⟩
              rw [hsplit0, evalInstrs_append, hstep1]; dsimp only []
              exact hR
            · -- `phase ≠ 0` (`phase = 1` or `phase = 2`)
              have hs := hinv.state
              simp only [hp0, ↓reduceIte] at hs
              obtain ⟨hrelT, hbpT, hbyT, hfrzT, hothT⟩ := hs
              have hphNe0 : (UInt64.ofNat phase == 0) = false := by
                have := hinv.phaseLe
                rcases (show phase = 1 ∨ phase = 2 by omega) with rfl | rfl <;> decide
              have hstep1Skip : evalInstrs mod oracle wf 1 [1]
                  [ .global_get Lyt.gBufPhase, .i64_eqz,
                    .if_ .empty (
                      ((List.range (tab.nb + tab.nw)).flatMap fun p => [.i64_const 0, .global_set (Lyt.gLen p)]) ++
                      (cfg.ownedIds.flatMap fun a => [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))])
                    ) [] ] [] locs1 st = .normal [] locs1 st := by
                rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hbpT]
                rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hphNe0, boolToI32_false]
                rw [evalInstrs_singleton, evalInstr_if_empty_false, evalInstrs_nil]
              by_cases hsame : phase = targetPhase
              · have hBcurEq : (if phase = 1 then B else B.extract LC B.size) = targetBuf := by
                  rw [hsame]; dsimp [targetPhase, targetBuf]; split <;> simp
                have hfrzSame : ∀ i (hi : i < cfg.frozenIds.length), r.arr64 cfg.frozenIds[i] = bufImgCfg targetBuf i := by
                  intro i hi; rw [← hBcurEq]; exact hfrzT i hi
                obtain ⟨stF, hevF, hrelF, hBufF, hbpF⟩ := caCheckB2_finish hm hcfg oracle wf B bufMem r j
                  baseOff targetPhase targetBuf targetJ true r st 0 0 0 hrelT hBufGet (hsame ▸ hbpT)
                  hbyT hfrzSame (fun _ _ => rfl) hothT (fun _ _ _ _ => rfl)
                refine ⟨stF, locs1, Or.inr (Or.inr (Or.inr ⟨?_, hrelF, hBufF, hbpF⟩))⟩
                rw [hsplit0, evalInstrs_append, hstep1Skip]; dsimp only []
                rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hbpT, hsame]
                rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc4_1]
                rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, bne_self_eq_false, boolToI32_false]
                rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
                exact hevF
              · have hneU64 : UInt64.ofNat phase ≠ UInt64.ofNat targetPhase := by
                  intro heq
                  have h1 := congrArg UInt64.toNat heq
                  have := hinv.phaseLe
                  have htpLe : targetPhase ≤ 2 := by dsimp [targetPhase]; split <;> decide
                  rw [u64_ofNat_toNat_of_lt (by omega), u64_ofNat_toNat_of_lt (by omega)] at h1
                  exact hsame h1
                obtain ⟨stMid, locsMid, hR⟩ := caCheckB2_reload hm hcfg oracle wf B bufMem hBufRel r j
                  baseOff hBaseLe targetPhase targetBuf hTargBufEq targetJ (by dsimp [hdrMinWords, subLen] at hSubGe; omega)
                  true r st (UInt64.ofNat phase) hrelT hBufGet hbpT hneU64
                  hbyT (fun _ _ => rfl) hothT (fun _ _ _ _ => rfl)
                refine ⟨stMid, locsMid, ?_⟩
                rw [hsplit0, evalInstrs_append, hstep1Skip]; dsimp only []
                exact hR
          -- Now run `check` in mode 2 on `mPre` (`bufMemCfg cfg targetBuf r targetJ`)!
          obtain ⟨stMid, locsMid, hMidCase⟩ := hMid
          rcases hMidCase with heM | htM | ⟨hretM, hst1M⟩ | ⟨hevM, hrelM, hBufM, hbpM⟩
          · rw [heM] at hcall; cases hcall
          · rw [htM] at hcall; cases hcall
          · rw [hretM] at hcall; dsimp only [] at hcall
            have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
            exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq' hst1M h (by decide)),
                   fun h2 => absurd h2 (fun h => status_ne_of_eq' hst1M h (by decide))⟩
          · rw [hevM] at hcall; dsimp only [] at hcall
            have hm2Eq : mPre.setG cfg.modeGlob 2 = bufMemCfg cfg targetBuf r targetJ := by
              cases r with
              | mk by_ wo_ gl_ =>
                simp only [mPre, bufMemCfg, L.Mem.setG, L.Mem.mk.injEq, true_and]
                funext g; by_cases hgm : g = cfg.modeGlob <;> simp [hgm, hcfg.modeNePlo, hcfg.modeNePhi]
            rcases evalInstrs_emitRunCheck hpm hcfg oracle wf 1 [1] hget hlook hnp 2 mPre locsMid stMid hrelM with
              he | ht | ⟨st2, hev2, hpost2⟩
            · rw [he] at hcall; cases hcall
            · rw [ht] at hcall; cases hcall
            · rw [hev2] at hcall; dsimp only [] at hcall
              rcases hpost2 with hs1 | ⟨hs2, e2, k2, herr2, hrun2, hne2, hcode2⟩ | ⟨hs0, rs₂, r', hrun2, hrel2, hfr2, hres2⟩
              · rw [evalInstrs_emitCheckStatusRet_exhausted mod oracle wf [1] locsMid st2 hs1] at hcall
                dsimp only [] at hcall; have ⟨_, hstEq⟩ := callResult_ok_i64_inj hcall; subst hstEq
                exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq' hs1 h (by decide)),
                       fun h2 => absurd h2 (fun h => status_ne_of_eq' hs1 h (by decide))⟩
              · rw [evalInstrs_emitCheckStatusRet_abort mod oracle wf [1] locsMid st2 hs2 herr2] at hcall
                dsimp only [] at hcall; have ⟨hkEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hkEq; subst hstEq
                rw [hm2Eq] at hrun2
                exact ⟨fun h0 => absurd h0 (fun h => status_ne_of_eq' hs2 h (by decide)),
                       fun _ => ⟨herr2, e2, hrun2, hne2, hcode2⟩⟩
              · rw [evalInstrs_emitCheckStatusRet_ok mod oracle wf [1] locsMid st2 hs0] at hcall
                dsimp only [] at hcall
                have hr2Get : st2.globals[Lyt.gRes 0]? = some (.i64 (rs₂.headD 0)) :=
                  gRes0_headD' (by rw [hm.nresEq]; exact hnres) hres2
                rw [evalInstrs_singleton] at hcall; simp only [evalInstr, stepInstr, hr2Get] at hcall
                have ⟨hresEq, hstEq⟩ := callResult_ok_i64_inj hcall; subst hresEq; subst hstEq
                rw [hm2Eq] at hrun2 hfr2
                have hFrzKept : ∀ i (hi : i < cfg.frozenIds.length),
                    r'.arr64 cfg.frozenIds[i] = bufImgCfg targetBuf i := by
                  intro i hi
                  have hdom := hcfg.frozenDom cfg.frozenIds[i] (List.getElem_mem hi)
                  have hmemF : wordIdx tab cfg.frozenIds[i] ∈ Lyt.frozenW := by
                    simp only [Lyt, driverLayout]
                    exact List.mem_map.mpr ⟨cfg.frozenIds[i], List.getElem_mem hi, rfl⟩
                  have hkeq := (hfr2.frozenKept rfl).2 cfg.frozenIds[i] hdom hmemF
                  have hidx : cfg.frozenIds.idxOf? cfg.frozenIds[i] = some i :=
                    List.idxOf?_eq_some_iff.mpr ⟨hi, rfl, fun k hk heq =>
                      List.pairwise_iff_getElem.mp hcfg.frozenNodup k i (by omega) hi hk heq⟩
                  simpa [bufMemCfg, L.Mem.arr64, hidx] using hkeq
                have hBuf2 : st2.mems[Lyt.memBuf]? = some bufMem := by rw [hfr2.extraMemsEq.2.2]; exact hBufM
                have hbp2 : st2.globals[Lyt.gBufPhase]? = some (.i64 (UInt64.ofNat targetPhase)) := by
                  rw [hfr2.extraGlobsEq.2.2]; exact hbpM
                have hTpLe : targetPhase ≤ 2 := by dsimp [targetPhase]; split <;> decide
                have hTpNe0 : targetPhase ≠ 0 := by dsimp [targetPhase]; split <;> decide
                have hTpBuf : (if targetPhase = 1 then B else B.extract LC B.size) = targetBuf := by
                  dsimp [targetPhase, targetBuf]; split <;> simp
                have hInv' : WorkerInv2 tab Lyt cfg B r' targetPhase st2 := {
                  bufRel := ⟨bufMem, hBuf2, hBufRel⟩
                  phaseLe := hTpLe
                  state := by
                    have hnb := hm.nbEq; have hnw := hm.nwEq
                    simp only [hTpNe0, ↓reduceIte]
                    refine ⟨hrel2, hbp2, ?_, fun i hi => by rw [hTpBuf]; exact hFrzKept i hi, ?_⟩
                    · intro a ha
                      obtain ⟨l1, _, hgl1, _, ha8_1⟩ := hrelM.arr8Rel a ha
                      obtain ⟨l2, _, hgl2, _, ha8_2⟩ := hrel2.arr8Rel a ha
                      have hp8 := tab.pos8_lt ha
                      have heq := hfr2.lensEq (tab.pos8 a) (by omega)
                      rw [hgl2, hgl1] at heq
                      have h2 : l2 = l1 := Val.i64.inj (Option.some.inj heq)
                      have hsz0 : (r'.arr8 a).size = 0 := by
                        have h3 : (UInt64.ofNat (r'.arr8 a).size).toNat = 0 := by
                          rw [← ha8_2.lenEq, h2, ha8_1.lenEq]; rfl
                        have := ha8_2.lenLt; have : maxByteLen = 2 ^ 34 := rfl
                        rwa [u64_ofNat_toNat_of_lt (by omega)] at h3
                      exact Array.eq_empty_of_size_eq_zero hsz0
                    · intro s hs hnf hno
                      obtain ⟨l1, _, hgl1, _, ha64_1⟩ := hrelM.arr64Rel s hs
                      obtain ⟨l2, _, hgl2, _, ha64_2⟩ := hrel2.arr64Rel s hs
                      have hp64 := tab.pos64_lt hs
                      have heq := hfr2.lensEq (tab.pos64 s) (by omega)
                      rw [hgl2, hgl1] at heq
                      have h2 : l2 = l1 := Val.i64.inj (Option.some.inj heq)
                      have hsz0 : (r'.arr64 s).size = 0 := by
                        have h3 : (UInt64.ofNat (r'.arr64 s).size).toNat = 0 := by
                          have hidxN : cfg.frozenIds.idxOf? s = none := List.idxOf?_eq_none_iff.mpr hnf
                          rw [← ha64_2.lenEq, h2, ha64_1.lenEq]
                          simp [mPre, L.Mem.setG, bufMemCfg, L.Mem.arr64, hidxN, List.contains_eq_mem, hno]
                        have := ha64_2.lenLt
                        rwa [u64_ofNat_toNat_of_lt (by omega)] at h3
                      exact Array.eq_empty_of_size_eq_zero hsz0
                }
                exact ⟨fun _ => ⟨rs₂, r', hrun2, rfl, hFrzKept, hInv'⟩,
                       fun h2 => absurd h2 (fun h => status_ne_of_eq' hs0 h (by decide))⟩

end ConAguaWasm.Compiler
