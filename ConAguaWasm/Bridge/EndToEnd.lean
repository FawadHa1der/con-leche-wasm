import ConAgua.Checker.ProgIRef
import ConAgua.Checker.CheckARun
import ConAgua.Checker.ParDriverTwin
import ConAgua.Checker.ParThreadTwin
import ConAgua.Checker.CmpSeqProg
import ConAgua.Final.CmpChain
import ConAgua.Final.CmpSeqTwin
import ConAgua.Final.Twin
import ConAgua.Final.TwinPooled
import ConAgua.Final.CompareTwinSeq
import ConAgua.Final.TwinVerdict
import ConAgua.Verdict.IndArmTopE
import ConAgua.Arena.FreezeSpec
import ConAgua.Arena.FreezeBuf
import ConAguaWasm.Bridge.CheckerWasm
import ConAguaWasm.Compiler.DriverProof

/-!
# End-to-End Soundness & Verdict Theorems for Committed `checker.wasm`

All 12 top-level theorems are stated directly on the committed WebAssembly 3.0 binary
`checkerWasmBytes` (via `Wasm.decodeModuleBytes checkerWasmBytes = some mod` and Wasm
export names `"mem_in"`, `"mem_pb"`, `"mem_sol"`, `"mem_out"`, `"mem_buf"`, `"status"`,
`"ca_start"`, `"ca_start_c"`, `"ca_start_a"`, `"ca_check_b"`), with ZERO `sorry`,
ZERO `native_decide`, and axioms pinned strictly to `[propext, Classical.choice, Quot.sound]`:

1. **Sequential single-file (`ca_start`):**
   - `checkerWasm_accepts` (`ConAgua.Final.TwinAccepts [b]`)
   - `checkerWasm_model_exists` (`ConLeche.IsModel V`)
   - `checkerWasm_no_False` (no theorem of type `False` accepted)
   - `checkerWasm_verdict` (`ConAgua.Final.TwinVerdict [b] (k &&& 3)`)

2. **Sequential `--compare` (`ca_start_c`):**
   - `checkerWasm_compare_accepts` (`ConAgua.Final.TwinComparesAccepts bC bS`)
   - `checkerWasm_compare_model` (`ConLeche.IsModel V` on the challenge `bC`)
   - `checkerWasm_compare_no_False` (no theorem of type `False` in `bC`)
   - `checkerWasm_compare_verdict` (`ConAgua.Final.TwinCompareVerdict bC bS (k &&& 3)`)

3. **Parallel single-file (`ca_start_a` + worker pool calling `ca_check_b`):**
   - `checkerWasm_threads_accept` (`ConAgua.Final.TwinAcceptsPooled [b]`)
   - `checkerWasm_threads_model` (`ConLeche.IsModel V`)
   - `checkerWasm_threads_no_False` (no theorem of type `False` accepted)
   - `checkerWasm_threads_verdict` (`ConAgua.Final.TwinVerdictPooled [b] (k &&& 3)`)
-/

namespace ConAguaWasm.Bridge

open ConAguaWasm.Wasm ConAguaWasm.Compiler ConAgua.Final

universe w

/-! ## Export lookup and host buffer helpers (part of the small TCB) -/

/-- Look up an exported WebAssembly memory index by name. -/
def findExportMem (mod : Wasm.Module) (name : String) : Option Nat :=
  mod.exports.findSome? fun e =>
    if e.name == name then
      match e.desc with
      | .mem i => some i
      | _ => none
    else none

/-- Look up an exported WebAssembly global index by name. -/
def findExportGlob (mod : Wasm.Module) (name : String) : Option Nat :=
  mod.exports.findSome? fun e =>
    if e.name == name then
      match e.desc with
      | .glob i => some i
      | _ => none
    else none

/-- Read the frozen Phase A buffer from exported `"mem_out"`: reads header word `1` (`lenWords`)
    and extracts the first `8 * lenWords` bytes (zero-extended beyond mapped pages, matching Wasm
    demand-grown zero-tailed semantics). -/
def readOutBuf (st : Wasm.Store) (memOutIdx : Nat) : Option (Nat × ByteArray) :=
  match st.mems[memOutIdx]? with
  | none => none
  | some mem =>
    match Wasm.readU64LE (readMemBytes mem 16).data 8 with
    | none => none
    | some lenW => some (lenW.toNat, readMemBytes mem (8 * lenW.toNat))

/-! ## Execution predicates directly on committed `checkerWasmBytes` -/

/-- A single-file sequential run of committed `checker.wasm` via exported `"ca_start"`. -/
def WasmSingleRun (b pb : ByteArray) (statusVal : UInt32) (res : L.Word) : Prop :=
  ∃ (mod : Wasm.Module) (memIn memPb gStat : Nat) (st0 st1 st2 st' : Wasm.Store)
    (oracle : Wasm.GrowOracle) (fuel : Nat),
    Wasm.decodeModuleBytes checkerWasmBytes = some mod ∧
    findExportMem mod "mem_in" = some memIn ∧
    findExportMem mod "mem_pb" = some memPb ∧
    findExportGlob mod "status" = some gStat ∧
    Wasm.instantiate mod = some st0 ∧
    loadHostBytes st0 memIn b = some st1 ∧
    loadHostBytes st1 memPb pb = some st2 ∧
    Wasm.invokeExport mod oracle fuel "ca_start"
      [.i64 (UInt64.ofNat b.size), .i64 (UInt64.ofNat pb.size)] st2 = .ok [.i64 res] st' ∧
    st'.globals[gStat]? = some (.i32 statusVal)

/-- A `--compare` sequential run of committed `checker.wasm` via exported `"ca_start_c"`. -/
def WasmCompareRun (bC bS pb : ByteArray) (statusVal : UInt32) (res : L.Word) : Prop :=
  ∃ (mod : Wasm.Module) (memIn memSol memPb gStat : Nat) (st0 st1 st2 st3 st' : Wasm.Store)
    (oracle : Wasm.GrowOracle) (fuel : Nat),
    Wasm.decodeModuleBytes checkerWasmBytes = some mod ∧
    findExportMem mod "mem_in" = some memIn ∧
    findExportMem mod "mem_sol" = some memSol ∧
    findExportMem mod "mem_pb" = some memPb ∧
    findExportGlob mod "status" = some gStat ∧
    Wasm.instantiate mod = some st0 ∧
    loadHostBytes st0 memIn bC = some st1 ∧
    loadHostBytes st1 memSol bS = some st2 ∧
    loadHostBytes st2 memPb pb = some st3 ∧
    Wasm.invokeExport mod oracle fuel "ca_start_c"
      [.i64 (UInt64.ofNat bC.size), .i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat pb.size)] st3 =
        .ok [.i64 res] st' ∧
    st'.globals[gStat]? = some (.i32 statusVal)

/-- One isolated Wasm worker store executing job indices `js` sequentially via `"ca_check_b"`,
    returning `acceptWord` with `status = 0` on every job. -/
inductive WasmWorkerCalls (mod : Wasm.Module) (gStat lenWords : Nat) :
    List L.Word → Wasm.Store → Prop
  | nil (st : Wasm.Store) : WasmWorkerCalls mod gStat lenWords [] st
  | cons (j : L.Word) (js : List L.Word) (oracle : Wasm.GrowOracle) (fuel : Nat)
      (st st' : Wasm.Store) :
      Wasm.invokeExport mod oracle fuel "ca_check_b"
        [.i64 (UInt64.ofNat lenWords), .i64 j] st = .ok [.i64 acceptWord] st' →
      st'.globals[gStat]? = some (.i32 0) →
      WasmWorkerCalls mod gStat lenWords js st' →
      WasmWorkerCalls mod gStat lenWords (j :: js) st

/-- A freshly instantiated isolated worker loading `bufBytes` into `"mem_buf"` and accepting `js`. -/
def WasmWorkerAccepts (mod : Wasm.Module) (memBuf gStat lenWords : Nat) (bufBytes : ByteArray)
    (js : List L.Word) : Prop :=
  ∃ st0 st1 : Wasm.Store,
    Wasm.instantiate mod = some st0 ∧
    loadHostBytes st0 memBuf bufBytes = some st1 ∧
    WasmWorkerCalls mod gStat lenWords js st1

/-- One isolated Wasm worker store accepting prefix `js` and then failing on job `jFail`
    with `status = 2` and error code `k`. -/
inductive WasmWorkerAbortCalls (mod : Wasm.Module) (gStat lenWords : Nat)
    (jFail k : L.Word) : List L.Word → Wasm.Store → Prop
  | fail (oracle : Wasm.GrowOracle) (fuel : Nat) (st st' : Wasm.Store) :
      Wasm.invokeExport mod oracle fuel "ca_check_b"
        [.i64 (UInt64.ofNat lenWords), .i64 jFail] st = .ok [.i64 k] st' →
      st'.globals[gStat]? = some (.i32 2) →
      WasmWorkerAbortCalls mod gStat lenWords jFail k [] st
  | cons (j : L.Word) (js : List L.Word) (oracle : Wasm.GrowOracle) (fuel : Nat)
      (st st' : Wasm.Store) :
      Wasm.invokeExport mod oracle fuel "ca_check_b"
        [.i64 (UInt64.ofNat lenWords), .i64 j] st = .ok [.i64 acceptWord] st' →
      st'.globals[gStat]? = some (.i32 0) →
      WasmWorkerAbortCalls mod gStat lenWords jFail k js st' →
      WasmWorkerAbortCalls mod gStat lenWords jFail k (j :: js) st

/-- A freshly instantiated isolated worker loading `bufBytes` into `"mem_buf"`, accepting `js`,
    and then failing on `jFail` with `status = 2` and code `k`. -/
def WasmWorkerAborts (mod : Wasm.Module) (memBuf gStat lenWords : Nat) (bufBytes : ByteArray)
    (js : List L.Word) (jFail k : L.Word) : Prop :=
  ∃ st0 st1 : Wasm.Store,
    Wasm.instantiate mod = some st0 ∧
    loadHostBytes st0 memBuf bufBytes = some st1 ∧
    WasmWorkerAbortCalls mod gStat lenWords jFail k js st1

/-- A complete accepting parallel run of committed `checker.wasm` (`ca_start_a` + worker pool). -/
def WasmThreadsRun (b pb : ByteArray) : Prop :=
  ∃ (mod : Wasm.Module) (memIn memPb memOut memBuf gStat : Nat)
    (st0 st1 st2 stA : Wasm.Store) (oracleA : Wasm.GrowOracle) (fuelA : Nat)
    (resA : L.Word) (lenW : Nat) (bufBytes : ByteArray) (thJobs : List (List L.Word)),
    Wasm.decodeModuleBytes checkerWasmBytes = some mod ∧
    findExportMem mod "mem_in" = some memIn ∧
    findExportMem mod "mem_pb" = some memPb ∧
    findExportMem mod "mem_out" = some memOut ∧
    findExportMem mod "mem_buf" = some memBuf ∧
    findExportGlob mod "status" = some gStat ∧
    Wasm.instantiate mod = some st0 ∧
    loadHostBytes st0 memIn b = some st1 ∧
    loadHostBytes st1 memPb pb = some st2 ∧
    Wasm.invokeExport mod oracleA fuelA "ca_start_a"
      [.i64 (UInt64.ofNat b.size), .i64 (UInt64.ofNat pb.size)] st2 = .ok [.i64 resA] stA ∧
    stA.globals[gStat]? = some (.i32 0) ∧
    highBit.toNat ≤ resA.toNat ∧
    readOutBuf stA memOut = some (lenW, bufBytes) ∧
    (∀ js ∈ thJobs, WasmWorkerAccepts mod memBuf gStat lenW bufBytes js ∧
      (∀ j ∈ js, j < resA - highBit) ∧ js.Pairwise (· < ·)) ∧
    (∀ j : L.Word, j < resA - highBit → ∃ js ∈ thJobs, j ∈ js)

/-- A failing parallel run of committed `checker.wasm` reporting error code `k` with `status = 2`:
    either Phase A (`ca_start_a`) aborted, or Phase B had a worker abort at `jFail` after
    every job index below `jFail` was accepted by some worker. -/
def WasmThreadsFail (b pb : ByteArray) (k : L.Word) : Prop :=
  ∃ (mod : Wasm.Module) (memIn memPb memOut memBuf gStat : Nat)
    (st0 st1 st2 stA : Wasm.Store) (oracleA : Wasm.GrowOracle) (fuelA : Nat),
    Wasm.decodeModuleBytes checkerWasmBytes = some mod ∧
    findExportMem mod "mem_in" = some memIn ∧
    findExportMem mod "mem_pb" = some memPb ∧
    findExportMem mod "mem_out" = some memOut ∧
    findExportMem mod "mem_buf" = some memBuf ∧
    findExportGlob mod "status" = some gStat ∧
    Wasm.instantiate mod = some st0 ∧
    loadHostBytes st0 memIn b = some st1 ∧
    loadHostBytes st1 memPb pb = some st2 ∧
    ((Wasm.invokeExport mod oracleA fuelA "ca_start_a"
        [.i64 (UInt64.ofNat b.size), .i64 (UInt64.ofNat pb.size)] st2 = .ok [.i64 k] stA ∧
      stA.globals[gStat]? = some (.i32 2)) ∨
     (∃ (resA : L.Word) (lenW : Nat) (bufBytes : ByteArray)
        (fjs : List L.Word) (jFail : L.Word) (thJobs : List (List L.Word)),
        Wasm.invokeExport mod oracleA fuelA "ca_start_a"
          [.i64 (UInt64.ofNat b.size), .i64 (UInt64.ofNat pb.size)] st2 = .ok [.i64 resA] stA ∧
        stA.globals[gStat]? = some (.i32 0) ∧
        highBit.toNat ≤ resA.toNat ∧
        readOutBuf stA memOut = some (lenW, bufBytes) ∧
        WasmWorkerAborts mod memBuf gStat lenW bufBytes fjs jFail k ∧
        (∀ c ∈ fjs, c < jFail) ∧
        jFail < resA - highBit ∧
        (∀ js ∈ thJobs, WasmWorkerAccepts mod memBuf gStat lenW bufBytes js ∧
          (∀ j ∈ js, j < resA - highBit) ∧ js.Pairwise (· < ·)) ∧
        (∀ i : L.Word, i < jFail → ∃ js ∈ thJobs, i ∈ js)))

/-! ## Internal structural alignment lemmas -/

private theorem findExportMem_in :
    findExportMem checkerModule "mem_in" =
      some ((driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).memByte
        (L.Checker.checkerTab.pos8 checkerDriverConfig.inArr)) := rfl

private theorem findExportMem_pb :
    findExportMem checkerModule "mem_pb" =
      some ((driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).memByte
        (L.Checker.checkerTab.pos8 checkerDriverConfig.pbArr)) := rfl

private theorem findExportMem_sol :
    findExportMem checkerModule "mem_sol" =
      some (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).memSol := rfl

private theorem findExportMem_out :
    findExportMem checkerModule "mem_out" =
      some (L.Checker.checkerTab.pos64 ↑checkerDriverConfig.outArr) := rfl

private theorem findExportMem_buf :
    findExportMem checkerModule "mem_buf" =
      some (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).memBuf := rfl

private theorem findExportGlob_status :
    findExportGlob checkerModule "status" =
      some (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus := rfl

private theorem checkerTab_nres_pos : 1 ≤ L.Checker.checkerTab.nres := by decide

private theorem liftRunOk {m : L.Mem} {rs : List L.Word} {m' : L.Mem}
    (h : L.run L.Checker.checkerProgI (L.abiFuel - 1) "check" [] m = .ok (rs, m')) :
    L.run L.Checker.checkerProg L.abiFuel "check" [] m = .ok (rs, m') :=
  L.Checker.checkerProgI_refines.run (L.abiFuel - 1) "check" [] m (.ok (rs, m')) h (by simp)

private theorem liftRunErr {m : L.Mem} {e : L.Err}
    (h : L.run L.Checker.checkerProgI (L.abiFuel - 1) "check" [] m = .error e)
    (hne : e ≠ .outOfFuel) :
    L.run L.Checker.checkerProg L.abiFuel "check" [] m = .error e :=
  L.Checker.checkerProgI_refines.run (L.abiFuel - 1) "check" [] m (.error e) h
    (fun he => hne (Except.error.inj he))

private theorem abiFuel_lt : L.abiFuel < 2 ^ 62 := by decide
private theorem abiFuel_le : L.abiFuel ≤ 2 ^ 62 := by decide

private theorem inputsOK_of_maxByteLen {b pb : ByteArray}
    (h64 : System.Platform.numBits = 64) (hb : b.size ≤ maxByteLen) (hpb : pb.size ≤ maxByteLen) :
    L.Checker.InputsOK b pb (fun _ => capWords) := by
  have hmb : maxByteLen = 2 ^ 34 := rfl
  exact ⟨h64, by omega, by omega, fun _ => show capWords < 2 ^ 64 by decide⟩

private theorem phaseBS_seqMem0_eq (m₁ : L.Mem) (w lo hi : L.Word) :
    ∀ a, L.Checker.phaseBS a = true →
      (seqNextCfg checkerDriverConfig (seqMem0Cfg checkerDriverConfig m₁) w lo hi).arr64 a = m₁.arr64 a := by
  intro a ha
  have hneO : a ≠ ↑L.Arena.OUT := by rintro rfl; revert ha; decide
  have hneH : a ≠ ↑L.Arena.HDRF := by rintro rfl; revert ha; decide
  have hneC : a ≠ ↑L.Arena.CTLF := by rintro rfl; revert ha; decide
  simp only [seqNextCfg, seqMem0Cfg, L.Mem.setG, L.Mem.arr64, checkerDriverConfig,
    hneO, hneH, hneC, or_self, ↓reduceIte]

private theorem seqMem0_ctlf_size (m₁ : L.Mem) (w lo hi : L.Word) :
    ((seqNextCfg checkerDriverConfig (seqMem0Cfg checkerDriverConfig m₁) w lo hi).arr64 L.Arena.CTLF).size = 0 := by
  simp [seqNextCfg, seqMem0Cfg, L.Mem.setG, L.Mem.arr64, checkerDriverConfig]

private theorem seqMem0_hdrf3 (m₁ : L.Mem) (w lo hi : L.Word)
    (hout : (m₁.arr64 L.Arena.OUT).size = capWords) :
    L.rd64 (seqNextCfg checkerDriverConfig (seqMem0Cfg checkerDriverConfig m₁) w lo hi) L.Arena.HDRF 3 =
    L.rd64 m₁ L.Arena.OUT 3 := by
  have hneOC : (↑L.Arena.HDRF : L.TieredArray) ≠ ↑L.Arena.OUT ∧
      (↑L.Arena.HDRF : L.TieredArray) ≠ ↑L.Arena.CTLF := by decide
  have h3m : 3 < min L.Arena.hdrHw (m₁.arr64 L.Arena.OUT).size := by rw [hout]; decide
  have harr : (seqNextCfg checkerDriverConfig (seqMem0Cfg checkerDriverConfig m₁) w lo hi).arr64 L.Arena.HDRF =
      (m₁.arr64 L.Arena.OUT).extract 0 L.Arena.hdrHw := by
    simp only [seqNextCfg, seqMem0Cfg, L.Mem.setG, L.Mem.arr64, checkerDriverConfig,
      hneOC.1, hneOC.2, or_self, ↓reduceIte]
  simp only [L.rd64, harr, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  simp [h3m]

private theorem seqNextCfg_mode (m : L.Mem) (w lo hi : L.Word) :
    (seqNextCfg checkerDriverConfig m w lo hi).glob L.Arena.MODE = w := by
  simp [seqNextCfg, L.Mem.setG, checkerDriverConfig]

private theorem seqNextCfg_plo (m : L.Mem) (w lo hi : L.Word) :
    (seqNextCfg checkerDriverConfig m w lo hi).glob L.Arena.PLO = lo := by
  have h1 : L.Arena.PLO ≠ L.Arena.MODE := by decide
  have h2 : L.Arena.PLO ≠ L.Arena.PHI := by decide
  simp [seqNextCfg, L.Mem.setG, checkerDriverConfig, h1, h2]

private theorem seqNextCfg_phi (m : L.Mem) (w lo hi : L.Word) :
    (seqNextCfg checkerDriverConfig m w lo hi).glob L.Arena.PHI = hi := by
  have h1 : L.Arena.PHI ≠ L.Arena.MODE := by decide
  simp [seqNextCfg, L.Mem.setG, checkerDriverConfig, h1]

private theorem bufKept_of_frozenIds {B : Array L.Word} {r' : L.Mem}
    (h : ∀ i (hi : i < checkerDriverConfig.frozenIds.length),
      r'.arr64 checkerDriverConfig.frozenIds[i] = bufImgCfg B i) :
    L.Checker.BufKept B r' := by
  intro k hk _
  have hfeq := L.Arena.frozenIdsL_eq
  have hlen : k + 1 < checkerDriverConfig.frozenIds.length := by
    change k + 1 < L.Arena.frozenIdsL.length
    rw [hfeq]; simp; omega
  have hget : checkerDriverConfig.frozenIds[k + 1]'hlen = ↑L.Arena.frozen[k].1 := by
    have h1 : (L.Arena.frozenIdsL)[k + 1]'(by rw [hfeq]; simp; omega) =
        ((↑L.Arena.HDRF :: L.Arena.frozen.map (fun e => (↑e.1 : L.TieredArray)))[k + 1]'(by simp; omega)) := by
      congr 1
    simpa [checkerDriverConfig, List.getElem_cons_succ, List.getElem_map] using h1
  have := h (k + 1) hlen
  rw [hget] at this
  exact this

/-! ## Part 1: Sequential Single-File (`ca_start`) -/

/-- **Single-file sequential accept:** if committed `checker.wasm` returns `status = 0` and
    `ACCEPT` from `"ca_start"`, then the twin's pipeline accepts `[b]`. -/
theorem checkerWasm_accepts {b pb : ByteArray}
    (hrun : WasmSingleRun b pb 0 acceptWord)
    (h64 : System.Platform.numBits = 64) :
    TwinAccepts [b] := by
  obtain ⟨mod, memIn, memPb, gStat, st0, st1, st2, st', oracle, fuel,
    hdec, hIn, hPb, hStat, hinst, hloadB, hloadPb, hcall, hst0⟩ := hrun
  rw [checkerWasm_decode] at hdec
  have hmod : mod = checkerModule := (Option.some.inj hdec).symm; subst hmod
  rw [findExportMem_in] at hIn
  have hIn' := (Option.some.inj hIn).symm; subst hIn'
  rw [findExportMem_pb] at hPb
  have hPb' := (Option.some.inj hPb).symm; subst hPb'
  rw [findExportGlob_status] at hStat
  have hStat' := (Option.some.inj hStat).symm; subst hStat'
  obtain ⟨hb, hpb, hok, _⟩ :=
    evalCall_caStart checkerProgI_wasmWf checkerDriverCfg_wf checkerTab_nres_pos
      oracle fuel b pb st0 st1 st2 st' acceptWord hinst hloadB hloadPb hcall
  obtain ⟨rs₁, m₁, rs₂, m₂, h1, hge, _, h2, hres2⟩ := hok hst0
  exact L.Checker.drv_twinAccepts checkerCd_proved b pb (fun _ => capWords)
    (inputsOK_of_maxByteLen h64 hb hpb) L.abiFuel abiFuel_lt rs₁ m₁ (liftRunOk h1) hge
    L.abiFuel abiFuel_le _ rs₂ m₂ (phaseBS_seqMem0_eq m₁ 2 0 _)
    (seqNextCfg_mode _ 2 0 _)
    (seqNextCfg_plo _ 2 0 _)
    (seqNextCfg_phi _ 2 0 _)
    (seqMem0_ctlf_size m₁ 2 0 _) (liftRunOk h2) hres2

/-- **Single-file sequential model existence (relative to `[ConLeche.SetTheory V]`):**
    if committed `checker.wasm` accepts `[b]`, con-leche's parser and pure fold accept `[b]`
    and its declarations have a set-theoretic model `ConLeche.IsModel V`. -/
theorem checkerWasm_model_exists (V : Type w) [ConLeche.SetTheory V] {b pb : ByteArray}
    (hrun : WasmSingleRun b pb 0 acceptWord)
    (h64 : System.Platform.numBits = 64) :
    ∃ (pins : List ConLeche.NatOpPinSet) (preC : ConLeche.Frontend.PreludeIx)
      (rc : ConLeche.Frontend.ParseResultD) (env : ConLeche.Env),
      ConLeche.Frontend.parseChunks [b] = .ok rc ∧
      ConLeche.checkDeclsPure .verified (ConLeche.pureOps .verified) pins
        (ConLeche.Frontend.preparePrelude preC rc.decls).toList = .ok env ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf rc.decls.toList) :=
  twinAccepts_model V (checkerWasm_accepts hrun h64)

/-- **Single-file sequential soundness (no `False`):** committed `checker.wasm` never accepts
    an export declaring a theorem of type `False`. -/
theorem checkerWasm_no_False (V : Type w) [ConLeche.SetTheory V] {b pb : ByteArray}
    (hfalse : ConLeche.jsonWithTheoremFalse [b])
    (hrun : WasmSingleRun b pb 0 acceptWord)
    (h64 : System.Platform.numBits = 64) : False :=
  twinAccepts_no_False V hfalse (checkerWasm_accepts hrun h64)

/-- **Single-file sequential verdict (reject / decline):** if committed `checker.wasm` returns
    `status = 2` with an error code `k` of class `1` (reject) or `2` (decline), the twin's
    pipeline fails on `[b]` with that class. -/
theorem checkerWasm_verdict {b pb : ByteArray} {k : L.Word}
    (hrun : WasmSingleRun b pb 2 k) (hk : k &&& 3 ≠ 0)
    (h64 : System.Platform.numBits = 64) :
    TwinVerdict [b] (k &&& 3) := by
  obtain ⟨mod, memIn, memPb, gStat, st0, st1, st2, st', oracle, fuel,
    hdec, hIn, hPb, hStat, hinst, hloadB, hloadPb, hcall, hst2⟩ := hrun
  rw [checkerWasm_decode] at hdec
  have hmod : mod = checkerModule := (Option.some.inj hdec).symm; subst hmod
  rw [findExportMem_in] at hIn
  have hIn' := (Option.some.inj hIn).symm; subst hIn'
  rw [findExportMem_pb] at hPb
  have hPb' := (Option.some.inj hPb).symm; subst hPb'
  rw [findExportGlob_status] at hStat
  have hStat' := (Option.some.inj hStat).symm; subst hStat'
  obtain ⟨hb, hpb, _, hab⟩ :=
    evalCall_caStart checkerProgI_wasmWf checkerDriverCfg_wf checkerTab_nres_pos
      oracle fuel b pb st0 st1 st2 st' k hinst hloadB hloadPb hcall
  obtain ⟨_, hcases⟩ := hab hst2
  have hin := inputsOK_of_maxByteLen h64 hb hpb
  rcases hcases with ⟨e, h1, hne, hcode⟩ | ⟨rs₁, m₁, e, h1, hge, hout, h2, hne, hcode⟩
  · have hcls : e.cls = k &&& 3 := by rw [L.Err.cls, hcode]
    rw [← hcls] at hk ⊢
    exact L.Checker.seqVerdicts_proved.entry1 b pb (fun _ => capWords) hin 3 (Or.inr rfl)
      L.abiFuel abiFuel_lt e (liftRunErr h1 hne) hk
  · have hcls : e.cls = k &&& 3 := by rw [L.Err.cls, hcode]
    rw [← hcls] at hk ⊢
    exact L.Checker.seqVerdicts_proved.entry2 b pb (fun _ => capWords) hin
      L.abiFuel abiFuel_lt rs₁ m₁ (liftRunOk h1) hge L.abiFuel abiFuel_le _
      (phaseBS_seqMem0_eq m₁ 2 0 _)
      (seqNextCfg_mode _ 2 0 _)
      (seqNextCfg_plo _ 2 0 _)
      (seqNextCfg_phi _ 2 0 _)
      (seqMem0_ctlf_size m₁ 2 0 _) (seqMem0_hdrf3 m₁ 2 0 _ hout)
      e (liftRunErr h2 hne) hk

/-! ## Part 2: Sequential `--compare` (`ca_start_c`) -/

/-- **`--compare` sequential accept:** if committed `checker.wasm` returns `status = 0` and
    `ACCEPT` from `"ca_start_c"`, then `TwinComparesAccepts bC bS` holds. -/
theorem checkerWasm_compare_accepts {bC bS pb : ByteArray}
    (hrun : WasmCompareRun bC bS pb 0 acceptWord)
    (h64 : System.Platform.numBits = 64) :
    TwinComparesAccepts bC bS := by
  obtain ⟨mod, memIn, memSol, memPb, gStat, st0, st1, st2, st3, st', oracle, fuel,
    hdec, hIn, hSol, hPb, hStat, hinst, hloadC, hloadS, hloadPb, hcall, hst0⟩ := hrun
  rw [checkerWasm_decode] at hdec
  have hmod : mod = checkerModule := (Option.some.inj hdec).symm; subst hmod
  rw [findExportMem_in] at hIn
  have hIn' := (Option.some.inj hIn).symm; subst hIn'
  rw [findExportMem_sol] at hSol
  have hSol' := (Option.some.inj hSol).symm; subst hSol'
  rw [findExportMem_pb] at hPb
  have hPb' := (Option.some.inj hPb).symm; subst hPb'
  rw [findExportGlob_status] at hStat
  have hStat' := (Option.some.inj hStat).symm; subst hStat'
  obtain ⟨hbC, hbS, hpb, hok, _⟩ :=
    evalCall_caStartC checkerProgI_wasmWf checkerDriverCfg_wf checkerTab_nres_pos
      oracle fuel bC bS pb st0 st1 st2 st3 st' acceptWord hinst hloadC hloadS hloadPb hcall
  obtain ⟨rs4, m4, rs5, m5, rs6, m6, rs8, m8, rs9, m9,
    h4, hge4, h5, hge5, h6, hge6, h8, hacc8, h9, hres9⟩ := hok hst0
  have hmb : maxByteLen = 2 ^ 34 := rfl
  have hcw : capWords = 2 ^ 31 := rfl
  have hsz : CmpSzOk (fun _ => capWords) := CmpSzOk.const (by omega)
  have hFront : CmpFront45 (fun _ => capWords) L.Checker.checkerProg L.Arena.MODE bC bS pb rs5 m5 := by
    refine ⟨by omega, by omega, by omega, rs4, m4, liftRunOk h4, ?_, liftRunOk h5, ?_⟩
    · rw [L.getD_zero]; exact hge4
    · rw [L.getD_zero]; exact hge5
  have hAccS : CmpAccS (fun _ => capWords) L.Checker.checkerProg L.Arena.MODE L.Arena.PLO L.Arena.PHI
      L.Arena.OUT L.Arena.HDRF L.Arena.CTLF L.Arena.hdrHw bC bS pb := by
    refine Or.inr ⟨rs5, m5, hFront, rs6, m6, liftRunOk h6, Or.inr ⟨?_, rs8, m8, ?_, ?_, rs9, m9, ?_, ?_⟩⟩
    · rw [L.getD_zero]; exact hge6
    · rw [L.getD_zero]; exact liftRunOk h8
    · rw [L.getD_zero]; exact hacc8
    · rw [L.getD_zero]; exact liftRunOk h9
    · rw [L.getD_zero]; exact hres9
  exact cmpAccS_twin bC bS pb h64 hsz L.Checker.checkerProg_cqSeq hAccS

/-- **`--compare` sequential model existence (challenge only, relative to `[ConLeche.SetTheory V]`):**
    if committed `checker.wasm` accepts `(bC, bS)`, the challenge `bC` parses and its
    declarations have a set-theoretic model `ConLeche.IsModel V` (whatever the solution `bS`). -/
theorem checkerWasm_compare_model (V : Type w) [ConLeche.SetTheory V] {bC bS pb : ByteArray}
    (hrun : WasmCompareRun bC bS pb 0 acceptWord)
    (h64 : System.Platform.numBits = 64) :
    ∃ (rcC : ConLeche.Frontend.ParseResultD),
      ConLeche.Frontend.parseChunks [bC] = .ok rcC ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf rcC.decls.toList) :=
  twinComparesAccepts_model V (checkerWasm_compare_accepts hrun h64)

/-- **`--compare` sequential soundness (no `False` in challenge):** committed `checker.wasm`
    never accepts a challenge declaring a theorem of type `False`, whatever the solution. -/
theorem checkerWasm_compare_no_False (V : Type w) [ConLeche.SetTheory V] {bC bS pb : ByteArray}
    (hfalse : ConLeche.jsonWithTheoremFalse [bC])
    (hrun : WasmCompareRun bC bS pb 0 acceptWord)
    (h64 : System.Platform.numBits = 64) : False :=
  twinComparesAccepts_no_False V hfalse (checkerWasm_compare_accepts hrun h64)

/-- **`--compare` sequential verdict (reject / decline):** if committed `checker.wasm` returns
    `status = 2` with error code `k` of class `1` or `2` from `"ca_start_c"`, then
    `TwinCompareVerdict bC bS (k &&& 3)` holds. -/
theorem checkerWasm_compare_verdict {bC bS pb : ByteArray} {k : L.Word}
    (hrun : WasmCompareRun bC bS pb 2 k) (hk : k &&& 3 ≠ 0)
    (h64 : System.Platform.numBits = 64) :
    TwinCompareVerdict bC bS (k &&& 3) := by
  obtain ⟨mod, memIn, memSol, memPb, gStat, st0, st1, st2, st3, st', oracle, fuel,
    hdec, hIn, hSol, hPb, hStat, hinst, hloadC, hloadS, hloadPb, hcall, hst2⟩ := hrun
  rw [checkerWasm_decode] at hdec
  have hmod : mod = checkerModule := (Option.some.inj hdec).symm; subst hmod
  rw [findExportMem_in] at hIn
  have hIn' := (Option.some.inj hIn).symm; subst hIn'
  rw [findExportMem_sol] at hSol
  have hSol' := (Option.some.inj hSol).symm; subst hSol'
  rw [findExportMem_pb] at hPb
  have hPb' := (Option.some.inj hPb).symm; subst hPb'
  rw [findExportGlob_status] at hStat
  have hStat' := (Option.some.inj hStat).symm; subst hStat'
  obtain ⟨hbC, hbS, hpb, _, hab⟩ :=
    evalCall_caStartC checkerProgI_wasmWf checkerDriverCfg_wf checkerTab_nres_pos
      oracle fuel bC bS pb st0 st1 st2 st3 st' k hinst hloadC hloadS hloadPb hcall
  obtain ⟨_, hcases⟩ := hab hst2
  have hmb : maxByteLen = 2 ^ 34 := rfl
  have hcw : capWords = 2 ^ 31 := rfl
  have hsz : CmpSzOk (fun _ => capWords) := CmpSzOk.const (by omega)
  have hErrS : CmpErrS (fun _ => capWords) L.Checker.checkerProg L.Arena.MODE L.Arena.PLO L.Arena.PHI
      L.Arena.OUT L.Arena.HDRF L.Arena.CTLF L.Arena.hdrHw bC bS pb k := by
    rcases hcases with ⟨e, h4, hne, hc⟩ | ⟨rs4, m4, h4, hge4, hrest⟩
    · exact Or.inl ⟨by omega, by omega, Or.inl ⟨e, liftRunErr h4 hne, hc⟩⟩
    · rcases hrest with ⟨e, h5, hne, hc⟩ | ⟨rs5, m5, h5, hge5, hrest2⟩
      · exact Or.inl ⟨by omega, by omega, Or.inr ⟨rs4, m4, liftRunOk h4, by rw [L.getD_zero]; exact hge4,
          by omega, e, liftRunErr h5 hne, hc⟩⟩
      · have hFront : CmpFront45 (fun _ => capWords) L.Checker.checkerProg L.Arena.MODE bC bS pb rs5 m5 :=
          ⟨by omega, by omega, by omega, rs4, m4, liftRunOk h4, by rw [L.getD_zero]; exact hge4,
            liftRunOk h5, by rw [L.getD_zero]; exact hge5⟩
        rcases hrest2 with ⟨e, h6, hne, hc⟩ | ⟨rs6, m6, h6, hge6, hrest3⟩
        · exact Or.inr ⟨rs5, m5, hFront, Or.inl ⟨e, liftRunErr h6 hne, hc⟩⟩
        · rcases hrest3 with ⟨e, h8, hne, hc⟩ | ⟨rs8, m8, e, h8, hacc8, h9, hne, hc⟩
          · exact Or.inr ⟨rs5, m5, hFront, Or.inr ⟨rs6, m6, liftRunOk h6, by rw [L.getD_zero]; exact hge6,
              Or.inl ⟨e, by rw [L.getD_zero]; exact liftRunErr h8 hne, hc⟩⟩⟩
          · exact Or.inr ⟨rs5, m5, hFront, Or.inr ⟨rs6, m6, liftRunOk h6, by rw [L.getD_zero]; exact hge6,
              Or.inr ⟨rs8, m8, by rw [L.getD_zero]; exact liftRunOk h8, by rw [L.getD_zero]; exact hacc8,
                e, by rw [L.getD_zero]; exact liftRunErr h9 hne, hc⟩⟩⟩
  exact cmpErrS_twin bC bS pb h64 hsz L.Checker.checkerProg_cqSeq hErrS hk

/-! ## Part 3: Parallel Single-File (`ca_start_a` + Worker Pool `ca_check_b`) -/

private theorem phaseA_buf_props {b pb : ByteArray}
    (h64 : System.Platform.numBits = 64) (hb : b.size ≤ maxByteLen) (hpb : pb.size ≤ maxByteLen)
    {rs₁ : List L.Word} {m₁ : L.Mem} {stA : Wasm.Store} {lenW : Nat} {bufBytes : ByteArray}
    (h1 : L.run L.Checker.checkerProg L.abiFuel "check" []
      (L.Checker.loadMemM b pb (fun _ => capWords) 1) = .ok (rs₁, m₁))
    (hge : highBit.toNat ≤ (rs₁.headD 0).toNat)
    (hsz64 : ∀ s, L.Checker.checkerTab.dom64 s = true → (m₁.arr64 s).size = capWords)
    (hrelA : MemRel L.Checker.checkerTab
      (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig) false m₁ stA)
    (hread : readOutBuf stA (L.Checker.checkerTab.pos64 ↑L.Arena.OUT) = some (lenW, bufBytes)) :
    let B := (m₁.arr64 L.Arena.OUT).extract 0 ((m₁.arr64 L.Arena.OUT).getD 1 0).toNat
    B.size = lenW ∧ B.size ≤ capWords ∧ B.getD 5 0 = 0 ∧
    bufBytes.size = 8 * B.size ∧
    (∀ i (hi : i < B.size), Wasm.readU64LE bufBytes.data (8 * i) = some B[i]) := by
  intro B
  have hin := inputsOK_of_maxByteLen h64 hb hpb
  have hcw : capWords = 2 ^ 31 := rfl
  have hr : rs₁.headD 0 ≠ 1 := fun e => by rw [e] at hge; simp [highBit] at hge
  obtain ⟨PA, m₇, m, _, hok, hm₁, _⟩ :=
    L.Checker.checkA_run b pb (fun _ => capWords) hin 1 (Or.inl rfl) L.abiFuel abiFuel_lt rs₁ m₁ h1 hr
  have hflag : L.Checker.modeFlag 1 = 1 := rfl
  rw [hflag] at hok hm₁
  have hO := L.Arena.parCompactMem_out m 1
  rw [← hm₁] at hO
  have hlt : (m.arr64 L.Arena.OUT).size < 2 ^ 64 := by
    rw [← hO.size L.Arena.OUT]
    exact L.Checker.run_load_size hin.2.2.2 h1 L.Arena.OUT
  have hOutSz : (m₁.arr64 L.Arena.OUT).size = capWords := hsz64 ↑L.Arena.OUT checkerDriverCfg_wf.outDom
  have hlenEq : ((m₁.arr64 L.Arena.OUT).getD 1 0).toNat = (L.Arena.fzOff m L.Arena.frozen.length).toNat := by
    rw [hm₁, (L.Arena.parCompactMem_hdr hok).2.1]
  have hBm : B = L.Arena.bufOf m := by
    dsimp only [B]
    rw [L.Arena.bufOf, hm₁, (L.Arena.parCompactMem_hdr hok).2.1]
  have hs := L.Arena.bufOf_size hok hlt
  have hoffs := L.Arena.buf_offs hok hlt
  have hlenLeOut : ((m₁.arr64 L.Arena.OUT).getD 1 0).toNat ≤ (m₁.arr64 L.Arena.OUT).size := by
    rw [hlenEq, hO.size, hs.2]; exact hoffs.2
  have hBsz : B.size = ((m₁.arr64 L.Arena.OUT).getD 1 0).toNat := by
    simp only [B, Array.size_extract]; omega
  have hB5 : B.getD 5 0 = 0 := by
    have hhW := L.Arena.hdrW_eq
    have hleW := L.Arena.hdrW_le_len hok hlt
    rw [hBm, L.Arena.bufOf_getD hok hlt (by omega)]
    exact L.Arena.parCompactMem_w5 hok
  obtain ⟨lenOut, memOut, _, hOutGet, hArrOut⟩ := hrelA.arr64Rel ↑L.Arena.OUT checkerDriverCfg_wf.outDom
  have h2le : 2 ≤ (m₁.arr64 L.Arena.OUT).size := by rw [hOutSz, hcw]; decide
  have ⟨_, _, hhdrW⟩ := readMemBytes_arr64 hArrOut h2le
  have hhdr1 : Wasm.readU64LE (readMemBytes memOut 16).data 8 = some ((m₁.arr64 L.Arena.OUT)[1]'(by omega)) :=
    hhdrW 1 (by decide)
  have hgetD1 : (m₁.arr64 L.Arena.OUT).getD 1 0 = (m₁.arr64 L.Arena.OUT)[1]'(by omega) := by
    simp [Array.getD, show 1 < (m₁.arr64 L.Arena.OUT).size by omega]
  simp only [readOutBuf, hOutGet, hhdr1, Option.some.injEq, Prod.mk.injEq] at hread
  obtain ⟨rfl, rfl⟩ := hread
  have hBszEq : B.size = ((m₁.arr64 L.Arena.OUT)[1]'(by omega)).toNat := by
    rw [hBsz, hgetD1]
  have ⟨hbsSz, _, hbsW⟩ :=
    readMemBytes_arr64 hArrOut (k := ((m₁.arr64 L.Arena.OUT)[1]'(by omega)).toNat)
      (by rw [← hgetD1]; exact hlenLeOut)
  refine ⟨hBszEq, by rw [hBsz, ← hOutSz]; exact hlenLeOut, hB5, by rw [hBszEq]; exact hbsSz, ?_⟩
  intro i hi
  have hi' : i < ((m₁.arr64 L.Arena.OUT)[1]'(by omega)).toNat := hBszEq ▸ hi
  have hrd := hbsW i hi'
  have hBget : B[i]'hi = (m₁.arr64 L.Arena.OUT)[i]'(Nat.lt_of_lt_of_le hi' (by rw [← hgetD1]; exact hlenLeOut)) := by
    simp [B, Array.getElem_extract]
  rw [hBget]; exact hrd

private theorem liftWorkerCalls {B : Array L.Word}
    (hB5 : B.getD 5 0 = 0) :
    ∀ (js : List L.Word) (r : L.Mem) (loaded : Bool) (st : Wasm.Store),
      WorkerInv L.Checker.checkerTab
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig)
        checkerDriverConfig B r loaded st →
      WasmWorkerCalls checkerModule
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus
        B.size js st →
      ∃ cs : List (L.Word × Nat × L.Mem),
        cs.map (·.1) = js ∧ L.Checker.ThreadRuns B r cs
  | [], _, _, _, _, .nil _ => ⟨[], rfl, trivial⟩
  | j :: js, r, loaded, st, hinv, .cons _ _ oracle fuel _ st' hcall hst0 hrest => by
    obtain ⟨hok, _⟩ :=
      evalCall_caCheckB checkerProgI_wasmWf checkerDriverCfg_wf (by decide)
        oracle fuel B r loaded j st st' acceptWord hinv hB5 hcall
    obtain ⟨rs, r', hrun, _, hfrz, hinv'⟩ := hok hst0
    obtain ⟨cs, hmap, htr⟩ := liftWorkerCalls hB5 js r' true st' hinv' hrest
    exact ⟨(j, L.abiFuel, r') :: cs, by simp [hmap],
      abiFuel_le, ⟨rs, liftRunOk hrun⟩, bufKept_of_frozenIds hfrz, htr⟩

private theorem liftWorkerFailCalls {B : Array L.Word} {jFail k : L.Word}
    (hB5 : B.getD 5 0 = 0) :
    ∀ (js : List L.Word) (r : L.Mem) (loaded : Bool) (st : Wasm.Store),
      WorkerInv L.Checker.checkerTab
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig)
        checkerDriverConfig B r loaded st →
      WasmWorkerAbortCalls checkerModule
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus
        B.size jFail k js st →
      ∃ (cs : List (L.Word × Nat × L.Mem)) (e : L.Err),
        cs.map (·.1) = js ∧ e.code = k ∧
        L.Checker.ThreadFails B jFail L.abiFuel e r cs
  | [], r, loaded, st, hinv, .fail oracle fuel _ st' hcall hst2 => by
    obtain ⟨_, hab⟩ :=
      evalCall_caCheckB checkerProgI_wasmWf checkerDriverCfg_wf (by decide)
        oracle fuel B r loaded jFail st st' k hinv hB5 hcall
    obtain ⟨_, e, hrun, hne, hcode⟩ := hab hst2
    exact ⟨[], e, rfl, hcode, abiFuel_le, liftRunErr hrun hne⟩
  | j :: js, r, loaded, st, hinv, .cons _ _ oracle fuel _ st' hcall hst0 hrest => by
    obtain ⟨hok, _⟩ :=
      evalCall_caCheckB checkerProgI_wasmWf checkerDriverCfg_wf (by decide)
        oracle fuel B r loaded j st st' acceptWord hinv hB5 hcall
    obtain ⟨rs, r', hrun, _, hfrz, hinv'⟩ := hok hst0
    obtain ⟨cs, e, hmap, hcode, htf⟩ := liftWorkerFailCalls hB5 js r' true st' hinv' hrest
    exact ⟨(j, L.abiFuel, r') :: cs, e, by simp [hmap], hcode,
      abiFuel_le, ⟨rs, liftRunOk hrun⟩, bufKept_of_frozenIds hfrz, htf⟩

private theorem freshWorkerMem_owned_zeros {m₁ : L.Mem}
    (hsz64 : ∀ s, L.Checker.checkerTab.dom64 s = true → (m₁.arr64 s).size = capWords) :
    ∀ b ∈ L.Arena.parOwnedL, (freshWorkerMem checkerDriverConfig).arr64 b = L.Arena.zeros (m₁.arr64 b).size := by
  intro b hb
  have hsz : (m₁.arr64 b).size = capWords := hsz64 b (checkerDriverCfg_wf.ownedDom b hb)
  rw [hsz]
  simp [freshWorkerMem, L.Mem.arr64, L.Arena.zeros, checkerDriverConfig, List.contains_eq_mem, hb]

private theorem liftPool {B : Array L.Word} {bufBytes : ByteArray} {kHi : L.Word}
    (hBlen : B.size ≤ capWords) (hB5 : B.getD 5 0 = 0)
    (hbsSz : bufBytes.size = 8 * B.size)
    (hbsW : ∀ i (hi : i < B.size), Wasm.readU64LE bufBytes.data (8 * i) = some B[i])
    {m₁ : L.Mem}
    (hsz64 : ∀ s, L.Checker.checkerTab.dom64 s = true → (m₁.arr64 s).size = capWords) :
    ∀ (thJobs : List (List L.Word)),
      (∀ js ∈ thJobs,
        WasmWorkerAccepts checkerModule
          (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).memBuf
          (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus
          B.size bufBytes js ∧
        (∀ j ∈ js, j < kHi) ∧ js.Pairwise (· < ·)) →
      ∃ ths : List (L.Mem × List (L.Word × Nat × L.Mem)),
        (∀ t ∈ ths, (∀ b ∈ L.Arena.parOwnedL, t.1.arr64 b = L.Arena.zeros (m₁.arr64 b).size) ∧
          t.1.glob L.Arena.INIT = 0 ∧ L.Checker.ThreadRuns B t.1 t.2 ∧ ∀ c ∈ t.2, c.1 < kHi) ∧
        (∀ t ∈ ths, (t.2.map (·.1)).Pairwise (· < ·)) ∧
        (∀ js ∈ thJobs, ∀ j ∈ js, ∃ t ∈ ths, ∃ c ∈ t.2, c.1 = j)
  | [], _ => ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h _ _ => absurd h List.not_mem_nil⟩
  | js :: rest, hall => by
    obtain ⟨⟨st0, st1, hinst, hload, hcalls⟩, hlt, hpw⟩ := hall js List.mem_cons_self
    have hinv0 := workerInv_init checkerProgI_wasmWf hinst hBlen hbsSz hbsW hload
    obtain ⟨cs, hmap, htr⟩ := liftWorkerCalls hB5 js (freshWorkerMem checkerDriverConfig) false st1 hinv0 hcalls
    obtain ⟨ths, hth, hinc, hcov⟩ :=
      liftPool hBlen hB5 hbsSz hbsW hsz64 rest (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    refine ⟨(freshWorkerMem checkerDriverConfig, cs) :: ths, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | htl
      · refine ⟨freshWorkerMem_owned_zeros hsz64, rfl, htr, fun c hc => hlt c.1 (hmap ▸ List.mem_map_of_mem hc)⟩
      · exact hth t htl
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | htl
      · rw [hmap]; exact hpw
      · exact hinc t htl
    · intro x hx j hj
      rcases List.mem_cons.mp hx with rfl | htl
      · rw [← hmap] at hj
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hj
        exact ⟨_, List.mem_cons_self, c, hc, rfl⟩
      · obtain ⟨t, ht, c, hc, hcj⟩ := hcov x htl j hj
        exact ⟨t, List.mem_cons_of_mem _ ht, c, hc, hcj⟩

/-- **Parallel single-file accept:** if committed `checker.wasm` runs Phase A (`"ca_start_a"`)
    and a pool of isolated worker instances calling `"ca_check_b"` accepts every job index,
    then the twin's pooled pipeline accepts `[b]`. -/
theorem checkerWasm_threads_accept {b pb : ByteArray}
    (hrun : WasmThreadsRun b pb) (h64 : System.Platform.numBits = 64) :
    TwinAcceptsPooled [b] := by
  obtain ⟨mod, memIn, memPb, memOut, memBuf, gStat, st0, st1, st2, stA, oracleA, fuelA,
    resA, lenW, bufBytes, thJobs, hdec, hIn, hPb, hOut, hBuf, hStat, hinst, hloadB, hloadPb,
    hcallA, hst0A, hgeA, hread, hthAll, hcovAll⟩ := hrun
  rw [checkerWasm_decode] at hdec
  have hmod : mod = checkerModule := (Option.some.inj hdec).symm; subst hmod
  rw [findExportMem_in] at hIn
  have hIn' := (Option.some.inj hIn).symm; subst hIn'
  rw [findExportMem_pb] at hPb
  have hPb' := (Option.some.inj hPb).symm; subst hPb'
  rw [findExportMem_out] at hOut
  have hOut' := (Option.some.inj hOut).symm; subst hOut'
  rw [findExportMem_buf] at hBuf
  have hBuf' := (Option.some.inj hBuf).symm; subst hBuf'
  rw [findExportGlob_status] at hStat
  have hStat' := (Option.some.inj hStat).symm; subst hStat'
  obtain ⟨hb, hpb, hokA, _⟩ :=
    evalCall_caStartA checkerProgI_wasmWf checkerDriverCfg_wf checkerTab_nres_pos
      oracleA fuelA b pb st0 st1 st2 stA resA hinst hloadB hloadPb hcallA
  obtain ⟨rs₁, m₁, h1, hres1, hsz64, hrelA⟩ := hokA hst0A
  have h1' := liftRunOk h1
  have hge1 : highBit.toNat ≤ (rs₁.headD 0).toNat := hres1 ▸ hgeA
  obtain ⟨hBszEq, hBlen, hB5, hbsSz, hbsW⟩ :=
    phaseA_buf_props h64 hb hpb h1' hge1 hsz64 hrelA hread
  let B := (m₁.arr64 L.Arena.OUT).extract 0 ((m₁.arr64 L.Arena.OUT).getD 1 0).toNat
  have hthAll' : ∀ js ∈ thJobs,
      WasmWorkerAccepts checkerModule
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).memBuf
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus
        B.size bufBytes js ∧
      (∀ j ∈ js, j < rs₁.headD 0 - 9223372036854775808) ∧ js.Pairwise (· < ·) := by
    intro js hjs
    have := hthAll js hjs
    rw [← hBszEq, ← hres1] at this
    exact this
  obtain ⟨ths, hth, hinc, hcov⟩ := liftPool hBlen hB5 hbsSz hbsW hsz64 thJobs hthAll'
  exact L.Checker.threads_twinAcceptsPooled checkerCd_proved b pb (fun _ => capWords)
    (inputsOK_of_maxByteLen h64 hb hpb) L.abiFuel abiFuel_lt rs₁ m₁ h1' hge1 B rfl ths hth
    (fun j hj => by
      obtain ⟨js, hjs, hjj⟩ := hcovAll j (hres1 ▸ hj)
      exact hcov js hjs j hjj)
    hinc

/-- **Parallel single-file model existence (relative to `[ConLeche.SetTheory V]`):**
    if committed `checker.wasm` accepts `[b]` in parallel mode, its declarations have a
    set-theoretic model `ConLeche.IsModel V`. -/
theorem checkerWasm_threads_model (V : Type w) [ConLeche.SetTheory V] {b pb : ByteArray}
    (hrun : WasmThreadsRun b pb) (h64 : System.Platform.numBits = 64) :
    ∃ (pins : List ConLeche.NatOpPinSet) (preC : ConLeche.Frontend.PreludeIx)
      (rc : ConLeche.Frontend.ParseResultD) (env : ConLeche.Env),
      ConLeche.Frontend.parseChunks [b] = .ok rc ∧
      ConLeche.checkDeclsPure .verified (ConLeche.pureOps .verified) pins
        (ConLeche.Frontend.preparePrelude preC rc.decls).toList = .ok env ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf rc.decls.toList) :=
  twinAcceptsPooled_model V (checkerWasm_threads_accept hrun h64)

/-- **Parallel single-file soundness (no `False`):** committed `checker.wasm` never accepts
    an export declaring a theorem of type `False` in parallel mode. -/
theorem checkerWasm_threads_no_False (V : Type w) [ConLeche.SetTheory V] {b pb : ByteArray}
    (hfalse : ConLeche.jsonWithTheoremFalse [b])
    (hrun : WasmThreadsRun b pb) (h64 : System.Platform.numBits = 64) : False :=
  twinAcceptsPooled_no_False V hfalse (checkerWasm_threads_accept hrun h64)

/-- **Parallel single-file verdict (reject / decline):** if committed `checker.wasm` reports
    `status = 2` with error code `k` of class `1` or `2` (in Phase A or at a worker's earliest
    failing job `jFail` with all jobs below `jFail` accepted), then `TwinVerdictPooled [b] (k &&& 3)`. -/
theorem checkerWasm_threads_verdict {b pb : ByteArray} {k : L.Word}
    (hfail : WasmThreadsFail b pb k) (hk : k &&& 3 ≠ 0)
    (h64 : System.Platform.numBits = 64) :
    TwinVerdictPooled [b] (k &&& 3) := by
  obtain ⟨mod, memIn, memPb, memOut, memBuf, gStat, st0, st1, st2, stA, oracleA, fuelA,
    hdec, hIn, hPb, hOut, hBuf, hStat, hinst, hloadB, hloadPb, hcases⟩ := hfail
  rw [checkerWasm_decode] at hdec
  have hmod : mod = checkerModule := (Option.some.inj hdec).symm; subst hmod
  rw [findExportMem_in] at hIn
  have hIn' := (Option.some.inj hIn).symm; subst hIn'
  rw [findExportMem_pb] at hPb
  have hPb' := (Option.some.inj hPb).symm; subst hPb'
  rw [findExportMem_out] at hOut
  have hOut' := (Option.some.inj hOut).symm; subst hOut'
  rw [findExportMem_buf] at hBuf
  have hBuf' := (Option.some.inj hBuf).symm; subst hBuf'
  rw [findExportGlob_status] at hStat
  have hStat' := (Option.some.inj hStat).symm; subst hStat'
  rcases hcases with ⟨hcallA, hst2A⟩ | ⟨resA, lenW, bufBytes, fjs, jFail, thJobs,
      hcallA, hst0A, hgeA, hread, hwfFail, hfjsLt, hjFailLt, hthAll, hbelow⟩
  · obtain ⟨hb, hpb, _, habA⟩ :=
      evalCall_caStartA checkerProgI_wasmWf checkerDriverCfg_wf checkerTab_nres_pos
        oracleA fuelA b pb st0 st1 st2 stA k hinst hloadB hloadPb hcallA
    obtain ⟨_, e, h1, hne, hcode⟩ := habA hst2A
    have hcls : e.cls = k &&& 3 := by rw [L.Err.cls, hcode]
    rw [← hcls] at hk ⊢
    exact (L.Checker.threadVerdicts_proved.entry1 b pb (fun _ => capWords)
      (inputsOK_of_maxByteLen h64 hb hpb) 1 (Or.inl rfl) L.abiFuel abiFuel_lt e
      (liftRunErr h1 hne) hk).pooled
  · obtain ⟨hb, hpb, hokA, _⟩ :=
      evalCall_caStartA checkerProgI_wasmWf checkerDriverCfg_wf checkerTab_nres_pos
        oracleA fuelA b pb st0 st1 st2 stA resA hinst hloadB hloadPb hcallA
    obtain ⟨rs₁, m₁, h1, hres1, hsz64, hrelA⟩ := hokA hst0A
    have h1' := liftRunOk h1
    have hge1 : highBit.toNat ≤ (rs₁.headD 0).toNat := hres1 ▸ hgeA
    obtain ⟨hBszEq, hBlen, hB5, hbsSz, hbsW⟩ :=
      phaseA_buf_props h64 hb hpb h1' hge1 hsz64 hrelA hread
    let B := (m₁.arr64 L.Arena.OUT).extract 0 ((m₁.arr64 L.Arena.OUT).getD 1 0).toNat
    obtain ⟨fst0, fst1, hfinst, hfload, hfcalls⟩ := hwfFail
    rw [← hBszEq] at hfcalls
    have hfinv0 := workerInv_init checkerProgI_wasmWf hfinst hBlen hbsSz hbsW hfload
    obtain ⟨fcs, e, hfmap, hcode, htf⟩ :=
      liftWorkerFailCalls hB5 fjs (freshWorkerMem checkerDriverConfig) false fst1 hfinv0 hfcalls
    have hthAll' : ∀ js ∈ thJobs,
        WasmWorkerAccepts checkerModule
          (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).memBuf
          (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus
          B.size bufBytes js ∧
        (∀ j ∈ js, j < rs₁.headD 0 - 9223372036854775808) ∧ js.Pairwise (· < ·) := by
      intro js hjs
      have := hthAll js hjs
      rw [← hBszEq, ← hres1] at this
      exact this
    obtain ⟨ths, hth, hinc, hcov⟩ := liftPool hBlen hB5 hbsSz hbsW hsz64 thJobs hthAll'
    have hcls : e.cls = k &&& 3 := by rw [L.Err.cls, hcode]
    rw [← hcls] at hk ⊢
    exact L.Checker.threadVerdicts_proved.thr b pb (fun _ => capWords)
      (inputsOK_of_maxByteLen h64 hb hpb) L.abiFuel abiFuel_lt rs₁ m₁ h1' hge1 B rfl
      (freshWorkerMem checkerDriverConfig) (freshWorkerMem_owned_zeros hsz64) rfl
      jFail fcs L.abiFuel e htf
      (fun c hc => hfjsLt c.1 (hfmap ▸ List.mem_map_of_mem hc))
      (hres1 ▸ hjFailLt) hk ths hth hinc
      (fun i hi => by
        obtain ⟨js, hjs, hij⟩ := hbelow i hi
        exact hcov js hjs i hij)

/-! ## Axiom audit guards (ZERO custom axioms, ZERO `sorry`, ZERO `native_decide`) -/

/-- info: 'ConAguaWasm.Bridge.checkerWasm_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_accepts

/-- info: 'ConAguaWasm.Bridge.checkerWasm_model_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_model_exists

/-- info: 'ConAguaWasm.Bridge.checkerWasm_no_False' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_no_False

/-- info: 'ConAguaWasm.Bridge.checkerWasm_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_verdict

/-- info: 'ConAguaWasm.Bridge.checkerWasm_compare_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_compare_accepts

/-- info: 'ConAguaWasm.Bridge.checkerWasm_compare_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_compare_model

/-- info: 'ConAguaWasm.Bridge.checkerWasm_compare_no_False' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_compare_no_False

/-- info: 'ConAguaWasm.Bridge.checkerWasm_compare_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_compare_verdict

/-- info: 'ConAguaWasm.Bridge.checkerWasm_threads_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_threads_accept

/-- info: 'ConAguaWasm.Bridge.checkerWasm_threads_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_threads_model

/-- info: 'ConAguaWasm.Bridge.checkerWasm_threads_no_False' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_threads_no_False

/-- info: 'ConAguaWasm.Bridge.checkerWasm_threads_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_threads_verdict

end ConAguaWasm.Bridge
