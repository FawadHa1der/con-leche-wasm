import ConAgua.Final.CmpChain
import ConAgua.Final.CmpChainC
import ConAgua.Final.CmpSeqTwin
import ConAgua.Final.CompareTwin
import ConAgua.Final.CompareTwinThr
import ConAgua.Final.CompareTwinVerdict
import ConAgua.Verdict.CmpVModes
import ConAgua.Verdict.CmpVSJobs
import ConAgua.Verdict.CmpVTJobsC
import ConAgua.Verdict.ThreadsE
import ConAgua.Checker.ProgI
import ConAgua.Checker.ProgIRef
import ConAgua.Checker.ProgWf
import ConAgua.Checker.CmpSPhase
import ConAgua.Checker.CmpSPhaseT
import ConAgua.Checker.CmpSPhaseThr
import ConAgua.Checker.CmpThreadsC
import ConAgua.Checker.CmpVerdictNv
import ConAgua.Checker.CompareChain6J
import ConAgua.Checker.CompareTwinFacts
import ConAgua.Checker.SeedReread
import ConAgua.Checker.C1Switch
import ConAgua.Checker.C1Back
import ConAgua.Checker.C1Hdr
import ConAgua.Checker.CrsProgPB
import ConAgua.Checker.RomProgInit
import ConAgua.Checker.JobsProg
import ConAgua.Checker.ArmsT
import ConAgua.Checker.LoopProg
import ConAgua.Arena.C1Pool
import ConAgua.Arena.FreezeFresh
import ConAgua.Arena.FreezeView
import ConAgua.Arena.FreezeCmpView
import ConAgua.Arena.IWFrame
import ConAgua.L.WordOff
import ConRon.Bridge.Compare.Mates
import ConRon.Bridge.Checker.Install
import ConAguaWasm.Bridge.EndToEnd
import ConAguaWasm.Compiler.DriverProofCompare
import ConAguaWasm.Compiler.ValidateProof
import ConAguaWasm.Compiler.CallDepthProof

/-!
# End-to-End Parallel `--compare` & Wasm 3.0 Static Validation Theorems for Committed `checker.wasm`

Completes the full 16/16 theorem suite (matching upstream `con-agua` 1-for-1) plus verified
in-Lean Wasm 3.0 static type validation directly on the committed `checkerWasmBytes` binary:

1. **Parallel `--compare` (`ca_start_ac` + two-phase worker pool calling `ca_check_b`):**
   - `checkerWasm_compare_threads_accept` (`ConAgua.Final.TwinComparesAcceptsPooled bC bS`)
   - `checkerWasm_compare_threads_model` (`ConLeche.IsModel V` on the challenge `bC`)
   - `checkerWasm_compare_threads_no_False` (no challenge declaring `False` accepted)
   - `checkerWasm_compare_threads_verdict` (`ConAgua.Final.TwinCompareVerdictPooled bC bS (k &&& 3)`)
2. **In-Lean WebAssembly 3.0 (`memory64` + `multi-memory`) static validation:**
   - `checkerModule_valid` (`Wasm.validateModule checkerModule = true`)
   - `checkerWasm_valid` (`∃ mod, Wasm.decodeModuleBytes checkerWasmBytes = some mod ∧ Wasm.validateModule mod = true`)

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace ConAguaWasm.Bridge

open ConAguaWasm.Wasm ConAguaWasm.Compiler ConAgua.Final
open ConRon.Arena ConRon.Bridge
open L.Arena (dnOf dnOf_inj)

universe w

local notation "VM" => ConLeche.CheckMode.verified

/-! ## Execution predicates for parallel `--compare` on committed `checkerWasmBytes` -/

/-- A complete accepting parallel `--compare` run of committed `checker.wasm`:
    Phase A (`"ca_start_ac"`) produces a two-phase frozen buffer in `"mem_out"` and returns
    `resA ≥ 2^63` (`kS + kC = resA - 2^63` total jobs); isolated workers load that buffer into
    `"mem_buf"` and claim strictly increasing subsets covering `[0, resA - 2^63)` via `"ca_check_b"`,
    returning `status = 0` and `ACCEPT` on every call. -/
def WasmCompareThreadsRun (bC bS pb : ByteArray) : Prop :=
  ∃ (mod : Wasm.Module) (memIn memSol memPb memOut memBuf gStat : Nat)
    (st0 st1 st2 st3 stA : Wasm.Store) (oracleA : Wasm.GrowOracle) (fuelA : Nat)
    (resA : L.Word) (lenW : Nat) (bufBytes : ByteArray) (thJobs : List (List L.Word)),
    Wasm.decodeModuleBytes checkerWasmBytes = some mod ∧
    findExportMem mod "mem_in" = some memIn ∧
    findExportMem mod "mem_sol" = some memSol ∧
    findExportMem mod "mem_pb" = some memPb ∧
    findExportMem mod "mem_out" = some memOut ∧
    findExportMem mod "mem_buf" = some memBuf ∧
    findExportGlob mod "status" = some gStat ∧
    Wasm.instantiate mod = some st0 ∧
    loadHostBytes st0 memIn bC = some st1 ∧
    loadHostBytes st1 memSol bS = some st2 ∧
    loadHostBytes st2 memPb pb = some st3 ∧
    Wasm.invokeExport mod oracleA fuelA "ca_start_ac"
      [.i64 (UInt64.ofNat bC.size), .i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat pb.size)] st3 =
        .ok [.i64 resA] stA ∧
    stA.globals[gStat]? = some (.i32 0) ∧
    highBit.toNat ≤ resA.toNat ∧
    readOutBuf stA memOut = some (lenW, bufBytes) ∧
    (∀ js ∈ thJobs, WasmWorkerAccepts mod memBuf gStat lenW bufBytes js ∧
      (∀ j ∈ js, j < resA - highBit) ∧ js.Pairwise (· < ·)) ∧
    (∀ j : L.Word, j < resA - highBit → ∃ js ∈ thJobs, j ∈ js)

/-- A failing parallel `--compare` run of committed `checker.wasm` reporting error code `k`
    with `status = 2`: either Phase A (`"ca_start_ac"`) aborted, or Phase B had a worker accept
    strictly increasing prefix `fjs` below `jFail` and abort on `jFail` while other workers
    accepted every job index below `jFail`. -/
def WasmCompareThreadsFail (bC bS pb : ByteArray) (k : L.Word) : Prop :=
  ∃ (mod : Wasm.Module) (memIn memSol memPb memOut memBuf gStat : Nat)
    (st0 st1 st2 st3 stA : Wasm.Store) (oracleA : Wasm.GrowOracle) (fuelA : Nat),
    Wasm.decodeModuleBytes checkerWasmBytes = some mod ∧
    findExportMem mod "mem_in" = some memIn ∧
    findExportMem mod "mem_sol" = some memSol ∧
    findExportMem mod "mem_pb" = some memPb ∧
    findExportMem mod "mem_out" = some memOut ∧
    findExportMem mod "mem_buf" = some memBuf ∧
    findExportGlob mod "status" = some gStat ∧
    Wasm.instantiate mod = some st0 ∧
    loadHostBytes st0 memIn bC = some st1 ∧
    loadHostBytes st1 memSol bS = some st2 ∧
    loadHostBytes st2 memPb pb = some st3 ∧
    ((Wasm.invokeExport mod oracleA fuelA "ca_start_ac"
        [.i64 (UInt64.ofNat bC.size), .i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat pb.size)] st3 =
          .ok [.i64 k] stA ∧
      stA.globals[gStat]? = some (.i32 2)) ∨
     (∃ (resA : L.Word) (lenW : Nat) (bufBytes : ByteArray)
        (fjs : List L.Word) (jFail : L.Word) (thJobs : List (List L.Word)),
        Wasm.invokeExport mod oracleA fuelA "ca_start_ac"
          [.i64 (UInt64.ofNat bC.size), .i64 (UInt64.ofNat bS.size), .i64 (UInt64.ofNat pb.size)] st3 =
            .ok [.i64 resA] stA ∧
        stA.globals[gStat]? = some (.i32 0) ∧
        highBit.toNat ≤ resA.toNat ∧
        readOutBuf stA memOut = some (lenW, bufBytes) ∧
        WasmWorkerAborts mod memBuf gStat lenW bufBytes fjs jFail k ∧
        (∀ c ∈ fjs, c < jFail) ∧
        fjs.Pairwise (· < ·) ∧
        jFail < resA - highBit ∧
        (∀ js ∈ thJobs, WasmWorkerAccepts mod memBuf gStat lenW bufBytes js ∧
          (∀ j ∈ js, j < resA - highBit) ∧ js.Pairwise (· < ·)) ∧
        (∀ i : L.Word, i < jFail → ∃ js ∈ thJobs, i ∈ js)))

/-! ## Private helpers mirroring `EndToEnd.lean` -/

private theorem findExportMem_in' :
    findExportMem checkerModule "mem_in" =
      some ((driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).memByte
        (L.Checker.checkerTab.pos8 checkerDriverConfig.inArr)) := rfl

private theorem findExportMem_pb' :
    findExportMem checkerModule "mem_pb" =
      some ((driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).memByte
        (L.Checker.checkerTab.pos8 checkerDriverConfig.pbArr)) := rfl

private theorem findExportMem_sol' :
    findExportMem checkerModule "mem_sol" =
      some (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).memSol := rfl

private theorem findExportMem_out' :
    findExportMem checkerModule "mem_out" =
      some (L.Checker.checkerTab.pos64 ↑checkerDriverConfig.outArr) := rfl

private theorem findExportMem_buf' :
    findExportMem checkerModule "mem_buf" =
      some (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).memBuf := rfl

private theorem findExportGlob_status' :
    findExportGlob checkerModule "status" =
      some (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus := rfl

private theorem checkerTab_nres_pos' : 1 ≤ L.Checker.checkerTab.nres := by decide

private theorem liftRunOk' {m : L.Mem} {rs : List L.Word} {m' : L.Mem}
    (h : L.run L.Checker.checkerProgI (L.abiFuel - 1) "check" [] m = .ok (rs, m')) :
    L.run L.Checker.checkerProg L.abiFuel "check" [] m = .ok (rs, m') :=
  L.Checker.checkerProgI_refines.run (L.abiFuel - 1) "check" [] m (.ok (rs, m')) h (by simp)

private theorem liftRunErr' {m : L.Mem} {e : L.Err}
    (h : L.run L.Checker.checkerProgI (L.abiFuel - 1) "check" [] m = .error e)
    (hne : e ≠ .outOfFuel) :
    L.run L.Checker.checkerProg L.abiFuel "check" [] m = .error e :=
  L.Checker.checkerProgI_refines.run (L.abiFuel - 1) "check" [] m (.error e) h
    (fun he => hne (Except.error.inj he))

private theorem abiFuel_le' : L.abiFuel ≤ 2 ^ 62 := by decide

private theorem bufKept_of_frozenIds' {B : Array L.Word} {r' : L.Mem}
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

private theorem freshWorkerMem_owned_zeros' {m : L.Mem}
    (hsz : ∀ b ∈ L.Arena.parOwnedL, (m.arr64 b).size = capWords) :
    ∀ b ∈ L.Arena.parOwnedL, (freshWorkerMem checkerDriverConfig).arr64 b = L.Arena.zeros (m.arr64 b).size := by
  intro b hb
  rw [hsz b hb]
  simp [freshWorkerMem, L.Mem.arr64, L.Arena.zeros, checkerDriverConfig, List.contains_eq_mem, hb]

private def runsEndW : L.Mem → List (L.Word × Nat × L.Mem) → L.Mem
  | r, [] => r
  | _, (_, _, r') :: cs => runsEndW r' cs

private theorem threadRuns_chainE' (B : Array L.Word) :
    ∀ (cs : List (L.Word × Nat × L.Mem)) (r : L.Mem), L.Checker.ThreadRuns B r cs →
      L.Arena.JobChainE (fun k r r' => ∃ n rs, n ≤ 2 ^ 62 ∧
        L.run L.Checker.checkerProg n "check" [] (L.Arena.bufMem B r (UInt64.ofNat k)) = .ok (rs, r') ∧
        L.Checker.BufKept B r')
        r (cs.map (·.1.toNat)) (runsEndW r cs)
  | [], r, _ => .nil r
  | (j, n, r') :: cs, r, ⟨hn, ⟨rs, hrun⟩, hkept, hrest⟩ =>
    .cons ⟨n, rs, hn, by rw [UInt64.ofNat_toNat]; exact hrun, hkept⟩ (threadRuns_chainE' B cs r' hrest)

private theorem c1_rdW_fresh' (m : L.Mem) {x : L.Word} (hx : x.toNat < 256) :
    L.Arena.rdW ((L.Arena.freshMem m).arr64 L.Arena.CTL) x = L.Arena.rdW (m.arr64 L.Arena.CTL) x := by
  rw [L.Checker.c1_rdW, L.Checker.c1_rdW, L.Arena.freshMem_arr, ite_eq_left rfl,
    L.Arena.truncFrozen_ctl, L.Arena.getD_freshCtl, ite_eq_left hx]

private theorem cp_lt_add' {j kS c : L.Word} (h : j < kS) (hnov : kS.toNat + c.toNat < 2 ^ 64) : j < kS + c := by
  have := UInt64.lt_iff_toNat_lt.mp h
  exact UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_add, Nat.mod_eq_of_lt hnov]; omega)

private theorem cp_add_lt' {j kS c : L.Word} (h : j < c) (hnov : kS.toNat + c.toNat < 2 ^ 64) : kS + j < kS + c := by
  have := UInt64.lt_iff_toNat_lt.mp h
  have hj : kS.toNat + j.toNat < 2 ^ 64 := by omega
  refine UInt64.lt_iff_toNat_lt.mpr ?_
  rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt hnov, Nat.mod_eq_of_lt hj]
  omega

private theorem cp_lt_of_lt_le'' {a b c : L.Word} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have := UInt64.lt_iff_toNat_lt.mp h1
  have := UInt64.le_iff_toNat_le.mp h2
  exact UInt64.lt_iff_toNat_lt.mpr (by omega)

/-! ## Constant-size (`capWords`) specializations of upstream `ConAgua` compare-threads lemmas -/

private def CmpOutWasm (bC bS pb : ByteArray) (B : Array L.Word) (k : L.Word) : Prop :=
  pb.size < 2 ^ 63 ∧ ∃ (PS : L.Checker.PhaseS bC bS) (m₇ m : L.Mem) (c : L.Word) (m9 mS : L.Mem),
    L.Checker.FoldOn bS pb (fun _ => capWords) PS.dsS PS.ipins PS.sE PS.IS PS.sF m₇ m ∧
    L.Checker.F6 PS m c m9 ∧
    m9.bytes = m.bytes ∧ L.Checker.CsViewS m m9 mS ∧
    (∀ b ∈ L.Arena.parOwnedL, (mS.arr64 b).size = capWords ∧ (m9.arr64 b).size = capWords) ∧
    L.Arena.HdrView B mS ∧ (B.getD 2 0).toNat = PS.dsS.size ∧
    B.getD 5 0 ≠ 0 ∧ (B.getD 5 0).toNat ≤ B.size ∧
    L.Arena.HdrView (B.extract (B.getD 5 0).toNat B.size) m9 ∧
    (∀ i < L.Arena.frozen.length, L.Arena.fzExt mS (L.Arena.fzAt i) = L.Arena.fzExt m9 (L.Arena.fzAt i)) ∧
    k = B.getD 2 0 + c ∧ (B.getD 2 0).toNat + c.toNat < 2 ^ 64

private theorem cmpSzOk_wasm : CmpSzOk (fun _ => capWords) :=
  CmpSzOk.const (by decide)

private theorem cmp_absz_wasm : ∀ s : L.TieredArray, (fun _ : L.TieredArray => capWords) s < 2 ^ 64 :=
  fun _ => show capWords < 2 ^ 64 by decide

private theorem cmp_csViewS_wasm {bC bS pb : ByteArray} {PS : L.Checker.PhaseS bC bS} {m₇ m : L.Mem}
    (hF : L.Checker.FoldOn bS pb (fun _ => capWords) PS.dsS PS.ipins PS.sE PS.IS PS.sF m₇ m)
    {c : L.Word} {m9 : L.Mem} (h6 : L.Checker.F6 PS m c m9) :
    L.Checker.CsViewS m m9 (L.Arena.viewS m9) := by
  have hcs := h6.csStash
  have hsz9 : ∀ b, (m9.arr64 b).size = capWords := fun b => by rw [L.Checker.F6.size h6, hF.sizeAt]
  have hv := L.Arena.viewSArr_s m9
  have hD := hF.build.decls
  have b1 := hD.count; have b2 := hD.room; have b3 := hD.dsize; have b4 := hD.ptop; have b5 := hD.psize
  have g : ∀ a : Array L.Word, L.Arena.rdW a 0 = a[0]?.getD 0 := fun a => by simp [L.Arena.rdW]
  have hm1 := hF.sizeAt L.Front.DECL
  have hm2 := hF.sizeAt L.Front.DLP
  have hvs : (L.Arena.viewSCtl m9).size = (m9.arr64 L.Arena.CTL).size := by
    have hfs : ∀ (ks : List Nat) (c : Array L.Word),
        (ks.foldl (fun c k => c.setIfInBounds k ((m9.arr64 L.Checker.SCTL).getD k 0)) c).size = c.size := by
      intro ks; induction ks with
      | nil => intro c; rfl
      | cons k ks ih => intro c; rw [List.foldl_cons, ih, Array.size_setIfInBounds]
    unfold L.Arena.viewSCtl
    rw [Array.size_setIfInBounds, hfs, Array.size_setIfInBounds]
  have hctl : 256 ≤ (m9.arr64 L.Arena.CTL).size := by rw [hsz9]; decide
  have hrd : ∀ x : L.Word, L.Arena.rdW (L.Arena.viewSCtl m9) x = (L.Arena.viewSCtl m9).getD x.toNat 0 := fun x => by
    simp only [L.Arena.rdW, Array.getD_eq_getD_getElem?]
  have hrd' : ∀ (a : Array L.Word) (x : L.Word), L.Arena.rdW a x = a.getD x.toNat 0 := fun a x => by
    simp only [L.Arena.rdW, Array.getD_eq_getD_getElem?]
  refine ⟨⟨fun b hb hc => ?_, fun x hx => ?_, fun b => ?_⟩, fun gi hg => ?_, fun gi hg => ?_,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun x hx => ?_, ?_, rfl⟩
  · apply L.Arena.viewS_arr
    intro hm
    simp only [L.Arena.vsChg, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hc rfl | exact hb (by decide)
  · have hp : L.Arena.vsPatched x.toNat = false := by
      have h1 : ¬ x.toNat ∈ L.Checker.rrWs := fun h => hx ((L.Checker.csC_iff x).mpr h)
      rw [L.Checker.rrWs_iff] at h1
      simp only [L.Arena.vsPatched, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      omega
    rw [show (L.Arena.viewS m9).arr64 ↑L.Arena.CTL = L.Arena.viewSCtl m9 from L.Arena.viewS_ctl m9,
      hrd, hrd', L.Arena.viewSCtl_getD m9 _ hp]
  · show (L.Arena.viewSArr m9 b).size = _
    by_cases hb : b ∈ L.Arena.vsChg
    · simp only [L.Arena.vsChg, List.mem_cons, List.not_mem_nil, or_false] at hb
      unfold L.Arena.viewSArr
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [ite_eq_left rfl, hsz9, hsz9]
      · rw [ite_eq_right (by decide), ite_eq_left rfl, hsz9, hsz9]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hsz9, hsz9]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hsz9, hsz9]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hsz9, hsz9]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hsz9, hsz9]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hsz9, hsz9]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hsz9, hsz9]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hsz9, hsz9]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; exact hvs
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hsz9, hsz9]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hsz9, hsz9]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hsz9, hsz9]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hsz9, hsz9]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hsz9, hsz9]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hsz9, hsz9]
    · rw [show L.Arena.viewSArr m9 b = (L.Arena.viewS m9).arr64 b from rfl, L.Arena.viewS_arr m9 b hb]
  · rcases (show gi = 0 ∨ gi = 1 ∨ gi = 2 by omega) with rfl | rfl | rfl <;> rfl
  · rcases (show gi = 0 ∨ gi = 1 ∨ gi = 2 by omega) with rfl | rfl | rfl <;> rfl
  · show (L.Arena.viewSArr m9 ↑L.Arena.FIRSTS)[j]? = _
    rw [hv.2.1]; exact hcs.firsts j hj
  · show (L.Arena.viewSArr m9 ↑L.Front.DECL)[j]? = _
    rw [hv.1]; exact hcs.decl j hj
  · show (L.Arena.viewSArr m9 ↑L.Front.DLP)[j]? = _
    rw [hv.2.2]; exact hcs.dlp j hj
  · show _ ≤ (L.Arena.viewSArr m9 ↑L.Arena.FIRSTS).size
    rw [hv.2.1, hsz9]
    have : capWords ≤ 8 * capWords := by decide
    rw [g]; omega
  · show _ ≤ (L.Arena.viewSArr m9 ↑L.Front.DECL).size
    rw [hv.1, hsz9, g]; omega
  · show (L.Arena.viewSArr m9 ↑L.Front.DECL).size < _
    rw [hv.1, hsz9]; omega
  · show _ ≤ (L.Arena.viewSArr m9 ↑L.Front.DLP).size
    rw [hv.2.2, hsz9, g]; omega
  · show (L.Arena.viewSArr m9 ↑L.Front.DLP).size < _
    rw [hv.2.2, hsz9]; omega
  · rw [show (L.Arena.viewS m9).arr64 ↑L.Arena.CTL = L.Arena.viewSCtl m9 from L.Arena.viewS_ctl m9, hrd, hrd']
    have := L.Arena.viewSCtl_128 m9 (by omega)
    simpa using this
  · have hx' : 162 ≤ x.toNat ∧ x.toNat ≤ 173 := by
      simp only [L.Arena.frozenCtl, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [show (L.Arena.viewS m9).arr64 ↑L.Arena.CTL = L.Arena.viewSCtl m9 from L.Arena.viewS_ctl m9,
      hrd, L.Arena.viewSCtl_at m9 _ (by omega),
      ite_eq_right (by omega), ite_eq_left hx', ← hrd']
    exact hcs.frz x hx
  · rw [show (L.Arena.viewS m9).arr64 ↑L.Arena.CTL = L.Arena.viewSCtl m9 from L.Arena.viewS_ctl m9,
      hrd, L.Arena.viewSCtl_at m9 _ (by simp; omega)]
    simp

private theorem cmp7_out_wasm (bC bS pb : ByteArray) (h64 : System.Platform.numBits = 64)
    {rs5 : List L.Word} {m5 : L.Mem} {rs7 : List L.Word} {m7 : L.Mem}
    (hf : CmpFront45 (fun _ => capWords) L.Checker.checkerProg L.Arena.MODE bC bS pb rs5 m5)
    (h7 : cmpRun L.Checker.checkerProg (m5.setG L.Arena.MODE 7) = .ok (rs7, m7))
    (_hge7 : 2 ^ 63 ≤ (rs7.getD 0 0).toNat) :
    ((m7.arr64 L.Arena.OUT).getD 1 0).toNat ≤ (m7.arr64 L.Arena.OUT).size ∧
    CmpOutWasm bC bS pb (cmpBuf L.Arena.OUT m7)
      ((rs5.getD 0 0 - 9223372036854775808) + (rs7.getD 0 0 - 9223372036854775808)) := by
  obtain ⟨PS, m₇, m, hF, hst, hk6, hm5, hres5⟩ := cmpFront_run bC bS pb h64 cmpSzOk_wasm hf
  rw [hm5] at h7
  obtain ⟨-, hpb, -, -⟩ := hf
  have hN : L.abiFuel < 2 ^ 62 := by simp [L.abiFuel]
  have hsz6 : ∀ g ≤ 2, (fun _ : L.TieredArray => capWords) (L.Arena.sixArr g) =
        (fun _ : L.TieredArray => capWords) (L.Arena.eixArr g) ∧
      (fun _ : L.TieredArray => capWords) (L.Arena.stxArr g) =
        (fun _ : L.TieredArray => capWords) (L.Arena.tixArr g) :=
    fun _ _ => ⟨rfl, rfl⟩
  have hO : L.Checker.OutEq m (m.setG L.Arena.MODE 7) :=
    (⟨fun _ _ => rfl, fun _ => rfl, rfl⟩ : L.Checker.OutEq m m).setG L.Arena.MODE 7
  obtain ⟨c, hpost, hres7⟩ := L.Checker.checkC3_run PS hF hst hk6 cmp_absz_wasm hpb hsz6 hO 7 1
    (Or.inr ⟨rfl, rfl⟩) (by simp [L.Mem.setG]) L.abiFuel hN rs7 m7 h7
  obtain ⟨m9, hF6, hok, hS⟩ := hpost.2 (by decide)
  have hsz9 : ∀ b, (m9.arr64 b).size = capWords := fun b => by rw [L.Checker.F6.size hF6, hF.sizeAt]
  have hlt : (m9.arr64 L.Arena.OUT).size < 2 ^ 64 := by rw [hsz9]; exact cmp_absz_wasm ↑L.Arena.OUT
  obtain ⟨hS', rfl⟩ := hS (by rw [(L.Arena.parCompactMem_out_b m9 1 L.Arena.hdrWW).size, hsz9]; decide)
  have hcw : L.rd64 m9 L.Arena.CTL (Nat.toUInt64 L.Arena.cmpCW) = 1 := by
    have := (L.Checker.F6.ext hF hF6).1
    simpa [L.rd64, L.Arena.rdW, Array.getD_eq_getD_getElem?] using this
  obtain ⟨hVS, -⟩ := L.Arena.cmpView_S hok hlt hS' hcw
  obtain ⟨hVC, -⟩ := L.Arena.cmpView_C hok hlt hS'
  obtain ⟨hsz, ho0, hlc, h256, hX1, hX2, h1, h5, -⟩ := L.Arena.cmpC_facts hok hlt hS'
  have hV := cmp_csViewS_wasm hF hF6
  have hhw := L.Arena.hdrW_eq
  have hL := L.Arena.frozenIdsL_length
  have hfl := L.Arena.frozen_length
  have hBe : cmpBuf L.Arena.OUT (L.Arena.cmpHdrSMem (L.Arena.parCompactMem m9 1 L.Arena.hdrWW) (L.Arena.fzOff m9 L.Arena.frozen.length)) =
      L.Arena.cmpBufS L.Arena.OUT (L.Arena.cmpHdrSMem (L.Arena.parCompactMem m9 1 L.Arena.hdrWW) (L.Arena.fzOff m9 L.Arena.frozen.length)) := rfl
  have hSz : (L.Arena.cmpBufS L.Arena.OUT (L.Arena.cmpHdrSMem (L.Arena.parCompactMem m9 1 L.Arena.hdrWW) (L.Arena.fzOff m9 L.Arena.frozen.length))).size =
      (L.Arena.hsImgs (L.Arena.parCompactMem m9 1 L.Arena.hdrWW) (L.Arena.fzOff m9 L.Arena.frozen.length)).2.toNat := by
    simp only [L.Arena.cmpBufS, h1, Array.size_extract]; omega
  have hSg : ∀ k < (L.Arena.hsImgs (L.Arena.parCompactMem m9 1 L.Arena.hdrWW) (L.Arena.fzOff m9 L.Arena.frozen.length)).2.toNat,
      (L.Arena.cmpBufS L.Arena.OUT (L.Arena.cmpHdrSMem (L.Arena.parCompactMem m9 1 L.Arena.hdrWW) (L.Arena.fzOff m9 L.Arena.frozen.length))).getD k 0 =
      ((L.Arena.cmpHdrSMem (L.Arena.parCompactMem m9 1 L.Arena.hdrWW) (L.Arena.fzOff m9 L.Arena.frozen.length)).arr64 L.Arena.OUT).getD k 0 := by
    intro k hk'
    simp only [L.Arena.cmpBufS, h1]
    rw [L.Arena.getD_extract_lt _ _ _ _ (by simp only [Array.size_extract]; omega), Nat.zero_add]
  have h5' : (L.Arena.cmpBufS L.Arena.OUT (L.Arena.cmpHdrSMem (L.Arena.parCompactMem m9 1 L.Arena.hdrWW) (L.Arena.fzOff m9 L.Arena.frozen.length))).getD 5 0 = L.Arena.hdrWW := by
    rw [hSg 5 (by omega), h5]
  have e154 : L.Arena.hdrWW.toNat = 154 := rfl
  have hD := hF.build.decls
  have hw2 : (L.Arena.cmpBufS L.Arena.OUT (L.Arena.cmpHdrSMem (L.Arena.parCompactMem m9 1 L.Arena.hdrWW) (L.Arena.fzOff m9 L.Arena.frozen.length))).getD 2 0 =
      (m.arr64 L.Front.DECL)[0]?.getD 0 := by
    have hc := hVS.cnt.1
    simp only [L.Arena.bufImg, hVS.hdr0, Nat.zero_add] at hc
    rw [L.Arena.getD_extract_lt _ _ _ _ (by simp only [Array.size_extract, hSz]; omega), Nat.zero_add] at hc
    rw [hc]
    show ((L.Arena.viewSArr m9 ↑L.Front.DECL).getD (UInt64.toNat 0) 0) = _
    rw [(L.Arena.viewSArr_s m9).1, Array.getD_eq_getD_getElem?]
    exact congrArg (·.getD 0) (hF6.csStash.decl 0 (by omega))
  have hc63 : c.toNat < 2 ^ 63 := by
    obtain ⟨m2, m3, dsC, sG, res, m4', I, a', h, -⟩ := L.Checker.F6.jobM hF hF6
    have := h.count.1
    have := h.decls.room; have := h.decls.dsize
    simp only [List.size_toArray] at *
    omega
  have f2 : L.Arena.OutFrame m9 (L.Arena.seedMem (L.Arena.hsImgs (L.Arena.parCompactMem m9 1 L.Arena.hdrWW) (L.Arena.fzOff m9 L.Arena.frozen.length)).1
      (L.Arena.hdrW.toUInt64 + L.Arena.fzOff m9 L.Arena.frozen.length)) :=
    (((L.Arena.parCompactMem_out_b m9 1 L.Arena.hdrWW).trans (L.Arena.OutFrame.hsMem _ _)).trans (L.Arena.OutFrame.xsGo _ _ _)).trans
      (((L.Arena.OutFrame.set64 _ _ _).trans (L.Arena.OutFrame.seedFold _ _ _)).trans (L.Arena.OutFrame.set64 _ _ _))
  have f3 : ∀ M o, L.Arena.OutFrame M (L.Arena.hsTail M o) := fun M o => by
    unfold L.Arena.hsTail
    exact (((((((L.Arena.OutFrame.set64 M _ _).trans (L.Arena.OutFrame.set64 _ _ _)).trans (L.Arena.OutFrame.set64 _ _ _)).trans
      (L.Arena.OutFrame.set64 _ _ _)).trans (L.Arena.OutFrame.set64 _ _ _)).trans (L.Arena.OutFrame.set64 _ _ _)).trans
      (L.Arena.OutFrame.set64 _ _ _)).trans (L.Arena.OutFrame.set64 _ _ _)
  have hFr : L.Arena.OutFrame m9 (L.Arena.cmpHdrSMem (L.Arena.parCompactMem m9 1 L.Arena.hdrWW) (L.Arena.fzOff m9 L.Arena.frozen.length)) :=
    f2.trans (f3 _ _)
  have hcnt := hD.count
  have hroom := hD.room; have hds := hD.dsize
  have hk5 : rs5.getD 0 0 - 9223372036854775808 = UInt64.ofNat PS.dsS.size := by
    rw [L.getD_zero, hres5, UInt64.add_comm, UInt64.add_sub_cancel]
  have hk7 : rs7.getD 0 0 - 9223372036854775808 = c := by
    rw [L.getD_zero, hres7, UInt64.add_comm, UInt64.add_sub_cancel]
  have hw2' : (m.arr64 L.Front.DECL)[0]?.getD 0 = UInt64.ofNat PS.dsS.size := by
    apply UInt64.toNat_inj.mp
    rw [hcnt, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  refine ⟨by rw [h1, hsz]; exact hX2, ?_⟩
  rw [hBe]
  refine ⟨hpb, PS, m₇, m, c, m9, L.Arena.viewS m9, hF, hF6,
    (hFr.bytes.symm.trans (run_check_bytes h7)).trans rfl, hV,
    fun b _ => ⟨by rw [hV.frame.size, hsz9], hsz9 b⟩,
    hVS, by rw [hw2, hcnt],
    by rw [h5']; decide, by rw [h5', hSz, e154]; omega,
    hVC, fun i hi => L.Arena.viewS_ext m9 hcw hi,
    by rw [hk5, hk7, hw2, hw2'], by rw [hw2, hcnt]; omega⟩

private theorem c1Thr_accepts_wasm {bC bS pb : ByteArray} (hpb : pb.size < 2 ^ 63)
    (PS : L.Checker.PhaseS bC bS) {m₇ m : L.Mem}
    (hF : L.Checker.FoldOn bS pb (fun _ => capWords) PS.dsS PS.ipins PS.sE PS.IS PS.sF m₇ m)
    {c : L.Word} {m9 mS : L.Mem} (h6 : L.Checker.F6 PS m c m9) (hb9 : m9.bytes = m.bytes)
    (hV : L.Checker.CsViewS m m9 mS)
    (B : Array L.Word) (hBS : L.Arena.HdrView B mS) (khi : L.Word) (hk : khi.toNat = PS.dsS.size)
    (BC : Array L.Word) (hBC : L.Arena.HdrView BC m9)
    (hext : ∀ i < L.Arena.frozen.length, L.Arena.fzExt mS (L.Arena.fzAt i) = L.Arena.fzExt m9 (L.Arena.fzAt i))
    (ths : List (L.Mem × List (L.Word × Nat × L.Mem) × List (L.Word × Nat × L.Mem)))
    (hth : ∀ t ∈ ths, (∀ b ∈ L.Arena.parOwnedL, t.1.arr64 b = L.Arena.zeros (mS.arr64 b).size) ∧ t.1.glob L.Arena.INIT = 0 ∧
      L.Checker.ThreadRuns B t.1 t.2.1 ∧ (∀ c' ∈ t.2.1, c'.1 < khi) ∧
      L.Checker.ThreadRuns BC (runsEndW t.1 t.2.1) t.2.2 ∧ ∀ c' ∈ t.2.2, c'.1 < c)
    (hcovS : ∀ j : L.Word, j < khi → ∃ t ∈ ths, ∃ c' ∈ t.2.1, c'.1 = j)
    (hcovC : ∀ j : L.Word, j < c → ∃ t ∈ ths, ∃ c' ∈ t.2.2, c'.1 = j)
    (hincS : ∀ t ∈ ths, (t.2.1.map (·.1)).Pairwise (· < ·))
    (hincC : ∀ t ∈ ths, (t.2.2.map (·.1)).Pairwise (· < ·)) :
    TwinComparesAcceptsPooled bC bS := by
  obtain ⟨m2, m3, dsC, sG, res, m4, I, a', h, hI, -⟩ := L.Checker.F6.jobM hF h6
  obtain ⟨hJM9, hwf, hoff, -⟩ := L.Checker.F6.jobMAt hF h6 h hI
  have hJM : L.Arena.JobM PS.ipins (dnOf sG.store) PS.dsS none PS.IS mS a' :=
    hJM9.csViewS (J := solutionOf PS.IS res) hV hF.build.idx hF.frozen hF.build.decls hF.fsize
  obtain ⟨-, -, -, -, ho⟩ := h.phase.out
  have hoS := L.Checker.StagesOut.cmp PS.pfx PS.pinsR
  obtain ⟨dsSP, hdenS⟩ := hoS.den
  obtain ⟨-, hxF, -, -, -, -⟩ :=
    buildIndex_run constsSpec tablesSpec hoS.drv hoS.pp hoS.off hoS.pd hdenS PS.idx
  obtain ⟨-, hxFG, -, -, -⟩ := h.phase.out
  have hxEG : Ext PS.sE.store sG.store := hxF.trans hxFG
  have hr : L.Rom.RomOK pb.data.toList := by simpa [L.Rom.RomOK] using hpb
  have hpre := hF.r7.since.pbpre
  have hinj : L.Ind.DnInj (dnOf sG.store) := dnOf_inj ho.drv.state.wf
  have hq : L.Ind.QuotDn (dnOf sG.store) := by
    obtain ⟨k, hk, hd⟩ := ho.quot
    exact ⟨k, by simp only [dnOf, hk]; exact hd⟩
  obtain ⟨hdf, hind⟩ := checkerCdG_proved pb PS.ipins (dnOf sG.store) PS.dsS hpb hpre hinj
  have hcd := L.Checker.checkerProg_cdProgPB pb.data.toList hr hpre hinj hq hdf hind
  have hJP := L.Checker.checkerProg_jobProgPB pb.data.toList hr hpre hcd (L.Checker.checkerProg_canonPB _)
  have hds : PS.dsS.size < 2 ^ 63 := by
    have := hF.build.decls.room; have := hF.build.decls.dsize; omega
  let a₀ : AState := { a' with caches := Caches.empty }
  let X₀ : L.Mem := L.Arena.freshMem mS
  let RelS : L.Mem → AState → Prop := fun r a =>
    ∀ j, L.Checker.ThrAtQ (L.Checker.c1Q X₀) PS.ipins (dnOf sG.store) PS.dsS PS.IS a₀ pb.data.toList
      (L.Checker.seedMem (L.Arena.bufMem B r j)) a
  let CallS : Nat → L.Mem → L.Mem → Prop := fun k r r' => ∃ n rs, n ≤ 2 ^ 62 ∧
    L.run L.Checker.checkerProg n "check" [] (L.Arena.bufMem B r (UInt64.ofNat k)) = .ok (rs, r') ∧
    L.Checker.BufKept B r'
  obtain ⟨pinsP, dsP, hst, hrec, hpp, hden, hPD, -, -, -, hH⟩ := L.Checker.poolHypsS_I h.phase hI RelS CallS
  have hdn : L.Arena.DnPers (dnOf sG.store) := fun k x hk => by
    simp only [dnOf] at hk; split at hk
    · assumption
    · cases hk
  have hLD : L.Arena.DeclsLpsDn (dnOf sG.store) PS.dsS :=
    L.Arena.declsLpsDn_dnOf hoS.pd ⟨_, ConRon.Bridge.Frontend.denoteDecls_ext hxEG _ _ hdenS⟩
  have h224 : L.Arena.rdW (X₀.arr64 L.Arena.CTL) 224 = 0 := by rw [c1_rdW_fresh' mS (by decide)]; exact hV.c224
  have hRS : L.Checker.RecStepQ (L.Checker.c1Q X₀) PS.ipins (dnOf sG.store) PS.dsS PS.IS a₀
      (L.Prog.subPB pb.data.toList L.Checker.checkerProg) :=
    L.Checker.c1_recStepQ (L.Checker.closedW_subPB _ L.Checker.checkerProg_cqF0W) hJP.record_job X₀ h224
      (L.Arena.recCall_stepX (J := none) hJP hoS.front hLD hdn hpp (by omega) hden hPD hrec
        (fun h => absurd h (by simp)) X₀)
  have hstepS : ∀ (k : Nat) (r r' : L.Mem) (a : AState) (hk : k < PS.dsS.size), RelS r a → CallS k r r' →
      (∃ env, FoldOK env (PS.IS.view k) (L.Arena.AM.st enterScratch a)) →
      ∃ a', recordJob VM PS.ipins none PS.IS k PS.dsS[k] a = .ok ((), a') ∧ RelS r' a' := by
    intro k r r' a hk hR ⟨n, rs, hn, hrun, hkept⟩ hfo
    have hk' : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    obtain ⟨⟨a', hrj, X, hJ, hQ, hPB, hX⟩, hI'⟩ :=
      L.Checker.runThrQ hJP.check_jobs hRS (fun X g hQ _ => L.Checker.c1Q_flush g hQ)
        hds n hn a (UInt64.ofNat k) (by rw [hk']; exact hk) (by rw [hk']; exact hfo) _ rfl (hR _) rfl rfl hrun
    refine ⟨a', ?_, fun j => ⟨X, hJ, hQ, hPB, fun t ht =>
      (L.Checker.thr_next _ j hI' hkept (L.Checker.thr_ctl_next hrun) t ht).trans (hX t ht)⟩⟩
    have e : PS.dsS[(UInt64.ofNat k).toNat]'(by rw [hk']; exact hk) = PS.dsS[k] := by simp only [hk']
    rw [← e]; simp only [hk'] at hrj ⊢; exact hrj
  have H := hH hstepS
  have hKI := L.Arena.indexKeysIn_of hJM.arena.base H.hI H.hpI
  have hJR0 := L.Arena.JobM.fresh (hJM.trunc hoff hKI (.inr (L.Checker.F6.extOKS hF h6 hV))) hwf hoff
  have hPB0 : X₀.arr8 L.Rom.PB = pb.data.toList.toArray := by
    rw [L.Checker.freshMem_arr8]
    show mS.bytes L.Rom.PB = _
    rw [hV.bytes, hb9, hF.bytes, ← L.Mem.arr8, hF.r7.since.keep.arr8]; exact L.Checker.loadMem_pb bS pb _
  have hstart0 : ∀ r : L.Mem, (∀ b ∈ L.Arena.parOwnedL, r.arr64 b = L.Arena.zeros (mS.arr64 b).size) →
      r.glob L.Arena.INIT = 0 → RelS r a'.worker := by
    intro r hz hI0 j
    refine ⟨X₀, ⟨_, ⟨hJR0, PExt.of_ext (Ext.refl _), rfl⟩, ?_⟩, ⟨L.Arena.MemFrame.refl _ _ _, fun _ _ h => h⟩, hPB0,
      L.Checker.csFirst_hdrView hBS r j hz hI0⟩
    exact ⟨by simp [AState.worker, L.Arena.estore_dropScratch_self hwf hoff], rfl, rfl⟩
  let thsE : List (L.Mem × List Nat × L.Mem) := ths.map fun t => (t.1, t.2.1.map (·.1.toNat), runsEndW t.1 t.2.1)
  have hinc' : ∀ t ∈ thsE, t.2.1.Pairwise (· < ·) := by
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    have := hincS t₀ ht₀
    rw [List.pairwise_map] at this ⊢
    exact this.imp fun h => UInt64.lt_iff_toNat_lt.mp h
  have hrange : ∀ t ∈ thsE, ∀ k ∈ t.2.1, k < PS.dsS.size := by
    intro t ht k hk'
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    obtain ⟨c', hc, rfl⟩ := List.mem_map.mp hk'
    have := (hth t₀ ht₀).2.2.2.1 c' hc
    rw [UInt64.lt_iff_toNat_lt, hk] at this
    exact this
  have hcov' : ∀ k < PS.dsS.size, ∃ t ∈ thsE, k ∈ t.2.1 := by
    intro k hk'
    have hk64 : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    obtain ⟨t, ht, c', hc, hcj⟩ := hcovS (UInt64.ofNat k) (by rw [UInt64.lt_iff_toNat_lt, hk, hk64]; exact hk')
    exact ⟨_, List.mem_map_of_mem ht, List.mem_map.mpr ⟨c', hc, by rw [hcj, hk64]⟩⟩
  have hE := L.Arena.pool_twinE H hst thsE
    (fun t ht => by
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact hstart0 _ (hth t₀ ht₀).1 (hth t₀ ht₀).2.1)
    (fun t ht => by
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact threadRuns_chainE' B _ _ (hth t₀ ht₀).2.2.1) hinc' hrange hcov'
  have hPS : PoolJobs VM PS.ipins none PS.IS PS.dsS a' :=
    ⟨thsE.map (·.2.1),
      fun k hk' => by obtain ⟨t, ht, hkt⟩ := hcov' k hk'; exact ⟨t.2.1, List.mem_map_of_mem ht, hkt⟩,
      fun w hw k hkw => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw; exact hrange t ht k hkw,
      fun w hw => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw; exact hinc' t ht,
      fun w hw => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
        obtain ⟨a'', hl, -⟩ := hE t ht
        exact ⟨a'', hl⟩⟩
  let J := solutionOf PS.IS res
  obtain ⟨hdfC, hindC⟩ := checkerCdG_proved pb PS.ipins (dnOf sG.store) res.toArray hpb hpre hinj
  have hcdC := L.Checker.checkerProg_cdProgPB pb.data.toList hr hpre hinj hq hdfC hindC
  have hJPC := L.Checker.checkerProg_jobProgPB pb.data.toList hr hpre hcdC (L.Checker.checkerProg_canonPB _)
  have hcnt : c.toNat = res.toArray.size := by simpa using h.count.1
  have hdsC : res.toArray.size < 2 ^ 63 := by
    have := h.decls.room; have := h.decls.dsize; simp only [List.size_toArray] at *; omega
  let RelC : L.Mem → AState → Prop := fun r a =>
    ∀ j, L.Checker.ThrAt PS.ipins (dnOf sG.store) res.toArray I a₀ pb.data.toList
      (L.Checker.seedMem (L.Arena.bufMem BC r j)) a (some J)
  let CallC : Nat → L.Mem → L.Mem → Prop := fun k r r' => ∃ n rs, n ≤ 2 ^ 62 ∧
    L.run L.Checker.checkerProg n "check" [] (L.Arena.bufMem BC r (UInt64.ofNat k)) = .ok (rs, r') ∧
    L.Checker.BufKept BC r'
  obtain ⟨pinsPC, dsPC, dsSPC, matesU, hstC, hspec, hppC, hdenC, hPDC, hHC⟩ :=
    L.Checker.poolHypsJ_ofPI h.phase hI hPS RelC CallC
  have hRSC : L.Checker.RecStep PS.ipins (dnOf sG.store) res.toArray I a₀
      (L.Prog.subPB pb.data.toList L.Checker.checkerProg) (some J) :=
    L.Arena.recCall_stepE (J := some J) hJPC ho.front (L.Arena.declsLpsDn_dnOf ho.pd ho.den) hdn hppC (by omega)
      hdenC hPDC hspec (fun _ => L.Checker.checkerProg_crsSpecPB pb.data.toList hr hpre hcdC)
  have hstepC : ∀ (k : Nat) (r r' : L.Mem) (a : AState) (hk : k < res.toArray.size), RelC r a → CallC k r r' →
      (∃ env, FoldOK env (I.view k) (L.Arena.AM.st enterScratch a)) →
      ∃ a', recordJob VM PS.ipins (some J) I k res.toArray[k] a = .ok ((), a') ∧ RelC r' a' := by
    intro k r r' a hk hR ⟨n, rs, hn, hrun, hkept⟩ hfo
    have hk' : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    obtain ⟨⟨a', hrj, X, hJ, hPB, hX⟩, hI'⟩ := L.Checker.runThr hJPC.check_jobs hRSC hdsC n hn a (UInt64.ofNat k)
      (by rw [hk']; exact hk) (by rw [hk']; exact hfo) _ rfl (hR _) rfl rfl hrun
    refine ⟨a', ?_, fun j => ⟨X, hJ, hPB, fun t ht =>
      (L.Checker.thr_next _ j hI' hkept (L.Checker.thr_ctl_next hrun) t ht).trans (hX t ht)⟩⟩
    have e : res.toArray[(UInt64.ofNat k).toNat]'(by rw [hk']; exact hk) = res.toArray[k] := by simp only [hk']
    rw [← e]; simp only [hk'] at hrj ⊢; exact hrj
  have HC := hHC hstepC
  have hKIC := L.Arena.indexKeysIn_of hJM9.arena.base HC.hI HC.hpI
  have hSK : L.Arena.SolKeysIn m9 J := L.Arena.solKeysIn_of hJM9.arena.base HC.hIS HC.hpIS HC.hmates
  have hJRC := L.Arena.JobM.fresh
    (hJM9.truncJ hoff hKIC (.inr (L.Checker.F6.extOK hF h6)) (fun J' e => by cases e; exact ⟨hSK, (L.Checker.F6.ext hF h6).1⟩))
    hwf hoff
  have hW : ∀ t : L.Mem × List (L.Word × Nat × L.Mem) × List (L.Word × Nat × L.Mem), ∃ w : AState, t ∈ ths →
      checkJobList VM PS.ipins none PS.IS PS.dsS (t.2.1.map (·.1.toNat)) a'.worker = .ok (.ok (), w) ∧
        RelS (runsEndW t.1 t.2.1) w ∧ WorkerOK a' w := fun t => by
    by_cases ht : t ∈ ths
    · obtain ⟨w, hw⟩ := hE _ (List.mem_map_of_mem ht)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨a', fun h => absurd h ht⟩
  obtain ⟨W, hWf⟩ := Classical.axiomOfChoice hW
  let thsC : List (L.Mem × AState × List Nat) := ths.map fun t => (runsEndW t.1 t.2.1, W t, t.2.2.map (·.1.toNat))
  have hincC' : ∀ t ∈ thsC, t.2.2.Pairwise (· < ·) := by
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    have := hincC t₀ ht₀
    rw [List.pairwise_map] at this ⊢
    exact this.imp fun h => UInt64.lt_iff_toNat_lt.mp h
  have hrangeC : ∀ t ∈ thsC, ∀ k ∈ t.2.2, k < res.toArray.size := by
    intro t ht k hk'
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    obtain ⟨c', hc, rfl⟩ := List.mem_map.mp hk'
    have := (hth t₀ ht₀).2.2.2.2.2 c' hc
    rw [UInt64.lt_iff_toNat_lt, hcnt] at this
    exact this
  have hcovC' : ∀ k < res.toArray.size, ∃ t ∈ thsC, k ∈ t.2.2 := by
    intro k hk'
    have hk64 : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    obtain ⟨t, ht, c', hc, hcj⟩ := hcovC (UInt64.ofNat k) (by rw [UInt64.lt_iff_toNat_lt, hcnt, hk64]; exact hk')
    exact ⟨_, List.mem_map_of_mem ht, List.mem_map.mpr ⟨c', hc, by rw [hcj, hk64]⟩⟩
  have hacc := L.Arena.pool_twinJW HC thsC
    (fun t ht => by
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact ⟨fun j => L.Checker.c1_thrBack hV.frame hext hBS hBC hJRC.toJobM j ((hWf t₀ ht₀).2.1 j), (hWf t₀ ht₀).2.2⟩)
    (fun t ht => by
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact L.Checker.threadRuns_chain BC _ _ (hth t₀ ht₀).2.2.2.2.1) hincC' hrangeC hcovC'
  refine ⟨PS.pins, PS.ipins, PS.dsS, res, PS.IS, I, a', h.stagesI hI,
    ths.map fun t => (t.2.1.map (·.1.toNat), t.2.2.map (·.1.toNat)), fun k hk' => ?_, fun k hk' => ?_,
    fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨t, ht, hkt⟩ := hcov' k hk'
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact ⟨_, List.mem_map_of_mem ht₀, hkt⟩
  · obtain ⟨t, ht, hkt⟩ := hcovC' k hk'
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact ⟨_, List.mem_map_of_mem ht₀, hkt⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp hq
    exact ⟨hrange _ (List.mem_map_of_mem ht₀), hrangeC _ (List.mem_map_of_mem ht₀)⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp hq
    exact ⟨hinc' _ (List.mem_map_of_mem ht₀), hincC' _ (List.mem_map_of_mem ht₀)⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp hq
    obtain ⟨w', hw'⟩ := hacc _ (List.mem_map_of_mem ht₀)
    exact ⟨W t₀, w', ((hWf t₀ ht₀).1), hw'⟩

private theorem cmpV_tjobSI_wasm {bC bS pb : ByteArray} (hpb : pb.size < 2 ^ 63)
    (PS : L.Checker.PhaseS bC bS) {m₇ m : L.Mem}
    (hF : L.Checker.FoldOn bS pb (fun _ => capWords) PS.dsS PS.ipins PS.sE PS.IS PS.sF m₇ m)
    {c : L.Word} {m9 mS : L.Mem} (h6 : L.Checker.F6 PS m c m9) (hb9 : m9.bytes = m.bytes)
    {m2 m3 m4 : L.Mem} {dsC : Array IDeclaration} {sG : AState} {res : List IDeclaration}
    {I : IStreamIndex} {a' : AState}
    (h : L.Checker.Side6 PS m c m2 m3 dsC sG res m4) (hI : buildIndex res.toArray sG = .ok (.ok I, a'))
    (hV : L.Checker.CsViewS m m9 mS)
    (B : Array L.Word) (hB : CsFirst B mS) (khi : L.Word) (hk : khi.toNat = PS.dsS.size)
    (r₀ : L.Mem) (hz : ∀ b ∈ L.Arena.parOwnedL, r₀.arr64 b = L.Arena.zeros (mS.arr64 b).size)
    (hI0 : r₀.glob L.Arena.INIT = 0) (j : L.Word) (cs : List (L.Word × Nat × L.Mem)) (n : Nat) (e : L.Err)
    (hruns : L.Checker.ThreadFails B j n e r₀ cs) (hcs : ∀ c' ∈ cs, c'.1 < j)
    (hj : j < khi) (hk0 : e.cls ≠ 0)
    (ths : List (L.Mem × List (L.Word × Nat × L.Mem)))
    (hth : ∀ t ∈ ths, (∀ b ∈ L.Arena.parOwnedL, t.1.arr64 b = L.Arena.zeros (mS.arr64 b).size) ∧ t.1.glob L.Arena.INIT = 0 ∧
      L.Checker.ThreadRuns B t.1 t.2 ∧ ∀ c' ∈ t.2, c'.1 < khi)
    (hinc : ∀ t ∈ ths, (t.2.map (·.1)).Pairwise (· < ·))
    (hbelow : ∀ i : L.Word, i < j → ∃ t ∈ ths, ∃ c' ∈ t.2, c'.1 = i) :
    TwinCompareVerdictPooled bC bS e.cls := by
  obtain ⟨hJM9, hwf, hoff, -⟩ := L.Checker.F6.jobMAt hF h6 h hI
  have hJM : L.Arena.JobM PS.ipins (dnOf sG.store) PS.dsS none PS.IS mS a' :=
    hJM9.csViewS (J := solutionOf PS.IS res) hV hF.build.idx hF.frozen hF.build.decls hF.fsize
  obtain ⟨-, -, -, -, ho⟩ := h.phase.out
  have hoS := L.Checker.StagesOut.cmp PS.pfx PS.pinsR
  obtain ⟨dsSP, hdenS⟩ := hoS.den
  obtain ⟨-, hxF, -, -, -, -⟩ :=
    buildIndex_run constsSpec tablesSpec hoS.drv hoS.pp hoS.off hoS.pd hdenS PS.idx
  obtain ⟨-, hxFG, -, -, -⟩ := h.phase.out
  have hxEG : Ext PS.sE.store sG.store := hxF.trans hxFG
  have hr : L.Rom.RomOK pb.data.toList := by simpa [L.Rom.RomOK] using hpb
  have hpre := hF.r7.since.pbpre
  have hinj : L.Ind.DnInj (dnOf sG.store) := dnOf_inj ho.drv.state.wf
  have hq : L.Ind.QuotDn (dnOf sG.store) := by
    obtain ⟨k, hk, hd⟩ := ho.quot
    exact ⟨k, by simp only [dnOf, hk]; exact hd⟩
  obtain ⟨hdf, hind⟩ := checkerCdG_proved pb PS.ipins (dnOf sG.store) PS.dsS hpb hpre hinj
  have hcd := L.Checker.checkerProg_cdProgPB pb.data.toList hr hpre hinj hq hdf hind
  have hJP := L.Checker.checkerProg_jobProgPB pb.data.toList hr hpre hcd (L.Checker.checkerProg_canonPB _)
  let p := L.Prog.subPB pb.data.toList L.Checker.checkerProg
  have hds : PS.dsS.size < 2 ^ 63 := by
    have := hF.build.decls.room; have := hF.build.decls.dsize; omega
  have hjN : j.toNat < PS.dsS.size := by rw [← hk]; exact UInt64.lt_iff_toNat_lt.mp hj
  have hcN : ∀ c' ∈ cs, c'.1.toNat < PS.dsS.size := fun c' hc => by
    have := UInt64.lt_iff_toNat_lt.mp (hcs c' hc); omega
  let a₀ : AState := { a' with caches := Caches.empty }
  let Rel : L.Mem → AState → Prop := fun r a =>
    ∀ j, L.Checker.ThrAt PS.ipins (dnOf sG.store) PS.dsS PS.IS a₀ pb.data.toList
      (L.Checker.seedMem (L.Arena.bufMem B r j)) a
  let Call : Nat → L.Mem → L.Mem → Prop := fun k r r' => ∃ n rs, n ≤ 2 ^ 62 ∧
    L.run L.Checker.checkerProg n "check" [] (L.Arena.bufMem B r (UInt64.ofNat k)) = .ok (rs, r') ∧
    L.Checker.BufKept B r'
  obtain ⟨pinsP, dsP, hst, hrec, hpp, hden, hPD, -, -, -, hH⟩ := L.Checker.poolHypsS_I h.phase hI Rel Call
  have hdn : L.Arena.DnPers (dnOf sG.store) := fun k x hk => by
    simp only [dnOf] at hk; split at hk
    · assumption
    · cases hk
  have hLD : L.Arena.DeclsLpsDn (dnOf sG.store) PS.dsS :=
    L.Arena.declsLpsDn_dnOf hoS.pd ⟨_, ConRon.Bridge.Frontend.denoteDecls_ext hxEG _ _ hdenS⟩
  have hRS : L.Checker.RecStep PS.ipins (dnOf sG.store) PS.dsS PS.IS a₀ p :=
    L.Arena.recCall_stepE (J := none) hJP hoS.front hLD hdn hpp (by omega) hden hPD hrec
      (fun h => absurd h (by simp))
  have hCE : L.Checker.CjStepE PS.ipins (dnOf sG.store) PS.dsS PS.IS a₀ p :=
    L.Checker.cjStepE_of hJP hoS.front hLD hdn hrec hpp hds hden hPD (L.Checker.jobG_ofDn hinj hq pb hpb hpre)
  have hstep : ∀ (k : Nat) (r r' : L.Mem) (a : AState) (hk : k < PS.dsS.size), Rel r a → Call k r r' →
      (∃ env, FoldOK env (PS.IS.view k) (L.Arena.AM.st enterScratch a)) →
      ∃ a', recordJob VM PS.ipins none PS.IS k PS.dsS[k] a = .ok ((), a') ∧ Rel r' a' := by
    intro k r r' a hk hR ⟨n, rs, hn, hrun, hkept⟩ hfo
    have hk' : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    obtain ⟨⟨a', hrj, X, hJ, hPB, hX⟩, hI'⟩ := L.Checker.runThr hJP.check_jobs hRS hds n hn a (UInt64.ofNat k)
      (by rw [hk']; exact hk) (by rw [hk']; exact hfo) _ rfl (hR _) rfl rfl hrun
    refine ⟨a', ?_, fun j => ⟨X, hJ, hPB, fun t ht =>
      (L.Checker.thr_next _ j hI' hkept (L.Checker.thr_ctl_next hrun) t ht).trans (hX t ht)⟩⟩
    have e : PS.dsS[(UInt64.ofNat k).toNat]'(by rw [hk']; exact hk) = PS.dsS[k] := by simp only [hk']
    rw [← e]; simp only [hk'] at hrj ⊢; exact hrj
  have H := hH hstep
  have hstart : ∀ r : L.Mem, (∀ b ∈ L.Arena.parOwnedL, r.arr64 b = L.Arena.zeros (mS.arr64 b).size) →
      r.glob L.Arena.INIT = 0 → Rel r a'.worker := by
    intro r hz hI0 j
    have hKI := L.Arena.indexKeysIn_of hJM.arena.base H.hI H.hpI
    have hJR := L.Arena.JobM.fresh (hJM.trunc hoff hKI (.inr (L.Checker.F6.extOKS hF h6 hV))) hwf hoff
    refine ⟨L.Arena.freshMem mS, ⟨_, ⟨hJR, PExt.of_ext (Ext.refl _), rfl⟩, ?_⟩, ?_, ?_⟩
    · exact ⟨by simp [AState.worker, L.Arena.estore_dropScratch_self hwf hoff], rfl, rfl⟩
    · rw [L.Checker.freshMem_arr8]
      show mS.bytes L.Rom.PB = _
      rw [hV.bytes, hb9, hF.bytes, ← L.Mem.arr8, hF.r7.since.keep.arr8]; exact L.Checker.loadMem_pb bS pb _
    · exact hB r j hz hI0
  let ths' : List (L.Mem × List Nat) := ths.map fun t => (t.1, t.2.map (·.1.toNat))
  have hinc' : ∀ t ∈ ths', t.2.Pairwise (· < ·) := by
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    have := hinc t₀ ht₀
    rw [List.pairwise_map] at this ⊢
    exact this.imp fun h => UInt64.lt_iff_toNat_lt.mp h
  have hpre := L.Arena.pool_prefix H hst ths'
    (fun t ht => by
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact hstart t₀.1 (hth t₀ ht₀).1 (hth t₀ ht₀).2.1)
    (fun t ht => by
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact L.Checker.threadRuns_chain B _ _ (hth t₀ ht₀).2.2.1)
    hinc' j.toNat (Nat.le_of_lt hjN) (fun i hi => by
      have hi64 : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
      obtain ⟨t, ht, c', hc, hci⟩ := hbelow (UInt64.ofNat i) (by rw [UInt64.lt_iff_toNat_lt, hi64]; exact hi)
      exact ⟨_, List.mem_map_of_mem ht, List.mem_map.mpr ⟨c', hc, by rw [hci, hi64]⟩⟩)
  have hfold : ∀ x a, x < PS.dsS.size → x ≤ j.toNat → WorkerOK a' a →
      ∃ env, FoldOK env (PS.IS.view x) (L.Arena.AM.st enterScratch a) := fun x a hx hxj hw => by
    obtain ⟨hP, hnd⟩ := hpre x hxj
    obtain ⟨hx', -⟩ := H.hden x hx
    exact L.Arena.worker_foldOK H.hpinsOK H.hpersPins H.hI H.hpI hx' hP hnd hw
  have walk : ∀ (cs : List (L.Word × Nat × L.Mem)) (r : L.Mem) (a : AState), Rel r a → WorkerOK a' a →
      L.Checker.ThreadFails B j n e r cs → (∀ c' ∈ cs, c'.1 < j) →
      L.Arena.ErrClaimV (checkJobList VM PS.ipins none PS.IS PS.dsS (cs.map (·.1.toNat) ++ [j.toNat])) a e := by
    intro cs
    induction cs with
    | nil =>
      intro r a hR hw ⟨hn, hrun⟩ _
      exact L.Checker.runThrE hCE n hn a j hjN (hfold _ a hjN (Nat.le_refl _) hw) _ rfl (hR j) rfl rfl hrun
    | cons c' cs ih =>
      intro r a hR hw h hc
      obtain ⟨j', n', r'⟩ := c'
      obtain ⟨hn', ⟨rs, hrun⟩, hkept, hrest⟩ := h
      have hjj : j'.toNat < j.toNat := UInt64.lt_iff_toNat_lt.mp (hc _ List.mem_cons_self)
      have hj' : j'.toNat < PS.dsS.size := by omega
      obtain ⟨⟨a₁, hrj, X, hJ, hPB, hX⟩, hI'⟩ := L.Checker.runThr hJP.check_jobs hRS hds n' hn' a j' hj'
        (hfold _ a hj' (by omega) hw) _ rfl (hR _) rfl rfl hrun
      have hR' : Rel r' a₁ := fun j =>
        ⟨X, hJ, hPB, fun t ht => (L.Checker.thr_next _ j hI' hkept (L.Checker.thr_ctl_next hrun) t ht).trans (hX t ht)⟩
      obtain ⟨hP, hnd⟩ := hpre j'.toNat (by omega)
      obtain ⟨hx', hdk⟩ := H.hden _ hj'
      obtain ⟨hw', -⟩ := job_spec H.hrec H.hpp H.hpinsOK H.hpersPins H.hpins H.hpd H.hI
        H.hpI hw hj' hx' hdk hP.envWF hnd hrj
      exact L.Checker.ErrClaimV.cons_ok hj' hrj
        (ih r' a₁ hR' hw' hrest fun c hc' => hc c (List.mem_cons_of_mem _ hc'))
  have hW := walk cs r₀ a'.worker (hstart r₀ hz hI0) (WorkerOK.start hst) hruns hcs
  refine .inr (.inl ⟨PS.pins, PS.ipins, PS.dsS, res, PS.IS, I, a', cs.map (·.1.toNat) ++ [j.toNat],
    h.stagesI hI, fun t ht => ?_, hW hk0⟩)
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨c', hc, rfl⟩ := List.mem_map.mp ht
    exact hcN c' hc
  · rw [List.mem_singleton.mp ht]; exact hjN

private theorem c1Thr_failC_wasm {bC bS pb : ByteArray} (hpb : pb.size < 2 ^ 63)
    (PS : L.Checker.PhaseS bC bS) {m₇ m : L.Mem}
    (hF : L.Checker.FoldOn bS pb (fun _ => capWords) PS.dsS PS.ipins PS.sE PS.IS PS.sF m₇ m)
    {c : L.Word} {m9 mS : L.Mem} (h6 : L.Checker.F6 PS m c m9) (hb9 : m9.bytes = m.bytes)
    (hV : L.Checker.CsViewS m m9 mS)
    (B : Array L.Word) (hBS : L.Arena.HdrView B mS) (khi : L.Word) (hk : khi.toNat = PS.dsS.size)
    (BC : Array L.Word) (hBC : L.Arena.HdrView BC m9)
    (hext : ∀ i < L.Arena.frozen.length, L.Arena.fzExt mS (L.Arena.fzAt i) = L.Arena.fzExt m9 (L.Arena.fzAt i))
    (r₀ : L.Mem) (hz : ∀ b ∈ L.Arena.parOwnedL, r₀.arr64 b = L.Arena.zeros (mS.arr64 b).size)
    (hI0 : r₀.glob L.Arena.INIT = 0)
    (csS : List (L.Word × Nat × L.Mem)) (hS : L.Checker.ThreadRuns B r₀ csS)
    (hcsS : ∀ c' ∈ csS, c'.1 < khi) (hincS1 : (csS.map (·.1)).Pairwise (· < ·))
    (j : L.Word) (csC : List (L.Word × Nat × L.Mem)) (n : Nat) (e : L.Err)
    (hruns : L.Checker.ThreadFails BC j n e (runsEndW r₀ csS) csC) (hcs : ∀ c' ∈ csC, c'.1 < j)
    (hj : j < c) (hk0 : e.cls ≠ 0)
    (ths : List (L.Mem × List (L.Word × Nat × L.Mem) × List (L.Word × Nat × L.Mem)))
    (hth : ∀ t ∈ ths, (∀ b ∈ L.Arena.parOwnedL, t.1.arr64 b = L.Arena.zeros (mS.arr64 b).size) ∧ t.1.glob L.Arena.INIT = 0 ∧
      L.Checker.ThreadRuns B t.1 t.2.1 ∧ (∀ c' ∈ t.2.1, c'.1 < khi) ∧
      L.Checker.ThreadRuns BC (runsEndW t.1 t.2.1) t.2.2 ∧ ∀ c' ∈ t.2.2, c'.1 < c)
    (hcovS : ∀ j' : L.Word, j' < khi → ∃ t ∈ ths, ∃ c' ∈ t.2.1, c'.1 = j')
    (hcovC : ∀ j' : L.Word, j' < j → ∃ t ∈ ths, ∃ c' ∈ t.2.2, c'.1 = j')
    (hincS : ∀ t ∈ ths, (t.2.1.map (·.1)).Pairwise (· < ·))
    (hincC : ∀ t ∈ ths, (t.2.2.map (·.1)).Pairwise (· < ·)) :
    TwinCompareVerdictPooled bC bS e.cls := by
  obtain ⟨m2, m3, dsC, sG, res, m4, I, a', h, hI, -⟩ := L.Checker.F6.jobM hF h6
  obtain ⟨hJM9, hwf, hoff, -⟩ := L.Checker.F6.jobMAt hF h6 h hI
  have hJM : L.Arena.JobM PS.ipins (dnOf sG.store) PS.dsS none PS.IS mS a' :=
    hJM9.csViewS (J := solutionOf PS.IS res) hV hF.build.idx hF.frozen hF.build.decls hF.fsize
  obtain ⟨-, -, -, -, ho⟩ := h.phase.out
  have hoS := L.Checker.StagesOut.cmp PS.pfx PS.pinsR
  obtain ⟨dsSP, hdenS⟩ := hoS.den
  obtain ⟨-, hxF, -, -, -, -⟩ :=
    buildIndex_run constsSpec tablesSpec hoS.drv hoS.pp hoS.off hoS.pd hdenS PS.idx
  obtain ⟨-, hxFG, -, -, -⟩ := h.phase.out
  have hxEG : Ext PS.sE.store sG.store := hxF.trans hxFG
  have hr : L.Rom.RomOK pb.data.toList := by simpa [L.Rom.RomOK] using hpb
  have hpre := hF.r7.since.pbpre
  have hinj : L.Ind.DnInj (dnOf sG.store) := dnOf_inj ho.drv.state.wf
  have hq : L.Ind.QuotDn (dnOf sG.store) := by
    obtain ⟨k, hk, hd⟩ := ho.quot
    exact ⟨k, by simp only [dnOf, hk]; exact hd⟩
  obtain ⟨hdf, hind⟩ := checkerCdG_proved pb PS.ipins (dnOf sG.store) PS.dsS hpb hpre hinj
  have hcd := L.Checker.checkerProg_cdProgPB pb.data.toList hr hpre hinj hq hdf hind
  have hJP := L.Checker.checkerProg_jobProgPB pb.data.toList hr hpre hcd (L.Checker.checkerProg_canonPB _)
  have hds : PS.dsS.size < 2 ^ 63 := by
    have := hF.build.decls.room; have := hF.build.decls.dsize; omega
  let a₀ : AState := { a' with caches := Caches.empty }
  let X₀ : L.Mem := L.Arena.freshMem mS
  let RelS : L.Mem → AState → Prop := fun r a =>
    ∀ j, L.Checker.ThrAtQ (L.Checker.c1Q X₀) PS.ipins (dnOf sG.store) PS.dsS PS.IS a₀ pb.data.toList
      (L.Checker.seedMem (L.Arena.bufMem B r j)) a
  let CallS : Nat → L.Mem → L.Mem → Prop := fun k r r' => ∃ n rs, n ≤ 2 ^ 62 ∧
    L.run L.Checker.checkerProg n "check" [] (L.Arena.bufMem B r (UInt64.ofNat k)) = .ok (rs, r') ∧
    L.Checker.BufKept B r'
  obtain ⟨pinsP, dsP, hst, hrec, hpp, hden, hPD, -, -, -, hH⟩ := L.Checker.poolHypsS_I h.phase hI RelS CallS
  have hdn : L.Arena.DnPers (dnOf sG.store) := fun k x hk => by
    simp only [dnOf] at hk; split at hk
    · assumption
    · cases hk
  have hLD : L.Arena.DeclsLpsDn (dnOf sG.store) PS.dsS :=
    L.Arena.declsLpsDn_dnOf hoS.pd ⟨_, ConRon.Bridge.Frontend.denoteDecls_ext hxEG _ _ hdenS⟩
  have h224 : L.Arena.rdW (X₀.arr64 L.Arena.CTL) 224 = 0 := by rw [c1_rdW_fresh' mS (by decide)]; exact hV.c224
  have hRS : L.Checker.RecStepQ (L.Checker.c1Q X₀) PS.ipins (dnOf sG.store) PS.dsS PS.IS a₀
      (L.Prog.subPB pb.data.toList L.Checker.checkerProg) :=
    L.Checker.c1_recStepQ (L.Checker.closedW_subPB _ L.Checker.checkerProg_cqF0W) hJP.record_job X₀ h224
      (L.Arena.recCall_stepX (J := none) hJP hoS.front hLD hdn hpp (by omega) hden hPD hrec
        (fun h => absurd h (by simp)) X₀)
  have hstepS : ∀ (k : Nat) (r r' : L.Mem) (a : AState) (hk : k < PS.dsS.size), RelS r a → CallS k r r' →
      (∃ env, FoldOK env (PS.IS.view k) (L.Arena.AM.st enterScratch a)) →
      ∃ a', recordJob VM PS.ipins none PS.IS k PS.dsS[k] a = .ok ((), a') ∧ RelS r' a' := by
    intro k r r' a hk hR ⟨n, rs, hn, hrun, hkept⟩ hfo
    have hk' : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    obtain ⟨⟨a', hrj, X, hJ, hQ, hPB, hX⟩, hI'⟩ :=
      L.Checker.runThrQ hJP.check_jobs hRS (fun X g hQ _ => L.Checker.c1Q_flush g hQ)
        hds n hn a (UInt64.ofNat k) (by rw [hk']; exact hk) (by rw [hk']; exact hfo) _ rfl (hR _) rfl rfl hrun
    refine ⟨a', ?_, fun j => ⟨X, hJ, hQ, hPB, fun t ht =>
      (L.Checker.thr_next _ j hI' hkept (L.Checker.thr_ctl_next hrun) t ht).trans (hX t ht)⟩⟩
    have e : PS.dsS[(UInt64.ofNat k).toNat]'(by rw [hk']; exact hk) = PS.dsS[k] := by simp only [hk']
    rw [← e]; simp only [hk'] at hrj ⊢; exact hrj
  have H := hH hstepS
  have hKI := L.Arena.indexKeysIn_of hJM.arena.base H.hI H.hpI
  have hJR0 := L.Arena.JobM.fresh (hJM.trunc hoff hKI (.inr (L.Checker.F6.extOKS hF h6 hV))) hwf hoff
  have hPB0 : X₀.arr8 L.Rom.PB = pb.data.toList.toArray := by
    rw [L.Checker.freshMem_arr8]
    show mS.bytes L.Rom.PB = _
    rw [hV.bytes, hb9, hF.bytes, ← L.Mem.arr8, hF.r7.since.keep.arr8]; exact L.Checker.loadMem_pb bS pb _
  have hstart0 : ∀ r : L.Mem, (∀ b ∈ L.Arena.parOwnedL, r.arr64 b = L.Arena.zeros (mS.arr64 b).size) →
      r.glob L.Arena.INIT = 0 → RelS r a'.worker := by
    intro r hz hI0 j
    refine ⟨X₀, ⟨_, ⟨hJR0, PExt.of_ext (Ext.refl _), rfl⟩, ?_⟩, ⟨L.Arena.MemFrame.refl _ _ _, fun _ _ h => h⟩, hPB0,
      L.Checker.csFirst_hdrView hBS r j hz hI0⟩
    exact ⟨by simp [AState.worker, L.Arena.estore_dropScratch_self hwf hoff], rfl, rfl⟩
  let thsE : List (L.Mem × List Nat × L.Mem) := (r₀, csS.map (·.1.toNat), runsEndW r₀ csS) ::
    ths.map fun t => (t.1, t.2.1.map (·.1.toNat), runsEndW t.1 t.2.1)
  have hincL : ∀ l : List (L.Word × Nat × L.Mem), (l.map (·.1)).Pairwise (· < ·) →
      (l.map (·.1.toNat)).Pairwise (· < ·) := fun l hl => by
    rw [List.pairwise_map] at hl ⊢
    exact hl.imp fun h => UInt64.lt_iff_toNat_lt.mp h
  have hrangeL : ∀ l : List (L.Word × Nat × L.Mem), (∀ c' ∈ l, c'.1 < khi) →
      ∀ k ∈ l.map (·.1.toNat), k < PS.dsS.size := fun l hl k hk' => by
    obtain ⟨c', hc, rfl⟩ := List.mem_map.mp hk'
    have := hl c' hc
    rw [UInt64.lt_iff_toNat_lt, hk] at this
    exact this
  have hinc' : ∀ t ∈ thsE, t.2.1.Pairwise (· < ·) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hincL _ hincS1
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact hincL _ (hincS t₀ ht₀)
  have hrange : ∀ t ∈ thsE, ∀ k ∈ t.2.1, k < PS.dsS.size := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hrangeL _ hcsS
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact hrangeL _ (hth t₀ ht₀).2.2.2.1
  have hcov' : ∀ k < PS.dsS.size, ∃ t ∈ thsE, k ∈ t.2.1 := by
    intro k hk'
    have hk64 : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    obtain ⟨t, ht, c', hc, hcj⟩ := hcovS (UInt64.ofNat k) (by rw [UInt64.lt_iff_toNat_lt, hk, hk64]; exact hk')
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem ht), List.mem_map.mpr ⟨c', hc, by rw [hcj, hk64]⟩⟩
  have hE := L.Arena.pool_twinE H hst thsE
    (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hstart0 _ hz hI0
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact hstart0 _ (hth t₀ ht₀).1 (hth t₀ ht₀).2.1)
    (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · exact threadRuns_chainE' B _ _ hS
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact threadRuns_chainE' B _ _ (hth t₀ ht₀).2.2.1) hinc' hrange hcov'
  have hPS : PoolJobs VM PS.ipins none PS.IS PS.dsS a' :=
    ⟨thsE.map (·.2.1),
      fun k hk' => by obtain ⟨t, ht, hkt⟩ := hcov' k hk'; exact ⟨t.2.1, List.mem_map_of_mem ht, hkt⟩,
      fun w hw k hkw => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw; exact hrange t ht k hkw,
      fun w hw => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw; exact hinc' t ht,
      fun w hw => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
        obtain ⟨a'', hl, -⟩ := hE t ht
        exact ⟨a'', hl⟩⟩
  let J := solutionOf PS.IS res
  obtain ⟨hdfC, hindC⟩ := checkerCdG_proved pb PS.ipins (dnOf sG.store) res.toArray hpb hpre hinj
  have hcdC := L.Checker.checkerProg_cdProgPB pb.data.toList hr hpre hinj hq hdfC hindC
  have hJPC := L.Checker.checkerProg_jobProgPB pb.data.toList hr hpre hcdC (L.Checker.checkerProg_canonPB _)
  have hcnt : c.toNat = res.toArray.size := by simpa using h.count.1
  have hdsC : res.toArray.size < 2 ^ 63 := by
    have := h.decls.room; have := h.decls.dsize; simp only [List.size_toArray] at *; omega
  let RelC : L.Mem → AState → Prop := fun r a =>
    ∀ j, L.Checker.ThrAt PS.ipins (dnOf sG.store) res.toArray I a₀ pb.data.toList
      (L.Checker.seedMem (L.Arena.bufMem BC r j)) a (some J)
  let CallC : Nat → L.Mem → L.Mem → Prop := fun k r r' => ∃ n rs, n ≤ 2 ^ 62 ∧
    L.run L.Checker.checkerProg n "check" [] (L.Arena.bufMem BC r (UInt64.ofNat k)) = .ok (rs, r') ∧
    L.Checker.BufKept BC r'
  obtain ⟨pinsPC, dsPC, dsSPC, matesU, hstC, hspec, hppC, hdenC, hPDC, hHC⟩ :=
    L.Checker.poolHypsJ_ofPI h.phase hI hPS RelC CallC
  have hRSC : L.Checker.RecStep PS.ipins (dnOf sG.store) res.toArray I a₀
      (L.Prog.subPB pb.data.toList L.Checker.checkerProg) (some J) :=
    L.Arena.recCall_stepE (J := some J) hJPC ho.front (L.Arena.declsLpsDn_dnOf ho.pd ho.den) hdn hppC (by omega)
      hdenC hPDC hspec (fun _ => L.Checker.checkerProg_crsSpecPB pb.data.toList hr hpre hcdC)
  have hstepC : ∀ (k : Nat) (r r' : L.Mem) (a : AState) (hk : k < res.toArray.size), RelC r a → CallC k r r' →
      (∃ env, FoldOK env (I.view k) (L.Arena.AM.st enterScratch a)) →
      ∃ a', recordJob VM PS.ipins (some J) I k res.toArray[k] a = .ok ((), a') ∧ RelC r' a' := by
    intro k r r' a hk hR ⟨n, rs, hn, hrun, hkept⟩ hfo
    have hk' : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    obtain ⟨⟨a', hrj, X, hJ, hPB, hX⟩, hI'⟩ := L.Checker.runThr hJPC.check_jobs hRSC hdsC n hn a (UInt64.ofNat k)
      (by rw [hk']; exact hk) (by rw [hk']; exact hfo) _ rfl (hR _) rfl rfl hrun
    refine ⟨a', ?_, fun j => ⟨X, hJ, hPB, fun t ht =>
      (L.Checker.thr_next _ j hI' hkept (L.Checker.thr_ctl_next hrun) t ht).trans (hX t ht)⟩⟩
    have e : res.toArray[(UInt64.ofNat k).toNat]'(by rw [hk']; exact hk) = res.toArray[k] := by simp only [hk']
    rw [← e]; simp only [hk'] at hrj ⊢; exact hrj
  have HC := hHC hstepC
  have hKIC := L.Arena.indexKeysIn_of hJM9.arena.base HC.hI HC.hpI
  have hSK : L.Arena.SolKeysIn m9 J := L.Arena.solKeysIn_of hJM9.arena.base HC.hIS HC.hpIS HC.hmates
  have hJRC := L.Arena.JobM.fresh
    (hJM9.truncJ hoff hKIC (.inr (L.Checker.F6.extOK hF h6)) (fun J' e => by cases e; exact ⟨hSK, (L.Checker.F6.ext hF h6).1⟩))
    hwf hoff
  have hcrs : L.Arena.CrsFor PS.ipins (dnOf sG.store) res.toArray
      (L.Prog.subPB pb.data.toList L.Checker.checkerProg) (some J) :=
    fun _ => L.Checker.checkerProg_crsSpecPB pb.data.toList hr hpre hcdC
  have hCE : L.Checker.CjStepE PS.ipins (dnOf sG.store) res.toArray I a₀
      (L.Prog.subPB pb.data.toList L.Checker.checkerProg) (some J) :=
    L.Checker.cjStepE_ofJ hJPC ho.front (L.Arena.declsLpsDn_dnOf ho.pd ho.den) hdn hppC hdsC hdenC hPDC hspec hcrs
      ⟨L.Checker.jobG_ofDn hinj hq pb hpb hpre, L.Checker.crsG_checker _⟩
  obtain ⟨wf, hlf, hRf, hwf0⟩ := hE _ List.mem_cons_self
  have hW : ∀ t : L.Mem × List (L.Word × Nat × L.Mem) × List (L.Word × Nat × L.Mem), ∃ w : AState, t ∈ ths →
      RelS (runsEndW t.1 t.2.1) w ∧ WorkerOK a' w := fun t => by
    by_cases ht : t ∈ ths
    · obtain ⟨w, -, hw⟩ := hE _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))
      exact ⟨w, fun _ => hw⟩
    · exact ⟨a', fun h => absurd h ht⟩
  obtain ⟨W, hWf⟩ := Classical.axiomOfChoice hW
  let thsC : List (L.Mem × AState × List Nat) := ths.map fun t => (runsEndW t.1 t.2.1, W t, t.2.2.map (·.1.toNat))
  have hincC' : ∀ t ∈ thsC, t.2.2.Pairwise (· < ·) := by
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact hincL _ (hincC t₀ ht₀)
  have hjN : j.toNat < res.toArray.size := by rw [← hcnt]; exact UInt64.lt_iff_toNat_lt.mp hj
  have hcN : ∀ c' ∈ csC, c'.1.toNat < res.toArray.size := fun c' hc => by
    have := UInt64.lt_iff_toNat_lt.mp (hcs c' hc); omega
  have hpreM := L.Arena.pool_prefixJW HC thsC
    (fun t ht => by
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact ⟨fun j => L.Checker.c1_thrBack hV.frame hext hBS hBC hJRC.toJobM j ((hWf t₀ ht₀).1 j), (hWf t₀ ht₀).2⟩)
    (fun t ht => by
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact L.Checker.threadRuns_chain BC _ _ (hth t₀ ht₀).2.2.2.2.1) hincC' j.toNat (Nat.le_of_lt hjN)
    (fun i hi => by
      have hi64 : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
      obtain ⟨t, ht, c', hc, hci⟩ := hcovC (UInt64.ofNat i) (by rw [UInt64.lt_iff_toNat_lt, hi64]; exact hi)
      exact ⟨_, List.mem_map_of_mem ht, List.mem_map.mpr ⟨c', hc, by rw [hci, hi64]⟩⟩)
  have hfold : ∀ x a, x < res.toArray.size → x ≤ j.toNat → WorkerOK a' a →
      ∃ env, FoldOK env (I.view x) (L.Arena.AM.st enterScratch a) := fun x a hx hxj hw => by
    obtain ⟨hx', -⟩ := HC.hden x hx
    exact L.Arena.worker_foldOKJ HC.hpinsOK HC.hpersPins HC.hI HC.hpI hx' (hpreM x hxj) hw
  have walk : ∀ (cs : List (L.Word × Nat × L.Mem)) (r : L.Mem) (a : AState), RelC r a → WorkerOK a' a →
      L.Checker.ThreadFails BC j n e r cs → (∀ c' ∈ cs, c'.1 < j) →
      L.Arena.ErrClaimV (checkJobList VM PS.ipins (some J) I res.toArray (cs.map (·.1.toNat) ++ [j.toNat])) a e := by
    intro cs
    induction cs with
    | nil =>
      intro r a hR hw ⟨hn, hrun⟩ _
      exact L.Checker.runThrE hCE n hn a j hjN (hfold _ a hjN (Nat.le_refl _) hw) _ rfl (hR j) rfl rfl hrun
    | cons c' cs ih =>
      intro r a hR hw h hc
      obtain ⟨j', n', r'⟩ := c'
      obtain ⟨hn', ⟨rs, hrun⟩, hkept, hrest⟩ := h
      have hjj : j'.toNat < j.toNat := UInt64.lt_iff_toNat_lt.mp (hc _ List.mem_cons_self)
      have hj' : j'.toNat < res.toArray.size := by omega
      obtain ⟨⟨a₁, hrj, X, hJ, hPB, hX⟩, hI'⟩ := L.Checker.runThr hJPC.check_jobs hRSC hdsC n' hn' a j' hj'
        (hfold _ a hj' (by omega) hw) _ rfl (hR _) rfl rfl hrun
      have hR' : RelC r' a₁ := fun j =>
        ⟨X, hJ, hPB, fun t ht => (L.Checker.thr_next _ j hI' hkept (L.Checker.thr_ctl_next hrun) t ht).trans (hX t ht)⟩
      obtain ⟨hx', hdk⟩ := HC.hden _ hj'
      obtain ⟨hw', -⟩ := job_specC HC.hrec HC.hpp HC.hpinsOK HC.hpersPins HC.hpins HC.hpd HC.hI
        HC.hpI HC.hIS HC.hpIS HC.hndS HC.hmates hw hj' hx' hdk (hpreM j'.toNat (by omega)) hrj
      exact L.Checker.ErrClaimV.cons_ok hj' hrj
        (ih r' a₁ hR' hw' hrest fun c hc' => hc c (List.mem_cons_of_mem _ hc'))
  have hWk := walk csC (runsEndW r₀ csS) wf
    (fun j => L.Checker.c1_thrBack hV.frame hext hBS hBC hJRC.toJobM j (hRf j)) hwf0 hruns hcs
  refine .inr (.inr ⟨PS.pins, PS.ipins, PS.dsS, res, PS.IS, I, a', wf, csS.map (·.1.toNat),
    csC.map (·.1.toNat) ++ [j.toNat], h.stagesI hI, hPS, hrangeL _ hcsS, fun t ht => ?_, hlf, hWk hk0⟩)
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨c', hc, rfl⟩ := List.mem_map.mp ht
    simpa using hcN c' hc
  · rw [List.mem_singleton.mp ht]; simpa using hjN

/-! ## Buffer extraction and two-phase worker call lifting -/

private theorem phaseAC_buf_props {m7 : L.Mem} {stA : Wasm.Store} {lenW : Nat} {bufBytes : ByteArray}
    (hlenLeOut : ((m7.arr64 L.Arena.OUT).getD 1 0).toNat ≤ (m7.arr64 L.Arena.OUT).size)
    (hOutSz : (m7.arr64 L.Arena.OUT).size = capWords)
    (hrelA : MemRel L.Checker.checkerTab
      (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig) false m7 stA)
    (hread : readOutBuf stA (L.Checker.checkerTab.pos64 ↑L.Arena.OUT) = some (lenW, bufBytes)) :
    let B := cmpBuf L.Arena.OUT m7
    B.size = lenW ∧ B.size ≤ capWords ∧
    bufBytes.size = 8 * B.size ∧
    (∀ i (hi : i < B.size), Wasm.readU64LE bufBytes.data (8 * i) = some B[i]) := by
  intro B
  have hcw : capWords = 2 ^ 31 := rfl
  have hBsz : B.size = ((m7.arr64 L.Arena.OUT).getD 1 0).toNat := by
    simp only [B, cmpBuf, Array.size_extract]; omega
  obtain ⟨lenOut, memOut, _, hOutGet, hArrOut⟩ := hrelA.arr64Rel ↑L.Arena.OUT checkerDriverCfg_wf.outDom
  have h2le : 2 ≤ (m7.arr64 L.Arena.OUT).size := by rw [hOutSz, hcw]; decide
  have ⟨_, _, hhdrW⟩ := readMemBytes_arr64 hArrOut h2le
  have hhdr1 : Wasm.readU64LE (readMemBytes memOut 16).data 8 = some ((m7.arr64 L.Arena.OUT)[1]'(by omega)) :=
    hhdrW 1 (by decide)
  have hgetD1 : (m7.arr64 L.Arena.OUT).getD 1 0 = (m7.arr64 L.Arena.OUT)[1]'(by omega) := by
    simp [Array.getD, show 1 < (m7.arr64 L.Arena.OUT).size by omega]
  simp only [readOutBuf, hOutGet, hhdr1, Option.some.injEq, Prod.mk.injEq] at hread
  obtain ⟨rfl, rfl⟩ := hread
  have hBszEq : B.size = ((m7.arr64 L.Arena.OUT)[1]'(by omega)).toNat := by rw [hBsz, hgetD1]
  have ⟨hbsSz, _, hbsW⟩ :=
    readMemBytes_arr64 hArrOut (k := ((m7.arr64 L.Arena.OUT)[1]'(by omega)).toNat)
      (by rw [← hgetD1]; exact hlenLeOut)
  refine ⟨hBszEq, by rw [hBsz, ← hOutSz]; exact hlenLeOut, by rw [hBszEq]; exact hbsSz, ?_⟩
  intro i hi
  have hi' : i < ((m7.arr64 L.Arena.OUT)[1]'(by omega)).toNat := hBszEq ▸ hi
  have hrd := hbsW i hi'
  have hBget : B[i]'hi = (m7.arr64 L.Arena.OUT)[i]'(Nat.lt_of_lt_of_le hi' (by rw [← hgetD1]; exact hlenLeOut)) := by
    simp [B, cmpBuf, Array.getElem_extract]
  rw [hBget]; exact hrd

private theorem sub_lt_of_le_lt_add {j kS c : L.Word}
    (hle : kS ≤ j) (hlt : j < kS + c) (hnov : kS.toNat + c.toNat < 2 ^ 64) :
    j - kS < c := by
  have h1 := UInt64.le_iff_toNat_le.mp hle
  have h2 := UInt64.lt_iff_toNat_lt.mp hlt
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt hnov] at h2
  exact UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_sub_of_le _ _ hle]; omega)

private theorem sub_lt_sub_of_le_lt {a b kS : L.Word}
    (hle : kS ≤ a) (hlt : a < b) : a - kS < b - kS := by
  have h1 := UInt64.le_iff_toNat_le.mp hle
  have h2 := UInt64.lt_iff_toNat_lt.mp hlt
  have hleb : kS ≤ b := UInt64.le_iff_toNat_le.mpr (by omega)
  exact UInt64.lt_iff_toNat_lt.mpr
    (by rw [UInt64.toNat_sub_of_le _ _ hle, UInt64.toNat_sub_of_le _ _ hleb]; omega)

private theorem liftWorkerCalls2_phase2 {B : Array L.Word}
    (hB5Ne : B.getD 5 0 ≠ 0) (hB5Le : (B.getD 5 0).toNat ≤ B.size) :
    let kS := B.getD 2 0
    let BC := B.extract (B.getD 5 0).toNat B.size
    ∀ (js : List L.Word) (r : L.Mem) (phase : Nat) (st : Wasm.Store),
      (∀ j ∈ js, kS ≤ j) →
      WorkerInv2 L.Checker.checkerTab
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig)
        checkerDriverConfig B r phase st →
      WasmWorkerCalls checkerModule
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus
        B.size js st →
      ∃ csC : List (L.Word × Nat × L.Mem),
        csC.map (·.1) = js.map (· - kS) ∧ L.Checker.ThreadRuns BC r csC
  | [], _, _, _, _, _, .nil _ => ⟨[], rfl, trivial⟩
  | j :: js, r, phase, st, hall, hinv, .cons _ _ oracle fuel _ st' hcall hst0 hrest => by
    have hge : B.getD 2 0 ≤ j := hall j List.mem_cons_self
    obtain ⟨hok, _⟩ :=
      evalCall_caCheckB2 checkerProgI_wasmWf checkerDriverCfg_wf (by decide)
        oracle fuel B r phase j st st' acceptWord hinv hB5Ne hB5Le hcall
    obtain ⟨rs, r', hrun, _, hfrz, hinv'⟩ := hok hst0
    simp only [hge, ↓reduceIte] at hrun hfrz hinv'
    obtain ⟨csC, hmap, htr⟩ := liftWorkerCalls2_phase2 hB5Ne hB5Le js r' 2 st'
      (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hinv' hrest
    exact ⟨(j - B.getD 2 0, L.abiFuel, r') :: csC, by simp [hmap],
      abiFuel_le', ⟨rs, liftRunOk' hrun⟩, bufKept_of_frozenIds' hfrz, htr⟩

private theorem liftWorkerCalls2 {B : Array L.Word}
    (hB5Ne : B.getD 5 0 ≠ 0) (hB5Le : (B.getD 5 0).toNat ≤ B.size) :
    let kS := B.getD 2 0
    let BC := B.extract (B.getD 5 0).toNat B.size
    ∀ (js : List L.Word) (r : L.Mem) (phase : Nat) (st : Wasm.Store),
      js.Pairwise (· < ·) →
      WorkerInv2 L.Checker.checkerTab
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig)
        checkerDriverConfig B r phase st →
      WasmWorkerCalls checkerModule
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus
        B.size js st →
      ∃ (csS csC : List (L.Word × Nat × L.Mem)),
        csS.map (·.1) = js.filter (fun x => decide (x < kS)) ∧
        csC.map (·.1) = (js.filter (fun x => decide (kS ≤ x))).map (· - kS) ∧
        L.Checker.ThreadRuns B r csS ∧
        L.Checker.ThreadRuns BC (runsEndW r csS) csC
  | [], _, _, _, _, _, .nil _ => ⟨[], [], rfl, rfl, trivial, trivial⟩
  | j :: js, r, phase, st, hpw, hinv, .cons _ _ oracle fuel _ st' hcall hst0 hrest => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    by_cases hge : B.getD 2 0 ≤ j
    · have hall : ∀ x ∈ j :: js, B.getD 2 0 ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hge
        · have := UInt64.le_iff_toNat_le.mp hge
          have := UInt64.lt_iff_toNat_lt.mp (hhead x htl)
          exact UInt64.le_iff_toNat_le.mpr (by omega)
      obtain ⟨csC, hmapC, htrC⟩ := liftWorkerCalls2_phase2 hB5Ne hB5Le (j :: js) r phase st hall hinv
        (.cons j js oracle fuel st st' hcall hst0 hrest)
      have hfiltS : (j :: js).filter (fun x => decide (x < B.getD 2 0)) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by
          simp only [decide_eq_true_eq]
          exact UInt64.not_lt.mpr (hall x hx))
      have hfiltC : (j :: js).filter (fun x => decide (B.getD 2 0 ≤ x)) = j :: js :=
        List.filter_eq_self.mpr (fun x hx => decide_eq_true (hall x hx))
      exact ⟨[], csC, by rw [hfiltS]; rfl, by rw [hfiltC]; exact hmapC, trivial, htrC⟩
    · have hlt : j < B.getD 2 0 := UInt64.lt_iff_toNat_lt.mpr (by
        have := mt UInt64.le_iff_toNat_le.mpr hge; omega)
      obtain ⟨hok, _⟩ :=
        evalCall_caCheckB2 checkerProgI_wasmWf checkerDriverCfg_wf (by decide)
          oracle fuel B r phase j st st' acceptWord hinv hB5Ne hB5Le hcall
      obtain ⟨rs, r', hrun, _, hfrz, hinv'⟩ := hok hst0
      simp only [hge, ↓reduceIte] at hrun hfrz hinv'
      obtain ⟨csS, csC, hmapS, hmapC, htrS, htrC⟩ :=
        liftWorkerCalls2 hB5Ne hB5Le js r' 1 st' htail hinv' hrest
      exact ⟨(j, L.abiFuel, r') :: csS, csC,
        by simp only [List.map_cons, List.filter_cons, hlt, decide_true, ↓reduceIte, hmapS],
        by simp only [List.filter_cons, hge, decide_false, Bool.false_eq_true, ↓reduceIte, hmapC],
        ⟨abiFuel_le', ⟨rs, liftRunOk' hrun⟩, bufKept_of_frozenIds' hfrz, htrS⟩,
        htrC⟩

private theorem liftWorkerFailCalls2_phase1 {B : Array L.Word} {jFail k : L.Word}
    (hB5Ne : B.getD 5 0 ≠ 0) (hB5Le : (B.getD 5 0).toNat ≤ B.size)
    (hjFailLt : jFail < B.getD 2 0) :
    ∀ (js : List L.Word) (r : L.Mem) (phase : Nat) (st : Wasm.Store),
      (∀ c ∈ js, c < jFail) →
      WorkerInv2 L.Checker.checkerTab
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig)
        checkerDriverConfig B r phase st →
      WasmWorkerAbortCalls checkerModule
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus
        B.size jFail k js st →
      ∃ (csS : List (L.Word × Nat × L.Mem)) (e : L.Err),
        csS.map (·.1) = js ∧ e.code = k ∧
        L.Checker.ThreadFails B jFail L.abiFuel e r csS
  | [], r, phase, st, _, hinv, .fail oracle fuel _ st' hcall hst2 => by
    have hnge : ¬ (B.getD 2 0 ≤ jFail) := UInt64.not_le.mpr hjFailLt
    obtain ⟨_, hab⟩ :=
      evalCall_caCheckB2 checkerProgI_wasmWf checkerDriverCfg_wf (by decide)
        oracle fuel B r phase jFail st st' k hinv hB5Ne hB5Le hcall
    obtain ⟨_, e, hrun, hne, hcode⟩ := hab hst2
    simp only [hnge, ↓reduceIte] at hrun
    exact ⟨[], e, rfl, hcode, abiFuel_le', liftRunErr' hrun hne⟩
  | j :: js, r, phase, st, hlt, hinv, .cons _ _ oracle fuel _ st' hcall hst0 hrest => by
    have hjLt : j < B.getD 2 0 := cp_lt_of_lt_le'' (hlt j List.mem_cons_self) (UInt64.le_of_lt hjFailLt)
    have hnge : ¬ (B.getD 2 0 ≤ j) := UInt64.not_le.mpr hjLt
    obtain ⟨hok, _⟩ :=
      evalCall_caCheckB2 checkerProgI_wasmWf checkerDriverCfg_wf (by decide)
        oracle fuel B r phase j st st' acceptWord hinv hB5Ne hB5Le hcall
    obtain ⟨rs, r', hrun, _, hfrz, hinv'⟩ := hok hst0
    simp only [hnge, ↓reduceIte] at hrun hfrz hinv'
    obtain ⟨csS, e, hmap, hcode, htf⟩ :=
      liftWorkerFailCalls2_phase1 hB5Ne hB5Le hjFailLt js r' 1 st'
        (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hinv' hrest
    exact ⟨(j, L.abiFuel, r') :: csS, e, by simp [hmap], hcode,
      abiFuel_le', ⟨rs, liftRunOk' hrun⟩, bufKept_of_frozenIds' hfrz, htf⟩

private theorem liftWorkerFailCalls2_phase2Only {B : Array L.Word} {jFail k : L.Word}
    (hB5Ne : B.getD 5 0 ≠ 0) (hB5Le : (B.getD 5 0).toNat ≤ B.size)
    (hjFailGe : B.getD 2 0 ≤ jFail) :
    let kS := B.getD 2 0
    let BC := B.extract (B.getD 5 0).toNat B.size
    ∀ (js : List L.Word) (r : L.Mem) (phase : Nat) (st : Wasm.Store),
      (∀ c ∈ js, kS ≤ c) →
      WorkerInv2 L.Checker.checkerTab
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig)
        checkerDriverConfig B r phase st →
      WasmWorkerAbortCalls checkerModule
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus
        B.size jFail k js st →
      ∃ (csC : List (L.Word × Nat × L.Mem)) (e : L.Err),
        csC.map (·.1) = js.map (· - kS) ∧ e.code = k ∧
        L.Checker.ThreadFails BC (jFail - kS) L.abiFuel e r csC
  | [], r, phase, st, _, hinv, .fail oracle fuel _ st' hcall hst2 => by
    obtain ⟨_, hab⟩ :=
      evalCall_caCheckB2 checkerProgI_wasmWf checkerDriverCfg_wf (by decide)
        oracle fuel B r phase jFail st st' k hinv hB5Ne hB5Le hcall
    obtain ⟨_, e, hrun, hne, hcode⟩ := hab hst2
    simp only [hjFailGe, ↓reduceIte] at hrun
    exact ⟨[], e, rfl, hcode, abiFuel_le', liftRunErr' hrun hne⟩
  | j :: js, r, phase, st, hgeAll, hinv, .cons _ _ oracle fuel _ st' hcall hst0 hrest => by
    have hge : B.getD 2 0 ≤ j := hgeAll j List.mem_cons_self
    obtain ⟨hok, _⟩ :=
      evalCall_caCheckB2 checkerProgI_wasmWf checkerDriverCfg_wf (by decide)
        oracle fuel B r phase j st st' acceptWord hinv hB5Ne hB5Le hcall
    obtain ⟨rs, r', hrun, _, hfrz, hinv'⟩ := hok hst0
    simp only [hge, ↓reduceIte] at hrun hfrz hinv'
    obtain ⟨csC, e, hmap, hcode, htf⟩ :=
      liftWorkerFailCalls2_phase2Only hB5Ne hB5Le hjFailGe js r' 2 st'
        (fun x hx => hgeAll x (List.mem_cons_of_mem _ hx)) hinv' hrest
    exact ⟨(j - B.getD 2 0, L.abiFuel, r') :: csC, e, by simp [hmap], hcode,
      abiFuel_le', ⟨rs, liftRunOk' hrun⟩, bufKept_of_frozenIds' hfrz, htf⟩

private theorem liftWorkerFailCalls2_phase2 {B : Array L.Word} {jFail k : L.Word}
    (hB5Ne : B.getD 5 0 ≠ 0) (hB5Le : (B.getD 5 0).toNat ≤ B.size)
    (hjFailGe : B.getD 2 0 ≤ jFail) :
    let kS := B.getD 2 0
    let BC := B.extract (B.getD 5 0).toNat B.size
    ∀ (js : List L.Word) (r : L.Mem) (phase : Nat) (st : Wasm.Store),
      js.Pairwise (· < ·) →
      WorkerInv2 L.Checker.checkerTab
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig)
        checkerDriverConfig B r phase st →
      WasmWorkerAbortCalls checkerModule
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus
        B.size jFail k js st →
      ∃ (csS csC : List (L.Word × Nat × L.Mem)) (e : L.Err),
        csS.map (·.1) = js.filter (fun x => decide (x < kS)) ∧
        csC.map (·.1) = (js.filter (fun x => decide (kS ≤ x))).map (· - kS) ∧
        e.code = k ∧
        L.Checker.ThreadRuns B r csS ∧
        L.Checker.ThreadFails BC (jFail - kS) L.abiFuel e (runsEndW r csS) csC
  | [], r, phase, st, _, hinv, .fail oracle fuel _ st' hcall hst2 => by
    obtain ⟨csC, e, hmapC, hcode, htf⟩ :=
      liftWorkerFailCalls2_phase2Only hB5Ne hB5Le hjFailGe [] r phase st
        (fun _ h => nomatch h) hinv (.fail oracle fuel st st' hcall hst2)
    exact ⟨[], csC, e, rfl, hmapC, hcode, trivial, htf⟩
  | j :: js, r, phase, st, hpw, hinv, .cons _ _ oracle fuel _ st' hcall hst0 hrest => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    by_cases hge : B.getD 2 0 ≤ j
    · have hall : ∀ x ∈ j :: js, B.getD 2 0 ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hge
        · have := UInt64.le_iff_toNat_le.mp hge
          have := UInt64.lt_iff_toNat_lt.mp (hhead x htl)
          exact UInt64.le_iff_toNat_le.mpr (by omega)
      obtain ⟨csC, e, hmapC, hcode, htf⟩ :=
        liftWorkerFailCalls2_phase2Only hB5Ne hB5Le hjFailGe (j :: js) r phase st hall hinv
          (.cons j js oracle fuel st st' hcall hst0 hrest)
      have hfiltS : (j :: js).filter (fun x => decide (x < B.getD 2 0)) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by
          simp only [decide_eq_true_eq]
          exact UInt64.not_lt.mpr (hall x hx))
      have hfiltC : (j :: js).filter (fun x => decide (B.getD 2 0 ≤ x)) = j :: js :=
        List.filter_eq_self.mpr (fun x hx => decide_eq_true (hall x hx))
      exact ⟨[], csC, e, by rw [hfiltS]; rfl, by rw [hfiltC]; exact hmapC, hcode, trivial, htf⟩
    · have hlt : j < B.getD 2 0 := UInt64.lt_iff_toNat_lt.mpr (by
        have := mt UInt64.le_iff_toNat_le.mpr hge; omega)
      obtain ⟨hok, _⟩ :=
        evalCall_caCheckB2 checkerProgI_wasmWf checkerDriverCfg_wf (by decide)
          oracle fuel B r phase j st st' acceptWord hinv hB5Ne hB5Le hcall
      obtain ⟨rs, r', hrun, _, hfrz, hinv'⟩ := hok hst0
      simp only [hge, ↓reduceIte] at hrun hfrz hinv'
      obtain ⟨csS, csC, e, hmapS, hmapC, hcode, htrS, htfC⟩ :=
        liftWorkerFailCalls2_phase2 hB5Ne hB5Le hjFailGe js r' 1 st' htail hinv' hrest
      exact ⟨(j, L.abiFuel, r') :: csS, csC, e,
        by simp only [List.map_cons, List.filter_cons, hlt, decide_true, ↓reduceIte, hmapS],
        by simp only [List.filter_cons, hge, decide_false, Bool.false_eq_true, ↓reduceIte, hmapC],
        hcode,
        ⟨abiFuel_le', ⟨rs, liftRunOk' hrun⟩, bufKept_of_frozenIds' hfrz, htrS⟩,
        htfC⟩

private theorem pairwise_filter {α : Type} {R : α → α → Prop} {p : α → Bool} :
    ∀ {l : List α}, l.Pairwise R → (l.filter p).Pairwise R
  | [], _ => .nil
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    rw [List.filter_cons]
    split
    · exact List.pairwise_cons.mpr ⟨fun b hb => ha b (List.mem_filter.mp hb).1, pairwise_filter hl⟩
    · exact pairwise_filter hl

private theorem liftPool2 {B : Array L.Word} {bufBytes : ByteArray} {c : L.Word} {mS : L.Mem}
    (hBlen : B.size ≤ capWords)
    (hB5Ne : B.getD 5 0 ≠ 0) (hB5Le : (B.getD 5 0).toNat ≤ B.size)
    (hnov : (B.getD 2 0).toNat + c.toNat < 2 ^ 64)
    (hbsSz : bufBytes.size = 8 * B.size)
    (hbsW : ∀ i (hi : i < B.size), Wasm.readU64LE bufBytes.data (8 * i) = some B[i])
    (hszS : ∀ b ∈ L.Arena.parOwnedL, (mS.arr64 b).size = capWords) :
    let kS := B.getD 2 0
    let BC := B.extract (B.getD 5 0).toNat B.size
    ∀ (thJobs : List (List L.Word)),
      (∀ js ∈ thJobs,
        WasmWorkerAccepts checkerModule
          (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).memBuf
          (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus
          B.size bufBytes js ∧
        (∀ j ∈ js, j < kS + c) ∧ js.Pairwise (· < ·)) →
      ∃ ths : List (L.Mem × List (L.Word × Nat × L.Mem) × List (L.Word × Nat × L.Mem)),
        (∀ t ∈ ths, (∀ b ∈ L.Arena.parOwnedL, t.1.arr64 b = L.Arena.zeros (mS.arr64 b).size) ∧
          t.1.glob L.Arena.INIT = 0 ∧
          L.Checker.ThreadRuns B t.1 t.2.1 ∧ (∀ c' ∈ t.2.1, c'.1 < kS) ∧
          L.Checker.ThreadRuns BC (runsEndW t.1 t.2.1) t.2.2 ∧ (∀ c' ∈ t.2.2, c'.1 < c)) ∧
        (∀ t ∈ ths, (t.2.1.map (·.1)).Pairwise (· < ·)) ∧
        (∀ t ∈ ths, (t.2.2.map (·.1)).Pairwise (· < ·)) ∧
        (∀ js ∈ thJobs, ∀ j ∈ js,
          (j < kS → ∃ t ∈ ths, ∃ x ∈ t.2.1, x.1 = j) ∧
          (kS ≤ j → ∃ t ∈ ths, ∃ x ∈ t.2.2, x.1 = j - kS))
  | [], _ =>
    ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ h _ _ => absurd h List.not_mem_nil⟩
  | js :: rest, hall => by
    obtain ⟨⟨st0, st1, hinst, hload, hcalls⟩, hlt, hpw⟩ := hall js List.mem_cons_self
    have hinv0 := workerInv2_init checkerProgI_wasmWf hinst hBlen hbsSz hbsW hload
    obtain ⟨csS, csC, hmapS, hmapC, htrS, htrC⟩ :=
      liftWorkerCalls2 hB5Ne hB5Le js (freshWorkerMem checkerDriverConfig) 0 st1 hpw hinv0 hcalls
    obtain ⟨ths, hth, hincS, hincC, hcov⟩ :=
      liftPool2 hBlen hB5Ne hB5Le hnov hbsSz hbsW hszS rest
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    refine ⟨(freshWorkerMem checkerDriverConfig, csS, csC) :: ths, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | htl
      · refine ⟨freshWorkerMem_owned_zeros' hszS, rfl, htrS, ?_, htrC, ?_⟩
        · intro x hx
          have hmem : x.1 ∈ js.filter (fun y => decide (y < B.getD 2 0)) := hmapS ▸ List.mem_map_of_mem hx
          exact of_decide_eq_true (List.mem_filter.mp hmem).2
        · intro x hx
          have hmem : x.1 ∈ (js.filter (fun y => decide (B.getD 2 0 ≤ y))).map (· - B.getD 2 0) :=
            hmapC ▸ List.mem_map_of_mem hx
          obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hmem
          obtain ⟨hyJs, hyGe⟩ := List.mem_filter.mp hy
          rw [← hyEq]
          exact sub_lt_of_le_lt_add (of_decide_eq_true hyGe) (hlt y hyJs) hnov
      · exact hth t htl
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | htl
      · rw [hmapS]; exact pairwise_filter hpw
      · exact hincS t htl
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | htl
      · rw [hmapC, List.pairwise_map]
        have hpwF := pairwise_filter (p := fun y => decide (B.getD 2 0 ≤ y)) hpw
        exact List.pairwise_iff_getElem.mpr fun i1 i2 hi1 hi2 h12 => by
          have haGe : B.getD 2 0 ≤ (js.filter (fun y => decide (B.getD 2 0 ≤ y)))[i1] :=
            of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi1)).2
          have hab := List.pairwise_iff_getElem.mp hpwF i1 i2 hi1 hi2 h12
          exact sub_lt_sub_of_le_lt haGe hab
      · exact hincC t htl
    · intro x hx j hj
      rcases List.mem_cons.mp hx with rfl | htl
      · constructor
        · intro hjS
          have hmem : j ∈ csS.map (·.1) := by rw [hmapS]; exact List.mem_filter.mpr ⟨hj, decide_eq_true hjS⟩
          obtain ⟨c', hc', hcj⟩ := List.mem_map.mp hmem
          exact ⟨_, List.mem_cons_self, c', hc', hcj⟩
        · intro hjGe
          have hmem : j - B.getD 2 0 ∈ csC.map (·.1) := by
            rw [hmapC]
            exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨hj, decide_eq_true hjGe⟩, rfl⟩
          obtain ⟨c', hc', hcj⟩ := List.mem_map.mp hmem
          exact ⟨_, List.mem_cons_self, c', hc', hcj⟩
      · obtain ⟨hS', hC'⟩ := hcov x htl j hj
        exact ⟨fun h => let ⟨t, ht, y, hy, he⟩ := hS' h; ⟨t, List.mem_cons_of_mem _ ht, y, hy, he⟩,
               fun h => let ⟨t, ht, y, hy, he⟩ := hC' h; ⟨t, List.mem_cons_of_mem _ ht, y, hy, he⟩⟩

/-! ## Part 4: Parallel `--compare` (`ca_start_ac` + Worker Pool `ca_check_b`) -/

/-- **Parallel `--compare` accept:** if committed `checker.wasm` runs Phase A (`"ca_start_ac"`)
    and a pool of isolated worker instances calling `"ca_check_b"` accepts every job index across
    both phases, then the twin's pooled comparison accepts `(bC, bS)`. -/
theorem checkerWasm_compare_threads_accept {bC bS pb : ByteArray}
    (hrun : WasmCompareThreadsRun bC bS pb) (h64 : System.Platform.numBits = 64) :
    TwinComparesAcceptsPooled bC bS := by
  obtain ⟨mod, memIn, memSol, memPb, memOut, memBuf, gStat, st0, st1, st2, st3, stA, oracleA, fuelA,
    resA, lenW, bufBytes, thJobs, hdec, hIn, hSol, hPb, hOut, hBuf, hStat,
    hinst, hloadC, hloadS, hloadPb, hcallA, hst0A, hgeA, hread, hthAll, hcovAll⟩ := hrun
  rw [checkerWasm_decode] at hdec
  have hmod : mod = checkerModule := (Option.some.inj hdec).symm; subst hmod
  rw [findExportMem_in'] at hIn; have hIn' := (Option.some.inj hIn).symm; subst hIn'
  rw [findExportMem_sol'] at hSol; have hSol' := (Option.some.inj hSol).symm; subst hSol'
  rw [findExportMem_pb'] at hPb; have hPb' := (Option.some.inj hPb).symm; subst hPb'
  rw [findExportMem_out'] at hOut; have hOut' := (Option.some.inj hOut).symm; subst hOut'
  rw [findExportMem_buf'] at hBuf; have hBuf' := (Option.some.inj hBuf).symm; subst hBuf'
  rw [findExportGlob_status'] at hStat; have hStat' := (Option.some.inj hStat).symm; subst hStat'
  obtain ⟨hbC, hbS, hpb, hokA, _⟩ :=
    evalCall_caStartAC checkerProgI_wasmWf checkerDriverCfg_wf checkerTab_nres_pos'
      oracleA fuelA bC bS pb st0 st1 st2 st3 stA resA hinst hloadC hloadS hloadPb hcallA
  obtain ⟨rs4, m4, rs5, m5, rs7, m7, h4, hge4, h5, hge5, h7, hge7, hnoOvf, hresA, hsz7, hrelA⟩ := hokA hst0A
  have hmb : maxByteLen = 2 ^ 34 := rfl
  have hFront : CmpFront45 (fun _ => capWords) L.Checker.checkerProg L.Arena.MODE bC bS pb rs5 m5 :=
    ⟨by omega, by omega, by omega, rs4, m4, liftRunOk' h4, by rw [L.getD_zero]; exact hge4,
      liftRunOk' h5, by rw [L.getD_zero]; exact hge5⟩
  obtain ⟨hlenLeOut, hpbLt, PS, m₇, m, c, m9, mS, hF, h6, hb9, hV, hsz, hfS, hk2S, hB5Ne, hB5Le,
      hfC, hext, hkEq, hnov⟩ :=
    cmp7_out_wasm bC bS pb h64 hFront (liftRunOk' h7) (by rw [L.getD_zero]; exact hge7)
  have hOutSz : (m7.arr64 L.Arena.OUT).size = capWords := hsz7 ↑L.Arena.OUT checkerDriverCfg_wf.outDom
  obtain ⟨hBszEq, hBlen, hbsSz, hbsW⟩ := phaseAC_buf_props hlenLeOut hOutSz hrelA hread
  let B := cmpBuf L.Arena.OUT m7
  have hresSub : resA - highBit = B.getD 2 0 + c := by
    rw [hresA, UInt64.add_assoc, UInt64.add_comm highBit, UInt64.add_sub_cancel, ← L.getD_zero, ← L.getD_zero]
    exact hkEq
  have hthAll' : ∀ js ∈ thJobs,
      WasmWorkerAccepts checkerModule
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).memBuf
        (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus
        B.size bufBytes js ∧
      (∀ j ∈ js, j < B.getD 2 0 + c) ∧ js.Pairwise (· < ·) := by
    intro js hjs
    have := hthAll js hjs
    rw [← hBszEq, hresSub] at this
    exact this
  obtain ⟨ths, hth, hincS, hincC, hcov⟩ :=
    liftPool2 hBlen hB5Ne hB5Le hnov hbsSz hbsW (fun b hb => (hsz b hb).1) thJobs hthAll'
  refine c1Thr_accepts_wasm hpbLt PS hF h6 hb9 hV B hfS (B.getD 2 0) hk2S
    (B.extract (B.getD 5 0).toNat B.size) hfC hext ths hth ?_ ?_ hincS hincC
  · intro j hj
    obtain ⟨js, hjs, hjj⟩ := hcovAll j (by rw [hresSub]; exact cp_lt_add' hj hnov)
    exact (hcov js hjs j hjj).1 hj
  · intro j hj
    obtain ⟨js, hjs, hjj⟩ := hcovAll (B.getD 2 0 + j) (by rw [hresSub]; exact cp_add_lt' hj hnov)
    have hnov' : (B.getD 2 0).toNat + c.toNat < 2 ^ 64 := hnov
    have hge : B.getD 2 0 ≤ B.getD 2 0 + j := by
      have hjN := UInt64.lt_iff_toNat_lt.mp hj
      exact UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
    obtain ⟨t, ht, x, hx, hxj⟩ := (hcov js hjs _ hjj).2 hge
    exact ⟨t, ht, x, hx, by rw [hxj, UInt64.add_comm, UInt64.add_sub_cancel]⟩

/-- **Parallel `--compare` model existence (challenge only, relative to `[ConLeche.SetTheory V]`):**
    if committed `checker.wasm` accepts `(bC, bS)` in parallel `--compare` mode, then the
    challenge `bC` parses and its declarations have a set-theoretic model `ConLeche.IsModel V`. -/
theorem checkerWasm_compare_threads_model (V : Type w) [ConLeche.SetTheory V] {bC bS pb : ByteArray}
    (hrun : WasmCompareThreadsRun bC bS pb) (h64 : System.Platform.numBits = 64) :
    ∃ (rcC : ConLeche.Frontend.ParseResultD),
      ConLeche.Frontend.parseChunks [bC] = .ok rcC ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf rcC.decls.toList) :=
  twinComparesAcceptsPooled_model V (checkerWasm_compare_threads_accept hrun h64)

/-- **Parallel `--compare` soundness (no `False` in challenge):** committed `checker.wasm` never
    accepts a challenge declaring a theorem of type `False` in parallel `--compare` mode,
    whatever the solution. -/
theorem checkerWasm_compare_threads_no_False (V : Type w) [ConLeche.SetTheory V] {bC bS pb : ByteArray}
    (hfalse : ConLeche.jsonWithTheoremFalse [bC])
    (hrun : WasmCompareThreadsRun bC bS pb) (h64 : System.Platform.numBits = 64) : False :=
  twinComparesAcceptsPooled_no_False V hfalse (checkerWasm_compare_threads_accept hrun h64)

/-- **Parallel `--compare` verdict (reject / decline):** if committed `checker.wasm` reports
    `status = 2` with error code `k` of class `1` (reject) or `2` (decline) in Phase A or on
    a worker's earliest failing job `jFail` with all jobs below `jFail` accepted, then
    `TwinCompareVerdictPooled bC bS (k &&& 3)` holds. -/
theorem checkerWasm_compare_threads_verdict {bC bS pb : ByteArray} {k : L.Word}
    (hfail : WasmCompareThreadsFail bC bS pb k) (hk : k &&& 3 ≠ 0)
    (h64 : System.Platform.numBits = 64) :
    TwinCompareVerdictPooled bC bS (k &&& 3) := by
  obtain ⟨mod, memIn, memSol, memPb, memOut, memBuf, gStat, st0, st1, st2, st3, stA, oracleA, fuelA,
    hdec, hIn, hSol, hPb, hOut, hBuf, hStat, hinst, hloadC, hloadS, hloadPb, hcases⟩ := hfail
  rw [checkerWasm_decode] at hdec
  have hmod : mod = checkerModule := (Option.some.inj hdec).symm; subst hmod
  rw [findExportMem_in'] at hIn; have hIn' := (Option.some.inj hIn).symm; subst hIn'
  rw [findExportMem_sol'] at hSol; have hSol' := (Option.some.inj hSol).symm; subst hSol'
  rw [findExportMem_pb'] at hPb; have hPb' := (Option.some.inj hPb).symm; subst hPb'
  rw [findExportMem_out'] at hOut; have hOut' := (Option.some.inj hOut).symm; subst hOut'
  rw [findExportMem_buf'] at hBuf; have hBuf' := (Option.some.inj hBuf).symm; subst hBuf'
  rw [findExportGlob_status'] at hStat; have hStat' := (Option.some.inj hStat).symm; subst hStat'
  have hmb : maxByteLen = 2 ^ 34 := rfl
  rcases hcases with ⟨hcallA, hst2A⟩ | ⟨resA, lenW, bufBytes, fjs, jFail, thJobs,
      hcallA, hst0A, hgeA, hread, hwfFail, hfjsLt, hfjsPw, hjFailLt, hthAll, hbelow⟩
  · -- Phase A (`ca_start_ac`) aborted
    obtain ⟨hbC, hbS, hpb, _, habA⟩ :=
      evalCall_caStartAC checkerProgI_wasmWf checkerDriverCfg_wf checkerTab_nres_pos'
        oracleA fuelA bC bS pb st0 st1 st2 st3 stA k hinst hloadC hloadS hloadPb hcallA
    obtain ⟨_, hbranch⟩ := habA hst2A
    rcases hbranch with ⟨e4, h4, hne4, hcode4⟩ | ⟨rs4, m4, h4, hge4, hrest⟩
    · have hcls : e4.cls = k &&& 3 := by rw [L.Err.cls, hcode4]
      rw [← hcls] at hk ⊢
      exact .inl (L.Checker.cmpV_a4 bC bS pb h64 cmp_absz_wasm (by omega) (by omega) e4
        (liftRunErr' h4 hne4) hk)
    · rcases hrest with ⟨e5, h5, hne5, hcode5⟩ | ⟨rs5, m5, h5, hge5, e7, h7, hne7, hcode7⟩
      · have hcls : e5.cls = k &&& 3 := by rw [L.Err.cls, hcode5]
        rw [← hcls] at hk ⊢
        exact .inl (L.Checker.cmpV_a5 bC bS pb h64 cmp_absz_wasm (by omega) (by omega) (by omega)
          rs4 m4 (liftRunOk' h4) (by rw [L.getD_zero]; exact hge4) e5 (liftRunErr' h5 hne5) hk)
      · have hcls0 : e7.cls = 0 :=
          L.Checker.cmpV_a67 (Or.inr (by simp [L.Mem.setG, checkerDriverConfig])) (liftRunErr' h7 hne7)
        have hcls : e7.cls = k &&& 3 := by rw [L.Err.cls, hcode7]
        exact absurd (hcls.symm.trans hcls0) hk
  · -- Phase B worker aborted at `jFail`
    obtain ⟨hbC, hbS, hpb, hokA, _⟩ :=
      evalCall_caStartAC checkerProgI_wasmWf checkerDriverCfg_wf checkerTab_nres_pos'
        oracleA fuelA bC bS pb st0 st1 st2 st3 stA resA hinst hloadC hloadS hloadPb hcallA
    obtain ⟨rs4, m4, rs5, m5, rs7, m7, h4, hge4, h5, hge5, h7, hge7, _, hresA, hsz7, hrelA⟩ := hokA hst0A
    have hFront : CmpFront45 (fun _ => capWords) L.Checker.checkerProg L.Arena.MODE bC bS pb rs5 m5 :=
      ⟨by omega, by omega, by omega, rs4, m4, liftRunOk' h4, by rw [L.getD_zero]; exact hge4,
        liftRunOk' h5, by rw [L.getD_zero]; exact hge5⟩
    obtain ⟨hlenLeOut, hpbLt, PS, m₇, m, c, m9, mS, hF, h6, hb9, hV, hsz, hfS, hk2S, hB5Ne, hB5Le,
        hfC, hext, hkEq, hnov⟩ :=
      cmp7_out_wasm bC bS pb h64 hFront (liftRunOk' h7) (by rw [L.getD_zero]; exact hge7)
    have hOutSz : (m7.arr64 L.Arena.OUT).size = capWords := hsz7 ↑L.Arena.OUT checkerDriverCfg_wf.outDom
    obtain ⟨hBszEq, hBlen, hbsSz, hbsW⟩ := phaseAC_buf_props hlenLeOut hOutSz hrelA hread
    let B := cmpBuf L.Arena.OUT m7
    have hresSub : resA - highBit = B.getD 2 0 + c := by
      rw [hresA, UInt64.add_assoc, UInt64.add_comm highBit, UInt64.add_sub_cancel, ← L.getD_zero, ← L.getD_zero]
      exact hkEq
    have hthAll' : ∀ js ∈ thJobs,
        WasmWorkerAccepts checkerModule
          (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).memBuf
          (driverLayout L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig).gStatus
          B.size bufBytes js ∧
        (∀ j ∈ js, j < B.getD 2 0 + c) ∧ js.Pairwise (· < ·) := by
      intro js hjs
      have := hthAll js hjs
      rw [← hBszEq, hresSub] at this
      exact this
    obtain ⟨ths, hth, hincS, hincC, hcov⟩ :=
      liftPool2 hBlen hB5Ne hB5Le hnov hbsSz hbsW (fun b hb => (hsz b hb).1) thJobs hthAll'
    obtain ⟨fst0, fst1, hfinst, hfload, hfcalls⟩ := hwfFail
    rw [← hBszEq] at hfcalls
    have hfinv0 := workerInv2_init checkerProgI_wasmWf hfinst hBlen hbsSz hbsW hfload
    by_cases hge : B.getD 2 0 ≤ jFail
    · -- Failing job is in Phase 2 (challenge job `jFail - kS`)
      obtain ⟨csS, csC, e, hmapS, hmapC, hcode, htrS, htfC⟩ :=
        liftWorkerFailCalls2_phase2 hB5Ne hB5Le hge fjs (freshWorkerMem checkerDriverConfig) 0 fst1
          hfjsPw hfinv0 hfcalls
      have hcls : e.cls = k &&& 3 := by rw [L.Err.cls, hcode]
      rw [← hcls] at hk ⊢
      have hjSubLt : jFail - B.getD 2 0 < c :=
        sub_lt_of_le_lt_add hge (by rw [← hresSub]; exact hjFailLt) hnov
      refine c1Thr_failC_wasm hpbLt PS hF h6 hb9 hV B hfS (B.getD 2 0) hk2S
        (B.extract (B.getD 5 0).toNat B.size) hfC hext
        (freshWorkerMem checkerDriverConfig) (freshWorkerMem_owned_zeros' fun b hb => (hsz b hb).1) rfl
        csS htrS ?_ ?_ (jFail - B.getD 2 0) csC L.abiFuel e htfC ?_ hjSubLt hk ths hth ?_ ?_ hincS hincC
      · intro c' hc'
        have hmem : c'.1 ∈ fjs.filter (fun y => decide (y < B.getD 2 0)) := hmapS ▸ List.mem_map_of_mem hc'
        exact of_decide_eq_true (List.mem_filter.mp hmem).2
      · rw [hmapS]; exact pairwise_filter hfjsPw
      · intro c' hc'
        have hmem : c'.1 ∈ (fjs.filter (fun y => decide (B.getD 2 0 ≤ y))).map (· - B.getD 2 0) :=
          hmapC ▸ List.mem_map_of_mem hc'
        obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hmem
        obtain ⟨hyFjs, hyGe⟩ := List.mem_filter.mp hy
        rw [← hyEq]
        exact sub_lt_sub_of_le_lt (of_decide_eq_true hyGe) (hfjsLt y hyFjs)
      · intro j' hj'
        obtain ⟨js, hjs, hjj⟩ := hbelow j' (cp_lt_of_lt_le'' hj' hge)
        exact (hcov js hjs j' hjj).1 hj'
      · intro j' hj'
        have e1 := UInt64.lt_iff_toNat_lt.mp hj'
        have e2 := UInt64.le_iff_toNat_le.mp hge
        rw [UInt64.toNat_sub_of_le _ _ hge] at e1
        have hltAdd : B.getD 2 0 + j' < jFail := UInt64.lt_iff_toNat_lt.mpr (by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by have := UInt64.toNat_lt jFail; omega)]; omega)
        obtain ⟨js, hjs, hjj⟩ := hbelow (B.getD 2 0 + j') hltAdd
        have hgeAdd : B.getD 2 0 ≤ B.getD 2 0 + j' := UInt64.le_iff_toNat_le.mpr (by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by have := UInt64.toNat_lt jFail; omega)]; omega)
        obtain ⟨t, ht, x, hx, hxj⟩ := (hcov js hjs _ hjj).2 hgeAdd
        exact ⟨t, ht, x, hx, by rw [hxj, UInt64.add_comm, UInt64.add_sub_cancel]⟩
    · -- Failing job is in Phase 1 (solution job `jFail < kS`)
      have hjLtS : jFail < B.getD 2 0 := UInt64.lt_iff_toNat_lt.mpr (by
        have := mt UInt64.le_iff_toNat_le.mpr hge; omega)
      obtain ⟨csS, e, hmapS, hcode, htfS⟩ :=
        liftWorkerFailCalls2_phase1 hB5Ne hB5Le hjLtS fjs (freshWorkerMem checkerDriverConfig) 0 fst1
          hfjsLt hfinv0 hfcalls
      have hcls : e.cls = k &&& 3 := by rw [L.Err.cls, hcode]
      rw [← hcls] at hk ⊢
      obtain ⟨m2, m3, dsC, sG, res, m4', I, a', h, hI, -⟩ := L.Checker.F6.jobM hF h6
      exact cmpV_tjobSI_wasm hpbLt PS hF h6 hb9 h hI hV B (L.Checker.csFirst_hdrView hfS)
        (B.getD 2 0) hk2S (freshWorkerMem checkerDriverConfig)
        (freshWorkerMem_owned_zeros' fun b hb => (hsz b hb).1) rfl
        jFail csS L.abiFuel e htfS
        (fun c' hc' => hfjsLt c'.1 (hmapS ▸ List.mem_map_of_mem hc'))
        hjLtS hk
        (ths.map fun t => (t.1, t.2.1))
        (fun t' ht' => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
          obtain ⟨h1, h2, h3, h4, -⟩ := hth t ht
          exact ⟨h1, h2, h3, h4⟩)
        (fun t' ht' => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
          exact hincS t ht)
        (fun i hi => by
          have hiS : i < B.getD 2 0 := cp_lt_of_lt_le'' hi (UInt64.le_of_lt hjLtS)
          obtain ⟨js, hjs, hij⟩ := hbelow i hi
          obtain ⟨t, ht, x, hx, hxi⟩ := (hcov js hjs i hij).1 hiS
          exact ⟨(t.1, t.2.1), List.mem_map.mpr ⟨t, ht, rfl⟩, x, hx, hxi⟩)

/-! ## Part 5: In-Lean WebAssembly 3.0 Static Validation (`validateModule`) -/

/-- The compiled `checkerModule` passes the in-Lean WebAssembly 3.0 (`memory64` + `multi-memory`)
    static type & index validator (`Wasm.validateModule`). -/
theorem checkerModule_valid : Wasm.validateModule checkerModule = true :=
  validateModule_compileCheckerModule checkerProgI_wasmWf checkerDriverCfg_wf checkerTab_nres_pos'

/-- The committed `checker.wasm` binary decodes to a module passing the in-Lean WebAssembly 3.0
    static type & index validator (`Wasm.validateModule`). -/
theorem checkerWasm_valid :
    ∃ mod, Wasm.decodeModuleBytes checkerWasmBytes = some mod ∧ Wasm.validateModule mod = true :=
  ⟨checkerModule, checkerWasm_decode, checkerModule_valid⟩

/-! ## Part 6: Statically Bounded Host Wasm Call-Stack Depth (O(1) Iterative Guarantee) -/

/-- Every exported function of `checkerModule` (`ca_start`, `ca_start_c`, `ca_start_a`,
    `ca_start_ac`, `ca_check_b`) has statically bounded host Wasm call-stack depth
    `≤ maxDirectRank + 4` (= 17 nested calls, i.e. at most 18 host frames including entry)
    across BOTH `.call` and `.call_indirect`. -/
theorem checkerModule_bounded_call_depth :
    ∀ exp ∈ checkerModule.exports, ∀ idx, exp.desc = .func idx →
      HasMaxCallDepth checkerModule (maxDirectRank + 4) idx :=
  compileCheckerModule_bounded_call_depth
    checkerProgI_wasmWf checkerDriverCfg_wf.rankWf
    checkerDriverCfg_wf.outDom checkerDriverCfg_wf.hdrfDom checkerDriverCfg_wf.frozenDom

/-- The committed `checker.wasm` binary decodes to a module where every exported entrypoint has
    statically bounded host Wasm call-stack depth `≤ maxDirectRank + 4` (= 17 nested calls /
    ≤ 18 host frames) regardless of input proof size or recursion depth. -/
theorem checkerWasm_bounded_call_depth :
    ∃ mod, Wasm.decodeModuleBytes checkerWasmBytes = some mod ∧
      ∀ exp ∈ mod.exports, ∀ idx, exp.desc = .func idx →
        HasMaxCallDepth mod (maxDirectRank + 4) idx :=
  ⟨checkerModule, checkerWasm_decode, checkerModule_bounded_call_depth⟩

/-! ## Axiom audit guards (ZERO custom axioms, ZERO `sorry`, ZERO `native_decide`) -/

/-- info: 'ConAguaWasm.Bridge.checkerWasm_compare_threads_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_compare_threads_accept

/-- info: 'ConAguaWasm.Bridge.checkerWasm_compare_threads_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_compare_threads_model

/-- info: 'ConAguaWasm.Bridge.checkerWasm_compare_threads_no_False' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_compare_threads_no_False

/-- info: 'ConAguaWasm.Bridge.checkerWasm_compare_threads_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_compare_threads_verdict

/-- info: 'ConAguaWasm.Bridge.checkerModule_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerModule_valid

/-- info: 'ConAguaWasm.Bridge.checkerWasm_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_valid

/-- info: 'ConAguaWasm.Bridge.checkerWasm_bounded_call_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_bounded_call_depth

end ConAguaWasm.Bridge
