import ConAguaWasm.Bridge.CheckerWfPart0
import ConAguaWasm.Bridge.CheckerWfPart1
import ConAguaWasm.Bridge.CheckerWfPart2
import ConAguaWasm.Bridge.CheckerWfPart3
import ConAguaWasm.Bridge.CheckerRankPart0
import ConAguaWasm.Bridge.CheckerRankPart1
import ConAguaWasm.Bridge.CheckerRankPart2
import ConAguaWasm.Bridge.CheckerRankPart3
import ConAguaWasm.Compiler.BinWfProof

/-!
# Kernel-Checked Well-Formedness of `checkerProgI` & `checkerDriverConfig`

Assembles the 4 parallel kernel-checked WF parts (`CheckerWfPart0..3`) and 4 parallel
direct-call stratification parts (`CheckerRankPart0..3`) into `checkerProgI_wasmWf : ProgWasmWf`
and `checkerDriverCfg_wf : DriverCfgWf`, with ZERO `sorry`, ZERO `native_decide`, and standard
axioms only.
-/

namespace ConAguaWasm.Bridge

open ConAguaWasm.Wasm ConAguaWasm.Compiler

wasm_wf_assemble checkerWf : L.Checker.checkerTab checkerFnTree checkerParamArity L.Checker.checkerProgI [0, 512, 1024, 1536, 2021]

direct_rank_wf_assemble checkerDirectRank_wf : L.Checker.checkerProgI checkerFnTree checkerDirectRank maxDirectRank [0, 512, 1024, 1536, 2021]

set_option maxRecDepth 200000 in
theorem checkerProgI_wasmWf :
    ProgWasmWf L.Checker.checkerTab checkerFnTree L.Checker.checkerProgI where
  treeEq := checkerFnTree_eq
  romLt := by
    rw [← L.Checker.checkerTab.romLen_eq]
    decide
  memsLt := by decide
  globsLt := by decide
  fnsLt := by
    have hlen : L.Checker.checkerProgI.length = checkerLayout.nFns :=
      congrArg WasmLayout.nFns checkerLayout_eq
    rw [hlen]
    decide
  maxParamsLt := by
    have hmp : progMaxParams L.Checker.checkerProgI = checkerLayout.maxParams :=
      congrArg WasmLayout.maxParams checkerLayout_eq
    rw [hmp]
    decide
  allFns := fun f fd h => by
    rw [checkerParamArity_eq]
    exact checkerWf_all (f, fd) h

set_option maxRecDepth 200000 in
theorem checkerDriverCfg_wf :
    DriverCfgWf L.Checker.checkerTab checkerFnTree L.Checker.checkerProgI checkerDriverConfig where
  checkIdx := by
    let idx := (checkerFnTree.find (L.nameCode "check")).getD 0
    have hfind : checkerFnTree.find (L.nameCode "check") = some idx := by decide +kernel
    obtain ⟨fd, hget, hlook, _⟩ := fnTree_find_spec checkerFnTree_eq hfind
    have hnp : fd.nparams = 0 := by
      have hpa := progParamArity_getElem? L.Checker.checkerProgI idx
      rw [hget, checkerParamArity_eq] at hpa
      have h0 : checkerParamArity[idx]? = some 0 := by decide +kernel
      rw [h0] at hpa
      exact Option.some.inj hpa.symm
    exact ⟨idx, fd, hfind, hget, hlook, hnp⟩
  inDom := by decide +kernel
  pbDom := by decide +kernel
  inNePb := by decide
  outDom := by decide +kernel
  hdrfDom := by decide +kernel
  ctlfDom := by decide +kernel
  outNeHdrf := by decide
  outNeCtlf := by decide
  hdrfNeCtlf := by decide
  hdrHwLe := by decide
  modeLt := by decide
  ploLt := by decide
  phiLt := by decide
  modeNePlo := by decide
  modeNePhi := by decide
  ploNePhi := by decide
  frozenDom := fun a ha => by
    have h : checkerDriverConfig.frozenIds.all (L.Checker.checkerTab.dom64 ·) = true := by decide +kernel
    exact List.all_eq_true.mp h a ha
  frozenNodup := by decide
  hdrMinLe := by decide
  ownedDom := fun a ha => by
    have h : checkerDriverConfig.ownedIds.all (L.Checker.checkerTab.dom64 ·) = true := by decide +kernel
    exact List.all_eq_true.mp h a ha
  ownedDisj := fun a ha hmem => by
    have h : checkerDriverConfig.ownedIds.all (fun x => !checkerDriverConfig.frozenIds.contains x) = true := by decide
    have hx := List.all_eq_true.mp h a ha
    simp [hmem] at hx
  rankWf := checkerDirectRank_wf

end ConAguaWasm.Bridge
