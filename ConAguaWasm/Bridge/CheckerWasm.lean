import ConAguaWasm.Bridge.CheckerWasmHeader
import ConAguaWasm.Bridge.CheckerWasmPart0
import ConAguaWasm.Bridge.CheckerWasmPart1
import ConAguaWasm.Bridge.CheckerWasmPart2
import ConAguaWasm.Bridge.CheckerWasmPart3
import ConAguaWasm.Bridge.CheckerWasmPart4
import ConAguaWasm.Bridge.CheckerWasmPart5
import ConAguaWasm.Bridge.CheckerWasmPart6
import ConAguaWasm.Bridge.CheckerWasmPart7
import ConAguaWasm.Bridge.CheckerWasmPart8
import ConAguaWasm.Bridge.CheckerWasmPart9
import ConAguaWasm.Bridge.CheckerWasmPart10
import ConAguaWasm.Bridge.CheckerWasmPart11
import ConAguaWasm.Bridge.CheckerWasmPart12
import ConAguaWasm.Bridge.CheckerWasmPart13
import ConAguaWasm.Bridge.CheckerWasmPart14
import ConAguaWasm.Bridge.CheckerWasmPart15
import ConAguaWasm.Bridge.CheckerWasmPart16
import ConAguaWasm.Bridge.CheckerWasmPart17
import ConAguaWasm.Bridge.CheckerWf

/-!
# Kernel-Checked Binary Equivalence & Decoder Roundtrip for `checker.wasm`

Assembles the 18 parallel code-entry parts (`CheckerWasmPart0..17`) and the
header/helpers/drivers/ROM proofs (`CheckerWasmHeader`) into:
- `checkerWasmBytes_eq : checkerWasmBytes = Wasm.encodeModuleBytes checkerModule`
- `checkerModule_binWf : checkerModule.BinWf`
- `checkerWasm_decode : Wasm.decodeModuleBytes checkerWasmBytes = some checkerModule`

All proved directly in Lean's kernel with ZERO `sorry`, ZERO `native_decide`,
and axioms strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace ConAguaWasm.Bridge

open ConAguaWasm.Wasm ConAguaWasm.Compiler

set_option maxRecDepth 200000 in
wasm_code_assemble checkerWasm : L.Checker.checkerTab checkerLayout checkerFnTree
  checkerNLocals checkerDirectRank L.Checker.checkerProgI
  [0, 194, 348, 557, 715, 840, 1004, 1070, 1204, 1354, 1372, 1521, 1650, 1770, 1908, 1936, 1964, 1992, 2021]

private theorem checkerUserBytes_len :
    ([checkerWasm.part0, checkerWasm.part1, checkerWasm.part2, checkerWasm.part3,
      checkerWasm.part4, checkerWasm.part5, checkerWasm.part6, checkerWasm.part7,
      checkerWasm.part8, checkerWasm.part9, checkerWasm.part10, checkerWasm.part11,
      checkerWasm.part12, checkerWasm.part13, checkerWasm.part14, checkerWasm.part15,
      checkerWasm.part16, checkerWasm.part17].flatten).length = 1691695 := by
  simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil,
    checkerWasm.part0_len, checkerWasm.part1_len, checkerWasm.part2_len, checkerWasm.part3_len,
    checkerWasm.part4_len, checkerWasm.part5_len, checkerWasm.part6_len, checkerWasm.part7_len,
    checkerWasm.part8_len, checkerWasm.part9_len, checkerWasm.part10_len, checkerWasm.part11_len,
    checkerWasm.part12_len, checkerWasm.part13_len, checkerWasm.part14_len, checkerWasm.part15_len,
    checkerWasm.part16_len, checkerWasm.part17_len]

theorem checkerWasmList_eq : checkerWasmList = Wasm.encodeModule checkerModule := by
  have hcodeLen : (Wasm.encodeULEB (checkerLayout.helperCount + checkerParamArity.size + 7)).length +
      checkerWasm.helpers.length +
      ([checkerWasm.part0, checkerWasm.part1, checkerWasm.part2, checkerWasm.part3,
        checkerWasm.part4, checkerWasm.part5, checkerWasm.part6, checkerWasm.part7,
        checkerWasm.part8, checkerWasm.part9, checkerWasm.part10, checkerWasm.part11,
        checkerWasm.part12, checkerWasm.part13, checkerWasm.part14, checkerWasm.part15,
        checkerWasm.part16, checkerWasm.part17].flatten).length +
      checkerWasm.drivers.length = 1824163 := by
    rw [checkerWasm.helpers_len, checkerUserBytes_len, checkerWasm.drivers_len]
    decide +kernel
  have henc := encodeModule_compileCheckerModule_split
    checkerLayout_eq checkerParamArity_eq checkerNLocals_eq checkerCheckIdx_eq checkerTab_rom_isEmpty
    checkerWasm_helpers_eq checkerWasm_userCode_eq checkerWasm_drivers_eq
    hcodeLen checkerWasm_hdr_eq checkerWasm_dataHdr_eq checkerWasm_rom_eq
  change checkerWasmList = Wasm.encodeModule (compileCheckerModule L.Checker.checkerTab checkerFnTree L.Checker.checkerProgI checkerDriverConfig)
  rw [henc]
  simp only [checkerWasmList, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

theorem checkerWasmBytes_eq : checkerWasmBytes = Wasm.encodeModuleBytes checkerModule := by
  simp only [checkerWasmBytes, Wasm.encodeModuleBytes, checkerWasmList_eq]

theorem checkerWasmList_len : checkerWasmList.length = 1862910 := by
  simp only [checkerWasmList, List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil,
    checkerWasm.hdr_len, checkerWasm.helpers_len,
    checkerWasm.part0_len, checkerWasm.part1_len, checkerWasm.part2_len, checkerWasm.part3_len,
    checkerWasm.part4_len, checkerWasm.part5_len, checkerWasm.part6_len, checkerWasm.part7_len,
    checkerWasm.part8_len, checkerWasm.part9_len, checkerWasm.part10_len, checkerWasm.part11_len,
    checkerWasm.part12_len, checkerWasm.part13_len, checkerWasm.part14_len, checkerWasm.part15_len,
    checkerWasm.part16_len, checkerWasm.part17_len,
    checkerWasm.drivers_len, checkerWasm.dataHdr_len, checkerWasm.rom_len]

theorem checkerModule_binWf : checkerModule.BinWf := by
  have hlen : (Wasm.encodeModule checkerModule).length < 2 ^ 32 := by
    rw [← checkerWasmList_eq, checkerWasmList_len]
    decide
  exact compileCheckerModule_binWf checkerProgI_wasmWf checkerDriverCfg_wf hlen

theorem checkerWasm_decode : Wasm.decodeModuleBytes checkerWasmBytes = some checkerModule := by
  rw [checkerWasmBytes_eq]
  exact Wasm.decodeModuleBytes_encodeModuleBytes checkerModule checkerModule_binWf

/-- info: 'ConAguaWasm.Bridge.checkerWasm_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerWasm_decode

end ConAguaWasm.Bridge
