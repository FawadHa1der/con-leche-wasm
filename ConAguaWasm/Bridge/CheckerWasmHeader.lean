import ConAguaWasm.Bridge.CheckerModule
import ConAguaWasm.Bridge.CheckerWasmFile
import ConAguaWasm.Bridge.EncodeSplit

/-!
# Kernel-Checked Header, Helpers, Drivers, and ROM of `checker.wasm`

Verifies inside Lean's kernel (ZERO `native_decide`, ZERO `sorry`) that:
- `checkerWasm.hdr` equals `wasmHdrFromParts` (magic, version, sections 1..7, section 10 header),
- `checkerWasm.helpers` equals `(checkerLayout.helperFuncs.map encodeCode).flatten`,
- `checkerWasm.drivers` equals `((Driver.driverFuncs ...).map encodeCode).flatten`,
- `checkerWasm.dataHdr` equals `dataHdrFromLen`, and
- `checkerWasm.rom` equals `L.Checker.checkerTab.rom` structurally.
-/

namespace ConAguaWasm.Bridge

open ConAguaWasm.Wasm ConAguaWasm.Compiler

def checkerCheckIdx : Nat := 210

theorem checkerCheckIdx_eq :
    (checkerFnTree.find (L.nameCode checkerDriverConfig.checkFn)).getD 0 = checkerCheckIdx := rfl

private theorem isEmpty_false_of_length_ne_zero {α : Type} : ∀ {l : List α}, l.length ≠ 0 → l.isEmpty = false
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem checkerTab_rom_isEmpty : L.Checker.checkerTab.rom.isEmpty = false := by
  apply isEmpty_false_of_length_ne_zero
  rw [← L.Checker.checkerTab.romLen_eq]; decide

set_option maxRecDepth 400000 in
theorem checkerWasm_hdr_eq :
    wasmHdrFromParts L.Checker.checkerTab checkerLayout checkerDriverConfig
      checkerCheckIdx checkerParamArity 1041291 = checkerWasm.hdr := by
  decide +kernel

set_option maxRecDepth 400000 in
wasm_helpers_eq checkerWasm : checkerLayout

set_option maxRecDepth 400000 in
theorem checkerWasm_drivers_eq :
    ((Driver.driverFuncs L.Checker.checkerTab checkerLayout checkerDriverConfig
      checkerCheckIdx).map Wasm.encodeCode).flatten = checkerWasm.drivers := by
  decide +kernel

theorem checkerWasm_dataHdr_eq :
    dataHdrFromLen checkerLayout.memRom L.Checker.checkerTab.romLen = checkerWasm.dataHdr := rfl

theorem checkerWasm_rom_eq :
    L.Checker.checkerTab.rom = checkerWasm.rom := rfl

end ConAguaWasm.Bridge
