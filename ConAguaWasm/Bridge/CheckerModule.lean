import ConAgua.Checker.ProgTab
import ConAgua.Checker.ProgI
import ConAgua.Arena.Globals
import ConAgua.Arena.Freeze
import ConAguaWasm.Bridge.Meta

/-!
# The Compiled `con-agua-wasm` Checker Module (`ConAguaWasm.Bridge.CheckerModule`)

Instantiates `compileCheckerModule` on `ConAgua`'s real inlined checker program
`L.Checker.checkerProgI` and layout table `L.Checker.checkerTab`, together with
kernel-checked literal caches (`checkerFnTree`, `checkerParamArity`, `checkerLayout`).
-/

namespace ConAguaWasm.Bridge

open ConAguaWasm.Wasm ConAguaWasm.Compiler

/-- Driver configuration wiring `ConAgua`'s concrete array IDs, global variables,
    and frozen/owned parallel array lists into the verified Wasm 3.0 driver. -/
def checkerDriverConfig : DriverConfig where
  checkFn := "check"
  inArr := L.IN
  pbArr := L.Rom.PB
  outArr := L.Arena.OUT
  hdrfArr := L.Arena.HDRF
  ctlfArr := L.Arena.CTLF
  hdrHw := L.Arena.hdrHw
  modeGlob := L.Arena.MODE
  ploGlob := L.Arena.PLO
  phiGlob := L.Arena.PHI
  frozenIds := L.Arena.frozenIdsL
  ownedIds := L.Arena.parOwnedL

set_option maxRecDepth 200000 in
-- Kernel-checked function-index tree for `L.Checker.checkerProgI`.
fn_idx_tree checkerFnTree : L.Checker.checkerProgI

set_option maxRecDepth 200000 in
-- Kernel-checked parameter-arity array for `L.Checker.checkerProgI`.
param_arity_lit checkerParamArity : L.Checker.checkerProgI

set_option maxRecDepth 200000 in
-- Kernel-checked `WasmLayout` literal for `driverLayout checkerTab checkerProgI checkerDriverConfig`.
layout_lit checkerLayout : L.Checker.checkerTab L.Checker.checkerProgI checkerDriverConfig

/-- Complete compiled WebAssembly 3.0 checker module. -/
def checkerModule : Wasm.Module :=
  compileCheckerModule L.Checker.checkerTab checkerFnTree L.Checker.checkerProgI checkerDriverConfig

end ConAguaWasm.Bridge
