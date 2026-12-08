import ConAguaWasm.Bridge.CheckerModule

/-!
# `emit-wasm`: Emits the verified `checker.wasm` WebAssembly 3.0 binary

Writes `ConAguaWasm.Wasm.encodeModuleBytes ConAguaWasm.Bridge.checkerModule`
to the requested output path (default: `checker.wasm`).
-/

open ConAguaWasm.Wasm ConAguaWasm.Bridge

def main (args : List String) : IO Unit := do
  let outPath := args.headD "checker.wasm"
  let bytes := encodeModuleBytes checkerModule
  IO.FS.writeBinFile outPath bytes
  IO.println s!"wrote {outPath} ({bytes.size} bytes, helpers={checkerLayout.helperCount}, userFns={checkerLayout.nFns}, mems={checkerLayout.totalMems}, globals={checkerLayout.totalGlobals})"
