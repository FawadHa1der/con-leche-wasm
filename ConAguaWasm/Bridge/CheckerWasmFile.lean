import ConAguaWasm.Bridge.Meta

/-!
# Committed `checker.wasm` Binary Literal (`ConAguaWasm.Bridge.CheckerWasmFile`)

Embeds the committed iterative Wasm64 `checker.wasm` binary (1,862,910 bytes) directly into
Lean's kernel as `checkerWasmBytes : ByteArray` (`checkerWasmList : List UInt8`), sliced along
Wasm section and code-entry boundaries into `checkerWasm.hdr`, `checkerWasm.helpers`,
`checkerWasm.part0` .. `checkerWasm.part17`, `checkerWasm.drivers`, `checkerWasm.dataHdr`,
and `checkerWasm.rom`, with structural length theorems for every slice.
-/

namespace ConAguaWasm.Bridge

set_option maxRecDepth 200000 in
include_wasm_file checkerWasm : "checker.wasm" 2246 2021
  [0, 194, 348, 557, 715, 840, 1004, 1070, 1204, 1354, 1372, 1521, 1650, 1770, 1908, 1936, 1964, 1992, 2021]

end ConAguaWasm.Bridge
