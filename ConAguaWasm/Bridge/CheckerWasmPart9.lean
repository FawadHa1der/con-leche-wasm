import ConAguaWasm.Bridge.CheckerModule
import ConAguaWasm.Bridge.CheckerWasmFile

namespace ConAguaWasm.Bridge

set_option maxRecDepth 200000 in
wasm_code_part checkerWasm 9 : L.Checker.checkerTab checkerLayout checkerFnTree checkerNLocals checkerDirectRank L.Checker.checkerProgI 1354 1372 4

end ConAguaWasm.Bridge
