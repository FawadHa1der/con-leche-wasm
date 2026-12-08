import ConAguaWasm.Bridge.CheckerModule
import ConAguaWasm.Bridge.CheckerWasmFile

namespace ConAguaWasm.Bridge

set_option maxRecDepth 200000 in
wasm_code_part checkerWasm 15 : L.Checker.checkerTab checkerLayout checkerFnTree L.Checker.checkerProgI 1936 1964 29

end ConAguaWasm.Bridge
