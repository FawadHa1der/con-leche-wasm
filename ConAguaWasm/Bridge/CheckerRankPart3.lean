import ConAguaWasm.Bridge.CheckerModule
import ConAguaWasm.Bridge.RankMeta

namespace ConAguaWasm.Bridge

open ConAguaWasm.Compiler

set_option maxRecDepth 200000 in
direct_rank_wf_part checkerDirectRank_wf : L.Checker.checkerProgI checkerFnTree checkerDirectRank maxDirectRank 1536 2021

end ConAguaWasm.Bridge
