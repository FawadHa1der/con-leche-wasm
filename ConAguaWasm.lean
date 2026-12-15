import ConAguaWasm.Wasm.Roundtrip
import ConAguaWasm.Wasm.Validate
import ConAguaWasm.Compiler.DriverProof
import ConAguaWasm.Compiler.DriverProofCompare
import ConAguaWasm.Compiler.ValidateProof
import ConAguaWasm.Compiler.CallDepthProof
import ConAguaWasm.Bridge.CheckerWasm
import ConAguaWasm.Bridge.EndToEnd
import ConAguaWasm.Bridge.CompareThreads

/-!
# `con-agua-wasm`: Formally Verified Iterative Wasm64 Lean 4 Proof Checker

Root umbrella module exporting:
- `ConAguaWasm.Wasm`: Self-contained WebAssembly 3.0 (`memory64` + `multi-memory` + `funcref`
  table / `call_indirect`) syntax, big-step operational semantics, binary encoder, decoder,
  verified encoder/decoder roundtrip (`Wasm.Roundtrip`), and pure in-Lean static type validator
  (`Wasm.Validate`).
- `ConAguaWasm.Compiler`: Formally verified iterative `L → Wasm64` compiler using a dedicated
  16 GiB `memory64` call stack (`memStack`), `call_indirect` trampoline (`fnTrampoline`),
  bottom-DAG direct/trampoline stratification (`directRank`), minimal CFG lowering (`IterCfg`),
  demand-grown zero-tailed multi-memory helpers, in-Wasm read-only guard (`gFrozenRO`), driver
  entrypoints (`ca_start`, `ca_start_c`, `ca_start_a`, `ca_start_ac`, `ca_check_b`), backward
  simulation proofs (`Compiler.IterProof`, `Compiler.DriverProof`, `Compiler.DriverProofCompare`),
  static validation proof (`Compiler.ValidateProof`), and statically bounded O(1) host Wasm
  call-stack depth proof (`Compiler.CallDepthProof`, ≤ 17 nested calls / ≤ 18 host frames).
- `ConAguaWasm.Bridge.CheckerWasm`: Pure-kernel verification that the committed 1,862,910-byte
  iterative Wasm64 `checker.wasm` binary decodes to `checkerModule`
  (`Wasm.decodeModuleBytes checkerWasmBytes = some checkerModule`).
- `ConAguaWasm.Bridge.EndToEnd`: 12 end-to-end soundness, model-existence, no-`False`, and
  verdict theorems for single-file (`ca_start`), compare (`ca_start_c`), and single-file
  parallel (`ca_start_a` + `ca_check_b`), stated directly on `checkerWasmBytes`.
- `ConAguaWasm.Bridge.CompareThreads`: The remaining 4 end-to-end theorems for parallel
  `--compare` (`ca_start_ac` + two-phase `ca_check_b`) completing all 16/16 end-to-end
  theorems, plus the static validation certificates (`checkerModule_valid`, `checkerWasm_valid`)
  and bounded call-depth certificate (`checkerWasm_bounded_call_depth`). Every top-level theorem
  (20 `#guard_msgs` total) is checked to depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

