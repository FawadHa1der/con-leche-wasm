import ConAguaWasm.Wasm.Roundtrip
import ConAguaWasm.Wasm.Validate
import ConAguaWasm.Compiler.DriverProof
import ConAguaWasm.Compiler.DriverProofCompare
import ConAguaWasm.Compiler.ValidateProof
import ConAguaWasm.Bridge.CheckerWasm
import ConAguaWasm.Bridge.EndToEnd
import ConAguaWasm.Bridge.CompareThreads

/-!
# `con-agua-wasm`: Formally Verified Wasm64 Lean 4 Proof Checker

Root umbrella module exporting:
- `ConAguaWasm.Wasm`: Self-contained WebAssembly 3.0 (`memory64` + `multi-memory`) syntax,
  big-step operational semantics, binary encoder, decoder, verified encoder/decoder roundtrip
  (`Wasm.Roundtrip`), and pure in-Lean static type validator (`Wasm.Validate`).
- `ConAguaWasm.Compiler`: Formally verified `L → Wasm64` compiler, demand-grown zero-tailed
  multi-memory helpers, in-Wasm read-only guard (`gFrozenRO`), driver entrypoints (`ca_start`,
  `ca_start_c`, `ca_start_a`, `ca_start_ac`, `ca_check_b`), backward simulation proofs
  (`Compiler.DriverProof`, `Compiler.DriverProofCompare`), and static validation proof
  (`Compiler.ValidateProof`).
- `ConAguaWasm.Bridge.CheckerWasm`: Pure-kernel verification that the committed 1,073,073-byte
  Wasm64 `checker.wasm` binary decodes to `checkerModule`
  (`Wasm.decodeModuleBytes checkerWasmBytes = some checkerModule`).
- `ConAguaWasm.Bridge.EndToEnd`: 12 end-to-end soundness, model-existence, no-`False`, and
  verdict theorems for single-file (`ca_start`), compare (`ca_start_c`), and single-file
  parallel (`ca_start_a` + `ca_check_b`), stated directly on `checkerWasmBytes`.
- `ConAguaWasm.Bridge.CompareThreads`: The remaining 4 end-to-end theorems for parallel
  `--compare` (`ca_start_ac` + two-phase `ca_check_b`) completing all 16/16 end-to-end
  theorems, plus the static validation certificates `checkerModule_valid` and
  `checkerWasm_valid`. Every top-level theorem is `#guard_msgs`-checked to depend strictly
  on `[propext, Classical.choice, Quot.sound]`.
-/

