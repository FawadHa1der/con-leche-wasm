import ConAguaWasm.Wasm.Roundtrip
import ConAguaWasm.Compiler.DriverProof
import ConAguaWasm.Bridge.CheckerWasm
import ConAguaWasm.Bridge.EndToEnd

/-!
# `con-agua-wasm`: Formally Verified WebAssembly 3.0 Lean 4 Proof Checker

Root umbrella module exporting:
- `ConAguaWasm.Wasm`: Self-contained WebAssembly 3.0 (multi-memory) syntax, big-step operational
  semantics, binary encoder, decoder, and verified encoder/decoder roundtrip (`Wasm.Roundtrip`).
- `ConAguaWasm.Compiler`: Formally verified `L → Wasm 3.0` compiler, demand-grown zero-tailed
  multi-memory helpers, in-Wasm read-only guard (`gFrozenRO`), driver entrypoints (`ca_start`,
  `ca_start_c`, `ca_start_a`, `ca_start_ac`, `ca_check_b`), and backward simulation proofs
  (`Compiler.DriverProof`).
- `ConAguaWasm.Bridge.CheckerWasm`: Pure-kernel verification that the committed 1,075,945-byte
  `checker.wasm` binary decodes to `checkerModule` (`Wasm.decodeModuleBytes checkerWasmBytes = some checkerModule`).
- `ConAguaWasm.Bridge.EndToEnd`: All 12 end-to-end soundness, model-existence, no-`False`, and
  verdict theorems stated directly on `checkerWasmBytes`, each verified with axioms strictly
  `[propext, Classical.choice, Quot.sound]`.
-/
