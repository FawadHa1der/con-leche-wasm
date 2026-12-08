# `con-agua-wasm` Architecture & Formal Verification Design

`con-agua-wasm` compiles the formally verified Lean 4 proof checker [`ConAgua`](https://github.com/leanprover/con-agua) from its structured imperative IR (`L`) directly to a self-contained **WebAssembly 3.0 (multi-memory)** binary (`checker.wasm`), with end-to-end soundness and verdict proofs verified completely inside Lean 4's kernel.

---

## 1. End-to-End Verification Chain & Trusted Computing Base (TCB)

Every one of the 12 top-level theorems in `ConAguaWasm/Bridge/EndToEnd.lean` is stated directly on the committed binary bytes `checkerWasmBytes` (embedded as a kernel literal from `checker.wasm`), looking up exports strictly by their Wasm export names (`"mem_in"`, `"mem_pb"`, `"mem_sol"`, `"mem_out"`, `"mem_buf"`, `"status"`, `"ca_start"`, `"ca_start_c"`, `"ca_start_a"`, `"ca_check_b"`):

```
committed checker.wasm (1,075,945 bytes)
   │  Wasm.decodeModuleBytes checkerWasmBytes = some checkerModule
   │  (proven in Lean's kernel via CheckerWasm.lean + Wasm.Roundtrip)
   ▼
checkerModule : Wasm.Module
   │  DriverProof.lean (ca_start, ca_start_c, ca_start_a, ca_check_b)
   │  + StmtProof / ExprProof / HelpersProof / BinWfProof / DriverInit
   ▼
L.run L.Checker.checkerProgI (abiFuel - 1) "check" [] m
   │  ConAgua.Checker.checkerProgI_refines
   ▼
L.run L.Checker.checkerProg abiFuel "check" [] m
   │  ConAgua.Final.{Twin, TwinPooled, CompareTwinSeq, TwinVerdict}
   ▼
ConLeche.Frontend.parseChunks + ConLeche.checkDeclsPure + ConLeche.IsModel V
```

### Trusted Computing Base
To trust the verdicts of `checker.wasm`, you need only trust:
1. **Lean 4's kernel** (standard axioms `[propext, Classical.choice, Quot.sound]` only — zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, enforced by `#guard_msgs in #print axioms` on every top-level theorem).
2. **`con-leche`'s kernel specification** (`ConLeche.Frontend.parseChunks`, `ConLeche.checkDeclsPure`, `ConLeche.SetTheory`, `ConLeche.IsModel`, `ConLeche.jsonWithTheoremFalse`).
3. **Our WebAssembly 3.0 formal semantics & binary decoder** (`ConAguaWasm/Wasm/{Syntax,Semantics,Decode}.lean`), cross-checked by:
   - verified encoder/decoder roundtrip (`Wasm.Roundtrip`: `decodeModuleBytes (encodeModuleBytes m) = some m`),
   - dual independent validators (`wasm-validate --enable-multi-memory` from `wabt` AND V8's `WebAssembly.validate`),
   - differential testing (`ConAguaWasm/Test/DiffEmit.lean` + `tests/diff_wasm.mjs`) comparing `L.run`, formal `Wasm.invokeExport`, and live Node/V8 execution.
4. **The host Wasm 3.0 engine** (e.g., Node.js V8 or a Wasm 3.0 browser) and the small host harness (`bin/con-agua-wasm.mjs` + `bin/worker.mjs` or `web/checker.mjs`) that copies inputs into `"mem_in"`/`"mem_sol"`/`"mem_pb"`, invokes the exported driver, and reads `"status"` + return value (plus `"mem_out"` → `"mem_buf"` for `--jobs=N`).

---

## 2. Self-Contained WebAssembly 3.0 Formalization (`ConAguaWasm/Wasm/`)

| Module | Role |
|---|---|
| `Wasm/Syntax.lean` | Core Wasm 3.0 AST: `ValType` (`i32`/`i64`), `Val`, `FuncType`, `MemArg` (multi-memory `memIdx` + `align` + `offset`), `Instr` (control, locals, globals, multi-memory loads/stores/size/grow/copy/fill, 32/64-bit integer ALU & signed/unsigned shifts/div/rem/rotations/clz/ctz/popcnt/conversions), `Func`, `MemType` (`min`/`max`), `Global`, `Export`, `DataSeg`, `Module`. |
| `Wasm/Semantics.lean` | Deterministic big-step fuel-indexed operational semantics (`evalInstr`, `evalSeq`, `evalCall`, `instantiate`, `invokeExport`) parameterized by a nondeterministic `GrowOracle : Nat → Nat → Nat → Bool` so all proofs hold regardless of whether `memory.grow` succeeds or fails at runtime. |
| `Wasm/Encode.lean` | Standards-compliant Wasm 3.0 binary encoder: unsigned/signed LEB128 (`encodeULEB`, `encodeSLEB32`, `encodeSLEB64`), multi-memory `memarg` encoding (`align \| 0x40` followed by `memIdx` when `memIdx ≠ 0`), two-byte `0xFC` bulk-memory prefix (`memory.copy` / `memory.fill`), active data segments with explicit `memIdx` (`flag = 0` for memory 0, `flag = 2` for `memIdx > 0`), and all standard sections (Type, Function, Memory, Global, Export, Code, Data). |
| `Wasm/Decode.lean` | Total parser for Wasm 3.0 binary modules (`decodeModuleBytes : ByteArray → Option Module`). |
| `Wasm/Roundtrip.lean` | Complete formal proof of `decodeModuleBytes_encodeModuleBytes : decodeModuleBytes (encodeModuleBytes m) = some m` (zero `sorry`, zero `native_decide`). |

---

## 3. Demand-Grown Zero-Tailed Multi-Memory Model (`Compiler/Layout.lean`, `Helpers.lean`, `Rel.lean`)

### Why Wasm 3.0 Multi-Memory?
`ConAgua`'s `L` IR operates over **205 distinct linear memories** (197 64-bit word arrays including tiered arrays `tier0`/`tier1`, plus 8 byte arrays including `IN`, `PB`, `ROM`, and scratch byte buffers), plus **3 driver-only memories** (`memSol`, `memBuf`, `memSave64` for `--compare` staging, Phase B frozen-buffer handoff, and `hdrHw` save/restore), for **208 total Wasm memories** (`numMems = 208`).

Each `L` array maps to its own isolated Wasm 3.0 linear memory:
- **Hard memory isolation by construction:** out-of-bounds accesses in one `L` array can never alias or corrupt another `L` array, making frame proofs (`Rel.lean`) modular per memory index.
- **Demand-grown zero-tailed representation:** Every non-ROM memory is declared with `min = 0` initial pages and `max = 32768` pages (`capPages = 32768`, i.e., `2 GiB` = `2^28` 64-bit words = `capWords`).
  - **Loads** beyond the currently grown page count (`addr >= memory.size * 65536`) short-circuit and return `0` without growing the memory!
  - **Stores** check bounds (`idx < cap`), check the in-Wasm read-only guard (`gFrozenRO`) on frozen memories, and grow the target memory on demand (`memory.grow`) only up to the touched page (or trap/abort cleanly with `status = 1` if the host declines growth).
  - **Zero-cost reset / instantiation:** Instantiating `checker.wasm` allocates **0 bytes** for all 207 mutable memories (only the small active ROM data segment is initialized), so worker instances spin up in microseconds.

### Static Tier-0 `.ld32t` / `.st32t` on Plain Arrays
`ConAgua`'s `IdTable` (`expr_get`, `expr_put`, `level_get`, `level_put`, `name_get`, `name_put`) emits `.ld32t b (.const 0) i` and `.st32t b (.const 0) i e` on non-tiered 64-bit arrays (`NID`, `LID`, `EID`), relying on `L`'s semantics that tier `0` accesses `↑a` directly. `Compiler/Wf.lean` models this precisely via `tier32Dom`:
- If the tier expression is a static constant `0`, only `tab.dom64 ↑a` is required (dispatched to the dedicated tier-0 helper proofs `evalCall_fnLd32t_t0` / `evalCall_fnSt32t_t0` in `HelpersProof.lean`).
- Otherwise both `tab.dom64 ↑a` and `tab.dom64 (L.tier1 a)` are required.

### Hardware-Free Read-Only Protection for Parallel Phase B (`gFrozenRO`)
In native `ConAgua` (`main.c`), Phase B worker threads map the frozen Phase A arenas read-only with `mprotect(PROT_READ)`. WebAssembly has no `mprotect`, so `con-agua-wasm` enforces the identical invariant **inside the verified Wasm module itself**:
- A mutable global `gFrozenRO : i32` (initially `0`, set to `1` by `ca_check_b` after unpacking `mem_buf` into the frozen arenas) guards every store helper targeting any memory in `cfg.frozenIds` (and `mem_buf`).
- If any compiled function attempts to mutate a frozen arena while `gFrozenRO = 1`, the helper sets `gStatus = 1` and aborts instead of modifying memory.
- This lets `DriverProof.lean` prove unconditionally that every `ca_check_b` call preserves `BufKept B r'` across all frozen arenas, enabling safe reuse of a single isolated worker instance across arbitrarily many jobs `j₁ < j₂ < ...`.

---

## 4. L → Wasm 3.0 Compiler & Verified Drivers (`ConAguaWasm/Compiler/`)

| Module | Summary |
|---|---|
| `Layout.lean` | Index assignments for all 208 memories, 234 globals (`gStatus`, `gErrCode`, `gFuel`, `gFrozenRO`, `gWorkerLoaded`, `gRes 0..7`, plus all `L` globals), 2,244 helper functions, 2,021 compiled user functions, and 7 driver functions (`4,272` functions total). |
| `Helpers.lean` | Verified Wasm runtime helpers: per-memory bounds-checked demand-grown loads/stores (`ld64`, `st64`, `ld32`, `st32`, `ld32t`, `st32t`, `ld8`, `st8`, `ld8Rom`), `memGrowTo`, `memZero`, `memCopy`, `loadBufToMem`, and abort propagation (`gStatus ≠ 0`). |
| `Compile.lean` | Total structural compiler from `L.Expr`, `L.Cond`, `L.Stmt`, and `L.Fn` to Wasm 3.0 bytecode: structured `block`/`loop` compilation of `while`/`if`, fuel decrement on function entry (`gFuel`), exact `L.Err` encoding (`(why <<< 2) \|\| cls`), and multi-return via globals `gRes 0..k`. |
| `Wf.lean` | Decidable syntactic well-formedness predicate `fnWf` / `progWf` checked on every function of `L.Checker.checkerProgI`. |
| `Driver.lean` | Five exported entrypoints (`ca_start`, `ca_start_c`, `ca_start_a`, `ca_start_ac`, `ca_check_b`) plus internal driver subroutines (`ca_run_check`, `ca_zero_owned`) matching native `ConAgua`'s exact multi-pass protocols: sequential single-file (mode `3` → mode `2`), sequential `--compare` (modes `4` → `5` → `6` → `8` → `9`), parallel Phase A (mode `1` / `10` → `mem_out`), and parallel Phase B worker (`mem_buf` unpack once + `gFrozenRO := 1` + per-job zeroing of `parOwnedL` + mode `2`). |
| `Rel.lean`, `HelpersProof.lean`, `ExprProof.lean`, `StmtProof.lean`, `BinWfProof.lean`, `DriverInit.lean`, `DriverProof.lean` | Full backward simulation proof: any terminating Wasm execution of an exported driver returning `status = 0` or `status = 2` corresponds to an exact sequence of `L.run L.Checker.checkerProgI (abiFuel - 1) "check"` executions with matching return values, error codes, and frozen buffer contents. |

---

## 5. Kernel-Checked Binary Verification (`ConAguaWasm/Bridge/`)

A key design goal was **zero `native_decide`** and **zero runtime trust** between the Lean AST `checkerModule` and the committed file `checker.wasm` on disk.

### How Lean's Kernel Verifies a 1.07 MB Binary Without `native_decide`
Reducing `Wasm.encodeModuleBytes checkerModule = checkerWasmBytes` as a single monolithic term would exceed memory/recursion limits. Instead, `ConAguaWasm/Bridge/` splits the verification cleanly into independent, parallelizable kernel-checked lemmas:

1. **`CheckerWasmFile.lean`** (`include_wasm_file`): A compile-time Lean macro (`Bridge/Meta.lean`) reads `checker.wasm` at elaboration time and emits:
   - `checkerWasmBytes : ByteArray` (pure kernel literal bytes),
   - exact structural slice definitions (`checkerWasmHdr`, `checkerWasmHelpers0..70`, `checkerWasmUser0..17`, `checkerWasmDrivers`, `checkerWasmDataHdr`, `checkerWasmRom`),
   - a pure-kernel proof `checkerWasmBytes_decomp` showing `checkerWasmBytes` is the exact concatenation of those slices.
2. **`CheckerWfPart0..3.lean` + `CheckerWf.lean`**: Proves `progWf checkerTab checkerFnTree checkerProgI = true` across all 2,021 functions in 4 parallel shards via `WfSplit.lean`.
3. **`CheckerWasmHeader.lean`**: Proves in Lean's kernel that the header, all 2,244 helpers (chunked in 32-helper slices `h0..h70`), all 7 drivers, the data section header, and the ROM data segment match `Wasm.encodeModuleBytes checkerModule` byte-for-byte.
4. **`CheckerWasmPart0..17.lean`**: Proves in Lean's kernel that each shard of ~113 compiled user functions encodes byte-for-byte identically to `checkerWasmUser0..17`.
5. **`CheckerWasm.lean`**: Reassembles all shards via `EncodeSplit.lean` to prove:
   ```lean
   theorem checkerWasm_eq : checkerWasmBytes = Wasm.encodeModuleBytes checkerModule
   theorem checkerWasm_decode : Wasm.decodeModuleBytes checkerWasmBytes = some checkerModule
   ```
   Both checked purely in Lean's kernel with axioms strictly `[propext, Classical.choice, Quot.sound]`.
6. **`EndToEnd.lean`**: Composes `checkerWasm_decode`, `DriverProof.lean`, `checkerProgI_refines`, and `ConAgua.Final.*` to prove all **12 end-to-end soundness and verdict theorems** directly on `checkerWasmBytes`.

---

## 6. Host Harnesses (`bin/`, `web/`)

- **Node.js CLI (`bin/con-agua-wasm.mjs` + `bin/worker.mjs`)**: Zero external npm dependencies; CLI flags and exit codes (`0` accept, `1` rejected, `2` declined, `3` error/exhausted) match `ConAgua/main.c`. In `--jobs=N` (`N > 1`) mode, Phase A runs `ca_start_a` (or `ca_start_ac` for `--compare`), extracts the frozen buffer from `mem_out` with demand-grown zero-tailed extension, and dispatches isolated `worker_threads` that share a single `SharedArrayBuffer` atomic job counter (strictly monotonic per worker) and report the smallest failing job index `j` on abort.
- **Browser Checker (`web/index.html` + `web/checker.mjs`)**: Pure client-side Wasm 3.0 checker supporting drag-and-drop / file picker / pasted NDJSON, transparent `.gz` decompression via `DecompressionStream`, single-file (`ca_start`) and `--compare` (`ca_start_c`) modes, and live SHA-256 verification of `checker.wasm` via Web Crypto API.
