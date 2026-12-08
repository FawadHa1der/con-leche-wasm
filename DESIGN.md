# `con-agua-wasm` Architecture & Formal Verification Design

`con-agua-wasm` compiles the formally verified Lean 4 proof checker [`ConAgua`](https://github.com/leanprover/con-agua) from its structured imperative IR (`L`) directly to a self-contained **Wasm64 (WebAssembly 3.0 `memory64` + `multi-memory`)** binary (`checker.wasm`), with end-to-end soundness and verdict proofs verified completely inside Lean 4's kernel.

---

## 1. End-to-End Verification Chain & Trusted Computing Base (TCB)

Every one of the 12 top-level theorems in `ConAguaWasm/Bridge/EndToEnd.lean` is stated directly on the committed Wasm64 binary bytes `checkerWasmBytes` (embedded as a kernel literal from `checker.wasm`), looking up exports strictly by their Wasm export names (`"mem_in"`, `"mem_pb"`, `"mem_sol"`, `"mem_out"`, `"mem_buf"`, `"status"`, `"ca_start"`, `"ca_start_c"`, `"ca_start_a"`, `"ca_check_b"`):

```
committed Wasm64 checker.wasm (1,073,073 bytes; 208 memory64 memories)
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
3. **Our WebAssembly 3.0 (`memory32` + `memory64` + `multi-memory`) formal semantics & binary decoder** (`ConAguaWasm/Wasm/{Syntax,Semantics,Decode}.lean`), cross-checked by:
   - verified encoder/decoder roundtrip (`Wasm.Roundtrip`: `decodeModuleBytes (encodeModuleBytes m) = some m`),
   - dual independent validators (`wasm-validate --enable-memory64 --enable-multi-memory` from `wabt` AND V8's `WebAssembly.validate`),
   - binary Section `0x05`/`0x0B` verification confirming all 208 memories have flag `0x05` (`memory64` with max) and the active ROM data segment uses `i64.const 0; end` (`0x42 0x00 0x0B`),
   - differential testing (`ConAguaWasm/Test/DiffEmit.lean` + `tests/diff_wasm.mjs`) comparing `L.run`, formal `Wasm.invokeExport`, and live Node/V8 execution on a Wasm64 multi-memory module.
4. **The host Wasm64 engine** (e.g., Node.js ≥ 22 V8 or a Wasm64 browser) and the small host harness (`bin/con-agua-wasm.mjs` + `bin/worker.mjs` or `web/checker.mjs`) that copies inputs into `"mem_in"`/`"mem_sol"`/`"mem_pb"`, invokes the exported driver, and reads `"status"` + return value (plus `"mem_out"` → `"mem_buf"` for `--jobs=N`).

---

## 2. Self-Contained WebAssembly 3.0 (Wasm64 + Multi-Memory) Formalization (`ConAguaWasm/Wasm/`)

| Module | Role |
|---|---|
| `Wasm/Syntax.lean` | Core Wasm 3.0 AST supporting both `memory32` and `memory64` (`is64 : Bool` on `Limits`, `DataSeg`, and `MemInst`): `ValType` (`i32`/`i64`), `Val`, `FuncType`, `MemArg` (multi-memory `memIdx` + `align` + 64-bit `offset`), `Instr` (control, locals, globals, multi-memory loads/stores/size/grow/copy/fill, 32/64-bit integer ALU & signed/unsigned shifts/div/rem/rotations/clz/ctz/popcnt/conversions), `Func`, `Limits` (`min`/`max`/`is64`), `Global`, `Export`, `DataSeg` (`memIdx`/`is64`/`offset`/`init`), `Module`. |
| `Wasm/Semantics.lean` | Deterministic big-step fuel-indexed operational semantics (`evalInstr`, `evalSeq`, `evalCall`, `instantiate`, `invokeExport`) parameterized by `GrowOracle : Nat → Nat → Nat → Bool`. Memory address/size/grow operations dispatch on `mem.is64`: `memory32` uses `Val.i32` (`maxPages32 = 65536`, OOM sentinel `0xFFFFFFFF`), while `memory64` uses native `Val.i64` (`maxPages64 = 2^48`, OOM sentinel `0xFFFFFFFFFFFFFFFF`), and `memory.copy` handles arbitrary 32/64-bit source/dest combinations via `memAddrNat` (for `n`, `i64` if either memory is 64-bit). |
| `Wasm/Encode.lean` | Standards-compliant Wasm 3.0 binary encoder: `encodeULEB` / `encodeSLEB32` / `encodeSLEB64`, `Limits` flags (`0x00`/`0x01` for `memory32`, `0x04`/`0x05` for `memory64`, with 64-bit ULEB128 limits), multi-memory `memarg` encoding (`align \| 0x40` followed by `memIdx` when `memIdx ≠ 0`, 64-bit ULEB128 offset), two-byte `0xFC` bulk-memory prefix (`memory.copy` / `memory.fill`), active data segments with `i32.const` (`0x41`) or `i64.const` (`0x42`) offset expressions according to `is64`, and all standard sections. |
| `Wasm/Decode.lean` | Total parser for Wasm 3.0 (`memory32` + `memory64` + `multi-memory`) binary modules (`decodeModuleBytes : ByteArray → Option Module`). |
| `Wasm/Roundtrip.lean` | Complete formal proof of `decodeModuleBytes_encodeModuleBytes : decodeModuleBytes (encodeModuleBytes m) = some m` covering both `is64 = false` and `is64 = true` (zero `sorry`, zero `native_decide`). |

---

## 3. Demand-Grown Zero-Tailed Wasm64 Multi-Memory Model (`Compiler/Layout.lean`, `Helpers.lean`, `Rel.lean`)

### Why Wasm64 (`memory64` + `multi-memory`)?
`ConAgua`'s `L` IR operates over **205 distinct linear memories** (197 64-bit word arrays including tiered arrays `tier0`/`tier1`, plus 8 byte arrays including `IN`, `PB`, `ROM`, and scratch byte buffers), plus **3 driver-only memories** (`memSol`, `memBuf`, `memSave64` for `--compare` staging, Phase B frozen-buffer handoff, and `hdrHw` save/restore), for **208 total Wasm64 linear memories** (`numMems = 208`).

Each `L` array maps to its own isolated Wasm64 (`is64 := true`, limits flag `0x05`) linear memory:
- **Native 64-bit addressing (smaller and cleaner bytecode):** `L` indices and lengths are natively 64-bit (`UInt64`). In Wasm64, `i64` byte offsets, page counts, and `memory.size`/`memory.grow` values flow directly into memory instructions with **zero `i32.wrap_i64` / `i64.extend_i32_u` conversions**, shrinking `checker.wasm` from `1,075,945` bytes (Wasm32) to **`1,073,073` bytes** (2,872 bytes smaller).
- **8× expanded per-memory capacity (`16 GiB` per memory):** Every non-ROM memory is declared with `is64 = true`, `min = 0` initial pages, and `max = 262,144` pages (`capPages = 262144`, i.e., **16 GiB** = `2^31` 64-bit words = `capWords` = `2^34` bytes = `maxByteLen`, the maximum `memory64` limit accepted by V8), eliminating Wasm32's 2–4 GiB per-arena ceiling.
- **Hard memory isolation by construction:** out-of-bounds accesses in one `L` array can never alias or corrupt another `L` array, making frame proofs (`Rel.lean`) modular per memory index.
- **Demand-grown zero-tailed representation:**
  - **Loads** beyond the currently grown page count (`idx >= memory.size << 13` for words, `idx >= memory.size << 16` for bytes) short-circuit and return `0` without growing the memory.
  - **Stores** check bounds (`idx < cap`), check the in-Wasm read-only guard (`gFrozenRO`) on frozen memories, and grow the target memory on demand (`memory.grow` returning `0xFFFFFFFFFFFFFFFF` on OOM) only up to the touched page (or trap/abort cleanly with `status = 1` if the host declines growth).
  - **Zero-cost reset / instantiation:** Instantiating `checker.wasm` allocates **0 bytes** for all 207 mutable memories (only the small active ROM data segment with `i64.const 0` offset is initialized), so worker instances spin up in microseconds.

### Static Tier-0 `.ld32t` / `.st32t` on Plain Arrays
`ConAgua`'s `IdTable` (`expr_get`, `expr_put`, `level_get`, `level_put`, `name_get`, `name_put`) emits `.ld32t b (.const 0) i` and `.st32t b (.const 0) i e` on non-tiered 64-bit arrays (`NID`, `LID`, `EID`), relying on `L`'s semantics that tier `0` accesses `↑a` directly. `Compiler/Wf.lean` models this precisely via `tier32Dom`:
- If the tier expression is a static constant `0`, only `tab.dom64 ↑a` is required (dispatched to the dedicated tier-0 helper proofs `evalCall_fnLd32t_t0` / `evalCall_fnSt32t_t0` in `HelpersProof.lean`).
- Otherwise both `tab.dom64 ↑a` and `tab.dom64 (L.tier1 a)` are required.

### Hardware-Free Read-Only Protection for Parallel Phase B (`gFrozenRO`)
In native `ConAgua` (`main.c`), Phase B worker threads map the frozen Phase A arenas read-only with `mprotect(PROT_READ)`. WebAssembly has no `mprotect`, so `con-agua-wasm` enforces the identical invariant **inside the verified Wasm64 module itself**:
- A mutable global `gFrozenRO : i32` (initially `0`, set to `1` by `ca_check_b` after unpacking `mem_buf` into the frozen arenas) guards every store helper targeting any memory in `cfg.frozenIds` (and `mem_buf`).
- If any compiled function attempts to mutate a frozen arena while `gFrozenRO = 1`, the helper sets `gStatus = 1` and aborts instead of modifying memory.
- This lets `DriverProof.lean` prove unconditionally that every `ca_check_b` call preserves `BufKept B r'` across all frozen arenas, enabling safe reuse of a single isolated worker instance across arbitrarily many jobs `j₁ < j₂ < ...`.

---

## 4. L → Wasm64 Compiler & Verified Drivers (`ConAguaWasm/Compiler/`)

| Module | Summary |
|---|---|
| `Layout.lean` | Index assignments for all 208 `memory64` memories (`capPages = 262144`, `capWords = 2^31`, `maxByteLen = 2^34`), 234 globals (`gStatus`, `gErrCode`, `gFuel`, `gFrozenRO`, `gWorkerLoaded`, `gRes 0..7`, plus all `L` globals), 2,244 helper functions, 2,021 compiled user functions, and 7 driver functions (`4,272` functions total). |
| `Helpers.lean` | Verified Wasm64 runtime helpers: per-memory bounds-checked demand-grown loads/stores using native `i64` addressing and `i64` `memory.size`/`memory.grow` (`ld64`, `st64`, `ld32`, `st32`, `ld32t`, `st32t`, `ld8`, `st8`, `ld8Rom`), `emitGrowToWord`, `memZero`, `memCopy`, `loadBufToMem`, and abort propagation (`gStatus ≠ 0`). |
| `Compile.lean` | Total structural compiler from `L.Expr`, `L.Cond`, `L.Stmt`, and `L.Fn` to Wasm64 bytecode: structured `block`/`loop` compilation of `while`/`if`, fuel decrement on function entry (`gFuel`), exact `L.Err` encoding (`(why <<< 2) \|\| cls`), and multi-return via globals `gRes 0..k`. |
| `Wf.lean` | Decidable syntactic well-formedness predicate `fnWf` / `progWf` checked on every function of `L.Checker.checkerProgI`. |
| `Driver.lean` | Five exported entrypoints (`ca_start`, `ca_start_c`, `ca_start_a`, `ca_start_ac`, `ca_check_b`) plus internal driver subroutines (`ca_run_check`, `ca_zero_owned`) matching native `ConAgua`'s exact multi-pass protocols: sequential single-file (mode `3` → mode `2`), sequential `--compare` (modes `4` → `5` → `6` → `8` → `9`), parallel Phase A (mode `1` / `10` → `mem_out`), and parallel Phase B worker (`mem_buf` unpack once + `gFrozenRO := 1` + per-job zeroing of `parOwnedL` + mode `2`), all operating over native Wasm64 memories with active `i64.const 0` ROM initialization. |
| `Rel.lean`, `HelpersProof.lean`, `ExprProof.lean`, `StmtProof.lean`, `BinWfProof.lean`, `DriverInit.lean`, `DriverProof.lean` | Full backward simulation proof: any terminating Wasm64 execution of an exported driver returning `status = 0` or `status = 2` corresponds to an exact sequence of `L.run L.Checker.checkerProgI (abiFuel - 1) "check"` executions with matching return values, error codes, and frozen buffer contents. |

---

## 5. Kernel-Checked Binary Verification (`ConAguaWasm/Bridge/`)

A key design goal was **zero `native_decide`** and **zero runtime trust** between the Lean AST `checkerModule` and the committed Wasm64 file `checker.wasm` on disk.

### How Lean's Kernel Verifies a 1.07 MB Wasm64 Binary Without `native_decide`
Reducing `Wasm.encodeModuleBytes checkerModule = checkerWasmBytes` as a single monolithic term would exceed memory/recursion limits. Instead, `ConAguaWasm/Bridge/` splits the verification cleanly into independent, parallelizable kernel-checked lemmas:

1. **`CheckerWasmFile.lean`** (`include_wasm_file`): A compile-time Lean macro (`Bridge/Meta.lean`) reads `checker.wasm` (`1,073,073` bytes) at elaboration time, checks its Wasm64 section structure (including `0x42 0x00 0x0B` `i64.const 0; end` in Section 11), and emits:
   - `checkerWasmBytes : ByteArray` (pure kernel literal bytes),
   - exact structural slice definitions (`checkerWasm.hdr`, `checkerWasm.helpers`, `checkerWasm.part0..17`, `checkerWasm.drivers`, `checkerWasm.dataHdr`, `checkerWasm.rom`),
   - a pure-kernel proof showing `checkerWasmList` is the exact concatenation of those slices.
2. **`CheckerWfPart0..3.lean` + `CheckerWf.lean`**: Proves `progWf checkerTab checkerFnTree checkerProgI = true` across all 2,021 functions in 4 parallel shards via `WfSplit.lean`.
3. **`CheckerWasmHeader.lean`**: Proves in Lean's kernel that the Wasm64 header (all 208 `memory64` `0x05` limits), all 2,244 Wasm64 helpers, all 7 Wasm64 drivers, the Wasm64 data section header (`i64.const 0`), and the ROM data segment match `Wasm.encodeModule checkerModule` byte-for-byte.
4. **`CheckerWasmPart0..17.lean`**: Proves in Lean's kernel that each shard of ~113 compiled user functions encodes byte-for-byte identically to `checkerWasm.part0..17`.
5. **`CheckerWasm.lean`**: Reassembles all shards via `EncodeSplit.lean` to prove:
   ```lean
   theorem checkerWasmBytes_eq : checkerWasmBytes = Wasm.encodeModuleBytes checkerModule
   theorem checkerWasm_decode : Wasm.decodeModuleBytes checkerWasmBytes = some checkerModule
   ```
   Both checked purely in Lean's kernel with axioms strictly `[propext, Classical.choice, Quot.sound]`.
6. **`EndToEnd.lean`**: Composes `checkerWasm_decode`, `DriverProof.lean`, `checkerProgI_refines`, and `ConAgua.Final.*` to prove all **12 end-to-end soundness and verdict theorems** directly on `checkerWasmBytes`.

---

## 6. Host Harnesses (`bin/`, `web/`)

- **Node.js CLI (`bin/con-agua-wasm.mjs` + `bin/worker.mjs`)**: Zero external npm dependencies; CLI flags and exit codes (`0` accept, `1` rejected, `2` declined, `3` error/exhausted) match `ConAgua/main.c`. Handles JS `WebAssembly.Memory.prototype.grow` across both Wasm 3.0 `BigInt` signatures and V8 12.4 `Number` signatures via `growMem(mem, delta)`, with `CAP_WORDS = 1n << 31n`. In `--jobs=N` (`N > 1`) mode, Phase A runs `ca_start_a` (or `ca_start_ac` for `--compare`), extracts the frozen buffer from `mem_out` with demand-grown zero-tailed extension, and dispatches isolated `worker_threads` that share a single `SharedArrayBuffer` atomic job counter (strictly monotonic per worker) and report the smallest failing job index `j` on abort.
- **Browser Checker (`web/index.html` + `web/checker.mjs`)**: Pure client-side Wasm64 checker supporting drag-and-drop / file picker / pasted NDJSON, transparent `.gz` decompression via `DecompressionStream`, single-file (`ca_start`) and `--compare` (`ca_start_c`) modes, `BigInt`/`Number`-compatible `memory64` `growMem`, and live SHA-256 verification of `checker.wasm` via Web Crypto API.
