# `con-agua-wasm` Architecture & Formal Verification Design

`con-agua-wasm` compiles the formally verified Lean 4 proof checker [`ConAgua`](https://github.com/leanprover/con-agua) from its structured imperative IR (`L`) directly to a self-contained, **provably iterative Wasm64 (WebAssembly 3.0 `memory64` + `multi-memory` + `call_indirect` trampoline)** binary (`checker.wasm`), with end-to-end soundness, verdict, static-validation, and O(1) bounded host call-stack depth proofs verified completely inside Lean 4's kernel.

---

## 1. End-to-End Verification Chain & Trusted Computing Base (TCB)

All **16 end-to-end soundness and verdict theorems** (`ConAguaWasm/Bridge/EndToEnd.lean` + `ConAguaWasm/Bridge/CompareThreads.lean`), the **in-Lean static validation theorem** (`checkerWasm_valid`), and the **statically bounded O(1) call-depth theorem** (`checkerWasm_bounded_call_depth`) are stated directly on the committed Wasm64 binary bytes `checkerWasmBytes` (embedded as a kernel literal from `checker.wasm`), looking up exports strictly by their Wasm export names (`"mem_in"`, `"mem_pb"`, `"mem_sol"`, `"mem_out"`, `"mem_buf"`, `"status"`, `"ca_start"`, `"ca_start_c"`, `"ca_start_a"`, `"ca_start_ac"`, `"ca_check_b"`):

```mermaid
flowchart TD
  BIN["Committed checker.wasm (1,862,910 B, 209 memory64 memories, 1 table, 4,274 fns)"]
  DEC["CheckerWasm.lean + Wasm.Roundtrip\nWasm.decodeModuleBytes checkerWasmBytes = some checkerModule"]
  VAL["Wasm.Validate + ValidateProof.lean + CallDepthProof.lean\nvalidateModule checkerModule = true & HasMaxCallDepth ≤ 17"]
  MOD["checkerModule : Wasm.Module"]
  DRV["DriverProof.lean + DriverProofCompare.lean\nca_start, ca_start_c, ca_start_a, ca_start_ac, ca_check_b\n+ IterProof / IterFrame / StmtProof / ExprProof / HelpersProof / BinWfProof / DriverInit"]
  LIR["L.run L.Checker.checkerProgI (abiFuel - 1) check"]
  REF["ConAgua.Checker.checkerProgI_refines\nL.run L.Checker.checkerProg abiFuel check"]
  FIN["ConAgua.Final.{Twin, TwinPooled, CompareTwinSeq, CompareTwinThr, TwinVerdict}"]
  SPEC["ConLeche.Frontend.parseChunks + ConLeche.checkDeclsPure\n+ ConLeche.IsModel V + no False theorem"]

  BIN --> DEC --> MOD
  MOD --> VAL
  MOD --> DRV --> LIR --> REF --> FIN --> SPEC
```

### Trusted Computing Base
To trust the verdicts of `checker.wasm`, you need only trust:
1. **Lean 4's kernel** (standard axioms `[propext, Classical.choice, Quot.sound]` only — zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, enforced by `#guard_msgs in #print axioms` on all 20 top-level theorems).
2. **`con-leche`'s kernel specification** (`ConLeche.Frontend.parseChunks`, `ConLeche.checkDeclsPure`, `ConLeche.SetTheory`, `ConLeche.IsModel`, `ConLeche.jsonWithTheoremFalse`).
3. **Our WebAssembly 3.0 (`memory32` + `memory64` + `multi-memory` + `funcref` table / `call_indirect`) formal semantics & binary decoder** (`ConAguaWasm/Wasm/{Syntax,Semantics,Decode}.lean`, 2,408 LOC), cross-checked by:
   - the **official W3C WebAssembly 3.0 spec test suite** (`ConAguaWasm/Test/SpecRunner.lean` + `scripts/run-w3c-spec-tests.py`): **6,882 / 6,882 PASS** (`0` failures across all 164 `.wast` core / `multi-memory` / `memory64` files covering **63 / 63 instructions**, including `711/711` `assert_malformed`, `102/102` `assert_invalid`, `21/21` `assert_uninstantiable`, `5,124/5,124` `assert_return`, `537/537` `assert_trap`, `11/11` `assert_exhaustion`; `1,634/1,634` unmodified Tier A),
   - a **mechanical W3C SpecTec cross-check** (`scripts/crosscheck-spectec.py` against `WebAssembly/spec/specification/wasm-3.0/*.spectec`): **63 / 63 exact matches** across opcodes, binary format rules (`5.1`–`5.4`), validation rules, and execution rules (`0` mismatches),
   - verified encoder/decoder roundtrip (`Wasm.Roundtrip`: `decodeModuleBytes (encodeModuleBytes m) = some m`),
   - in-Lean Wasm 3.0 static type/limit/mutability/export/table/elem/data/alignment validator (`Wasm.Validate` + `ValidateProof.lean`: `validateModule checkerModule = true`),
   - dual independent external validators (`wasm-validate --enable-memory64 --enable-multi-memory` from `wabt` AND V8's `WebAssembly.validate`),
   - binary Section `0x04`/`0x05`/`0x09`/`0x0B` verification confirming all 209 memories have flag `0x05` (`memory64` with max), 1 `funcref` table, 1 active elem segment, and active ROM data segment with `i64.const 0; end` (`0x42 0x00 0x0B`),
   - differential testing (`ConAguaWasm/Test/DiffEmit.lean` + `tests/diff_wasm.mjs`) comparing `L.run`, formal `Wasm.invokeExport`, and live Node/V8 execution (25/25 cases including self/mutual recursion + 5/5 V8 main-thread recursion stress tests at depth 50,000–100,001).
4. **The host Wasm64 engine** (e.g., Node.js ≥ 22 V8 or a Wasm64 browser) and the small host harness (`bin/con-agua-wasm.mjs` + `bin/io.mjs` + `bin/worker.mjs` or `web/checker.mjs` + `web/worker.mjs`) that copies inputs into `"mem_in"`/`"mem_sol"`/`"mem_pb"`, invokes the exported driver, and reads `"status"` + return value (plus `"mem_out"` → `"mem_buf"` for `--jobs=N`).

---

## 2. Self-Contained WebAssembly 3.0 (Wasm64 + Multi-Memory + Table) Formalization (`ConAguaWasm/Wasm/`)

| Module | Role |
|---|---|
| `Wasm/Syntax.lean` | Core Wasm 3.0 AST supporting `memory32`, `memory64` (`is64 : Bool` on `Limits`, `DataSeg`, and `MemInst`), `multi-memory`, `funcref` `TableType`, active `ElemSeg`, and the exact 63-instruction `Instr` subset (`unreachable`, `nop`, `block`, `loop`, `if_`, `br`, `br_if`, `ret`, `call`, `call_indirect`, `drop`, `local_{get,set,tee}`, `global_{get,set}`, `i64_load`, `i32_load8_u`, `i64_load8_u`, `i64_load32_u`, `i64_store`, `i32_store8`, `i64_store8`, `i64_store32`, `memory_size`, `memory_grow`, `i32_const`, `i64_const`, `i32_{eqz,eq,ne,lt_u,gt_u,le_u,ge_u,add,sub,mul,and,or,shl,shr_u}`, `i64_{eqz,eq,ne,lt_s,lt_u,gt_s,gt_u,le_s,le_u,ge_s,ge_u,add,sub,mul,and,or,xor,shl,shr_u}`, `i32_wrap_i64`, `i64_extend_i32_u`). |
| `Wasm/Semantics.lean` | Deterministic big-step fuel-indexed operational semantics (`evalInstr`, `evalSeq`, `evalCall`, `instantiate`, `invokeExport`) parameterized by `GrowOracle : Nat → Nat → Nat → Bool`. Memory address/size/grow operations dispatch on `mem.is64` (`memory32` `i32`, `maxPages32 = 65536`; `memory64` `i64`, `maxPages64 = 2^48`). `call_indirect` pops `i32` table index, checks table bounds, null-ref trap, and dynamic `typeIdx` match before dispatching. |
| `Wasm/Validate.lean` | Complete WebAssembly 3.0 (`memory32` + `memory64` + `multi-memory` + `funcref` table/elem + `call_indirect`) static type, limits, global mutability, export uniqueness/bounds, table/elem/data addressing, natural alignment, and polymorphic unreachable stack validator (`validateModule : Module → Bool`). |
| `Wasm/Encode.lean` | Standards-compliant Wasm 3.0 binary encoder: `encodeULEB` / `encodeSLEB32` / `encodeSLEB64`, `Limits` flags (`0x00`/`0x01`/`0x04`/`0x05`), Section `0x04` (`Table`), Section `0x09` (`Elem`), multi-memory `memarg` encoding (`align \| 0x40` + `memIdx`), `call_indirect` (`0x11` + `typeIdx` + `tableIdx`), active `i32.const`/`i64.const` data segments, and all standard sections. |
| `Wasm/Decode.lean` | Total parser for Wasm 3.0 binary modules (`decodeModuleBytes : ByteArray → Option Module`), matching W3C SpecTec `5.1`–`5.4` (LEB128 byte-length bounds `5`/`10`, Section `0x04`/`0x09`, active elem modes `0`/`2`, `< 2^32` total locals guard). |
| `Wasm/Roundtrip.lean` | Complete formal proof of `decodeModuleBytes_encodeModuleBytes : decodeModuleBytes (encodeModuleBytes m) = some m` covering `memory32`, `memory64`, `table`, `elem`, and all 63 instructions (zero `sorry`, zero `native_decide`). |

### 2.1 Bespoke vs. Established Wasm Semantics, `WasmCert-Coq`, and the Future Community Lean 4 Upgrade Path

#### What “Wasm Semantics” Means Here
Lean’s kernel cannot directly observe a browser or Node.js/V8 executing `checker.wasm`. Instead, our end-to-end soundness theorems are proved **relative to a mathematical rulebook of WebAssembly written inside Lean**:
- **`Wasm/Decode.lean`** defines how raw `.wasm` bytes parse into a `Wasm.Module`,
- **`Wasm/Validate.lean`** defines static well-typedness and index/limit checks, and
- **`Wasm/Semantics.lean`** defines what every instruction does to the operand stack, locals, globals, tables, and linear memories (including wraparound arithmetic mod `2^32`/`2^64`, unbounded effective-address bounds checks with `TRAP`, little-endian byte loads/stores, structured `block`/`loop`/`br` unwinding, dynamic `call_indirect` table dispatch, and nondeterministic `memory.grow` modeled via `∀ oracle : GrowOracle`).

Because Lean only checks that our proofs obey *our* rulebook, any discrepancy between our rulebook and the W3C WebAssembly 3.0 standard would be a specification bug in the TCB. We mitigate this by keeping our subset compact (63 instructions, 2,408 LOC), cross-checking all 63 instructions against **W3C SpecTec** (`0` mismatches), and executing **6,882 official W3C WebAssembly 3.0 spec tests** directly through our compiled Lean TCB (`6,882 / 6,882 PASS`, `0` failures).

#### Why Not Import `WasmCert-Coq` (`WasmCert-Rocq`) Directly — and Its Trust Assumptions
`WasmCert-Coq` (now `WasmCert-Rocq`) and `WasmCert-Isabelle` are the most widely audited mechanized WebAssembly specifications, alongside the W3C’s own **SpecTec** DSL. However, `WasmCert-Coq` cannot simply be imported into `con-agua-wasm` today for two concrete reasons:
1. **Different proof assistant and logic:** `ConAgua` and `ConLeche` are mechanized in **Lean 4**, whereas `WasmCert-Coq` is mechanized in **Rocq (Coq)** (a separate kernel and type theory).
2. **Missing Wasm 3.0 `memory64` + `multi-memory` support:** `WasmCert-Coq` currently formalizes Wasm 2.0 (+ GC subtyping / tail-call), not Wasm 3.0’s `memory64` and `multi-memory` features required by `checker.wasm`’s 209 64-bit linear memories.

Attempting to bridge `WasmCert-Coq` anyway would introduce significant **additional trust assumptions** rather than shrinking the TCB:
- **Manual Rocq → Lean 4 port:** Hand-translating `WasmCert-Coq` into Lean 4 and manually adding `memory64`/`multi-memory` does not eliminate human translation trust — you would still trust the unverified port and the hand-written Wasm 3.0 extensions, just as you audit `ConAguaWasm/Wasm/` today.
- **Cross-prover split or proof translation (Lean 4 ↔ Rocq):** Proving the Wasm compiler in Rocq against `WasmCert-Coq` while keeping `ConAgua`/`ConLeche` in Lean 4 (or translating terms via a logical framework) **expands** the TCB to include:
  1. **Both** the Lean 4 kernel **and** the Rocq kernel,
  2. An unverified **cross-prover glue seam or translator** asserting that Lean’s `L.Checker.checkerProgI` / `checker.wasm` bytes and Rocq’s definitions mean the exact same object,
  3. Joint consistency of Lean’s classical/quotient axioms (`propext`, `Classical.choice`, `Quot.sound`) combined with Rocq’s logic, plus any unverified `memory64`/`multi-memory` extension added to `WasmCert-Coq`.

#### Drop-In Upgrade Path Once a Community-Approved Lean 4 Wasm 3.0 Semantics Exists
Native Lean 4 WebAssembly 3.0 formalizations (e.g., emerging academic Lean 4 mechanizations such as WasmPi and Talos, or a future official W3C SpecTec → Lean 4 backend) are under active development. Once a stable, community-approved Lean 4 WebAssembly 3.0 library (with `memory64`, `multi-memory`, `call_indirect`, and binary decoding) is available, **`con-agua-wasm` can adopt it without rewriting any compiler or driver proofs** via a single refinement bridge module inside Lean 4:
1. **AST embedding & decoder agreement:** Map our 63-instruction `Wasm.Module` into `StdWasm.Module` (`embed`) and prove that `StdWasm.decode checkerWasmBytes = some (embed checkerModule)`.
2. **63-instruction execution refinement:** Prove that any accepting execution of `embed checkerModule` under `StdWasm`’s operational semantics implies there exist `fuel` and `oracle : GrowOracle` such that `Wasm.invokeExport checkerModule oracle fuel` reaches the identical accepting outcome.

Composing that single Lean 4 bridge theorem with `Bridge/EndToEnd.lean` and `Bridge/CompareThreads.lean` immediately restates all 16 end-to-end soundness theorems directly against the community-approved Lean 4 Wasm 3.0 semantics—while keeping **only Lean 4’s single kernel** in the TCB.

---

## 3. Demand-Grown Zero-Tailed Wasm64 Multi-Memory Model (`Compiler/Layout.lean`, `Helpers.lean`, `Rel.lean`)

### Why Wasm64 (`memory64` + `multi-memory`)?
`ConAgua`'s `L` IR operates over **205 distinct linear memories** (197 64-bit word arrays including tiered arrays `tier0`/`tier1`, plus 8 byte arrays including `IN`, `PB`, `ROM`, and scratch byte buffers), plus **4 compiler/driver memories** (`memSol`, `memBuf`, `memSave64` for `--compare` staging, Phase B frozen-buffer handoff, and `hdrHw` save/restore, plus **`memStack`** for the iterative trampoline activation stack), for **209 total Wasm64 linear memories** (`numMems = 209`).

Each `L` array maps to its own isolated Wasm64 (`is64 := true`, limits flag `0x05`) linear memory:
- **Native 64-bit addressing:** `L` indices and lengths are natively 64-bit (`UInt64`). In Wasm64, `i64` byte offsets, page counts, and `memory.size`/`memory.grow` values flow directly into memory instructions with zero `i32.wrap_i64` / `i64.extend_i32_u` conversions.
- **8× expanded per-memory capacity (`16 GiB` per memory):** Every non-ROM memory (including `memStack`) is declared with `is64 = true`, `min = 0` initial pages, and `max = 262,144` pages (`capPages = 262144`, i.e., **16 GiB** = `2^31` 64-bit words = `capWords` = `2^34` bytes = `maxByteLen`, the maximum `memory64` limit accepted by V8), eliminating Wasm32's 2–4 GiB per-arena ceiling.
- **Hard memory isolation by construction:** out-of-bounds accesses in one `L` array or `memStack` can never alias or corrupt another `L` array, making frame proofs (`Rel.lean`, `IterFrame.lean`) modular per memory index.
- **Demand-grown zero-tailed representation:**
  - **Loads** beyond the currently grown page count (`idx >= memory.size << 13` for words, `idx >= memory.size << 16` for bytes) short-circuit and return `0` without growing the memory.
  - **Stores** check bounds (`idx < cap`), check the in-Wasm read-only guard (`gFrozenRO`) on frozen memories, and grow the target memory on demand (`memory.grow` returning `0xFFFFFFFFFFFFFFFF` on OOM) only up to the touched page (or trap/abort cleanly with `status = 1` if the host declines growth).
  - **Zero-cost reset / instantiation:** Instantiating `checker.wasm` allocates **0 bytes** for all 208 mutable memories (only the small active ROM data segment with `i64.const 0` offset is initialized), so worker instances spin up in microseconds.

### Static Tier-0 `.ld32t` / `.st32t` on Plain Arrays
`ConAgua`'s `IdTable` (`expr_get`, `expr_put`, `level_get`, `level_put`, `name_get`, `name_put`) emits `.ld32t b (.const 0) i` and `.st32t b (.const 0) i e` on non-tiered 64-bit arrays (`NID`, `LID`, `EID`), relying on `L`'s semantics that tier `0` accesses `↑a` directly. `Compiler/Wf.lean` models this precisely via `tier32Dom`:
- If the tier expression is a static constant `0`, only `tab.dom64 ↑a` is required (dispatched to the dedicated tier-0 helper proofs `evalCall_fnLd32t_t0` / `evalCall_fnSt32t_t0` in `HelpersProof.lean`).
- Otherwise both `tab.dom64 ↑a` and `tab.dom64 (L.tier1 a)` are required.

### Hardware-Free Read-Only Protection for Parallel Phase B (`gFrozenRO`)
In native `ConAgua` (`main.c`), Phase B worker threads map the frozen Phase A arenas read-only with `mprotect(PROT_READ)`. WebAssembly has no `mprotect`, so `con-agua-wasm` enforces the identical invariant **inside the verified Wasm64 module itself**:
- A mutable global `gFrozenRO : i32` (initially `0`, set to `1` by `ca_check_b` after unpacking `mem_buf` into the frozen arenas) guards every store helper targeting any memory in `cfg.frozenIds` (and `mem_buf`).
- If any compiled function attempts to mutate a frozen arena while `gFrozenRO = 1`, the helper sets `gStatus = 1` and aborts instead of modifying memory.
- In two-phase `--compare` parallel runs (`ca_start_ac` + `ca_check_b`), `gBufPhase : i64` tracks whether the worker currently holds phase 1 (solution header S at offset `0`) or phase 2 (challenge header C at offset `B[5]`), temporarily clearing `gFrozenRO := 0` only during the header switch while preserving all worker-owned arrays and globals, then re-arming `gFrozenRO := 1` before calling `check`.
- This lets `DriverProof.lean` and `DriverProofCompare.lean` prove unconditionally that every `ca_check_b` call preserves `BufKept` across all frozen arenas, enabling safe reuse of a single isolated worker instance across arbitrarily many jobs `j₁ < j₂ < ...`.

---

## 4. Provably Iterative L → Wasm64 Compiler & Verified Drivers (`ConAguaWasm/Compiler/`)

### 4.1 Iterative `call_indirect` Trampoline & Bottom-DAG Stratification (`IterCfg.lean`, `IterFrame.lean`, `IterProof.lean`, `CallDepthProof.lean`)

A naive recursive `L → Wasm` compiler mirrors every `L` function call with a host Wasm `.call` frame. Deep Lean 4 proofs (such as `natmul_deep_major.ndjson`, Arena's `magma-list-deep-n36`, or 10,000-deep proof spines) easily exceed V8's default ~1 MiB main-thread and browser Web Worker call stacks (`RangeError: Maximum call stack size exceeded`).

`con-agua-wasm` eliminates unbounded host stack recursion **inside the verified Wasm64 binary itself** while keeping non-recursive hot helpers at 100% native speed:

1. **Bottom-DAG Direct-Call Stratification (`directRank` + `directRankWf`):**
   - Each of the `2,021` user functions receives a rank `r ∈ [0 .. maxDirectRank]` (`maxDirectRank = 13`):
     - **889 bottom-DAG leaf/non-recursive functions** (`1 ≤ r ≤ 13`) only call functions with strictly smaller positive rank `0 < rank[j] < r` (verified in Lean's kernel across 4 parallel shards `CheckerRankPart0..3.lean`). They compile directly to native Wasm64 functions (`compileFn`) with statically bounded call depth `≤ 13`.
     - **1,132 recursive/caller functions** (`r = 0`, including `"check"`) compile via minimal CFG lowering (`compileCfgFn`) into zero-arg step functions `() → ()` registered in `table 0` (1 `funcref` table, 1 active elem segment) and dispatched iteratively by `fnTrampoline` via `call_indirect`.
2. **Minimal CFG Lowering (`lowerStmtToCfg` in `IterCfg.lean`):**
   - Inside any trampoline function, any statement subtree containing only direct calls (`stmtOnlyDirect = true`) stays an **atomic native Wasm64 block** compiled verbatim by `compileStmt`—so tight inner loops, arithmetic, `copy64`, `copy8w`, and `scan8` run natively without yielding to the trampoline.
   - Only control paths reaching a non-direct `.call` split into `CfgBlock` transitions (`atom`, `branch`, `whileTick`, `call`, `recv`, `exit`), dispatched by a balanced binary `if` tree of depth `≤ ⌈log₂ N⌉`.
3. **Dedicated 16 GiB `memory64` Activation Stack (`memStack` + 5 globals `gFP`, `gSP`, `gCurFn`, `gCurPC`, `gAction`):**
   - Each trampoline frame stores a 3-word header `(callerFn, retPC, callerFP)` followed by its `nlocals` 64-bit slots in `memStack` (demand-grown via `fnStackGrow` up to `capWords = 2^31` words = **16 GiB**, setting `gStatus := 1` cleanly if the host refuses growth).
   - On a non-direct call, the caller writes the callee's header + arguments at `gSP`, spills live locals into its own frame at `gFP`, sets `gAction := 1`, and returns to `fnTrampoline`, which loops (`br 0`) to dispatch the callee via `call_indirect` without growing the host Wasm call stack.
   - Aborts (`gStatus = 2`) and exhaustion (`gStatus = 1`) unwind immediately in O(1) directly out of `fnTrampoline`.
4. **Machine-Checked O(1) Call-Stack Depth Theorem (`CallDepthProof.lean`):**
   - `HasMaxCallDepth mod d f` inductively bounds the maximum nested call depth across **both** `.call` **and** `.call_indirect` (for every table entry in `mod.elems`).
   - `compileCheckerModule_bounded_call_depth` proves that every exported driver entrypoint (`ca_start`, `ca_start_c`, `ca_start_a`, `ca_start_ac`, `ca_check_b`) satisfies `HasMaxCallDepth checkerModule (maxDirectRank + 4)` = **≤ 17 nested calls (≤ 18 host frames including entry)** for **all** inputs and **all** recursion depths!

### 4.2 Compiler & Proof Modules

| Module | Summary |
|---|---|
| `Layout.lean` | Index assignments for all 209 `memory64` memories (`capPages = 262144`, `capWords = 2^31`, `maxByteLen = 2^34`, incl. `memStack`), 1 `funcref` table + 1 active elem segment, 239 globals (`gStatus`, `gFrozenRO`, `gErrcode`, `gFuel`, `gRes 0..k`, `L` globals, `gLen`, `gSolLen`, `gBufLen`, `gBufPhase`, `gFP`, `gSP`, `gCurFn`, `gCurPC`, `gAction`), 2,246 helper functions (incl. `fnStackGrow` and `fnTrampoline`), 2,021 compiled user functions (889 direct + 1,132 trampoline), and 7 driver functions (`4,274` functions total). |
| `Helpers.lean` | Verified Wasm64 runtime helpers: per-memory bounds-checked demand-grown loads/stores using native `i64` addressing and `i64` `memory.size`/`memory.grow` (`ld64`, `st64`, `ld32`, `st32`, `ld32h`, `ld64t`, `st64t`, `ld32t`, `st32t`, `ld32ht`, `len64t`, `ld8`, `st8`, `ld8x8`, `ldRom`, `ldRom8x8`, `ldRomSlice`, `ldRom8x8Slice`, `mulhi`), `emitGrowToWord`, `frozenGuard`, `mkFnStackGrow`, and `mkFnTrampoline`. |
| `IterCfg.lean` | Bottom-DAG direct-call stratification (`maxDirectRank = 13`, `fnDirectRankWf`, `directRankWf`, `computeDirectRank`), minimal CFG IR (`CfgBlock`), lowering (`lowerStmtToCfg`, `lowerFnToCfg`), balanced binary dispatch tree emitter, and `compileCfgFn` / `compileOneFn` / `compileProgFnsIter`. |
| `Compile.lean` | Total structural compiler from `L.Expr`, `L.Cond`, `L.Stmt`, and `L.FunDecl` to Wasm64 bytecode: structured `block`/`loop` compilation of `while`/`if`, fuel decrement on function entry (`gFuel`), exact `L.Err` encoding (`(why <<< 2) \|\| cls`), and multi-return via globals `gRes 0..k`. |
| `Wf.lean` | Decidable syntactic well-formedness predicate `fnWf` / `progWf` checked on every function of `L.Checker.checkerProgI`. |
| `Driver.lean` | Five exported entrypoints (`ca_start`, `ca_start_c`, `ca_start_a`, `ca_start_ac`, `ca_check_b`) plus two internal driver subroutines (`mkFnCopyInFromSol`, `mkFnCopyHdrfFromOut`) matching native `ConAgua`'s exact multi-pass protocols, invoking `"check"` via `fnTrampoline`. |
| `ValidateProof.lean` | Parametric in-Lean Wasm 3.0 static validation proof (`validateModule_compileCheckerModule`): proves in O(1) kernel time that any well-formed compiled iterative checker module satisfies every Wasm 3.0 type, limit, table, elem, `call_indirect`, global mutability, export, data-segment, and alignment rule. |
| `CallDepthProof.lean` | Machine-checked static call-depth proof (`compileCheckerModule_bounded_call_depth`): certifies `HasMaxCallDepth ≤ maxDirectRank + 4` (= 17 nested calls / ≤ 18 frames) across both `.call` and `.call_indirect` for all 5 exported drivers. |
| `Rel.lean`, `HelpersProof.lean`, `ExprProof.lean`, `StmtProof.lean`, `IterFrame.lean`, `IterProof.lean`, `BinWfProof.lean`, `DriverInit.lean`, `DriverProof.lean`, `DriverProofCompare.lean` | Full backward simulation proofs covering direct functions (`StmtProof.lean`), `memStack` activation-stack framing (`IterFrame.lean`), the iterative `call_indirect` trampoline & CFG execution (`IterProof.lean`), and all 5 exported drivers (`DriverProof.lean`, `DriverProofCompare.lean`): any terminating Wasm64 execution returning `status = 0` or `status = 2` corresponds to an exact sequence of `L.run L.Checker.checkerProgI (abiFuel - 1) "check"` executions with matching return values, error codes, and frozen buffer contents. |

---

## 5. Kernel-Checked Binary Verification (`ConAguaWasm/Bridge/`)

A key design goal was **zero `native_decide`** and **zero runtime trust** between the Lean AST `checkerModule` and the committed Wasm64 file `checker.wasm` on disk.

### How Lean's Kernel Verifies a 1.86 MB Iterative Wasm64 Binary Without `native_decide`
Reducing `Wasm.encodeModuleBytes checkerModule = checkerWasmBytes` as a single monolithic term would exceed memory/recursion limits. Instead, `ConAguaWasm/Bridge/` splits the verification cleanly into independent, parallelizable kernel-checked lemmas:

1. **`CheckerWasmFile.lean`** (`include_wasm_file`): A compile-time Lean macro (`Bridge/Meta.lean`) reads `checker.wasm` (`1,862,910` bytes) at elaboration time, checks its Wasm64 section structure (including `0x42 0x00 0x0B` `i64.const 0; end` in Section 11), and emits:
   - `checkerWasmBytes : ByteArray` (pure kernel literal bytes),
   - exact structural slice definitions (`checkerWasm.hdr`, `checkerWasm.helpers`, `checkerWasm.part0..17`, `checkerWasm.drivers`, `checkerWasm.dataHdr`, `checkerWasm.rom`),
   - a pure-kernel proof showing `checkerWasmList` is the exact concatenation of those slices.
2. **`CheckerWfPart0..3.lean` + `CheckerRankPart0..3.lean` + `CheckerWf.lean`**: Proves `progWf checkerTab checkerFnTree checkerProgI = true` (4 parallel shards via `WfSplit.lean`) AND `directRankWf checkerProgI checkerFnTree checkerDirectRank maxDirectRank = true` (4 parallel shards via `RankMeta.lean`) across all 2,021 functions.
3. **`CheckerWasmHeader.lean`**: Proves in Lean's kernel that the Wasm64 header (all 209 `memory64` `0x05` limits, 1 `funcref` table, 1 active elem segment, linear-time `sec3UserTypes`), all 2,246 Wasm64 helpers (including `fnStackGrow` and `fnTrampoline`), all 7 Wasm64 drivers, the Wasm64 data section header (`i64.const 0`), and the ROM data segment match `Wasm.encodeModule checkerModule` byte-for-byte.
4. **`CheckerWasmPart0..17.lean`**: Proves in Lean's kernel that each shard of compiled user functions encodes byte-for-byte identically to `checkerWasm.part0..17`.
5. **`CheckerWasm.lean`**: Reassembles all shards via `EncodeSplit.lean` to prove:
   ```lean
   theorem checkerWasmBytes_eq : checkerWasmBytes = Wasm.encodeModuleBytes checkerModule
   theorem checkerWasm_decode : Wasm.decodeModuleBytes checkerWasmBytes = some checkerModule
   ```
   Both checked purely in Lean's kernel with axioms strictly `[propext, Classical.choice, Quot.sound]`.
6. **`EndToEnd.lean` + `CompareThreads.lean`**: Composes `checkerWasm_decode`, `validateModule_compileCheckerModule`, `compileCheckerModule_bounded_call_depth`, `DriverProof.lean`, `DriverProofCompare.lean`, `checkerProgI_refines`, and `ConAgua.Final.*` to prove all **16 end-to-end soundness and verdict theorems**, `checkerModule_valid` / `checkerWasm_valid`, and `checkerModule_bounded_call_depth` / `checkerWasm_bounded_call_depth` directly on `checkerWasmBytes`.

---

## 6. Host Harnesses & Proof Explorer (`bin/`, `web/`)

- **Node.js CLI (`bin/con-agua-wasm.mjs` + `bin/io.mjs` + `bin/worker.mjs`)**: Zero external npm dependencies; CLI flags and exit codes (`0` accept, `1` rejected, `2` declined, `3` error/exhausted) match `ConAgua/main.c`. Runs sequential single-file, sequential `--compare`, and Phase A directly on Node's default ~1 MiB main thread with zero stack-size workarounds (thanks to the iterative `memStack` trampoline). Streams inputs >2 GiB in 64 MiB chunks via `fs.openSync`/`fs.readSync` directly into Wasm64 linear memories (up to 16 GiB = `2^34` bytes, bypassing Node's ~2 GiB `Buffer` limit), handles stdin (`-`) in ≤64 MiB chunks, and shares Phase A frozen buffers across `worker_threads` via zero-copy 512 MiB `SharedArrayBuffer` slices with an atomic monotonic job counter.
- **Browser Proof Architecture Explorer & Live Wasm64 Checker (`web/index.html`, `web/checker.html`, `web/checker.mjs`, `web/worker.mjs`, `scripts/build-site.mjs`)**:
  - `web/index.html`: Interactive self-explaining Proof Architecture Explorer featuring a high-level SVG proof DAG with click-to-drill-down source inspector, TCB vs Kernel-Verified overlay, interactive 4-mode execution protocol stepper, and filterable 20-theorem ledger linked directly to exact GitHub source lines.
  - `web/checker.html`: Client-side iterative Wasm64 proof checker running non-blocking dedicated Web Workers (handling arbitrarily deep proofs like `natmul_deep_major.ndjson` without browser call-stack overflow, with automatic multi-worker parallel Phase B via `SharedArrayBuffer` + `Atomics` when COOP/COEP `crossOriginIsolated` is active, and graceful single-worker fallback otherwise), transparent `.gz` decompression via `DecompressionStream`, and live Web Crypto SHA-256 verification.

