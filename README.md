# `con-agua-wasm`

**A formally verified, provably iterative Lean 4 proof checker compiled end-to-end to Wasm64 (WebAssembly 3.0 `memory64` + `multi-memory` + `call_indirect` trampoline), with its committed `checker.wasm` binary verified directly inside Lean 4's kernel.**

`con-agua-wasm` compiles [`ConAgua`](https://github.com/leanprover/con-agua) from its structured imperative IR (`L`) to a standalone **1,862,910-byte** iterative Wasm64 (WebAssembly 3.0 `memory64` + `multi-memory`) binary ([`checker.wasm`](./checker.wasm)) with **209 64-bit linear memories** (up to **16 GiB per memory**, including a dedicated 16 GiB `memory64` call stack `memStack`), **1 `funcref` table**, and a **provably O(1) host Wasm call-stack depth (≤ 17 nested calls / ≤ 18 host frames)** regardless of proof recursion depth. It runs directly on Node.js's default ~1 MiB main thread (sequential or multi-threaded via `worker_threads`, >2 GiB chunked streaming I/O, zero npm dependencies, zero stack-size flags) and client-side in Wasm64 browsers (dedicated Web Workers + parallel Phase B via `SharedArrayBuffer`).

- **Live Proof Architecture Explorer:** [https://con-agua-wasm.pages.dev/](https://con-agua-wasm.pages.dev/) (interactive 6-tier clickable proof DAG, 4-mode protocol stepper, 20-theorem verification ledger, and live [Client-Side Wasm64 Checker](https://con-agua-wasm.pages.dev/checker.html) with COOP/COEP parallel Web Workers)
- **Binary:** `checker.wasm` (`1,862,910` bytes, `209` Wasm64 `memory64` memories with flag `0x05`, `1` `funcref` table + `1` active elem segment, `239` globals, `4,274` functions: `2,246` helpers + `889` direct bottom-DAG user functions + `1,132` iterative trampoline CFG user functions + `7` drivers, active ROM data segment with `i64.const 0` offset)
- **Capacity & Stack Bound:** `capPages = 262,144` (**16 GiB per memory** = `2^31` 64-bit words = `2^34` bytes, 8× Wasm32 capacity, max accepted by V8); dedicated 16 GiB `memStack` with kernel-proved **≤ 17 nested host Wasm calls (≤ 18 frames)** across both `.call` and `.call_indirect` (`checkerWasm_bounded_call_depth`).
- **SHA-256:** `c01e041c9b8f48bfd93773d1cf11267c248dc254e9ce00e67c750ef587aab95c`
- **Formal Guarantees:** **16 / 16 end-to-end theorems** across all 4 modes (single-file, `--compare`, single-file parallel, and parallel `--compare`) + **in-Lean WebAssembly 3.0 static type validator** (`checkerModule_valid`, `checkerWasm_valid`) + **statically bounded O(1) host call depth** (`checkerWasm_bounded_call_depth`) + **kernel-checked binary decode** (`checkerWasm_decode`) — **20 `#guard_msgs in #print axioms` guards** total.
- **Lean Kernel Axioms:** strictly `[propext, Classical.choice, Quot.sound]` — **0 `sorry`, 0 `admit`, 0 custom axioms, 0 `native_decide`**, and **0 x86 / `Kraken.X64` / C / LLVM dependencies**.
- **Validation:** passes in-Lean `Wasm.validateModule`, `wasm-validate --enable-memory64 --enable-multi-memory` (`wabt`), and V8 `WebAssembly.validate`, plus Section `0x04`/`0x05`/`0x09`/`0x0B` structural checks.
- **W3C WebAssembly 3.0 Spec Conformance:** **6,882 / 6,882 PASS** (`0` failures across all 164 official `WebAssembly/spec` `.wast` core / `multi-memory` / `memory64` files covering **63 / 63 instructions**, including `711/711` `assert_malformed`, `102/102` `assert_invalid`, `21/21` `assert_uninstantiable`, `5,124/5,124` `assert_return`, `537/537` `assert_trap`, `11/11` `assert_exhaustion`) + **63 / 63 exact match** against W3C SpecTec (`specification/wasm-3.0/*.spectec`, `0` mismatches).
- **Full `con-leche` E2E Suite:** **691 / 691** agree in sequential mode and **691 / 691** agree in `--jobs=4` parallel mode — **0 UNSOUND, 0 INCOMPLETE, 0 kindDiff, 0 CRASH, 0 TIMEOUT** (including `natmul_deep_major.ndjson` directly on the default V8 main thread and browser Web Workers).
- **Lean Kernel Arena Suite (`274 / 278` verified — `274 / 274 PASS`):** All **238 / 238** `lean-arena-tests.tar.gz` tests pass in BOTH `--jobs=1` (main thread) and `--jobs=4` modes (`476 / 476` runs: `135 accepted`, `95 rejected`, `8 declined`), **plus 36 locally reproduced Arena exports** (all byte-for-byte SHA-256 identical to `latest-results.json`): all **30 remaining `corner-cases/*`** (`31 / 31` total matching native `ConAgua` `3ae9fec` with `0` diffs), **`perf/magma-string-n4`** (`16.7 MB`), **`perf/magma-string-pair-n9`** (`16.7 MB`), **`reachability`** (`18.1 MB`, 6 `decide +kernel` BFS proofs, `--jobs=1` main thread), **`init`** (`331.7 MB`, `6.5M` lines), **`std`** (`557.2 MB`, `10.6M` lines), and **`con-leche`** (`669.4 MB`, `12.7M` lines) — **1-to-1 verdict parity with native `ConAgua` (`3ae9fec`), 0 UNSOUND, 0 MISMATCH, 0 CRASH, 0 TIMEOUT** — plus **12 / 12 synthetic ultra-deep proof scale shapes** (`spine 10000`, `telescope 5000`, `lets 10000`, `chain 5000`, `dag 20000`, `thm 10000`, `ctors 1000`, etc.) passing on the default main thread where the old recursive checker crashed with `RangeError: Maximum call stack size exceeded`.

---

## Proof Architecture Overview

```mermaid
flowchart TD
    BIN["checker.wasm<br/>1,862,910 B · 209 mem64 · 1 table · 4,274 fns"]
    DEC["Bridge/CheckerWasm.lean<br/>18 rfl shards + EncodeSplit + BinWfProof<br/>checkerWasm_decode"]
    RT["Wasm/Roundtrip.lean<br/>decodeModuleBytes (encodeModuleBytes m) = some m"]
    VAL["Wasm/Validate.lean + ValidateProof + CallDepthProof<br/>validateModule = true &amp; HasMaxCallDepth ≤ 17"]
    TCB_W["Minimal TCB: Wasm/{Syntax,Semantics,Decode}.lean<br/>63 Wasm 3.0 instrs · memory64 + multi-memory + call_indirect · ∀ GrowOracle"]
    COMP["Compiler/{Layout,Helpers,IterCfg,Compile,Driver,Wf}.lean<br/>Bottom-DAG directRank + CFG trampoline + 16 GiB memStack + gFrozenRO"]
    SIM["Compiler/{Rel,HelpersProof,ExprProof,StmtProof,IterFrame,IterProof}.lean<br/>Zero-tailed MemRel &amp; iterative trampoline simulation to L.exec"]
    DRV1["Compiler/{DriverInit,DriverProof}.lean<br/>ca_start · ca_start_c · ca_start_a · ca_check_b"]
    DRV2["Compiler/DriverProofCompare.lean<br/>ca_start_ac · WorkerInv2 · 2-phase ca_check_b"]
    CA["ConAgua L-IR Refinement (100% x86-free)<br/>Twin · TwinPooled · CompareTwin · CompareTwinThr"]
    CL["Minimal TCB: ConLeche Kernel &amp; Set Theory<br/>parseChunks · checkDeclsPure · IsModel V · ¬False"]
    E2E1["Bridge/EndToEnd.lean<br/>12 E2E Theorems (Single, Compare, Single Parallel)"]
    E2E2["Bridge/CompareThreads.lean<br/>4 Parallel --compare E2E + valid + bounded_call_depth"]

    BIN --> DEC
    RT --> DEC
    COMP --> DEC
    TCB_W --> RT
    TCB_W --> VAL
    COMP --> VAL
    TCB_W --> SIM
    COMP --> SIM
    SIM --> DRV1
    SIM --> DRV2
    DRV1 --> DRV2
    CL --> CA
    DEC --> E2E1
    DRV1 --> E2E1
    CA --> E2E1
    CL --> E2E1
    DEC --> E2E2
    VAL --> E2E2
    DRV2 --> E2E2
    CA --> E2E2
    CL --> E2E2
```

An interactive, click-to-drill-down web version of this proof architecture—linking every node, protocol step, and theorem directly to exact source lines—lives in [`web/index.html`](./web/index.html), alongside the live client-side Wasm64 checker in [`web/checker.html`](./web/checker.html).

---

## Formal Guarantees (20 Guarded Top-Level Theorems on Committed Wasm64 `checker.wasm`)

Every theorem in [`ConAguaWasm/Bridge/CheckerWasm.lean`](./ConAguaWasm/Bridge/CheckerWasm.lean), [`ConAguaWasm/Bridge/EndToEnd.lean`](./ConAguaWasm/Bridge/EndToEnd.lean), and [`ConAguaWasm/Bridge/CompareThreads.lean`](./ConAguaWasm/Bridge/CompareThreads.lean) is stated **directly on the committed Wasm64 binary bytes** `checkerWasmBytes` (via `Wasm.decodeModuleBytes checkerWasmBytes = some mod` and Wasm export names `"mem_in"`, `"mem_pb"`, `"mem_sol"`, `"mem_out"`, `"mem_buf"`, `"status"`, `"ca_start"`, `"ca_start_c"`, `"ca_start_a"`, `"ca_start_ac"`, `"ca_check_b"`) and guarded by `#guard_msgs in #print axioms` to depend strictly on `[propext, Classical.choice, Quot.sound]`:

| Mode | Theorem | Guarantee |
|---|---|---|
| **Binary, Validation & O(1) Stack Bound** | `checkerWasm_decode` | `Wasm.decodeModuleBytes checkerWasmBytes = some checkerModule` (18 parallel kernel `rfl` shards + `Wasm.Roundtrip`) |
| | `checkerModule_valid` | `Wasm.validateModule checkerModule = true` (in-Lean WebAssembly 3.0 `memory64` + `multi-memory` + `call_indirect` static validator) |
| | `checkerWasm_valid` | Committed `checkerWasmBytes` decodes to a module passing `Wasm.validateModule` |
| | `checkerWasm_bounded_call_depth` | Committed `checkerWasmBytes` decodes to a module where every exported function has statically bounded host Wasm call-stack depth `≤ maxDirectRank + 4` (= **17 nested calls / ≤ 18 frames**) across both `.call` and `.call_indirect` |
| **Single-file (`ca_start`)** | `checkerWasm_accepts` | `status = 0`, return `ACCEPT` ⇒ `ConAgua.Final.TwinAccepts [b]` |
| | `checkerWasm_model_exists` | `status = 0`, return `ACCEPT` ⇒ `con-leche` parses `[b]`, `checkDeclsPure` accepts, and a set-theoretic model `ConLeche.IsModel V` exists |
| | `checkerWasm_no_False` | Committed Wasm64 `checker.wasm` never accepts an export declaring a theorem of type `False` |
| | `checkerWasm_verdict` | `status = 2`, class `1` (reject) or `2` (decline) ⇒ `ConAgua.Final.TwinVerdict [b] (k &&& 3)` |
| **`--compare` (`ca_start_c`)** | `checkerWasm_compare_accepts` | `status = 0`, return `ACCEPT` ⇒ `ConAgua.Final.TwinComparesAccepts bC bS` |
| | `checkerWasm_compare_model` | `status = 0`, return `ACCEPT` ⇒ challenge `bC` parses and has `ConLeche.IsModel V` (whatever `bS`) |
| | `checkerWasm_compare_no_False` | Never accepts a challenge declaring a theorem of type `False` (whatever `bS`) |
| | `checkerWasm_compare_verdict` | `status = 2`, class `1` or `2` ⇒ `ConAgua.Final.TwinCompareVerdict bC bS (k &&& 3)` |
| **Parallel (`ca_start_a` + `ca_check_b`)** | `checkerWasm_threads_accept` | Phase A + worker pool accepting all jobs ⇒ `ConAgua.Final.TwinAcceptsPooled [b]` |
| | `checkerWasm_threads_model` | Parallel acceptance ⇒ `con-leche` parses `[b]` and `ConLeche.IsModel V` exists |
| | `checkerWasm_threads_no_False` | Parallel execution never accepts a theorem of type `False` |
| | `checkerWasm_threads_verdict` | Phase A abort or earliest failing worker job `jFail` (all `< jFail` accepted) ⇒ `ConAgua.Final.TwinVerdictPooled [b] (k &&& 3)` |
| **Parallel `--compare` (`ca_start_ac` + 2-phase `ca_check_b`)** | `checkerWasm_compare_threads_accept` | Two-phase Phase A + worker pool accepting all challenge & solution jobs ⇒ `ConAgua.Final.TwinComparesAcceptsPooled bC bS` |
| | `checkerWasm_compare_threads_model` | Parallel `--compare` acceptance ⇒ challenge `bC` parses and has `ConLeche.IsModel V` (whatever `bS`) |
| | `checkerWasm_compare_threads_no_False` | Parallel `--compare` never accepts a challenge declaring a theorem of type `False` (whatever `bS`) |
| | `checkerWasm_compare_threads_verdict` | Phase A abort or earliest failing challenge/solution job `jFail` (all `< jFail` accepted) ⇒ `ConAgua.Final.TwinCompareVerdictPooled bC bS (k &&& 3)` |

See [`DESIGN.md`](./DESIGN.md) for the complete architecture, Trusted Computing Base (TCB), iterative `call_indirect` trampoline + bottom-DAG stratification (`IterCfg.lean`, `IterProof.lean`, `CallDepthProof.lean`), demand-grown zero-tailed Wasm64 multi-memory model, in-Wasm read-only protection (`gFrozenRO`), two-phase `--compare` buffer handoff (`gBufPhase`), and split kernel-checked binary verification design.

---

## Quickstart

### 1. Node.js CLI (Node.js ≥ 22, zero npm dependencies, >2 GiB chunked streaming I/O)

```bash
# Verify a single NDJSON proof export (sequential, directly on default main thread)
./bin/con-agua-wasm.mjs path/to/export.ndjson

# Verify in parallel across 4 isolated Wasm64 worker threads
./bin/con-agua-wasm.mjs --jobs=4 path/to/export.ndjson

# Verify a challenge/solution pair (--compare)
./bin/con-agua-wasm.mjs --compare challenge.ndjson solution.ndjson
./bin/con-agua-wasm.mjs --jobs=4 --compare challenge.ndjson solution.ndjson

# Read from stdin
gzip -dc path/to/export.ndjson.gz | ./bin/con-agua-wasm.mjs -
```

Exit codes match `ConAgua/main.c` exactly:
- `0`: `accept`
- `1`: `rejected[: <reason>]`
- `2`: `declined[: <reason>]`
- `3`: `error[: <reason>]` / `exhausted` / usage or I/O error

> **Note on >2 GiB inputs & arbitrarily deep proofs:** `bin/io.mjs` streams files directly into Wasm64 `memory64` arenas in 64 MiB chunks, bypassing Node's `2 GiB` single-`Buffer` limit up to `16 GiB` per memory (`capPages = 262,144`). Because `checker.wasm` is **provably iterative** (host Wasm call-stack depth ≤ 18 frames, activation frames stored in a demand-grown 16 GiB `memory64` stack `memStack`), arbitrarily deep proofs—such as `natmul_deep_major.ndjson`, Lean Kernel Arena's `magma-list-deep-n36`, and 10,000–20,000-deep proof trees—run directly on Node's default ~1 MiB main thread and inside standard browser Web Workers with **no** `ulimit`, `--stack-size`, or worker-stack hacks.

### 2. Interactive Proof Explorer & Client-Side Parallel Wasm64 Browser Checker

Build the static bundle (including COOP/COEP `_headers` for `SharedArrayBuffer` parallel Phase B Web Workers) and serve `dist/`:

```bash
node scripts/build-site.mjs
npx serve dist
# Open /             -> Interactive Proof Architecture Explorer
# Open /checker.html -> Live Client-Side Wasm64 Checker (sequential or multi-worker Phase B)
```

Requires a Wasm64 (`memory64` + `multi-memory`) browser (Firefox 134+, Chrome 133+, Edge 133+). Supports single-file (`ca_start` / `ca_start_a`) and compare (`ca_start_c` / `ca_start_ac`), transparent `.ndjson.gz` decompression via `DecompressionStream`, live Web Crypto SHA-256 verification of `checker.wasm`, arbitrarily deep proof trees (O(1) host stack depth), and non-blocking Web Worker execution with parallel Phase B worker pools when cross-origin isolated. *(Note: because each of the 209 `memory64` arenas declares `max = 16 GiB`, Chromium builds with V8's 1 TiB pointer-compression sandbox cage may reject `WebAssembly.Instance` virtual-address reservation before execution; Node.js ≥ 22 and non-sandboxed Wasm64 engines instantiate all 209 arenas with zero committed overhead.)*

---

## Building, Re-Emitting, and Auditing

### Build & Verify All Lean Proofs
```bash
lake build
```

### Re-Emit `checker.wasm`
```bash
lake build emit-wasm
lake exe emit-wasm checker.wasm
```

### Run the Full 7-Gate Audit Suite
```bash
bash scripts/audit.sh
```

`scripts/audit.sh` verifies all 7 gates end-to-end:
1. **Forbidden shortcut scan** — zero `sorry`, `admit`, custom `axiom`, or `native_decide` in `ConAguaWasm/`.
2. **Full `lake build`** — checks all 4,760 Lean build jobs and all 20 `#guard_msgs in #print axioms` guards with 0 warnings in `ConAguaWasm/`.
3. **Reproducible binary check** — re-runs `lake exe emit-wasm` and asserts `cmp -s` byte-for-byte identity with committed `checker.wasm` (`1,862,910` bytes).
4. **Dual Wasm64 validators, JS harnesses & `dist/` bundle** — `wasm-validate --enable-memory64 --enable-multi-memory`, V8 `WebAssembly.validate`, Section `0x04`/`0x05`/`0x09`/`0x0B` structural check (`209/209` `memory64` flag `0x05`, `1` table, `1` elem, `i64.const 0` ROM offset), JS syntax checks (`bin/io.mjs`, `bin/con-agua-wasm.mjs`, `bin/worker.mjs`, `web/checker.mjs`, `web/worker.mjs`, `scripts/build-site.mjs`), `dist/` site build, and direct main-thread `web/checker.mjs` verification of BOTH `indexed_vec.ndjson` AND `natmul_deep_major.ndjson`.
5. **Differential & deep-recursion test suite** — `ConAguaWasm/Test/DiffEmit.lean` + `wasm-validate --enable-memory64 --enable-multi-memory` + `tests/diff_wasm.mjs` (25/25 cases matching `L.run == Wasm.runModuleBytes == V8` on an 8-memory Wasm64 iterative module, plus 5/5 V8 main-thread recursion stress tests at depth 50,000–100,001).
6. **ConAgua corner fixtures** — 9/9 agree in sequential & `--jobs=4` modes, plus upstream D60 (`natval_escaped_digits.ndjson` exiting 3 as documented in `ConAgua/tests/corners`).
7. **Full `con-leche` E2E suite** — 691/691 fixtures (single-file + `--compare`) in both sequential (`--jobs=1`) and parallel (`--jobs=4`) modes.

### Run Official W3C WebAssembly 3.0 Spec Suite & SpecTec Cross-Check
```bash
lake build spec-runner
git clone --depth 1 https://github.com/WebAssembly/spec.git /tmp/wasm-spec
python3 scripts/crosscheck-spectec.py --spec-dir /tmp/wasm-spec/specification/wasm-3.0
python3 scripts/run-w3c-spec-tests.py --spec-dir /tmp/wasm-spec --wasm-tools wasm-tools
```
Exercises our compiled Lean 4 TCB (`Wasm.decodeModuleBytes`, `Wasm.validateModule`, `Wasm.instantiate`, `Wasm.invokeExport`) directly on all 164 official `.wast` files (`test/core/`, `test/core/multi-memory/`, `test/core/memory64/`): **1,634 / 1,634 PASS** unmodified (Tier A) and **6,882 / 6,882 PASS** across all **63 / 63 instructions** (Tier B), with **0 failures** and **63 / 63 exact SpecTec matches**.

### Run the Lean Kernel Arena Test Suite
```bash
node scripts/run-arena-tests.mjs --dir=/path/to/arena/tests --results=/path/to/latest-results.json --jobs=1
node scripts/run-arena-tests.mjs --dir=/path/to/arena/tests --results=/path/to/latest-results.json --jobs=4
```
Tested across **274 / 278** entries from `leanprover/lean-kernel-arena` (`latest-results.json`) — **274 / 274 PASS**, **0 unsound, 0 crashes, 0 timeouts**, and **100% 1-to-1 verdict parity** with native `ConAgua` (`3ae9fec`):

| Arena Subset | Size (Lines) | SHA-256 vs Arena | Mode | Result | Wall Time / Peak RSS |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`lean-arena-tests.tar.gz` (238 tests)** | up to `10 MiB` | official tarball | `--jobs=1` & `--jobs=4` | **238 / 238 PASS** (`135` accept, `95` reject, `8` decline) | `476 / 476` runs (`0` diff) |
| **30 remaining `corner-cases/*`** *(31 total incl. `proof-param-ok`)* | `601 B` – `67 KB` | **31 / 31 exact** | `--jobs=1` & `--jobs=4` | **31 / 31 exact match** vs native `ConAgua` `3ae9fec` (`22` accept, `9` reject)\* | `9.2s` / `18.4s` |
| **`perf/magma-string-n4`** | `16.7 MB` (`346.3k`) | exact (`b63ebfd3…`) | `--jobs=1` & `--jobs=4` | **`accept`** (exit `0`) | `24.6s` / `18.0s` |
| **`perf/magma-string-pair-n9`** | `16.7 MB` (`346.4k`) | exact (`ed9a15a4…`) | `--jobs=1` & `--jobs=4` | **`accept`** (exit `0`) | `66.7s` / `61.2s` |
| **`reachability`** *(6 `decide +kernel` BFS proofs)* | `18.1 MB` (`361.8k`) | exact (`31d06d90…`) | `--jobs=1` (main thread) | **`accept`** (exit `0`) | `358.8s` / `1,109 MB` |
| **`init`** *(full Lean 4 `Init`)* | `331.7 MB` (`6.5M`) | exact (`93b61a43…`) | `--jobs=4` | **`accept`** (exit `0`) | `210.9s` / `2,223 MB` |
| **`std`** *(full Lean 4 `Std`)* | `557.2 MB` (`10.6M`) | exact (`15b659c1…`) | `--jobs=4` | **`accept`** (exit `0`) | `323.1s` / `4,789 MB` |
| **`con-leche`** *(`model_exists` + frontend proof)* | `669.4 MB` (`12.7M`) | exact (`799c9744…`) | `--jobs=2` | **`accept`** (exit `0`) | `372.9s` / `2,596 MB` |

\* `corner-cases/eta-rule-k` and `corner-cases/eta-rec-struct` (`outcome: either`) were rejected by the older `con-agua` revision (`104d9cb`, Nov 30) in `latest-results.json`, whereas **both** native `ConAgua` at our pinned revision `3ae9fec` (`ronsync14`) and `checker.wasm` accept them identically. The remaining **4 / 278** whole-project exports (`cedar` 862.8 MB [declined by `con-agua`], `navier-stokes-euler` 1.5 GB, `cslib` 2.3 GB, `mathlib` 5.9 GB / 10.7 GB native RSS) are not bundled in `lean-arena-tests.tar.gz` and were not built locally on an 8 GiB RAM VM.

---

## WebAssembly Semantics, Trust Assumptions & Future Community Semantics

Lean’s kernel cannot directly observe a browser or Node.js/V8 executing `checker.wasm`. Instead, all 16 end-to-end theorems are proved **relative to a mathematical WebAssembly 3.0 rulebook written inside Lean** ([`ConAguaWasm/Wasm/Syntax.lean`](./ConAguaWasm/Wasm/Syntax.lean), [`Semantics.lean`](./ConAguaWasm/Wasm/Semantics.lean), [`Decode.lean`](./ConAguaWasm/Wasm/Decode.lean), 2,408 LOC) covering the exact 63 instructions emitted by our compiler—including wraparound integer arithmetic, unbounded-address bounds-checked little-endian loads/stores, structured `block`/`loop`/`br` unwinding, `funcref` table dispatch (`call_indirect`), and nondeterministic `memory.grow` quantified over every host `GrowOracle`.

- **Why a bespoke Lean 4 formalization today (and why not `WasmCert-Coq` directly)?**
  Established mechanizations like `WasmCert-Coq` (`WasmCert-Rocq`) and `WasmCert-Isabelle` live in **Rocq/Coq** and **Isabelle/HOL** rather than Lean 4, and `WasmCert-Coq` currently formalizes Wasm 2.0 (+ subtyping/tail-call) without Wasm 3.0’s `memory64` + `multi-memory` required by `checker.wasm`’s 209 64-bit memories. Bridging `WasmCert-Coq` across provers would *enlarge* the TCB (trusting **both** Lean 4 and Rocq kernels, a cross-prover translator or unverified specification seam, and manual `memory64`/`multi-memory` extensions), while hand-porting it to Lean 4 still trusts the manual translation. Instead, we keep our Lean 4 TCB compact (2,408 LOC) and validate it directly against **6,882 official W3C Wasm 3.0 spec assertions** and **W3C SpecTec (63/63 rules, 0 mismatches)**.
- **Clean upgrade path once a community-approved Lean 4 Wasm 3.0 semantics is available:**
  Once a standardized, community-approved Lean 4 WebAssembly 3.0 library (with `memory64`, `multi-memory`, `call_indirect`, and binary decoding—such as emerging Lean 4 Wasm 3.0 formalizations or a future W3C SpecTec → Lean 4 backend) is available, `con-agua-wasm` can adopt it **without rewriting any compiler or driver proofs**. We only need a single Lean 4 refinement bridge proving that (1) decoding `checkerWasmBytes` agrees under both decoders and (2) any accepting execution in the community semantics refines our 63-instruction `Wasm.invokeExport` for some `fuel` and `GrowOracle`—upgrading all 16 end-to-end theorems while keeping **only Lean 4’s single kernel** in the TCB.

See [`DESIGN.md` §2.1](./DESIGN.md#21-bespoke-vs-established-wasm-semantics-wasmcert-coq-and-the-future-community-lean-4-upgrade-path) for the full TCB and trust-assumption analysis.

---

## Repository Layout

```
.
├── checker.wasm                # Committed, kernel-verified iterative Wasm64 checker (1,862,910 B)
├── pins.bin                    # Nat-op pin table (byte-identical to ConAgua/pins.bin)
├── reasons.json                # 259 human-readable diagnostic reason strings
├── ConAguaWasm.lean            # Root Lean umbrella module
├── ConAguaWasm/
│   ├── Wasm/                   # Wasm 3.0 (memory32 + memory64 + multi-memory + table/elem/call_indirect) AST, semantics, encoder, decoder, Roundtrip, Validate
│   ├── Compiler/               # Verified iterative L → Wasm64 compiler (IterCfg, memStack, fnTrampoline), helpers, drivers, simulation proofs (IterFrame, IterProof, DriverProof, DriverProofCompare), ValidateProof & CallDepthProof
│   ├── Bridge/                 # Split kernel-checked binary & directRank verification + 16 End-to-End theorems (EndToEnd, CompareThreads) + static validity & O(1) call-depth bound
│   ├── Emit/Main.lean          # Deterministic `emit-wasm` Wasm64 binary emitter
│   └── Test/
│       ├── DiffEmit.lean       # Differential test emitter (L vs formal Wasm64 vs V8, incl. deep recursion)
│       └── SpecRunner.lean     # Compiled Lean 4 runner for official W3C Wasm 3.0 .wast spec tests
├── bin/
│   ├── io.mjs                  # Chunked >2 GiB streaming loader directly into Wasm64 memories
│   ├── con-agua-wasm.mjs       # Zero-dependency Node.js CLI (main-thread seq + --jobs=N + --compare)
│   └── worker.mjs              # Isolated Wasm64 Phase B worker thread
├── web/
│   ├── index.html              # Interactive Proof Architecture Explorer (clickable DAG + 20-theorem ledger)
│   ├── checker.html            # Client-side Wasm64 proof checker UI
│   ├── styles.css              # Shared archival design system
│   ├── checker.mjs             # Zero-dependency browser Wasm64 engine (single + parallel Phase B)
│   └── worker.mjs              # Dedicated browser Web Worker for non-blocking & parallel execution
├── scripts/
│   ├── audit.sh                # 7-gate end-to-end verification & audit script
│   ├── build-site.mjs          # Static bundle builder for Cloudflare Pages (with COOP/COEP _headers)
│   ├── crosscheck-spectec.py   # Mechanical 63-instruction cross-check vs W3C SpecTec Wasm 3.0
│   ├── e2e.mjs                 # E2E test harness against con-leche / ConAgua suites
│   ├── run-arena-tests.mjs     # Lean Kernel Arena suite runner & 1-to-1 con-agua parity checker
│   └── run-w3c-spec-tests.py   # Tier A + Tier B official W3C Wasm 3.0 spec conformance harness
├── tests/
│   └── diff_wasm.mjs           # V8 + Wasm64 binary check + deep-recursion differential test runner
├── .github/workflows/
│   └── deploy-cloudflare.yml   # Automated Cloudflare deployment of dist/
├── DESIGN.md                   # Detailed architecture & formal verification design
└── README.md
```
