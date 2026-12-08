# `con-agua-wasm`

**A formally verified Lean 4 proof checker compiled end-to-end to Wasm64 (WebAssembly 3.0 `memory64` + `multi-memory`), with its committed `checker.wasm` binary verified directly inside Lean 4's kernel.**

`con-agua-wasm` compiles [`ConAgua`](https://github.com/leanprover/con-agua) from its structured imperative IR (`L`) to a standalone **1,073,073-byte** Wasm64 (WebAssembly 3.0 `memory64` + `multi-memory`) binary ([`checker.wasm`](./checker.wasm)) with **208 64-bit linear memories** (up to **16 GiB per memory**, native 64-bit addressing and `i64` `memory.size`/`memory.grow`) that runs identically in Node.js (sequential or multi-threaded via `worker_threads`, zero npm dependencies) and client-side in Wasm64 browsers.

- **Binary:** `checker.wasm` (`1,073,073` bytes, `208` Wasm64 `memory64` memories with flag `0x05`, `234` globals, `4,272` functions, active ROM data segment with `i64.const 0` offset)
- **Capacity:** `capPages = 262,144` (**16 GiB per memory** = `2^31` 64-bit words = `2^34` bytes, 8× Wasm32 capacity, max accepted by V8)
- **SHA-256:** `96a378d8b099c5dfc088193e74411781dbc1591a00759002767bd93e0582c502`
- **Lean Kernel Axioms:** strictly `[propext, Classical.choice, Quot.sound]` — **0 `sorry`, 0 `admit`, 0 custom axioms, 0 `native_decide`** across the entire codebase, enforced by `#guard_msgs in #print axioms` on every top-level theorem.
- **Validation:** passes both `wasm-validate --enable-memory64 --enable-multi-memory` (`wabt`) and V8 `WebAssembly.validate`, plus binary Section `0x05`/`0x0B` structural checks (`208/208` `memory64` flag `0x05`, `i64.const 0` ROM offset).
- **Full `con-leche` E2E Suite:** **691 / 691** agree in sequential mode (`180.2s`) and **691 / 691** agree in `--jobs=4` parallel mode (`327.6s`) — **0 UNSOUND, 0 INCOMPLETE, 0 kindDiff, 0 CRASH, 0 TIMEOUT**.

---

## Formal Guarantees (12 End-to-End Theorems on Committed Wasm64 `checker.wasm`)

Every theorem in [`ConAguaWasm/Bridge/EndToEnd.lean`](./ConAguaWasm/Bridge/EndToEnd.lean) is stated **directly on the committed Wasm64 binary bytes** `checkerWasmBytes` (via `Wasm.decodeModuleBytes checkerWasmBytes = some mod` and Wasm export names `"mem_in"`, `"mem_pb"`, `"mem_sol"`, `"mem_out"`, `"mem_buf"`, `"status"`, `"ca_start"`, `"ca_start_c"`, `"ca_start_a"`, `"ca_check_b"`).

First, [`ConAguaWasm/Bridge/CheckerWasm.lean`](./ConAguaWasm/Bridge/CheckerWasm.lean) proves directly in Lean's kernel (combining `Wasm.Roundtrip` and 18 parallel kernel-checked shards):
- `checkerWasmBytes_eq : checkerWasmBytes = Wasm.encodeModuleBytes checkerModule`
- `checkerWasm_decode : Wasm.decodeModuleBytes checkerWasmBytes = some checkerModule`

Then `EndToEnd.lean` proves all **12 end-to-end soundness and verdict theorems** (every one guarded by `#guard_msgs in #print axioms` to depend strictly on `[propext, Classical.choice, Quot.sound]`):

| Mode | Theorem | Guarantee |
|---|---|---|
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

See [`DESIGN.md`](./DESIGN.md) for the complete architecture, Trusted Computing Base (TCB), demand-grown zero-tailed Wasm64 multi-memory model, in-Wasm read-only protection (`gFrozenRO`), and split kernel-checked binary verification design.

---

## Quickstart

### 1. Node.js CLI (Node.js ≥ 22, zero npm dependencies)

```bash
# Verify a single NDJSON proof export (sequential)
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

> **Note on deeply recursive proofs:** For standard inputs, the CLI runs directly on the main thread with zero thread overhead. If an extreme proof exceeds V8's default ~1 MiB main-thread call stack (e.g., 200,000+ nested frames in `natmul_deep_major.ndjson`), the CLI transparently falls back to a dedicated 256 MiB worker thread without requiring `ulimit` or Node `--stack-size` flags.

### 2. Browser UI (Client-Side Wasm64 / WebAssembly 3.0)

Serve the repository root with any static HTTP server and open `/web/index.html` in a Wasm64 (`memory64` + `multi-memory`) browser (Chrome 133+, Firefox 134+, Edge 133+):

```bash
python3 -m http.server 8080
# Open http://localhost:8080/web/index.html
```

Supports single-file (`ca_start`) and challenge/solution compare (`ca_start_c`), drag-and-drop or pasted NDJSON, transparent `.ndjson.gz` decompression via `DecompressionStream`, and live Web Crypto SHA-256 verification of `checker.wasm`.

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
2. **Full `lake build`** — checks all 4,677 Lean modules and all 13 `#guard_msgs in #print axioms` guards.
3. **Reproducible binary check** — re-runs `lake exe emit-wasm` and asserts `cmp -s` byte-for-byte identity with committed `checker.wasm` (`1,073,073` bytes).
4. **Dual Wasm64 validator & browser harness check** — `wasm-validate --enable-memory64 --enable-multi-memory`, V8 `WebAssembly.validate`, Section `0x05`/`0x0B` structural check (`208/208` `memory64` flag `0x05`, `i64.const 0` ROM offset), JS syntax checks, and live `web/checker.mjs` verification.
5. **Differential test suite** — `ConAguaWasm/Test/DiffEmit.lean` + `wasm-validate --enable-memory64 --enable-multi-memory` + `tests/diff_wasm.mjs` (18/18 cases matching `L.run == Wasm.runModuleBytes == V8` on a 7-memory Wasm64 module).
6. **ConAgua corner fixtures** — 9/9 agree in sequential & `--jobs=4` modes, plus upstream D60 (`natval_escaped_digits.ndjson` exiting 3 as documented in `ConAgua/tests/corners`).
7. **Full `con-leche` E2E suite** — 691/691 fixtures (single-file + `--compare`) in both sequential (`--jobs=1`) and parallel (`--jobs=4`) modes.

---

## Repository Layout

```
.
├── checker.wasm                # Committed, kernel-verified Wasm64 checker (1,073,073 B)
├── pins.bin                    # Nat-op pin table (byte-identical to ConAgua/pins.bin)
├── reasons.json                # 259 human-readable diagnostic reason strings
├── ConAguaWasm.lean            # Root Lean umbrella module
├── ConAguaWasm/
│   ├── Wasm/                   # Wasm 3.0 (memory32 + memory64 + multi-memory) AST, semantics, encoder, decoder, Roundtrip proof
│   ├── Compiler/               # Verified L → Wasm64 compiler, helpers, drivers & simulation proofs
│   ├── Bridge/                 # Split kernel-checked binary equivalence + 12 EndToEnd theorems
│   ├── Emit/Main.lean          # Deterministic `emit-wasm` Wasm64 binary emitter
│   └── Test/DiffEmit.lean      # Differential test emitter (L vs formal Wasm64 vs V8)
├── bin/
│   ├── con-agua-wasm.mjs       # Zero-dependency Node.js CLI (seq + --jobs=N + --compare)
│   └── worker.mjs              # Isolated Wasm64 worker thread (Phase B + deep-stack fallback)
├── web/
│   ├── index.html              # Client-side browser proof checker UI
│   └── checker.mjs             # Zero-dependency browser Wasm64 engine
├── scripts/
│   ├── audit.sh                # 7-gate end-to-end verification & audit script
│   └── e2e.mjs                 # E2E test harness against con-leche / ConAgua suites
├── tests/
│   └── diff_wasm.mjs           # V8 + Wasm64 binary check differential test runner
├── DESIGN.md                   # Detailed architecture & formal verification design
└── README.md
```
