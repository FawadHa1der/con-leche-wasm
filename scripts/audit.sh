#!/usr/bin/env bash
# End-to-end verification and audit gate for con-agua-wasm.
# Exits 0 ONLY if:
#   1. Full `lake build` succeeds with 0 errors and 0 warnings (including all `#guard_msgs in #print axioms`).
#   2. ZERO `sorry`, `admit`, `axiom`, or `native_decide` appear anywhere in `ConAguaWasm/`.
#   3. Re-emitting `checker.wasm` from `lake exe emit-wasm` reproduces the committed `checker.wasm` byte-for-byte.
#   4. `checker.wasm` passes BOTH `wasm-validate --enable-memory64 --enable-multi-memory` (wabt) AND Node/V8 `WebAssembly.validate`.
#   5. Differential test suite (`DiffEmit` + `tests/diff_wasm.mjs`) passes 100%.
#   6. Full E2E test suite (`scripts/e2e.mjs`) passes in BOTH sequential and `--jobs=4` parallel modes
#      (0 UNSOUND, 0 INCOMPLETE, 0 CRASH, 0 TIMEOUT), plus ConAgua corner tests.

set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "=== [1/7] Checking for forbidden proof shortcuts (sorry / admit / axiom / native_decide) ==="
python3 - <<'PY'
import pathlib, re, sys

def strip_lean_comments_and_strings(src: str) -> str:
    out = []
    i, n = 0, len(src)
    depth = 0
    in_str = False
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ''
        if depth > 0:
            if c == '/' and nxt == '-':
                depth += 1
                out.append('  ')
                i += 2
            elif c == '-' and nxt == '/':
                depth -= 1
                out.append('  ')
                i += 2
            else:
                out.append('\n' if c == '\n' else ' ')
                i += 1
        elif in_str:
            if c == '\\' and i + 1 < n:
                out.append('\n' if nxt == '\n' else ' ')
                out.append(' ')
                i += 2
            elif c == '"':
                in_str = False
                out.append(' ')
                i += 1
            else:
                out.append('\n' if c == '\n' else ' ')
                i += 1
        else:
            if c == '/' and nxt == '-':
                depth = 1
                out.append('  ')
                i += 2
            elif c == '-' and nxt == '-':
                while i < n and src[i] != '\n':
                    out.append(' ')
                    i += 1
            elif c == '"':
                in_str = True
                out.append(' ')
                i += 1
            else:
                out.append(c)
                i += 1
    return ''.join(out)

bad = []
pat_shortcut = re.compile(r'\b(sorry|admit|native_decide)\b')
pat_axiom = re.compile(r'^\s*(?:private\s+|protected\s+)?axiom\b')

for p in sorted(pathlib.Path('ConAguaWasm').rglob('*.lean')):
    cleaned = strip_lean_comments_and_strings(p.read_text(encoding='utf-8'))
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        m = pat_shortcut.search(line)
        if m:
            bad.append(f'{p}:{lineno}: forbidden token {m.group(1)!r}')
        if pat_axiom.match(line):
            bad.append(f'{p}:{lineno}: forbidden custom axiom declaration')

if bad:
    for item in bad:
        print('FAIL:', item, file=sys.stderr)
    sys.exit(1)
print('PASS: zero sorry, admit, custom axiom, or native_decide in ConAguaWasm/')
PY

echo "=== [2/7] Full Lean kernel build & #guard_msgs axiom checks ==="
lake build

echo "=== [3/7] Verifying committed checker.wasm matches emit-wasm byte-for-byte ==="
TMP_WASM="$(mktemp /tmp/con_agua_wasm_reemit.XXXXXX.wasm)"
trap 'rm -f "$TMP_WASM"' EXIT
lake build emit-wasm
lake exe emit-wasm "$TMP_WASM"
cmp -s checker.wasm "$TMP_WASM"
echo "PASS: checker.wasm matches emit-wasm output byte-for-byte ($(wc -c < checker.wasm) bytes)"
sha256sum checker.wasm

echo "=== [4/7] Validating Wasm64 checker.wasm (wabt + V8 + memory64 binary check), JS/browser harnesses & dist/ bundle ==="
wasm-validate --enable-memory64 --enable-multi-memory checker.wasm
node --check bin/io.mjs
node --check bin/con-agua-wasm.mjs
node --check bin/worker.mjs
node --check web/checker.mjs
node --check web/worker.mjs
node --check scripts/build-site.mjs
node --check scripts/e2e.mjs
node --check scripts/run-arena-tests.mjs
node --check tests/diff_wasm.mjs
node scripts/build-site.mjs
test -f dist/index.html && test -f dist/checker.html && test -f dist/styles.css && test -f dist/_headers && cmp -s checker.wasm dist/checker.wasm
node --input-type=module -e '
  import fs from "node:fs";
  import { ConAguaWasmChecker, sha256Hex } from "./web/checker.mjs";
  const bytes = new Uint8Array(fs.readFileSync("checker.wasm"));
  if (!WebAssembly.validate(bytes)) {
    console.error("FAIL: V8 WebAssembly.validate returned false");
    process.exit(1);
  }
  const readULEB = (buf, pos) => {
    let val = 0n, shift = 0n;
    while (true) {
      const b = buf[pos++];
      val |= BigInt(b & 0x7f) << shift;
      if ((b & 0x80) === 0) return [val, pos];
      shift += 7n;
    }
  };
  let pos = 8, memCount = 0, mem64Count = 0, tableCount = 0, elemCount = 0, dataOk = false;
  while (pos < bytes.length) {
    const id = bytes[pos++];
    const [len, next] = readULEB(bytes, pos);
    if (id === 0x04) {
      const [cnt] = readULEB(bytes, next);
      tableCount = Number(cnt);
    } else if (id === 0x05) {
      let p = next;
      const [cnt, p1] = readULEB(bytes, p);
      memCount = Number(cnt);
      p = p1;
      for (let i = 0; i < memCount; i++) {
        const flags = bytes[p++];
        if (flags !== 0x05) {
          console.error(`FAIL: checker.wasm memory ${i} flags=0x${flags.toString(16)} (expected 0x05 memory64+max)`);
          process.exit(1);
        }
        mem64Count++;
        [, p] = readULEB(bytes, p);
        [, p] = readULEB(bytes, p);
      }
    } else if (id === 0x09) {
      const [cnt] = readULEB(bytes, next);
      elemCount = Number(cnt);
    } else if (id === 0x0B) {
      let p = next;
      const [cnt, p1] = readULEB(bytes, p);
      p = p1;
      const mode = bytes[p++];
      if (mode === 0x02) [, p] = readULEB(bytes, p);
      if (Number(cnt) === 1 && bytes[p] === 0x42 && bytes[p + 1] === 0x00 && bytes[p + 2] === 0x0B) {
        dataOk = true;
      }
    }
    pos = next + Number(len);
  }
  if (memCount !== 209 || mem64Count !== 209 || tableCount !== 1 || elemCount !== 1 || !dataOk) {
    console.error(`FAIL: Wasm64 structural check failed (memCount=${memCount}, mem64Count=${mem64Count}, tableCount=${tableCount}, elemCount=${elemCount}, dataOk=${dataOk})`);
    process.exit(1);
  }
  const mod = new WebAssembly.Module(bytes);
  const exports = WebAssembly.Module.exports(mod).map(e => `${e.name}:${e.kind}`);
  const pins = new Uint8Array(fs.readFileSync("pins.bin"));
  const reasons = JSON.parse(fs.readFileSync("reasons.json", "utf8"));
  const hash = await sha256Hex(bytes);
  const chk = new ConAguaWasmChecker(mod, bytes, pins, reasons, hash);
  const sample = fs.readFileSync(".lake/packages/con-leche/tests/e2e/indexed_vec.ndjson");
  const r = chk.checkSingle(new Uint8Array(sample));
  if (r.exitCode !== 0 || r.kind !== "accept") {
    console.error("FAIL: web/checker.mjs smoke test failed:", r);
    process.exit(1);
  }
  const deepSample = fs.readFileSync(".lake/packages/con-leche/tests/e2e/natmul_deep_major.ndjson");
  const rd = chk.checkSingle(new Uint8Array(deepSample));
  if (rd.exitCode !== 0 || rd.kind !== "accept") {
    console.error("FAIL: web/checker.mjs main-thread natmul_deep_major failed:", rd);
    process.exit(1);
  }
  console.log(`PASS: Wasm64 (${mem64Count}/${memCount} memory64, ${tableCount} table, ${elemCount} elem, i64.const 0 ROM), V8 validate=true, main-thread indexed_vec ACCEPT (${r.elapsedMs.toFixed(0)}ms) & natmul_deep_major ACCEPT (${rd.elapsedMs.toFixed(0)}ms), exports: ${exports.join(", ")}`);
'

echo "=== [5/7] Differential test suite (L vs formal Wasm64 vs V8 vs wasm-validate) ==="
lake env lean --run ConAguaWasm/Test/DiffEmit.lean /tmp/con_agua_audit_diff.wasm /tmp/con_agua_audit_diff.json
wasm-validate --enable-memory64 --enable-multi-memory /tmp/con_agua_audit_diff.wasm
node tests/diff_wasm.mjs /tmp/con_agua_audit_diff.wasm /tmp/con_agua_audit_diff.json
rm -f /tmp/con_agua_audit_diff.wasm /tmp/con_agua_audit_diff.json

echo "=== [6/7] ConAgua corner fixtures (sequential + --jobs=4; D60 checked explicitly) ==="
node scripts/e2e.mjs --tests=.lake/packages/ConAgua/tests/corners --jobs=1 --parallel=2 --only='^(?!e2e/natval_escaped_digits\.ndjson$)'
node scripts/e2e.mjs --tests=.lake/packages/ConAgua/tests/corners --jobs=4 --parallel=2 --only='^(?!e2e/natval_escaped_digits\.ndjson$)'
node -e '
  const fs = require("fs"), zlib = require("zlib"), { spawnSync } = require("child_process");
  const raw = zlib.gunzipSync(fs.readFileSync(".lake/packages/ConAgua/tests/corners/e2e/natval_escaped_digits.ndjson.gz"));
  const tmp = "/tmp/con_agua_d60_check.ndjson";
  fs.writeFileSync(tmp, raw);
  const r = spawnSync("./bin/con-agua-wasm.mjs", [tmp], { encoding: "utf8" });
  fs.unlinkSync(tmp);
  if (r.status !== 3) { console.error("FAIL: D60 natval_escaped_digits expected exit 3, got", r.status); process.exit(1); }
  console.log("PASS: upstream D60 natval_escaped_digits exits 3 as documented in ConAgua/tests/corners");
'

echo "=== [7/7] Full con-leche E2E suite (sequential + --jobs=4, single-file + --compare) ==="
node scripts/e2e.mjs --tests=.lake/packages/con-leche/tests --jobs=1 --parallel=2
node scripts/e2e.mjs --tests=.lake/packages/con-leche/tests --jobs=4 --parallel=2

echo "=== ALL 7 AUDIT GATES PASSED ==="
