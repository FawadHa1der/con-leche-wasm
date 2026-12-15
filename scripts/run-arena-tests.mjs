#!/usr/bin/env node
// Run Lean Kernel Arena test suite through `bin/con-agua-wasm.mjs` and compare
// every verdict 1-to-1 against `con-agua`'s verdicts in `latest-results.json`.
//
// Usage:
//   node scripts/run-arena-tests.mjs --dir=<arena_tests_dir> [--results=<latest-results.json>]
//        [--jobs=1] [--parallel=4] [--timeout=120] [--wasm=checker.wasm]

import fs from 'node:fs';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, '..');
const BIN = path.join(REPO_ROOT, 'bin', 'con-agua-wasm.mjs');

function parseArgs(argv) {
  const opts = {
    dir: null,
    results: null,
    jobs: 1,
    parallel: 4,
    timeoutSec: 120,
    wasm: path.join(REPO_ROOT, 'checker.wasm'),
    filter: null,
  };
  for (const a of argv) {
    if (a.startsWith('--dir=')) opts.dir = a.slice(6);
    else if (a.startsWith('--results=')) opts.results = a.slice(10);
    else if (a.startsWith('--jobs=')) opts.jobs = Number(a.slice(7));
    else if (a.startsWith('--parallel=')) opts.parallel = Number(a.slice(11));
    else if (a.startsWith('--timeout=')) opts.timeoutSec = Number(a.slice(10));
    else if (a.startsWith('--wasm=')) opts.wasm = path.resolve(a.slice(7));
    else if (a.startsWith('--filter=')) opts.filter = new RegExp(a.slice(9));
    else {
      console.error(`Unknown arg: ${a}`);
      process.exit(2);
    }
  }
  if (!opts.dir) {
    console.error('Usage: node scripts/run-arena-tests.mjs --dir=<tests_dir> [--results=<latest-results.json>] [--jobs=N] [--parallel=N]');
    process.exit(2);
  }
  return opts;
}

function walkNdjson(dir, out = []) {
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) walkNdjson(full, out);
    else if (ent.isFile() && ent.name.endsWith('.ndjson')) out.push(full);
  }
  return out;
}

function relToTestName(rel) {
  let s = rel.replace(/\\/g, '/');
  for (const pref of ['good/', 'bad/', 'weird/', 'ugly/']) {
    if (s.startsWith(pref)) {
      s = s.slice(pref.length);
      break;
    }
  }
  return s.endsWith('.ndjson') ? s.slice(0, -7) : s;
}

function exitCodeToStatus(code) {
  if (code === 0) return 'accepted';
  if (code === 1) return 'rejected';
  if (code === 2) return 'declined';
  return 'error';
}

function runOne(file, opts) {
  return new Promise((resolve) => {
    const t0 = performance.now();
    const args = [`--jobs=${opts.jobs}`, `--wasm=${opts.wasm}`, file];
    const child = spawn(process.execPath, [BIN, ...args], {
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    let stdout = '';
    let stderr = '';
    let timedOut = false;
    child.stdout.on('data', (d) => { stdout += d.toString(); });
    child.stderr.on('data', (d) => { stderr += d.toString(); });
    const timer = setTimeout(() => {
      timedOut = true;
      child.kill('SIGKILL');
    }, opts.timeoutSec * 1000);
    child.on('close', (code, signal) => {
      clearTimeout(timer);
      resolve({
        code,
        signal,
        timedOut,
        stdout: stdout.trim(),
        stderr: stderr.trim(),
        ms: performance.now() - t0,
      });
    });
  });
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  const rootDir = path.resolve(opts.dir);
  let files = walkNdjson(rootDir).sort();
  if (opts.filter) {
    files = files.filter((f) => opts.filter.test(path.relative(rootDir, f)));
  }

  const expectedByTest = new Map();
  const outcomeByTest = new Map();
  if (opts.results) {
    const raw = JSON.parse(fs.readFileSync(opts.results, 'utf8'));
    for (const t of raw.tests || []) {
      outcomeByTest.set(t.name, t.outcome);
    }
    for (const r of raw.results || []) {
      if (r.checker === 'con-agua') {
        expectedByTest.set(r.test, r);
      }
    }
  }

  let nextIdx = 0;
  let doneCount = 0;
  let passed = 0;
  let unsound = 0;
  let mismatch = 0;
  let crashes = 0;
  let timeouts = 0;
  const statusCounts = { accepted: 0, rejected: 0, declined: 0, error: 0 };
  const failures = [];
  const slow = [];
  const tStart = performance.now();

  async function worker() {
    while (true) {
      const i = nextIdx++;
      if (i >= files.length) break;
      const file = files[i];
      const rel = path.relative(rootDir, file);
      const name = relToTestName(rel);
      const res = await runOne(file, opts);
      slow.push({ name, rel, ms: res.ms, status: exitCodeToStatus(res.code) });
      doneCount++;
      if (res.ms >= 5000 || doneCount % 25 === 0 || doneCount === files.length) {
        const elapsed = ((performance.now() - tStart) / 1000).toFixed(1);
        const tag = res.ms >= 5000 ? ` (${name}: ${(res.ms / 1000).toFixed(1)}s)` : '';
        console.log(`  [${doneCount}/${files.length}] ${elapsed}s elapsed${tag}`);
      }

      if (res.timedOut) {
        timeouts++;
        failures.push({ name, rel, kind: 'TIMEOUT', detail: `>${opts.timeoutSec}s` });
        continue;
      }
      if (res.signal || res.code === null) {
        crashes++;
        failures.push({ name, rel, kind: 'CRASH', detail: `signal=${res.signal} stderr=${res.stderr}` });
        continue;
      }

      const actual = exitCodeToStatus(res.code);
      statusCounts[actual] = (statusCounts[actual] || 0) + 1;

      const ref = expectedByTest.get(name);
      const arenaOutcome = outcomeByTest.get(name) || (rel.startsWith('good/') ? 'accept' : rel.startsWith('bad/') ? 'reject' : null);

      // Check soundness against Arena ground truth
      if (arenaOutcome === 'reject' && actual === 'accepted') {
        unsound++;
        failures.push({ name, rel, kind: 'UNSOUND', detail: `accepted a reject test! stdout=${res.stdout}` });
        continue;
      }

      // Check 1-to-1 parity with con-agua (if reference results provided)
      if (ref) {
        if (actual !== ref.status) {
          mismatch++;
          failures.push({
            name,
            rel,
            kind: 'MISMATCH_CON_AGUA',
            detail: `actual=${actual} (exit ${res.code}, stdout=${JSON.stringify(res.stdout)}, stderr=${JSON.stringify(res.stderr)}) vs con-agua=${ref.status} (exit ${ref.exit_code})`,
          });
          continue;
        }
      } else if (arenaOutcome === 'accept' && actual !== 'accepted') {
        mismatch++;
        failures.push({
          name,
          rel,
          kind: 'MISMATCH_OUTCOME',
          detail: `actual=${actual} vs expected=${arenaOutcome} (stdout=${JSON.stringify(res.stdout)})`,
        });
        continue;
      } else if (arenaOutcome === 'reject' && actual !== 'rejected' && actual !== 'declined') {
        mismatch++;
        failures.push({
          name,
          rel,
          kind: 'MISMATCH_OUTCOME',
          detail: `actual=${actual} vs expected=${arenaOutcome} (stdout=${JSON.stringify(res.stdout)})`,
        });
        continue;
      }

      passed++;
    }
  }

  const workers = Array.from({ length: Math.max(1, opts.parallel) }, () => worker());
  await Promise.all(workers);

  const totalSec = ((performance.now() - tStart) / 1000).toFixed(2);
  slow.sort((a, b) => b.ms - a.ms);

  console.log(`Arena suite (--jobs=${opts.jobs}, ${files.length} files, ${totalSec}s):`);
  console.log(`  PASSED=${passed}/${files.length}  UNSOUND=${unsound}  MISMATCH=${mismatch}  CRASH=${crashes}  TIMEOUT=${timeouts}`);
  console.log(`  Verdicts: accepted=${statusCounts.accepted} rejected=${statusCounts.rejected} declined=${statusCounts.declined} error=${statusCounts.error}`);
  console.log('  Top 5 slowest:');
  for (const s of slow.slice(0, 5)) {
    console.log(`    ${(s.ms / 1000).toFixed(2)}s  [${s.status}]  ${s.name}`);
  }
  if (failures.length > 0) {
    console.error('\nFAILURES:');
    for (const f of failures) {
      console.error(`  [${f.kind}] ${f.name} (${f.rel}): ${f.detail}`);
    }
    process.exit(1);
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(2);
});
