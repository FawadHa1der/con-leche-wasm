#!/usr/bin/env node
// Standalone zero-dependency E2E test harness for con-agua-wasm.
// Mirrors ConAgua/scripts/diff-e2e.py across con-leche's e2e-expected.txt
// (single-file + --compare argument rows), arena-expected.txt, and ConAgua corners.

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import zlib from 'node:zlib';
import { spawn, execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, '..');

const ALLOW = { 'e2e/stack_fuel_offset.ndjson': 900 };
const T_LOOP = 10;

function parseArgs(argv) {
  const opts = {
    bin: path.join(REPO_ROOT, 'bin', 'con-agua-wasm.mjs'),
    jobs: 1,
    parallel: 2,
    timeout: 300,
    tests: path.join(REPO_ROOT, '.lake', 'packages', 'con-leche', 'tests'),
    only: null,
    includeArena: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a.startsWith('--bin=')) opts.bin = path.resolve(a.slice(6));
    else if (a.startsWith('--jobs=')) opts.jobs = Number.parseInt(a.slice(7), 10);
    else if (a.startsWith('--parallel=')) opts.parallel = Number.parseInt(a.slice(11), 10);
    else if (a.startsWith('--timeout=')) opts.timeout = Number.parseFloat(a.slice(10));
    else if (a.startsWith('--tests=')) opts.tests = path.resolve(a.slice(8));
    else if (a.startsWith('--only=')) opts.only = new RegExp(a.slice(7));
    else if (a === '--include-arena') opts.includeArena = true;
    else {
      console.error(`unknown arg: ${a}`);
      process.exit(2);
    }
  }
  return opts;
}

function readExpectations(filePath) {
  const rows = [];
  for (const line of fs.readFileSync(filePath, 'utf8').split(/\r?\n/)) {
    const w = line.trim().split(/\s+/);
    if (w.length >= 2 && /^\d+$/.test(w[0])) {
      rows.push({ want: Number.parseInt(w[0], 10), rest: w.slice(1) });
    }
  }
  return rows;
}

function readFlagged(testsDir) {
  const out = new Map();
  const shPath = path.join(testsDir, 'arena.sh');
  if (!fs.existsSync(shPath)) return out;
  const txt = fs.readFileSync(shPath, 'utf8');
  const m = txt.match(/declare -A E2E_FLAGS=\(([\s\S]*?)\n\)/);
  if (!m) return out;
  for (const match of m[1].matchAll(/\[([^\]]+)\]=(\S+)/g)) {
    out.set(match[1], match[2]);
  }
  return out;
}

function materializeFile(srcPath, dstPath) {
  if (fs.existsSync(srcPath)) return srcPath;
  const gzPath = srcPath + '.gz';
  if (fs.existsSync(gzPath)) {
    if (!fs.existsSync(dstPath)) {
      fs.mkdirSync(path.dirname(dstPath), { recursive: true });
      const raw = zlib.gunzipSync(fs.readFileSync(gzPath));
      fs.writeFileSync(dstPath, raw);
    }
    return dstPath;
  }
  return null;
}

function collectFixtures(testsDir, workDir, includeArena) {
  const flagged = readFlagged(testsDir);
  const fixtures = [];
  const missing = [];
  const skipped = [];

  const e2eRows = readExpectations(path.join(testsDir, 'e2e-expected.txt'));
  for (const { want, rest } of e2eRows) {
    if (rest[0].startsWith('-')) {
      // Argument row (e.g. --compare -- chal.ndjson sol.ndjson)
      const args = rest.map((tok) => {
        if (tok.endsWith('.ndjson')) {
          const resolved = materializeFile(
            path.join(testsDir, 'e2e', tok),
            path.join(workDir, 'e2e', tok)
          );
          if (!resolved) missing.push(`args/${tok}`);
          return resolved || tok;
        }
        return tok;
      });
      fixtures.push({ id: 'args/' + rest.join(' '), args, want });
    } else {
      const rel = rest[0];
      if (flagged.has(rel)) {
        skipped.push({ id: 'e2e/' + rel, flags: flagged.get(rel) });
        continue;
      }
      const resolved = materializeFile(
        path.join(testsDir, 'e2e', rel),
        path.join(workDir, 'e2e', rel)
      );
      if (!resolved) {
        missing.push('e2e/' + rel);
      } else {
        fixtures.push({ id: 'e2e/' + rel, args: [resolved], want });
      }
    }
  }

  const tarball = path.join(testsDir, 'arena', 'lean-arena-tests.tar.gz');
  const arenaExp = path.join(testsDir, 'arena-expected.txt');
  if (includeArena && fs.existsSync(tarball) && fs.existsSync(arenaExp)) {
    const arenaDir = path.join(workDir, 'arena');
    fs.mkdirSync(arenaDir, { recursive: true });
    execFileSync('tar', ['-xzf', tarball, '-C', arenaDir]);
    for (const { want, rest } of readExpectations(arenaExp)) {
      const rel = rest[0];
      const p = path.join(arenaDir, rel);
      if (!fs.existsSync(p)) missing.push('arena/' + rel);
      else fixtures.push({ id: 'arena/' + rel, args: [p], want });
    }
  }

  return { fixtures, missing, skipped };
}

function runOne(bin, jobs, defaultTimeout, fx) {
  return new Promise((resolve) => {
    const cliArgs = (jobs > 1 ? [`--jobs=${jobs}`] : []).concat(fx.args);
    let timeoutSec = Math.max(defaultTimeout, ALLOW[fx.id] || 0);
    if (fx.want === 124) timeoutSec = Math.min(timeoutSec, T_LOOP);

    const t0 = performance.now();
    const child = spawn(bin, cliArgs, { stdio: ['ignore', 'pipe', 'pipe'] });
    let stdout = '';
    let stderr = '';
    child.stdout.on('data', (c) => { stdout += c.toString('utf8'); });
    child.stderr.on('data', (c) => { stderr += c.toString('utf8'); });

    let timedOut = false;
    const timer = setTimeout(() => {
      timedOut = true;
      child.kill('SIGKILL');
    }, Math.round(timeoutSec * 1000));

    child.on('close', (code, signal) => {
      clearTimeout(timer);
      const dt = (performance.now() - t0) / 1000;
      const rc = timedOut ? null : signal ? -1 : code;
      const lines = stdout.trim().split(/\r?\n/).filter(Boolean);
      let out = rc === null ? 'timeout' : (lines[lines.length - 1] || '');
      if (stderr.trim()) out += ` [stderr: ${stderr.trim().slice(0, 160)}]`;

      let cls;
      if (rc === null) cls = fx.want === 124 ? 'agree' : 'TIMEOUT';
      else if (rc === 0) cls = fx.want === 0 ? 'agree' : 'UNSOUND';
      else if (rc === 1 || rc === 2 || rc === 3) cls = fx.want === 0 ? 'INCOMPLETE' : 'agree';
      else cls = 'CRASH';

      resolve({ id: fx.id, want: fx.want, rc, out, cls, dt });
    });
  });
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'con-agua-wasm-e2e-'));
  try {
    const { fixtures, missing, skipped } = collectFixtures(opts.tests, workDir, opts.includeArena);
    if (missing.length > 0) {
      for (const m of missing) console.error(`MISSING ${m}`);
      process.exitCode = 2;
      return;
    }
    for (const s of skipped) {
      console.log(`SKIPPED    ${s.id}: con-leche runs it with ${s.flags}`);
    }
    let todo = opts.only ? fixtures.filter((f) => opts.only.test(f.id)) : fixtures;
    // Largest inputs first so slow cases don't serialize at the tail
    const totalSize = (fx) =>
      fx.args.reduce((acc, a) => acc + (fs.existsSync(a) && fs.statSync(a).isFile() ? fs.statSync(a).size : 0), 0);
    todo.sort((a, b) => totalSize(b) - totalSize(a));

    const t0 = performance.now();
    const results = [];
    let nextIdx = 0;
    const workers = Array.from({ length: Math.max(1, opts.parallel) }, async () => {
      while (true) {
        const i = nextIdx++;
        if (i >= todo.length) break;
        const r = await runOne(opts.bin, opts.jobs, opts.timeout, todo[i]);
        results.push(r);
        if (r.cls !== 'agree') {
          console.log(`${r.cls.padEnd(10)} ${r.id}: expect ${r.want}, exit ${r.rc} (${r.out})`);
        }
      }
    });
    await Promise.all(workers);
    const wall = (performance.now() - t0) / 1000;

    const counts = { agree: 0, UNSOUND: 0, INCOMPLETE: 0, CRASH: 0, TIMEOUT: 0 };
    let acc = 0;
    let kindDiff = 0;
    for (const r of results) {
      counts[r.cls] = (counts[r.cls] || 0) + 1;
      if (r.cls === 'agree' && r.want === 0) acc++;
      if (r.cls === 'agree' && (r.rc === 1 || r.rc === 2) && (r.want === 1 || r.want === 2) && r.rc !== r.want) {
        kindDiff++;
      }
    }
    const modeLabel = opts.jobs > 1 ? `--jobs=${opts.jobs}` : 'sequential';
    console.log(`\ne2e (${modeLabel}): ${results.length} fixtures in ${wall.toFixed(1)}s`);
    console.log(`  agree       ${counts.agree} (${acc} accepted, ${counts.agree - acc} not accepted)`);
    console.log(`  kindDiff    ${kindDiff}`);
    console.log(`  UNSOUND     ${counts.UNSOUND}`);
    console.log(`  INCOMPLETE  ${counts.INCOMPLETE}`);
    console.log(`  CRASH       ${counts.CRASH}`);
    console.log(`  TIMEOUT     ${counts.TIMEOUT}`);
    const slowest = [...results].sort((a, b) => b.dt - a.dt).slice(0, 3);
    console.log('  slowest     ' + slowest.map((r) => `${r.id} ${r.dt.toFixed(1)}s`).join(', '));

    process.exitCode = counts.agree === results.length ? 0 : 1;
  } finally {
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

main();
