#!/usr/bin/env node
// Node.js CLI harness for con-agua-wasm (zero external npm dependencies).
// Streams inputs directly into Wasm64 (memory64 + multi-memory) in 64 MiB chunks,
// supporting proof files up to Wasm64's 16 GiB per-memory ceiling without Node's 2 GiB Buffer cap.
// Exact exit codes and stdout formatting matching ConAgua/main.c:
//   0: accept
//   1: rejected[: <reason>]
//   2: declined[: <reason>]
//   3: error[: <reason>] | exhausted | ok <dec> | usage/IO error

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { Worker } from 'node:worker_threads';
import {
  ACCEPT,
  HIGH_BIT,
  openInputSpec,
  loadInputSpecIntoMem,
  extractFrozenBufferShared,
} from './io.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, '..');
const WORKER_URL = new URL('./worker.mjs', import.meta.url);
const WORKER_STACK_MB = 256;

function isStackOverflow(err) {
  return err instanceof RangeError && /call stack/i.test(err.message);
}

function runWorkerOnce(workerData) {
  return new Promise((resolve) => {
    const w = new Worker(WORKER_URL, {
      workerData,
      resourceLimits: { stackSizeMb: WORKER_STACK_MB },
    });
    let settled = false;
    w.on('message', (msg) => {
      settled = true;
      resolve(msg);
    });
    w.on('error', (err) => {
      if (!settled) {
        settled = true;
        resolve({ ok: false, failed: true, trap: true, message: err.message });
      }
    });
    w.on('exit', (code) => {
      if (!settled) {
        settled = true;
        resolve(
          code === 0
            ? { ok: true, failed: false }
            : { ok: false, failed: true, trap: true, message: `worker exited with code ${code}` }
        );
      }
    });
  });
}

function loadReasons() {
  const reasonsPath = path.join(REPO_ROOT, 'reasons.json');
  try {
    return JSON.parse(fs.readFileSync(reasonsPath, 'utf8'));
  } catch {
    return [''];
  }
}

function printVerdict(status, res, reasons, quiet) {
  const out = (line) => {
    if (!quiet) process.stdout.write(line + '\n');
  };
  if (status === 0 && res === ACCEPT) {
    out('accept');
    return 0;
  }
  if (status === 0) {
    out(`ok ${res.toString()}`);
    return 3;
  }
  if (status === 1) {
    out('exhausted');
    return 3;
  }
  const cls = Number(res & 3n);
  const whyBig = res >> 2n;
  const why = whyBig <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(whyBig) : -1;
  const msg = why >= 0 && why < reasons.length ? reasons[why] : 'unknown reason';
  const sep = whyBig !== 0n ? ': ' : '';
  if (cls === 1) {
    out(`rejected${sep}${msg}`);
    return 1;
  }
  if (cls === 2) {
    out(`declined${sep}${msg}`);
    return 2;
  }
  out(`error${sep}${msg}`);
  return 3;
}

function parseJobsFlag(arg) {
  if (!arg.startsWith('--jobs=')) return -1;
  const val = arg.slice(7);
  if (!/^[0-9]+$/.test(val)) return 0;
  const n = Number.parseInt(val, 10);
  return n >= 1 ? n : 0;
}

function usage(prog) {
  process.stderr.write(
    `usage: ${prog} [--jobs=N] [--pins=PATH] [--wasm=PATH] [--quiet] FILE\n` +
    `       ${prog} [--jobs=N] --compare [--pins=PATH] [--wasm=PATH] [--quiet] [--] CHALLENGE SOLUTION\n`
  );
  return 3;
}

async function runPhaseA(mod, inSpec, solSpec, pinsSpec) {
  try {
    const inst = new WebAssembly.Instance(mod);
    const { ca_start_a, ca_start_ac, mem_in, mem_pb, mem_sol, mem_out, status } = inst.exports;
    const inLen = loadInputSpecIntoMem(mem_in, inSpec);
    const pinsLen = loadInputSpecIntoMem(mem_pb, pinsSpec);
    let rawRes;
    if (solSpec !== null) {
      const solLen = loadInputSpecIntoMem(mem_sol, solSpec);
      rawRes = ca_start_ac(inLen, solLen, pinsLen);
    } else {
      rawRes = ca_start_a(inLen, pinsLen);
    }
    const res = BigInt.asUintN(64, rawRes);
    const st = status.value >>> 0;
    if (!(st === 0 && res >= HIGH_BIT)) {
      return { ok: true, status: st, res, hasBuf: false };
    }
    const extracted = extractFrozenBufferShared(mem_out);
    if (!extracted.valid) {
      return { ok: true, status: 2, res: 0n, hasBuf: false };
    }
    return {
      ok: true,
      status: st,
      res,
      hasBuf: true,
      lenWords: extracted.lenWords,
      bufTotalBytes: extracted.totalBytes,
      bufSlices: extracted.slices,
    };
  } catch (err) {
    if (!isStackOverflow(err)) {
      return { ok: false, message: err instanceof Error ? err.message : String(err) };
    }
    // Deep-stack fallback in a dedicated 256 MiB worker thread
    const msg = await runWorkerOnce({ mode: 'phaseA', module: mod, inSpec, solSpec, pinsSpec });
    if (!msg.ok) return msg;
    return {
      ok: true,
      status: msg.status,
      res: BigInt(msg.res),
      hasBuf: !!msg.hasBuf,
      lenWords: msg.lenWords ? BigInt(msg.lenWords) : 0n,
      bufTotalBytes: msg.bufTotalBytes || 0,
      bufSlices: msg.bufSlices || null,
    };
  }
}

async function runParallel(mod, jobs, inSpec, solSpec, pinsSpec, reasons, quiet) {
  const phaseA = await runPhaseA(mod, inSpec, solSpec, pinsSpec);
  if (!phaseA.ok) {
    process.stderr.write(`error: wasm phase A failed: ${phaseA.message}\n`);
    return 3;
  }
  const { status: st, res, hasBuf, lenWords, bufTotalBytes, bufSlices } = phaseA;
  if (!hasBuf || !(st === 0 && res >= HIGH_BIT)) {
    return printVerdict(st, res, reasons, quiet);
  }

  const totalJobs = res - HIGH_BIT;
  if (totalJobs === 0n) {
    return printVerdict(0, ACCEPT, reasons, quiet);
  }

  const ctrlBuf = new SharedArrayBuffer(16);
  const numWorkers = Number(totalJobs < BigInt(jobs) ? totalJobs : BigInt(jobs));

  const results = await Promise.all(
    Array.from({ length: numWorkers }, () =>
      runWorkerOnce({
        mode: 'phaseB',
        module: mod,
        bufSlices,
        bufTotalBytes,
        bufWords: lenWords.toString(),
        totalJobs: totalJobs.toString(),
        ctrlBuf,
      })
    )
  );

  // Report the failure with the smallest job index j (matching ConAgua/main.c).
  let firstFail = null;
  let trapFail = null;
  for (const r of results) {
    if (!r.failed) continue;
    if (r.trap) {
      if (!trapFail) trapFail = r;
      continue;
    }
    const j = BigInt(r.j);
    if (!firstFail || j < firstFail.j) {
      firstFail = { j, status: r.status, res: BigInt(r.res) };
    }
  }
  if (firstFail) {
    return printVerdict(firstFail.status, firstFail.res, reasons, quiet);
  }
  if (trapFail) {
    process.stderr.write(`error: wasm worker trap: ${trapFail.message}\n`);
    return 3;
  }
  return printVerdict(0, ACCEPT, reasons, quiet);
}

async function runSingle(mod, inSpec, solSpec, pinsSpec, reasons, quiet) {
  try {
    const inst = new WebAssembly.Instance(mod);
    const { ca_start, ca_start_c, mem_in, mem_pb, mem_sol, status } = inst.exports;
    const inLen = loadInputSpecIntoMem(mem_in, inSpec);
    const pinsLen = loadInputSpecIntoMem(mem_pb, pinsSpec);
    let rawRes;
    if (solSpec !== null) {
      const solLen = loadInputSpecIntoMem(mem_sol, solSpec);
      rawRes = ca_start_c(inLen, solLen, pinsLen);
    } else {
      rawRes = ca_start(inLen, pinsLen);
    }
    const res = BigInt.asUintN(64, rawRes);
    const st = status.value >>> 0;
    return printVerdict(st, res, reasons, quiet);
  } catch (err) {
    if (!isStackOverflow(err)) {
      process.stderr.write(`error: wasm execution failed: ${err.message}\n`);
      return 3;
    }
    // Deep-stack fallback in a dedicated 256 MiB worker thread
    const msg = await runWorkerOnce({ mode: 'single', module: mod, inSpec, solSpec, pinsSpec });
    if (!msg.ok) {
      process.stderr.write(`error: wasm execution failed: ${msg.message}\n`);
      return 3;
    }
    return printVerdict(msg.status, BigInt(msg.res), reasons, quiet);
  }
}

async function main() {
  const prog = path.basename(process.argv[1] || 'con-agua-wasm');
  const args = process.argv.slice(2);
  let jobs = 1;
  let cmp = false;
  let quiet = false;
  let pinsPath = path.join(REPO_ROOT, 'pins.bin');
  let wasmPath = path.join(REPO_ROOT, 'checker.wasm');

  let idx = 0;
  while (idx < args.length) {
    const a = args[idx];
    const jn = parseJobsFlag(a);
    if (jn === 0) {
      process.stderr.write('bad --jobs\n');
      process.exit(3);
    }
    if (jn > 0) {
      jobs = jn;
      idx++;
    } else if (a === '--compare' && !cmp) {
      cmp = true;
      idx++;
    } else if (a === '--quiet') {
      quiet = true;
      idx++;
    } else if (a.startsWith('--pins=')) {
      pinsPath = a.slice(7);
      idx++;
    } else if (a.startsWith('--wasm=')) {
      wasmPath = a.slice(7);
      idx++;
    } else {
      break;
    }
  }

  const rest = args.slice(idx);
  const reasons = loadReasons();

  let fileA;
  let fileB = null;
  if (cmp) {
    const fargs = rest[0] === '--' ? rest.slice(1) : rest;
    if (fargs.length !== 2) {
      process.stderr.write(`${prog}: --compare takes two files, a challenge and its solution\n`);
      process.exit(3);
    }
    if (fargs[0] === fargs[1]) {
      process.stderr.write(`${prog}: --compare takes two different files, a challenge and its solution\n`);
      process.exit(3);
    }
    fileA = fargs[0];
    fileB = fargs[1];
  } else {
    const fargs = rest[0] === '--' ? rest.slice(1) : rest;
    if (fargs.length !== 1) {
      process.exit(usage(prog));
    }
    fileA = fargs[0];
  }

  let wasmBytes, pinsSpec, inSpec, solSpec = null;
  try {
    wasmBytes = fs.readFileSync(wasmPath);
    pinsSpec = openInputSpec(pinsPath);
    inSpec = openInputSpec(fileA);
    if (fileB !== null) {
      solSpec = openInputSpec(fileB);
    }
  } catch (err) {
    process.stderr.write(`error: ${err.message}\n`);
    process.exit(3);
  }

  let mod;
  try {
    mod = new WebAssembly.Module(wasmBytes);
  } catch (err) {
    process.stderr.write(`error: invalid wasm module: ${err.message}\n`);
    process.exit(3);
  }

  if (jobs > 1) {
    const code = await runParallel(mod, jobs, inSpec, solSpec, pinsSpec, reasons, quiet);
    process.exit(code);
  }

  const code = await runSingle(mod, inSpec, solSpec, pinsSpec, reasons, quiet);
  process.exit(code);
}

main();
