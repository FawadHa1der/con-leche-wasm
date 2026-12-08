// Client-side browser engine for con-agua-wasm (zero dependencies, pure Wasm64 / WebAssembly 3.0).
// Supports:
// - Synchronous single-file (`ca_start`) and `--compare` (`ca_start_c`) verification (Node + Browser).
// - Non-blocking dedicated Web Worker execution (`checkSingleAsync`, `checkCompareAsync`).
// - Multi-worker parallel Phase A + Phase B (`ca_start_a` / `ca_start_ac` + `ca_check_b` via
//   SharedArrayBuffer + Atomics) when `crossOriginIsolated` (COOP/COEP) is active, with automatic
//   graceful fallback to single-worker sequential execution otherwise.

const PAGE_SIZE = 65536;
const ACCEPT = 0x414343455054n;
const HIGH_BIT = 1n << 63n;

function growMem(mem, delta) {
  if (delta <= 0) return;
  try {
    return mem.grow(BigInt(delta));
  } catch (err) {
    if (err instanceof TypeError) {
      return mem.grow(delta);
    }
    throw err;
  }
}

function loadHostBytes(mem, bytes) {
  const needPages = Math.ceil(bytes.byteLength / PAGE_SIZE);
  const curPages = mem.buffer.byteLength / PAGE_SIZE;
  if (needPages > curPages) {
    growMem(mem, needPages - curPages);
  }
  if (bytes.byteLength > 0) {
    new Uint8Array(mem.buffer, 0, bytes.byteLength).set(bytes);
  }
}

async function fetchWithFallback(paths) {
  let lastErr = null;
  for (const p of paths) {
    try {
      const resp = await fetch(p);
      if (resp.ok) return resp;
      lastErr = new Error(`${p}: HTTP ${resp.status}`);
    } catch (err) {
      lastErr = err;
    }
  }
  throw lastErr || new Error('fetch failed');
}

export function canUseWebWorker() {
  return typeof Worker !== 'undefined';
}

export function canUseParallelWorkers() {
  return (
    typeof Worker !== 'undefined' &&
    globalThis.crossOriginIsolated === true &&
    typeof SharedArrayBuffer !== 'undefined'
  );
}

export async function sha256Hex(bytes) {
  if (!globalThis.crypto?.subtle) return '(unavailable)';
  const digest = await crypto.subtle.digest('SHA-256', bytes);
  return Array.from(new Uint8Array(digest))
    .map((b) => b.toString(16).padStart(2, '0'))
    .join('');
}

export async function maybeGunzip(fileName, bytes) {
  const isGz =
    fileName.endsWith('.gz') ||
    (bytes.byteLength >= 2 && bytes[0] === 0x1f && bytes[1] === 0x8b);
  if (!isGz) return bytes;
  if (typeof DecompressionStream === 'undefined') {
    throw new Error('Gzipped input requires browser DecompressionStream support');
  }
  const ds = new DecompressionStream('gzip');
  const stream = new Blob([bytes]).stream().pipeThrough(ds);
  const buf = await new Response(stream).arrayBuffer();
  return new Uint8Array(buf);
}

export function decodeVerdict(status, res, reasons) {
  if (status === 0 && res === ACCEPT) {
    return { kind: 'accept', exitCode: 0, label: 'ACCEPT', detail: 'Verified valid against con-leche specification.' };
  }
  if (status === 0) {
    return { kind: 'error', exitCode: 3, label: 'ERROR', detail: `Unexpected ok value: ${res.toString()}` };
  }
  if (status === 1) {
    return { kind: 'exhausted', exitCode: 3, label: 'EXHAUSTED', detail: 'Fuel or resource limit exhausted.' };
  }
  const cls = Number(res & 3n);
  const whyBig = res >> 2n;
  const why = whyBig <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(whyBig) : -1;
  const msg = why >= 0 && why < reasons.length ? reasons[why] : 'unknown reason';
  if (cls === 1) {
    return { kind: 'rejected', exitCode: 1, label: 'REJECTED', detail: msg || 'invalid proof' };
  }
  if (cls === 2) {
    return { kind: 'declined', exitCode: 2, label: 'DECLINED', detail: msg || 'not implemented' };
  }
  return { kind: 'error', exitCode: 3, label: 'ERROR', detail: msg || `status=${status}, code=${res}` };
}

function runBrowserWorker(workerUrl, payload) {
  return new Promise((resolve) => {
    const w = new Worker(workerUrl, { type: 'module' });
    let settled = false;
    const finish = (msg) => {
      if (!settled) {
        settled = true;
        w.terminate();
        resolve(msg);
      }
    };
    w.onmessage = (e) => finish(e.data);
    w.onerror = (err) => finish({ ok: false, failed: true, trap: true, message: err.message || 'worker error' });
    w.postMessage(payload);
  });
}

export class ConAguaWasmChecker {
  constructor(module, wasmBytes, pinsBytes, reasons, sha256, workerUrl = null) {
    this.module = module;
    this.wasmBytes = wasmBytes;
    this.pinsBytes = pinsBytes;
    this.reasons = reasons;
    this.sha256 = sha256;
    this.workerUrl = workerUrl || new URL('./worker.mjs', import.meta.url);
  }

  static async load(opts = {}) {
    const wasmPaths = opts.wasmUrl ? [opts.wasmUrl] : ['./checker.wasm', '../checker.wasm'];
    const pinsPaths = opts.pinsUrl ? [opts.pinsUrl] : ['./pins.bin', '../pins.bin'];
    const reasonsPaths = opts.reasonsUrl ? [opts.reasonsUrl] : ['./reasons.json', '../reasons.json'];

    const [wasmResp, pinsResp, reasonsResp] = await Promise.all([
      fetchWithFallback(wasmPaths),
      fetchWithFallback(pinsPaths),
      fetchWithFallback(reasonsPaths),
    ]);
    const [wasmBuf, pinsBuf, reasons] = await Promise.all([
      wasmResp.arrayBuffer(),
      pinsResp.arrayBuffer(),
      reasonsResp.json(),
    ]);
    const wasmBytes = new Uint8Array(wasmBuf);
    const pinsBytes = new Uint8Array(pinsBuf);
    if (!WebAssembly.validate(wasmBytes)) {
      throw new Error('checker.wasm failed WebAssembly.validate (browser may lack Wasm64 memory64 + multi-memory)');
    }
    const [module, hash] = await Promise.all([
      WebAssembly.compile(wasmBytes),
      sha256Hex(wasmBytes),
    ]);
    return new ConAguaWasmChecker(module, wasmBytes, pinsBytes, reasons, hash, opts.workerUrl || null);
  }

  checkSingle(inBytes) {
    const t0 = performance.now();
    const inst = new WebAssembly.Instance(this.module);
    const { ca_start, mem_in, mem_pb, status } = inst.exports;
    loadHostBytes(mem_in, inBytes);
    loadHostBytes(mem_pb, this.pinsBytes);
    const res = BigInt.asUintN(64, ca_start(BigInt(inBytes.byteLength), BigInt(this.pinsBytes.byteLength)));
    const st = status.value >>> 0;
    const elapsedMs = performance.now() - t0;
    return {
      ...decodeVerdict(st, res, this.reasons),
      status: st,
      rawResult: res,
      elapsedMs,
      inputBytes: inBytes.byteLength,
      executionMode: 'main-thread',
      workersUsed: 1,
    };
  }

  checkCompare(chalBytes, solBytes) {
    const t0 = performance.now();
    const inst = new WebAssembly.Instance(this.module);
    const { ca_start_c, mem_in, mem_sol, mem_pb, status } = inst.exports;
    loadHostBytes(mem_in, chalBytes);
    loadHostBytes(mem_sol, solBytes);
    loadHostBytes(mem_pb, this.pinsBytes);
    const res = BigInt.asUintN(
      64,
      ca_start_c(
        BigInt(chalBytes.byteLength),
        BigInt(solBytes.byteLength),
        BigInt(this.pinsBytes.byteLength)
      )
    );
    const st = status.value >>> 0;
    const elapsedMs = performance.now() - t0;
    return {
      ...decodeVerdict(st, res, this.reasons),
      status: st,
      rawResult: res,
      elapsedMs,
      challengeBytes: chalBytes.byteLength,
      solutionBytes: solBytes.byteLength,
      executionMode: 'main-thread',
      workersUsed: 1,
    };
  }

  /**
   * Non-blocking verification running off the main thread in dedicated Web Worker(s).
   * When `jobs > 1` and `crossOriginIsolated` (COOP/COEP + SharedArrayBuffer) is available,
   * executes Phase A (`ca_start_a` / `ca_start_ac`) followed by `min(jobs, totalJobs)` isolated
   * Phase B workers calling `ca_check_b` with monotonic atomic job claiming.
   * Otherwise gracefully falls back to a single dedicated Web Worker running `ca_start` / `ca_start_c`.
   */
  async checkAsync({ inBytes, solBytes = null, jobs = 1, onProgress = null }) {
    const t0 = performance.now();
    const isCompare = solBytes !== null && solBytes !== undefined;
    const baseMeta = isCompare
      ? { challengeBytes: inBytes.byteLength, solutionBytes: solBytes.byteLength }
      : { inputBytes: inBytes.byteLength };

    if (!canUseWebWorker()) {
      return isCompare ? this.checkCompare(inBytes, solBytes) : this.checkSingle(inBytes);
    }

    const reqJobs = Math.max(1, Math.floor(Number(jobs) || 1));
    const useParallel = reqJobs > 1 && canUseParallelWorkers();

    if (!useParallel) {
      if (onProgress) onProgress({ stage: 'single', workers: 1 });
      const msg = await runBrowserWorker(this.workerUrl, {
        mode: 'single',
        module: this.module,
        inBytes,
        solBytes: isCompare ? solBytes : null,
        pinsBytes: this.pinsBytes,
      });
      const elapsedMs = performance.now() - t0;
      if (!msg.ok) {
        return {
          kind: 'error',
          exitCode: 3,
          label: 'ERROR',
          detail: msg.message || 'Web Worker execution failed',
          status: 3,
          rawResult: 0n,
          elapsedMs,
          ...baseMeta,
          executionMode: 'worker-single',
          workersUsed: 1,
        };
      }
      const res = BigInt(msg.res);
      return {
        ...decodeVerdict(msg.status, res, this.reasons),
        status: msg.status,
        rawResult: res,
        elapsedMs,
        ...baseMeta,
        executionMode: reqJobs > 1 ? 'worker-single (no COOP/COEP)' : 'worker-single',
        workersUsed: 1,
      };
    }

    // Parallel Phase A in dedicated Web Worker
    if (onProgress) onProgress({ stage: 'phaseA', workers: reqJobs });
    const phaseA = await runBrowserWorker(this.workerUrl, {
      mode: 'phaseA',
      module: this.module,
      inBytes,
      solBytes: isCompare ? solBytes : null,
      pinsBytes: this.pinsBytes,
    });
    if (!phaseA.ok) {
      return {
        kind: 'error',
        exitCode: 3,
        label: 'ERROR',
        detail: `Phase A failed: ${phaseA.message || 'unknown error'}`,
        status: 3,
        rawResult: 0n,
        elapsedMs: performance.now() - t0,
        ...baseMeta,
        executionMode: 'worker-parallel',
        workersUsed: 1,
      };
    }

    const resA = BigInt(phaseA.res);
    if (!phaseA.hasBuf || !(phaseA.status === 0 && resA >= HIGH_BIT)) {
      return {
        ...decodeVerdict(phaseA.status, resA, this.reasons),
        status: phaseA.status,
        rawResult: resA,
        elapsedMs: performance.now() - t0,
        ...baseMeta,
        executionMode: 'worker-parallel',
        workersUsed: 1,
        totalJobs: 0,
      };
    }

    const totalJobs = resA - HIGH_BIT;
    if (totalJobs === 0n) {
      return {
        ...decodeVerdict(0, ACCEPT, this.reasons),
        status: 0,
        rawResult: ACCEPT,
        elapsedMs: performance.now() - t0,
        ...baseMeta,
        executionMode: 'worker-parallel',
        workersUsed: 1,
        totalJobs: 0,
      };
    }

    // Parallel Phase B across isolated Web Workers sharing atomic ctrlBuf + zero-copy bufSlices
    const ctrlBuf = new SharedArrayBuffer(24);
    const doneArr = new BigUint64Array(ctrlBuf, 16, 1);
    const numWorkers = Number(totalJobs < BigInt(reqJobs) ? totalJobs : BigInt(reqJobs));
    if (onProgress) {
      onProgress({ stage: 'phaseB', done: 0, total: Number(totalJobs), workers: numWorkers });
    }

    let timer = null;
    if (onProgress) {
      timer = setInterval(() => {
        onProgress({
          stage: 'phaseB',
          done: Number(Atomics.load(doneArr, 0)),
          total: Number(totalJobs),
          workers: numWorkers,
        });
      }, 100);
    }

    let results;
    try {
      results = await Promise.all(
        Array.from({ length: numWorkers }, () =>
          runBrowserWorker(this.workerUrl, {
            mode: 'phaseB',
            module: this.module,
            bufSlices: phaseA.bufSlices,
            bufTotalBytes: phaseA.bufTotalBytes,
            bufWords: phaseA.lenWords,
            totalJobs: totalJobs.toString(),
            ctrlBuf,
          })
        )
      );
    } finally {
      if (timer !== null) clearInterval(timer);
    }

    const elapsedMs = performance.now() - t0;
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
      return {
        ...decodeVerdict(firstFail.status, firstFail.res, this.reasons),
        status: firstFail.status,
        rawResult: firstFail.res,
        elapsedMs,
        ...baseMeta,
        executionMode: 'worker-parallel',
        workersUsed: numWorkers,
        totalJobs: Number(totalJobs),
      };
    }
    if (trapFail) {
      return {
        kind: 'error',
        exitCode: 3,
        label: 'ERROR',
        detail: `Worker trap: ${trapFail.message || 'unknown error'}`,
        status: 3,
        rawResult: 0n,
        elapsedMs,
        ...baseMeta,
        executionMode: 'worker-parallel',
        workersUsed: numWorkers,
        totalJobs: Number(totalJobs),
      };
    }

    return {
      ...decodeVerdict(0, ACCEPT, this.reasons),
      status: 0,
      rawResult: ACCEPT,
      elapsedMs,
      ...baseMeta,
      executionMode: 'worker-parallel',
      workersUsed: numWorkers,
      totalJobs: Number(totalJobs),
    };
  }
}
