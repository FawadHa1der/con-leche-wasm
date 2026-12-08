// Client-side browser engine for con-agua-wasm (zero dependencies, pure Wasm64 / WebAssembly 3.0).
// Supports single-file (`ca_start`) and `--compare` (`ca_start_c`) verification directly
// in the browser with built-in gzip decompression (`DecompressionStream`).

const PAGE_SIZE = 65536;
const ACCEPT = 0x414343455054n;

function growMem(mem, delta) {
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
  new Uint8Array(mem.buffer, 0, bytes.byteLength).set(bytes);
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

export class ConAguaWasmChecker {
  constructor(module, wasmBytes, pinsBytes, reasons, sha256) {
    this.module = module;
    this.wasmBytes = wasmBytes;
    this.pinsBytes = pinsBytes;
    this.reasons = reasons;
    this.sha256 = sha256;
  }

  static async load(opts = {}) {
    const wasmPaths = opts.wasmUrl ? [opts.wasmUrl] : ['../checker.wasm', './checker.wasm'];
    const pinsPaths = opts.pinsUrl ? [opts.pinsUrl] : ['../pins.bin', './pins.bin'];
    const reasonsPaths = opts.reasonsUrl ? [opts.reasonsUrl] : ['../reasons.json', './reasons.json'];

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
    return new ConAguaWasmChecker(module, wasmBytes, pinsBytes, reasons, hash);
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
    };
  }
}
