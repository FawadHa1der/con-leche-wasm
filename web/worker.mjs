// Browser Web Worker for `con-agua-wasm` (WebAssembly 3.0: memory64 + multi-memory).
// Executes single-file (`ca_start`), `--compare` (`ca_start_c`), parallel Phase A
// (`ca_start_a` / `ca_start_ac`), and isolated parallel Phase B workers (`ca_check_b`)
// off the main UI thread.

const PAGE_SIZE = 65536;
const CAP_PAGES = 262144;
const CAP_WORDS = 1n << 31n;
const MAX_BYTE_LEN = CAP_PAGES * PAGE_SIZE;
const ACCEPT = 0x414343455054n;
const HIGH_BIT = 1n << 63n;
const SAB_CHUNK_BYTES = 512 * 1024 * 1024;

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

function ensureMemBytes(mem, byteLength) {
  if (byteLength > MAX_BYTE_LEN) {
    throw new Error(`byte length ${byteLength} exceeds Wasm64 16 GiB limit`);
  }
  const needPages = Math.ceil(byteLength / PAGE_SIZE);
  const curPages = mem.buffer.byteLength / PAGE_SIZE;
  if (needPages > curPages) {
    growMem(mem, needPages - curPages);
  }
}

function loadHostBytes(mem, bytes) {
  ensureMemBytes(mem, bytes.byteLength);
  if (bytes.byteLength > 0) {
    new Uint8Array(mem.buffer, 0, bytes.byteLength).set(bytes);
  }
  return BigInt(bytes.byteLength);
}

function loadSharedSlices(memBuf, slices, totalBytes) {
  ensureMemBytes(memBuf, totalBytes);
  let offset = 0;
  for (const sab of slices) {
    if (sab.byteLength > 0) {
      new Uint8Array(memBuf.buffer, offset, sab.byteLength).set(new Uint8Array(sab));
      offset += sab.byteLength;
    }
  }
}

function extractFrozenShared(memOut) {
  const outBytesAvail = memOut.buffer.byteLength;
  if (outBytesAvail < 16) return { valid: false };
  const outWords = new BigUint64Array(memOut.buffer, 0, 2);
  const lenWords = outWords[1];
  if (lenWords < 6n || lenWords > CAP_WORDS) return { valid: false };
  const totalBytes = Number(lenWords) * 8;
  const slices = [];
  let offset = 0;
  while (offset < totalBytes) {
    const sliceLen = Math.min(SAB_CHUNK_BYTES, totalBytes - offset);
    const sab = new SharedArrayBuffer(sliceLen);
    if (offset < outBytesAvail) {
      const copyLen = Math.min(sliceLen, outBytesAvail - offset);
      new Uint8Array(sab, 0, copyLen).set(new Uint8Array(memOut.buffer, offset, copyLen));
    }
    slices.push(sab);
    offset += sliceLen;
  }
  return { valid: true, lenWords, totalBytes, slices };
}

self.onmessage = (event) => {
  const data = event.data;
  const mode = data.mode;

  if (mode === 'single') {
    try {
      const { module, inBytes, solBytes, pinsBytes } = data;
      const inst = new WebAssembly.Instance(module);
      const { ca_start, ca_start_c, mem_in, mem_pb, mem_sol, status } = inst.exports;
      const inLen = loadHostBytes(mem_in, inBytes);
      const pinsLen = loadHostBytes(mem_pb, pinsBytes);
      let rawRes;
      if (solBytes !== null && solBytes !== undefined) {
        const solLen = loadHostBytes(mem_sol, solBytes);
        rawRes = ca_start_c(inLen, solLen, pinsLen);
      } else {
        rawRes = ca_start(inLen, pinsLen);
      }
      const res = BigInt.asUintN(64, rawRes);
      const st = status.value >>> 0;
      self.postMessage({ ok: true, status: st, res: res.toString() });
    } catch (err) {
      self.postMessage({
        ok: false,
        message: err instanceof Error ? err.message : String(err),
      });
    }
    return;
  }

  if (mode === 'phaseA') {
    try {
      const { module, inBytes, solBytes, pinsBytes } = data;
      const inst = new WebAssembly.Instance(module);
      const { ca_start_a, ca_start_ac, mem_in, mem_pb, mem_sol, mem_out, status } = inst.exports;
      const inLen = loadHostBytes(mem_in, inBytes);
      const pinsLen = loadHostBytes(mem_pb, pinsBytes);
      let rawRes;
      if (solBytes !== null && solBytes !== undefined) {
        const solLen = loadHostBytes(mem_sol, solBytes);
        rawRes = ca_start_ac(inLen, solLen, pinsLen);
      } else {
        rawRes = ca_start_a(inLen, pinsLen);
      }
      const res = BigInt.asUintN(64, rawRes);
      const st = status.value >>> 0;
      if (!(st === 0 && res >= HIGH_BIT)) {
        self.postMessage({ ok: true, status: st, res: res.toString(), hasBuf: false });
        return;
      }
      const extracted = extractFrozenShared(mem_out);
      if (!extracted.valid) {
        self.postMessage({ ok: true, status: 2, res: '0', hasBuf: false });
        return;
      }
      self.postMessage({
        ok: true,
        status: st,
        res: res.toString(),
        hasBuf: true,
        lenWords: extracted.lenWords.toString(),
        bufTotalBytes: extracted.totalBytes,
        bufSlices: extracted.slices,
      });
    } catch (err) {
      self.postMessage({
        ok: false,
        message: err instanceof Error ? err.message : String(err),
      });
    }
    return;
  }

  if (mode === 'phaseB') {
    const { module, bufSlices, bufTotalBytes, bufWords, totalJobs, ctrlBuf } = data;
    const nextArr = new BigUint64Array(ctrlBuf, 0, 1);
    const stopArr = new Int32Array(ctrlBuf, 8, 1);
    const doneArr = new BigUint64Array(ctrlBuf, 16, 1);
    let localDone = 0;

    try {
      const inst = new WebAssembly.Instance(module);
      const { ca_check_b, mem_buf, status } = inst.exports;
      loadSharedSlices(mem_buf, bufSlices, bufTotalBytes);
      const lenBig = BigInt(bufWords);
      const kBig = BigInt(totalJobs);

      while (Atomics.load(stopArr, 0) === 0) {
        const j = Atomics.add(nextArr, 0, 1n);
        if (j >= kBig) break;
        const res = BigInt.asUintN(64, ca_check_b(lenBig, j));
        const st = status.value >>> 0;
        if (!(st === 0 && res === ACCEPT)) {
          Atomics.store(stopArr, 0, 1);
          self.postMessage({
            failed: true,
            j: j.toString(),
            status: st,
            res: res.toString(),
            localDone,
          });
          return;
        }
        localDone++;
        Atomics.add(doneArr, 0, 1n);
      }
      self.postMessage({ failed: false, localDone });
    } catch (err) {
      Atomics.store(stopArr, 0, 1);
      self.postMessage({
        failed: true,
        trap: true,
        message: err instanceof Error ? err.message : String(err),
        localDone,
      });
    }
  }
};
