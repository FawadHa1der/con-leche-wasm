// Worker thread for `con-agua-wasm`:
// - Default (`phaseB`): parallel Phase B checking (`--jobs=N`, N > 1), instantiating an
//   isolated Wasm64 instance, loading `mem_buf` once from zero-copy SharedArrayBuffer slices,
//   and claiming job indices monotonically.
// - `single` / `phaseA`: deep-stack fallback (256 MiB stack) when main thread hits V8's
//   default ~1 MiB call stack limit on deeply recursive proofs, streaming inputs in 64 MiB chunks.

import { parentPort, workerData } from 'node:worker_threads';
import {
  ACCEPT,
  HIGH_BIT,
  loadInputSpecIntoMem,
  extractFrozenBufferShared,
  loadSharedSlicesIntoMem,
} from './io.mjs';

const mode = workerData.mode || 'phaseB';

if (mode === 'single') {
  try {
    const { module, inSpec, solSpec, pinsSpec } = workerData;
    const inst = new WebAssembly.Instance(module);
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
    parentPort.postMessage({ ok: true, status: st, res: res.toString() });
  } catch (err) {
    parentPort.postMessage({
      ok: false,
      message: err instanceof Error ? err.message : String(err),
    });
  }
} else if (mode === 'phaseA') {
  try {
    const { module, inSpec, solSpec, pinsSpec } = workerData;
    const inst = new WebAssembly.Instance(module);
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
      parentPort.postMessage({ ok: true, status: st, res: res.toString(), hasBuf: false });
    } else {
      const extracted = extractFrozenBufferShared(mem_out);
      if (!extracted.valid) {
        parentPort.postMessage({ ok: true, status: 2, res: '0', hasBuf: false });
      } else {
        parentPort.postMessage({
          ok: true,
          status: st,
          res: res.toString(),
          hasBuf: true,
          lenWords: extracted.lenWords.toString(),
          bufTotalBytes: extracted.totalBytes,
          bufSlices: extracted.slices,
        });
      }
    }
  } catch (err) {
    parentPort.postMessage({
      ok: false,
      message: err instanceof Error ? err.message : String(err),
    });
  }
} else {
  const { module, bufSlices, bufTotalBytes, bufWords, totalJobs, ctrlBuf } = workerData;
  const nextArr = new BigUint64Array(ctrlBuf, 0, 1);
  const stopArr = new Int32Array(ctrlBuf, 8, 1);

  try {
    const inst = new WebAssembly.Instance(module);
    const { ca_check_b, mem_buf, status } = inst.exports;
    loadSharedSlicesIntoMem(mem_buf, bufSlices, bufTotalBytes);

    const lenBig = BigInt(bufWords);
    const kBig = BigInt(totalJobs);

    while (Atomics.load(stopArr, 0) === 0) {
      const j = Atomics.add(nextArr, 0, 1n);
      if (j >= kBig) break;
      const res = BigInt.asUintN(64, ca_check_b(lenBig, j));
      const st = status.value >>> 0;
      if (!(st === 0 && res === ACCEPT)) {
        Atomics.store(stopArr, 0, 1);
        parentPort.postMessage({
          failed: true,
          j: j.toString(),
          status: st,
          res: res.toString(),
        });
        process.exit(0);
      }
    }
    parentPort.postMessage({ failed: false });
  } catch (err) {
    Atomics.store(stopArr, 0, 1);
    parentPort.postMessage({
      failed: true,
      trap: true,
      message: err instanceof Error ? err.message : String(err),
    });
  }
}
