// Worker thread for `con-agua-wasm`:
// - Default (`phaseB`): parallel Phase B checking (`--jobs=N`, N > 1), instantiating an
//   isolated Wasm instance, loading `mem_buf` once, and claiming job indices monotonically.
// - `single` / `phaseA`: deep-stack fallback (256 MiB stack) when main thread hits V8's
//   default ~1 MiB call stack limit on deeply recursive proofs.

import { parentPort, workerData } from 'node:worker_threads';

const PAGE_SIZE = 65536;
const ACCEPT = 0x414343455054n;
const HIGH_BIT = 1n << 63n;
const CAP_WORDS = 1n << 31n;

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

const mode = workerData.mode || 'phaseB';

if (mode === 'single') {
  try {
    const { module, inBytes, solBytes, pinsBytes } = workerData;
    const inst = new WebAssembly.Instance(module);
    const { ca_start, ca_start_c, mem_in, mem_pb, mem_sol, status } = inst.exports;
    loadHostBytes(mem_in, inBytes);
    loadHostBytes(mem_pb, pinsBytes);
    let rawRes;
    if (solBytes !== null) {
      loadHostBytes(mem_sol, solBytes);
      rawRes = ca_start_c(
        BigInt(inBytes.byteLength),
        BigInt(solBytes.byteLength),
        BigInt(pinsBytes.byteLength)
      );
    } else {
      rawRes = ca_start(BigInt(inBytes.byteLength), BigInt(pinsBytes.byteLength));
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
    const { module, inBytes, solBytes, pinsBytes } = workerData;
    const inst = new WebAssembly.Instance(module);
    const { ca_start_a, ca_start_ac, mem_in, mem_pb, mem_sol, mem_out, status } = inst.exports;
    loadHostBytes(mem_in, inBytes);
    loadHostBytes(mem_pb, pinsBytes);
    let rawRes;
    if (solBytes !== null) {
      loadHostBytes(mem_sol, solBytes);
      rawRes = ca_start_ac(
        BigInt(inBytes.byteLength),
        BigInt(solBytes.byteLength),
        BigInt(pinsBytes.byteLength)
      );
    } else {
      rawRes = ca_start_a(BigInt(inBytes.byteLength), BigInt(pinsBytes.byteLength));
    }
    const res = BigInt.asUintN(64, rawRes);
    const st = status.value >>> 0;
    if (!(st === 0 && res >= HIGH_BIT)) {
      parentPort.postMessage({ ok: true, status: st, res: res.toString(), hasBuf: false });
    } else {
      const outBytesAvail = mem_out.buffer.byteLength;
      if (outBytesAvail < 16) {
        parentPort.postMessage({ ok: true, status: 2, res: '0', hasBuf: false });
      } else {
        const outWords = new BigUint64Array(mem_out.buffer);
        const lenWords = outWords[1];
        if (lenWords < 6n || lenWords > CAP_WORDS) {
          parentPort.postMessage({ ok: true, status: 2, res: '0', hasBuf: false });
        } else {
          const bufByteLen = Number(lenWords) * 8;
          const bufBytes = new Uint8Array(bufByteLen);
          const copyLen = Math.min(bufByteLen, outBytesAvail);
          bufBytes.set(new Uint8Array(mem_out.buffer, 0, copyLen));
          parentPort.postMessage(
            { ok: true, status: st, res: res.toString(), hasBuf: true, lenWords: lenWords.toString(), bufBytes },
            [bufBytes.buffer]
          );
        }
      }
    }
  } catch (err) {
    parentPort.postMessage({
      ok: false,
      message: err instanceof Error ? err.message : String(err),
    });
  }
} else {
  const { module, bufBytes, bufWords, totalJobs, ctrlBuf } = workerData;
  const nextArr = new BigUint64Array(ctrlBuf, 0, 1);
  const stopArr = new Int32Array(ctrlBuf, 8, 1);

  try {
    const inst = new WebAssembly.Instance(module);
    const { ca_check_b, mem_buf, status } = inst.exports;
    loadHostBytes(mem_buf, bufBytes);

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
