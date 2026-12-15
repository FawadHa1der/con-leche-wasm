// Parallel Phase B worker thread for `con-agua-wasm` (`--jobs=N`, N > 1):
// instantiates an isolated Wasm64 instance, loads `mem_buf` once from zero-copy
// SharedArrayBuffer slices, and claims job indices monotonically via Atomics.
// No stack-size overrides are needed: the iterative trampoline bounds host Wasm
// call depth to <= 18 frames regardless of proof recursion depth.

import { parentPort, workerData } from 'node:worker_threads';
import { ACCEPT, loadSharedSlicesIntoMem } from './io.mjs';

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
