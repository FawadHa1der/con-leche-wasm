#!/usr/bin/env node
import fs from 'node:fs';

const wasmPath = process.argv[2] || '/tmp/diff_test.wasm';
const jsonPath = process.argv[3] || '/tmp/diff_test.json';

const bytes = fs.readFileSync(wasmPath);
if (!WebAssembly.validate(bytes)) {
  console.error('FAIL: WebAssembly.validate rejected module!');
  process.exit(1);
}
console.log(`V8 WebAssembly.validate: OK (${bytes.length} bytes)`);

const mod = new WebAssembly.Module(bytes);
const cases = JSON.parse(fs.readFileSync(jsonPath, 'utf8'));

let passed = 0;
for (const tc of cases) {
  const inst = new WebAssembly.Instance(mod);
  const fn = inst.exports[tc.fn];
  const args = tc.args.map(s => BigInt(s));
  let actual;
  try {
    const res = BigInt.asUintN(64, fn(...args));
    const st = inst.exports.status.value;
    if (st === 0) actual = `ok:${res}`;
    else if (st === 2) actual = `abort:${res}`;
    else actual = `status:${st}:${res}`;
  } catch (e) {
    if (e instanceof WebAssembly.RuntimeError) {
      actual = 'trap';
    } else {
      throw e;
    }
  }
  if (actual !== tc.expected) {
    console.error(`FAIL ${tc.fn}(${tc.args.join(', ')}): V8=${actual} != expected=${tc.expected}`);
    process.exit(1);
  }
  passed++;
}
console.log(`V8 differential execution: ALL ${passed}/${cases.length} cases matched L.run == Wasm.runModuleBytes == V8!`);
