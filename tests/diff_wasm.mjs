#!/usr/bin/env node
import fs from 'node:fs';

const wasmPath = process.argv[2] || '/tmp/diff_test.wasm';
const jsonPath = process.argv[3] || '/tmp/diff_test.json';

const bytes = fs.readFileSync(wasmPath);
if (!WebAssembly.validate(bytes)) {
  console.error('FAIL: WebAssembly.validate rejected module!');
  process.exit(1);
}

// Verify every memory in Section 0x05 uses Wasm64 memory64 limits (flags 0x04/0x05)
{
  const readULEB = (buf, pos) => {
    let val = 0n, shift = 0n;
    while (true) {
      const b = buf[pos++];
      val |= BigInt(b & 0x7f) << shift;
      if ((b & 0x80) === 0) return [val, pos];
      shift += 7n;
    }
  };
  let pos = 8, memCount = 0;
  while (pos < bytes.length) {
    const id = bytes[pos++];
    const [len, next] = readULEB(bytes, pos);
    if (id === 0x05) {
      let p = next;
      const [cnt, p1] = readULEB(bytes, p);
      memCount = Number(cnt);
      p = p1;
      for (let i = 0; i < memCount; i++) {
        const flags = bytes[p++];
        if (flags !== 0x04 && flags !== 0x05) {
          console.error(`FAIL: memory ${i} has non-memory64 flags 0x${flags.toString(16)}`);
          process.exit(1);
        }
        [, p] = readULEB(bytes, p);
        if (flags === 0x05) [, p] = readULEB(bytes, p);
      }
    }
    pos = next + Number(len);
  }
  if (memCount === 0) {
    console.error('FAIL: no memories found in Section 0x05');
    process.exit(1);
  }
  console.log(`V8 WebAssembly.validate: OK (${bytes.length} bytes, ${memCount}/${memCount} memory64 memories)`);
}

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
