// Shared Wasm64 memory and chunked >2 GiB streaming I/O helpers for `con-agua-wasm` CLI and workers.
// Bypasses Node.js's ~2 GiB single-Buffer limit by streaming files in 64 MiB chunks directly
// into Wasm64 linear memories (up to 16 GiB = 262,144 pages = 2^34 bytes per memory).

import fs from 'node:fs';

export const PAGE_SIZE = 65536;
export const CAP_PAGES = 262144; // 16 GiB / 64 KiB
export const CAP_WORDS = 1n << 31n; // 2^31 words = 16 GiB
export const MAX_BYTE_LEN = CAP_PAGES * PAGE_SIZE; // 2^34 = 17,179,869,184 bytes (16 GiB)
export const ACCEPT = 0x414343455054n;
export const HIGH_BIT = 1n << 63n;

export const IO_CHUNK_BYTES = 64 * 1024 * 1024; // 64 MiB streaming chunk
export const SAB_CHUNK_BYTES = 512 * 1024 * 1024; // 512 MiB SharedArrayBuffer slice

/**
 * Grow a Wasm64 (or Wasm32) WebAssembly.Memory cleanly across Node/V8 versions.
 */
export function growMem(mem, delta) {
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

/**
 * Ensure `mem` has at least enough 64 KiB pages for `byteLength` bytes.
 */
export function ensureMemBytes(mem, byteLength) {
  if (byteLength > MAX_BYTE_LEN) {
    throw new Error(`byte length ${byteLength} exceeds Wasm64 16 GiB limit (${MAX_BYTE_LEN})`);
  }
  const needPages = Math.ceil(byteLength / PAGE_SIZE);
  const curPages = mem.buffer.byteLength / PAGE_SIZE;
  if (needPages > curPages) {
    growMem(mem, needPages - curPages);
  }
}

/**
 * Load a single Uint8Array/Buffer directly into `mem` at offset 0.
 */
export function loadBytesIntoMem(mem, bytes) {
  ensureMemBytes(mem, bytes.byteLength);
  if (bytes.byteLength > 0) {
    new Uint8Array(mem.buffer, 0, bytes.byteLength).set(bytes);
  }
  return BigInt(bytes.byteLength);
}

/**
 * Stream an open file descriptor into a list of <=64 MiB Uint8Array chunks (used for stdin `-`
 * so stdin can be replayed into a deep-stack fallback worker without hitting the 2 GiB Buffer cap).
 */
export function readFdAsChunks(fd, label = 'stdin') {
  const chunks = [];
  let totalBytes = 0;
  while (true) {
    const buf = new Uint8Array(IO_CHUNK_BYTES);
    let n;
    try {
      n = fs.readSync(fd, buf, 0, buf.byteLength, null);
    } catch (err) {
      if (err && err.code === 'EAGAIN') continue;
      throw err;
    }
    if (n <= 0) break;
    totalBytes += n;
    if (totalBytes > MAX_BYTE_LEN) {
      throw new Error(`${label}: stream exceeds Wasm64 16 GiB memory limit`);
    }
    chunks.push(n === buf.byteLength ? buf : buf.subarray(0, n));
  }
  return { kind: 'chunks', chunks, totalBytes };
}

/**
 * Prepare an input descriptor for `filePath` (regular file path stays lazy for zero-copy chunked
 * direct streaming into Wasm64 memory; stdin `-` or non-seekable pipes are chunk-buffered).
 */
export function openInputSpec(filePath) {
  if (filePath === '-') {
    return readFdAsChunks(0, 'stdin');
  }
  const st = fs.statSync(filePath);
  if (st.isFile()) {
    if (st.size > MAX_BYTE_LEN) {
      throw new Error(`${filePath}: size ${st.size} exceeds Wasm64 16 GiB memory limit`);
    }
    return { kind: 'file', path: filePath, totalBytes: st.size };
  }
  // Named pipe / character device / /dev/fd/N: read into <=64 MiB chunks once.
  const fd = fs.openSync(filePath, 'r');
  try {
    return readFdAsChunks(fd, filePath);
  } finally {
    fs.closeSync(fd);
  }
}

/**
 * Load an input descriptor (`{ kind: 'file', path }` or `{ kind: 'chunks', chunks, totalBytes }`)
 * directly into a Wasm64 `WebAssembly.Memory` in 64 MiB chunks (handles files up to 16 GiB).
 */
export function loadInputSpecIntoMem(mem, spec) {
  if (spec.kind === 'chunks') {
    ensureMemBytes(mem, spec.totalBytes);
    let offset = 0;
    for (const chunk of spec.chunks) {
      if (chunk.byteLength > 0) {
        new Uint8Array(mem.buffer, offset, chunk.byteLength).set(chunk);
        offset += chunk.byteLength;
      }
    }
    return BigInt(offset);
  }
  // Stream regular file directly into Wasm64 memory in 64 MiB chunks.
  const fd = fs.openSync(spec.path, 'r');
  try {
    const st = fs.fstatSync(fd);
    const total = st.size;
    if (total > MAX_BYTE_LEN) {
      throw new Error(`${spec.path}: size ${total} exceeds Wasm64 16 GiB memory limit`);
    }
    ensureMemBytes(mem, total);
    let offset = 0;
    while (offset < total) {
      const len = Math.min(IO_CHUNK_BYTES, total - offset);
      const view = new Uint8Array(mem.buffer, offset, len);
      const n = fs.readSync(fd, view, 0, len, offset);
      if (n <= 0) break;
      offset += n;
    }
    return BigInt(offset);
  } finally {
    fs.closeSync(fd);
  }
}

/**
 * Extract the Phase A frozen buffer from `mem_out` into an array of SharedArrayBuffer slices
 * (512 MiB max per slice), zero-extending demand-grown trailing pages up to `8 * lenWords`.
 * Supports frozen buffers up to the full Wasm64 16 GiB ceiling with zero copy across workers.
 */
export function extractFrozenBufferShared(memOut) {
  const outBytesAvail = memOut.buffer.byteLength;
  if (outBytesAvail < 16) {
    return { valid: false };
  }
  const outWords = new BigUint64Array(memOut.buffer, 0, 2);
  const lenWords = outWords[1];
  if (lenWords < 6n || lenWords > CAP_WORDS) {
    return { valid: false };
  }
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

/**
 * Load chunked SharedArrayBuffer frozen-buffer slices directly into a worker's Wasm64 `mem_buf`.
 */
export function loadSharedSlicesIntoMem(memBuf, slices, totalBytes) {
  ensureMemBytes(memBuf, totalBytes);
  let offset = 0;
  for (const sab of slices) {
    if (sab.byteLength > 0) {
      new Uint8Array(memBuf.buffer, offset, sab.byteLength).set(new Uint8Array(sab));
      offset += sab.byteLength;
    }
  }
}
