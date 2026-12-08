#!/usr/bin/env node
// Assemble static deployment bundle in `dist/` for Cloudflare Pages / static hosting.
// Copies the Proof Architecture Explorer (`index.html`), Live Wasm64 Checker (`checker.html`),
// shared styles/scripts (`styles.css`, `checker.mjs`, `worker.mjs`), verified Wasm64 binary
// (`checker.wasm`), pins table (`pins.bin`), reason strings (`reasons.json`), and COOP/COEP
// headers (`_headers`) enabling SharedArrayBuffer parallel Phase B Web Workers.

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const rootDir = path.resolve(__dirname, '..');
const webDir = path.join(rootDir, 'web');
const distDir = path.join(rootDir, 'dist');

fs.rmSync(distDir, { recursive: true, force: true });
fs.mkdirSync(distDir, { recursive: true });

const webFiles = ['index.html', 'checker.html', 'styles.css', 'checker.mjs', 'worker.mjs'];
for (const name of webFiles) {
  const src = path.join(webDir, name);
  if (!fs.existsSync(src)) {
    throw new Error(`Missing required web asset: ${src}`);
  }
  fs.copyFileSync(src, path.join(distDir, name));
}

const rootAssets = ['checker.wasm', 'pins.bin', 'reasons.json'];
for (const name of rootAssets) {
  const src = path.join(rootDir, name);
  if (!fs.existsSync(src)) {
    throw new Error(`Missing required root asset: ${src}`);
  }
  fs.copyFileSync(src, path.join(distDir, name));
}

const headers = `/*
  Cross-Origin-Opener-Policy: same-origin
  Cross-Origin-Embedder-Policy: require-corp
  X-Content-Type-Options: nosniff
  Referrer-Policy: strict-origin-when-cross-origin

/*.wasm
  Content-Type: application/wasm
  Cache-Control: public, max-age=31536000, immutable
`;

fs.writeFileSync(path.join(distDir, '_headers'), headers, 'utf8');

const totalBytes = fs
  .readdirSync(distDir)
  .reduce((acc, f) => acc + fs.statSync(path.join(distDir, f)).size, 0);

console.log(
  `Built dist/ (${webFiles.length + rootAssets.length + 1} files, ${(totalBytes / 1024).toFixed(1)} KiB total)`
);
