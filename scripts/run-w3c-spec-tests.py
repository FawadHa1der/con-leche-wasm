#!/usr/bin/env python3
"""
Run the official W3C WebAssembly 3.0 spec test suite (`test/core/*.wast`,
`test/core/multi-memory/*.wast`, `test/core/memory64/*.wast`) directly through
our compiled Lean 4 TCB (`Wasm.decodeModuleBytes`, `Wasm.validateModule`,
`Wasm.instantiate`, and `Wasm.invokeExport` via `.lake/build/bin/spec-runner`).

Runs two tiers:
  - Tier A: All 164 official `.wast` files UNMODIFIED.
  - Tier B: All 164 files with mixed-instruction valid modules subset-filtered to our
            exact 62 instructions (keeping every supported function's original W3C
            bytecode byte-for-byte, stubbing unsupported sibling functions to
            `unreachable`, skipping assertions targeting stubbed exports, and tainting
            stateful instances if a prior mutating or cross-module action was skipped).
            Negative tests (`assert_invalid`, `assert_malformed`, `assert_uninstantiable`)
            are NEVER modified.

Usage:
  lake build spec-runner
  python3 scripts/run-w3c-spec-tests.py --spec-dir /path/to/WebAssembly/spec --wasm-tools /path/to/wasm-tools
"""
import argparse, json, pathlib, shutil, subprocess, sys, tempfile
from collections import Counter

REPO = pathlib.Path(__file__).resolve().parent.parent

SUPPORTED_OPS = {
    0x00: "unreachable", 0x01: "nop", 0x02: "block", 0x03: "loop", 0x04: "if",
    0x0C: "br", 0x0D: "br_if", 0x0F: "return", 0x10: "call", 0x11: "call_indirect", 0x1A: "drop",
    0x20: "local.get", 0x21: "local.set", 0x22: "local.tee",
    0x23: "global.get", 0x24: "global.set",
    0x29: "i64.load", 0x2D: "i32.load8_u", 0x31: "i64.load8_u", 0x35: "i64.load32_u",
    0x37: "i64.store", 0x3A: "i32.store8", 0x3C: "i64.store8", 0x3E: "i64.store32",
    0x3F: "memory.size", 0x40: "memory.grow",
    0x41: "i32.const", 0x42: "i64.const",
    0x45: "i32.eqz", 0x46: "i32.eq", 0x47: "i32.ne", 0x49: "i32.lt_u",
    0x4B: "i32.gt_u", 0x4D: "i32.le_u", 0x4F: "i32.ge_u",
    0x50: "i64.eqz", 0x51: "i64.eq", 0x52: "i64.ne",
    0x53: "i64.lt_s", 0x54: "i64.lt_u", 0x55: "i64.gt_s", 0x56: "i64.gt_u",
    0x57: "i64.le_s", 0x58: "i64.le_u", 0x59: "i64.ge_s", 0x5A: "i64.ge_u",
    0x6A: "i32.add", 0x6B: "i32.sub", 0x6C: "i32.mul", 0x71: "i32.and",
    0x72: "i32.or", 0x74: "i32.shl", 0x76: "i32.shr_u",
    0x7C: "i64.add", 0x7D: "i64.sub", 0x7E: "i64.mul", 0x83: "i64.and",
    0x84: "i64.or", 0x85: "i64.xor", 0x86: "i64.shl", 0x88: "i64.shr_u",
    0xA7: "i32.wrap_i64", 0xAD: "i64.extend_i32_u",
}
MEM_OPS = {0x29, 0x2D, 0x31, 0x35, 0x37, 0x3A, 0x3C, 0x3E}
U32_IMM_OPS = {0x0C, 0x0D, 0x10, 0x20, 0x21, 0x22, 0x23, 0x24, 0x3F, 0x40}


def read_uleb(buf, pos, max_bytes=10):
    val, shift, cnt = 0, 0, 0
    while True:
        if pos >= len(buf) or cnt >= max_bytes:
            return None
        b = buf[pos]; pos += 1; cnt += 1
        val |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            return val, pos
        shift += 7


def read_sleb(buf, pos, max_bytes=10):
    val, shift, cnt = 0, 0, 0
    while True:
        if pos >= len(buf) or cnt >= max_bytes:
            return None
        b = buf[pos]; pos += 1; cnt += 1
        val |= (b & 0x7F) << shift
        shift += 7
        if (b & 0x80) == 0:
            if b & 0x40:
                val |= -(1 << shift)
            return val, pos


def enc_uleb(n):
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def enc_section(sec_id, payload):
    return bytes([sec_id]) + enc_uleb(len(payload)) + payload


def check_body_62(body_bytes):
    pos = 0
    r = read_uleb(body_bytes, pos, 5)
    if r is None: return False, set(), set()
    n_decls, pos = r
    total_locs = 0
    for _ in range(n_decls):
        r = read_uleb(body_bytes, pos, 5)
        if r is None: return False, set(), set()
        cnt, pos = r
        total_locs += cnt
        if total_locs >= (1 << 32) or pos >= len(body_bytes):
            return False, set(), set()
        vt = body_bytes[pos]; pos += 1
        if vt not in (0x7F, 0x7E):
            return False, set(), set()
    callees, ops_used, depth = set(), set(), 1
    while depth > 0:
        if pos >= len(body_bytes): return False, set(), set()
        op = body_bytes[pos]; pos += 1
        if op == 0x0B: depth -= 1; continue
        if op == 0x05:
            if depth <= 1: return False, set(), set()
            continue
        if op not in SUPPORTED_OPS: return False, set(), set()
        ops_used.add(op)
        if op in (0x02, 0x03, 0x04):
            if pos >= len(body_bytes): return False, set(), set()
            if body_bytes[pos] not in (0x40, 0x7F, 0x7E): return False, set(), set()
            pos += 1; depth += 1
        elif op in U32_IMM_OPS:
            r = read_uleb(body_bytes, pos, 5)
            if r is None: return False, set(), set()
            idx, pos = r
            if op == 0x10: callees.add(idx)
        elif op == 0x11:
            r = read_uleb(body_bytes, pos, 5)
            if r is None: return False, set(), set()
            _, pos = r
            r = read_uleb(body_bytes, pos, 5)
            if r is None: return False, set(), set()
            _, pos = r
        elif op in MEM_OPS:
            r = read_uleb(body_bytes, pos, 5)
            if r is None: return False, set(), set()
            flags, pos = r
            if flags >= 128: return False, set(), set()
            if flags >= 64:
                r = read_uleb(body_bytes, pos, 5)
                if r is None: return False, set(), set()
                _, pos = r
            r = read_uleb(body_bytes, pos, 10)
            if r is None: return False, set(), set()
            _, pos = r
        elif op == 0x41:
            r = read_sleb(body_bytes, pos, 5)
            if r is None: return False, set(), set()
            _, pos = r
        elif op == 0x42:
            r = read_sleb(body_bytes, pos, 10)
            if r is None: return False, set(), set()
            _, pos = r
    return (pos == len(body_bytes)), callees, ops_used


def filter_wasm_module(raw):
    if len(raw) < 8 or raw[:8] != b"\x00asm\x01\x00\x00\x00":
        return None
    pos, sections = 8, {}
    while pos < len(raw):
        sec_id = raw[pos]; pos += 1
        r = read_uleb(raw, pos, 5)
        if r is None: return None
        sz, pos = r
        if pos + sz > len(raw): return None
        payload = raw[pos:pos + sz]; pos += sz
        if sec_id == 0: continue
        if sec_id in sections: return None
        sections[sec_id] = payload
    for forbidden in (2, 8, 13):
        if forbidden in sections: return None

    type_raws, type_ok = [], []
    if 1 in sections:
        p = sections[1]
        r = read_uleb(p, 0, 5)
        if r is None: return None
        cnt, idx = r
        for _ in range(cnt):
            start = idx
            if idx >= len(p) or p[idx] != 0x60: return None
            idx += 1
            r = read_uleb(p, idx, 5)
            if r is None: return None
            np, idx = r
            if idx + np > len(p): return None
            params = p[idx:idx + np]; idx += np
            r = read_uleb(p, idx, 5)
            if r is None: return None
            nr, idx = r
            if idx + nr > len(p): return None
            results = p[idx:idx + nr]; idx += nr
            type_raws.append(p[start:idx])
            type_ok.append(all(b in (0x7F, 0x7E) for b in params) and all(b in (0x7F, 0x7E) for b in results))
        if idx != len(p): return None

    fn_type_idxs = []
    if 3 in sections:
        p = sections[3]
        r = read_uleb(p, 0, 5)
        if r is None: return None
        cnt, idx = r
        for _ in range(cnt):
            r = read_uleb(p, idx, 5)
            if r is None: return None
            ti, idx = r
            fn_type_idxs.append(ti)
        if idx != len(p): return None

    table_payload = sections.get(4)
    if table_payload is not None:
        r = read_uleb(table_payload, 0, 5)
        if r is None: return None
        tcnt, tidx = r
        for _ in range(tcnt):
            if tidx >= len(table_payload) or table_payload[tidx] != 0x70: return None
            tidx += 1
            if tidx >= len(table_payload): return None
            fl = table_payload[tidx]; tidx += 1
            if fl not in (0x00, 0x01): return None
            r = read_uleb(table_payload, tidx, 10)
            if r is None: return None
            _, tidx = r
            if fl == 0x01:
                r = read_uleb(table_payload, tidx, 10)
                if r is None: return None
                _, tidx = r
        if tidx != len(table_payload): return None

    mem_payload = sections.get(5)
    if mem_payload is not None:
        r = read_uleb(mem_payload, 0, 5)
        if r is None: return None
        mcnt, midx = r
        for _ in range(mcnt):
            if midx >= len(mem_payload): return None
            fl = mem_payload[midx]; midx += 1
            if fl not in (0x00, 0x01, 0x04, 0x05): return None
            r = read_uleb(mem_payload, midx, 10)
            if r is None: return None
            _, midx = r
            if fl in (0x01, 0x05):
                r = read_uleb(mem_payload, midx, 10)
                if r is None: return None
                _, midx = r
        if midx != len(mem_payload): return None

    glob_payload = sections.get(6)
    has_mut_glob = False
    if glob_payload is not None:
        r = read_uleb(glob_payload, 0, 5)
        if r is None: return None
        gcnt, gidx = r
        for _ in range(gcnt):
            if gidx + 2 > len(glob_payload): return None
            vt, mut = glob_payload[gidx], glob_payload[gidx + 1]; gidx += 2
            if vt not in (0x7F, 0x7E) or mut not in (0, 1): return None
            if mut == 1: has_mut_glob = True
            if gidx >= len(glob_payload): return None
            init_op = glob_payload[gidx]; gidx += 1
            if init_op == 0x41:
                r = read_sleb(glob_payload, gidx, 5)
            elif init_op == 0x42:
                r = read_sleb(glob_payload, gidx, 10)
            else:
                return None
            if r is None: return None
            _, gidx = r
            if gidx >= len(glob_payload) or glob_payload[gidx] != 0x0B: return None
            gidx += 1
        if gidx != len(glob_payload): return None

    exports = []
    if 7 in sections:
        p = sections[7]
        r = read_uleb(p, 0, 5)
        if r is None: return None
        ecnt, eidx = r
        for _ in range(ecnt):
            r = read_uleb(p, eidx, 5)
            if r is None: return None
            nlen, eidx = r
            if eidx + nlen > len(p): return None
            try: name = p[eidx:eidx + nlen].decode("utf-8")
            except UnicodeDecodeError: return None
            eidx += nlen
            if eidx >= len(p): return None
            kind = p[eidx]; eidx += 1
            r = read_uleb(p, eidx, 5)
            if r is None: return None
            item_idx, eidx = r
            exports.append((name, kind, item_idx))
        if eidx != len(p): return None

    elem_payload = sections.get(9)
    elem_funcs = set()
    if elem_payload is not None:
        p = elem_payload
        r = read_uleb(p, 0, 5)
        if r is None: return None
        ecnt, eidx = r
        for _ in range(ecnt):
            r = read_uleb(p, eidx, 5)
            if r is None: return None
            mode, eidx = r
            if mode == 0:
                if eidx >= len(p) or p[eidx] != 0x41: return None
                eidx += 1
                r = read_sleb(p, eidx, 5)
                if r is None: return None
                _, eidx = r
                if eidx >= len(p) or p[eidx] != 0x0B: return None
                eidx += 1
            elif mode == 2:
                r = read_uleb(p, eidx, 5)
                if r is None: return None
                _, eidx = r
                if eidx >= len(p) or p[eidx] != 0x41: return None
                eidx += 1
                r = read_sleb(p, eidx, 5)
                if r is None: return None
                _, eidx = r
                if eidx + 2 > len(p) or p[eidx] != 0x0B or p[eidx + 1] != 0x00: return None
                eidx += 2
            else:
                return None
            r = read_uleb(p, eidx, 5)
            if r is None: return None
            fcnt, eidx = r
            for _ in range(fcnt):
                r = read_uleb(p, eidx, 5)
                if r is None: return None
                fi, eidx = r
                elem_funcs.add(fi)
        if eidx != len(p): return None

    code_bodies = []
    if 10 in sections:
        p = sections[10]
        r = read_uleb(p, 0, 5)
        if r is None: return None
        ccnt, cidx = r
        for _ in range(ccnt):
            r = read_uleb(p, cidx, 5)
            if r is None: return None
            bsz, cidx = r
            if cidx + bsz > len(p): return None
            code_bodies.append(p[cidx:cidx + bsz]); cidx += bsz
        if cidx != len(p): return None
    if len(fn_type_idxs) != len(code_bodies): return None

    data_payload = None
    if 11 in sections:
        p = sections[11]
        r = read_uleb(p, 0, 5)
        if r is None: return None
        dcnt, didx = r
        active_segs = []
        for _ in range(dcnt):
            start = didx
            r = read_uleb(p, didx, 5)
            if r is None: return None
            mode, didx = r
            if mode == 1:
                r = read_uleb(p, didx, 5)
                if r is None: return None
                blen, didx = r
                if didx + blen > len(p): return None
                didx += blen; continue
            elif mode == 2:
                r = read_uleb(p, didx, 5)
                if r is None: return None
                _, didx = r
            elif mode != 0:
                return None
            if didx >= len(p): return None
            op = p[didx]; didx += 1
            if op == 0x41: r = read_sleb(p, didx, 5)
            elif op == 0x42: r = read_sleb(p, didx, 10)
            else: return None
            if r is None: return None
            _, didx = r
            if didx >= len(p) or p[didx] != 0x0B: return None
            didx += 1
            r = read_uleb(p, didx, 5)
            if r is None: return None
            blen, didx = r
            if didx + blen > len(p): return None
            didx += blen
            active_segs.append(p[start:didx])
        if didx != len(p): return None
        if active_segs:
            data_payload = enc_uleb(len(active_segs)) + b"".join(active_segs)

    n_fns = len(code_bodies)
    fn_local_ok, fn_callees, fn_ops = [False] * n_fns, [set() for _ in range(n_fns)], [set() for _ in range(n_fns)]
    for i in range(n_fns):
        ti = fn_type_idxs[i]
        if ti < len(type_ok) and type_ok[ti]:
            ok, callees, ops = check_body_62(code_bodies[i])
            if ok and 0x11 in ops:
                callees = set(callees) | elem_funcs
            fn_local_ok[i], fn_callees[i], fn_ops[i] = ok, callees, ops

    fn_ok = list(fn_local_ok)
    changed = True
    while changed:
        changed = False
        for i in range(n_fns):
            if fn_ok[i] and any(c >= n_fns or not fn_ok[c] for c in fn_callees[i]):
                fn_ok[i] = False; changed = True

    def trans_ops(fidx):
        seen, ops, stack = set(), set(), [fidx]
        while stack:
            u = stack.pop()
            if u in seen: continue
            seen.add(u); ops |= fn_ops[u]; stack.extend(fn_callees[u])
        return ops

    kept_exports, skip_exports, export_ops = [], [], {}
    has_supported_export = False
    for name, kind, item_idx in exports:
        if kind == 0:
            if item_idx < n_fns and fn_ok[item_idx]:
                kept_exports.append((name, kind, item_idx))
                export_ops[name] = trans_ops(item_idx)
                has_supported_export = True
            else:
                skip_exports.append(name)
        elif kind in (1, 2, 3):
            kept_exports.append((name, kind, item_idx))
            if kind == 3: has_supported_export = True
        else:
            skip_exports.append(name)
    if not has_supported_export: return None

    out = bytearray(b"\x00asm\x01\x00\x00\x00")
    if type_raws:
        tp = bytearray(enc_uleb(len(type_raws)))
        for tr, ok in zip(type_raws, type_ok): tp += tr if ok else b"\x60\x00\x00"
        out += enc_section(1, bytes(tp))
    if fn_type_idxs:
        fp = bytearray(enc_uleb(len(fn_type_idxs)))
        for ti in fn_type_idxs: fp += enc_uleb(ti)
        out += enc_section(3, bytes(fp))
    if table_payload is not None: out += enc_section(4, table_payload)
    if mem_payload is not None: out += enc_section(5, mem_payload)
    if glob_payload is not None: out += enc_section(6, glob_payload)
    if kept_exports:
        ep = bytearray(enc_uleb(len(kept_exports)))
        for name, kind, item_idx in kept_exports:
            nb = name.encode("utf-8")
            ep += enc_uleb(len(nb)) + nb + bytes([kind]) + enc_uleb(item_idx)
        out += enc_section(7, bytes(ep))
    if elem_payload is not None: out += enc_section(9, elem_payload)
    if code_bodies:
        cp = bytearray(enc_uleb(len(code_bodies)))
        for i, body in enumerate(code_bodies):
            b = body if fn_ok[i] else b"\x00\x00\x0b"
            cp += enc_uleb(len(b)) + b
        out += enc_section(10, bytes(cp))
    if data_payload is not None: out += enc_section(11, data_payload)
    return bytes(out), skip_exports, export_ops, (mem_payload is not None or table_payload is not None or has_mut_glob)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--spec-dir", required=True, help="Path to WebAssembly/spec repo root")
    ap.add_argument("--wasm-tools", default="wasm-tools", help="Path to wasm-tools binary")
    ap.add_argument("--runner", default=str(REPO / ".lake/build/bin/spec-runner"), help="Path to compiled Lean spec-runner")
    args = ap.parse_args()

    core = pathlib.Path(args.spec_dir) / "test/core"
    wast_files = sorted(list(core.glob("*.wast")) + list((core / "multi-memory").glob("*.wast")) + list((core / "memory64").glob("*.wast")))
    if not wast_files:
        print(f"ERROR: no .wast files found under {core}", file=sys.stderr)
        sys.exit(2)

    with tempfile.TemporaryDirectory(prefix="con_agua_w3c_") as tmp:
        tmp_p = pathlib.Path(tmp)
        tier_a_dir, tier_b_dir = tmp_p / "tier_a", tmp_p / "tier_b"
        tier_a_dir.mkdir(); tier_b_dir.mkdir()

        tier_a_jsons = []
        for f in wast_files:
            slug = str(f.relative_to(core)).replace("/", "__").replace(".wast", "")
            wdir = tier_a_dir / slug; wdir.mkdir()
            jout = wdir / "spec.json"
            r = subprocess.run([args.wasm_tools, "json-from-wast", str(f), "--wasm-dir", str(wdir), "-o", str(jout)], capture_output=True, text=True)
            if r.returncode != 0:
                print(f"ERROR converting {f}: {r.stderr}", file=sys.stderr)
                sys.exit(1)
            tier_a_jsons.append(str(jout))

        op_hits = Counter()
        tier_b_jsons = []
        for jpath_s in tier_a_jsons:
            jpath = pathlib.Path(jpath_s)
            dst_dir = tier_b_dir / jpath.parent.name; dst_dir.mkdir()
            data = json.loads(jpath.read_text())
            cur_ops, cur_stf, cur_sk, cur_tainted, cur_name = {}, False, set(), False, None
            named_info, new_cmds = {}, []
            for cmd in data["commands"]:
                cmd = dict(cmd)
                ty = cmd["type"]
                if ty == "module" and cmd.get("module_type") == "binary" and "filename" in cmd:
                    src_w = jpath.parent / cmd["filename"]
                    raw = src_w.read_bytes()
                    res = filter_wasm_module(raw)
                    if res is None:
                        shutil.copy2(src_w, dst_dir / cmd["filename"])
                        cur_ops, cur_stf, cur_sk, cur_tainted, cur_name = {}, False, set(), False, None
                    else:
                        new_b, skip_exps, exp_ops, is_stf = res
                        (dst_dir / cmd["filename"]).write_bytes(new_b)
                        if skip_exps: cmd["skip_exports"] = skip_exps
                        cur_ops, cur_stf, cur_sk, cur_tainted, cur_name = exp_ops, is_stf, set(skip_exps), False, cmd.get("name")
                        if cur_name: named_info[cur_name] = [exp_ops, is_stf, set(skip_exps), False]
                    new_cmds.append(cmd)
                elif ty == "register":
                    mname = cmd.get("name") or cur_name
                    if mname and mname in named_info and named_info[mname][1]:
                        named_info[mname][3] = True
                    if cur_stf: cur_tainted = True
                    new_cmds.append(cmd)
                else:
                    if "filename" in cmd and (jpath.parent / cmd["filename"]).exists():
                        shutil.copy2(jpath.parent / cmd["filename"], dst_dir / cmd["filename"])
                    if ty in ("assert_return", "assert_trap", "assert_exhaustion", "action") and "action" in cmd:
                        act = cmd["action"]
                        mname = act.get("module")
                        em, stf, sk, tainted = named_info[mname] if (mname and mname in named_info) else (cur_ops, cur_stf, cur_sk, cur_tainted)
                        field = act.get("field", "")
                        if tainted: continue
                        if act.get("type") == "invoke" and field in sk:
                            fl = field.lower()
                            is_pure_read = (ty == "assert_trap") or any(k in fl for k in ("load", "get", "size", "8_s", "16_s", "16_u", "32_s", "32_u", "aligned", "address", "as-"))
                            if stf and (ty == "action" or not is_pure_read):
                                if mname and mname in named_info: named_info[mname][3] = True
                                else: cur_tainted = True
                            new_cmds.append(cmd); continue
                        if act.get("type") == "invoke" and field in em:
                            for op in em[field]: op_hits[op] += 1
                    new_cmds.append(cmd)
            data["commands"] = new_cmds
            out_j = dst_dir / "spec.json"
            out_j.write_text(json.dumps(data))
            tier_b_jsons.append(str(out_j))

        n_ops = len(SUPPORTED_OPS)
        print(f"Converted {len(wast_files)} W3C Wasm 3.0 .wast files; Tier B exercises {len(op_hits)}/{n_ops} instructions.")
        print("\n=== TIER A (Unmodified W3C WebAssembly 3.0 Spec Suite) ===")
        ra = subprocess.run([args.runner] + tier_a_jsons)
        print(f"\n=== TIER B ({n_ops}/{n_ops}-Opcode Subset W3C WebAssembly 3.0 Spec Suite) ===")
        rb = subprocess.run([args.runner] + tier_b_jsons)
        sys.exit(0 if (ra.returncode == 0 and rb.returncode == 0) else 1)


if __name__ == "__main__":
    main()
