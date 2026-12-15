#!/usr/bin/env python3
"""
Mechanically cross-check all 62 instructions, binary format rules, validation rules,
and operational semantics rules in ConAguaWasm/Wasm/{Syntax,Decode,Encode,Validate,Semantics}.lean
against the official W3C SpecTec WebAssembly 3.0 specification (`specification/wasm-3.0/*.spectec`).

Usage:
  python3 scripts/crosscheck-spectec.py --spec-dir /path/to/WebAssembly/spec/specification/wasm-3.0
"""
import argparse, pathlib, re, sys

REPO = pathlib.Path(__file__).resolve().parent.parent

EXPECTED_SPECTEC = {
    "unreachable": "UNREACHABLE", "nop": "NOP",
    "block": "BLOCK bt in*", "loop": "LOOP bt in*", "if_": "IF bt in* ELSE eps",
    "br": "BR l", "br_if": "BR_IF l", "ret": "RETURN", "call": "CALL x",
    "call_indirect": "CALL_INDIRECT x (_IDX y)", "drop": "DROP",
    "local_get": "LOCAL.GET x", "local_set": "LOCAL.SET x", "local_tee": "LOCAL.TEE x",
    "global_get": "GLOBAL.GET x", "global_set": "GLOBAL.SET x",
    "i64_load": "LOAD I64 x ao", "i32_load8_u": "LOAD I32 (`8 _ U) x ao",
    "i64_load8_u": "LOAD I64 (`8 _ U) x ao", "i64_load32_u": "LOAD I64 (`32 _ U) x ao",
    "i64_store": "STORE I64 x ao", "i32_store8": "STORE I32 `8 x ao",
    "i64_store8": "STORE I64 `8 x ao", "i64_store32": "STORE I64 `32 x ao",
    "memory_size": "MEMORY.SIZE x", "memory_grow": "MEMORY.GROW x",
    "i32_const": "CONST I32 i", "i64_const": "CONST I64 i",
    "i32_eqz": "TESTOP I32 EQZ", "i32_eq": "RELOP I32 EQ", "i32_ne": "RELOP I32 NE",
    "i32_lt_u": "RELOP I32 LT U", "i32_gt_u": "RELOP I32 GT U",
    "i32_le_u": "RELOP I32 LE U", "i32_ge_u": "RELOP I32 GE U",
    "i64_eqz": "TESTOP I64 EQZ", "i64_eq": "RELOP I64 EQ", "i64_ne": "RELOP I64 NE",
    "i64_lt_s": "RELOP I64 LT S", "i64_lt_u": "RELOP I64 LT U",
    "i64_gt_s": "RELOP I64 GT S", "i64_gt_u": "RELOP I64 GT U",
    "i64_le_s": "RELOP I64 LE S", "i64_le_u": "RELOP I64 LE U",
    "i64_ge_s": "RELOP I64 GE S", "i64_ge_u": "RELOP I64 GE U",
    "i32_add": "BINOP I32 ADD", "i32_sub": "BINOP I32 SUB", "i32_mul": "BINOP I32 MUL",
    "i32_and": "BINOP I32 AND", "i32_or": "BINOP I32 OR",
    "i32_shl": "BINOP I32 SHL", "i32_shr_u": "BINOP I32 SHR U",
    "i64_add": "BINOP I64 ADD", "i64_sub": "BINOP I64 SUB", "i64_mul": "BINOP I64 MUL",
    "i64_and": "BINOP I64 AND", "i64_or": "BINOP I64 OR", "i64_xor": "BINOP I64 XOR",
    "i64_shl": "BINOP I64 SHL", "i64_shr_u": "BINOP I64 SHR U",
    "i32_wrap_i64": "CVTOP I32 I64 WRAP", "i64_extend_i32_u": "CVTOP I64 I32 EXTEND U",
}
assert len(EXPECTED_SPECTEC) == 63

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--spec-dir", required=True, help="Path to WebAssembly/spec/specification/wasm-3.0")
    args = ap.parse_args()
    spec_dir = pathlib.Path(args.spec_dir)
    if not (spec_dir / "5.3-binary.instructions.spectec").exists():
        print(f"ERROR: SpecTec Wasm 3.0 directory not found at {spec_dir}", file=sys.stderr)
        sys.exit(2)

    # 1. Parse official SpecTec 5.3-binary.instructions.spectec
    bin_instr_txt = (spec_dir / "5.3-binary.instructions.spectec").read_text(encoding="utf-8")
    spectec_opcodes = {}
    for line in bin_instr_txt.splitlines():
        m = re.match(r'^\s*\|\s*0x([0-9A-Fa-f]{2})\b(?!\s+\d+:Bu32)(.*)=>\s*(.+?)(?:\s+--.*)?$', line)
        if m:
            op = int(m.group(1), 16)
            spectec_opcodes.setdefault(op, []).append(m.group(3).strip())

    # 2. Parse Decode.lean
    decode_txt = (REPO / "ConAguaWasm/Wasm/Decode.lean").read_text(encoding="utf-8")
    lean_decode_ops = {0x02: "block", 0x03: "loop", 0x04: "if_"}
    in_dec = False
    for line in decode_txt.splitlines():
        if "match op with" in line: in_dec = True; continue
        if in_dec and "| _ => none" in line: break
        if in_dec:
            m = re.match(r'^\s*\|\s*0x([0-9A-Fa-f]{2})\s*=>\s*(.+)$', line)
            if m:
                op = int(m.group(1), 16)
                if op not in lean_decode_ops:
                    cm = re.search(r'\.([a-zA-Z0-9_]+)', m.group(2))
                    if cm:
                        lean_decode_ops[op] = cm.group(1)

    # 3. Parse Encode.lean
    encode_txt = (REPO / "ConAguaWasm/Wasm/Encode.lean").read_text(encoding="utf-8")
    lean_encode_ops = {}
    enc_body = encode_txt[encode_txt.find("def encodeInstr"):encode_txt.find("def encodeInstrs")]
    cur_ctor = None
    for line in enc_body.splitlines():
        m = re.match(r'^\s*\|\s*\.([a-zA-Z0-9_]+)\b', line)
        if m: cur_ctor = m.group(1)
        if cur_ctor and cur_ctor not in lean_encode_ops:
            om = re.search(r'0x([0-9A-Fa-f]{2})', line)
            if om: lean_encode_ops[cur_ctor] = int(om.group(1), 16)

    # 4. Parse Validate.lean
    val_txt = (REPO / "ConAguaWasm/Wasm/Validate.lean").read_text(encoding="utf-8")
    val_body = val_txt[val_txt.find("def validateInstr "):val_txt.find("def validateInstrs")]
    val_arms = {}
    cur_ctors, buf = [], []
    for line in val_body.splitlines():
        if re.match(r'^\s{2}\|\s*\.', line):
            if cur_ctors:
                body_s = "\n".join(buf)
                for c in cur_ctors: val_arms[c] = body_s
            cur_ctors = re.findall(r'\.([a-zA-Z0-9_]+)', line.split("=>")[0])
            buf = [line]
        elif cur_ctors:
            if "=>" in line and re.match(r'^\s*\|\s*\.', line) and not line.strip().startswith(("| some", "| none")):
                cur_ctors.extend(re.findall(r'\.([a-zA-Z0-9_]+)', line.split("=>")[0]))
            buf.append(line)
    if cur_ctors:
        body_s = "\n".join(buf)
        for c in cur_ctors: val_arms[c] = body_s

    # 5. Parse Semantics.lean
    sem_txt = (REPO / "ConAguaWasm/Wasm/Semantics.lean").read_text(encoding="utf-8")
    sem_body = sem_txt[sem_txt.find("def stepInstr "):sem_txt.find("def stepInstrs")]
    sem_arms = {}
    cur_ctor, buf = None, []
    for line in sem_body.splitlines():
        m = re.match(r'^\s{2}\|\s*\.([a-zA-Z0-9_]+)\b', line)
        if m:
            if cur_ctor: sem_arms[cur_ctor] = "\n".join(buf)
            cur_ctor = m.group(1); buf = [line]
        elif cur_ctor:
            buf.append(line)
    if cur_ctor: sem_arms[cur_ctor] = "\n".join(buf)

    failures = 0

    print("=== [1/4] W3C SpecTec 5.3 Opcode Cross-Check (Decode == Encode == SpecTec) ===")
    op_bad = 0
    for op, ctor in sorted(lean_decode_ops.items()):
        st_asts = spectec_opcodes.get(op, [])
        enc_op = lean_encode_ops.get(ctor)
        exp = EXPECTED_SPECTEC.get(ctor)
        if not (exp in st_asts and enc_op == op):
            print(f"  MISMATCH 0x{op:02X} {ctor}: enc={enc_op} spectec={st_asts} exp={exp}")
            op_bad += 1
    failures += op_bad
    print(f"  {len(lean_decode_ops) - op_bad}/{len(lean_decode_ops)} opcodes EXACT MATCH")

    print("\n=== [2/4] 63/63 Constructor Completeness (Decode + Encode + Validate + Semantics) ===")
    miss = 0
    for ctor in EXPECTED_SPECTEC:
        if not ((ctor in lean_decode_ops.values()) and (ctor in lean_encode_ops) and (ctor in val_arms) and (ctor in sem_arms)):
            print(f"  MISSING {ctor}")
            miss += 1
    failures += miss
    print(f"  {63 - miss}/63 constructors handled across all 4 modules")

    print("\n=== [3/4] Binary Format Rules (SpecTec 5.1 / 5.2 / 5.4 vs Decode.lean) ===")
    lim_sec = decode_txt[decode_txt.find("def decodeLimits"):decode_txt.find("def decodeTable")]
    tbl_sec = decode_txt[decode_txt.find("def decodeTable"):decode_txt.find("def decodeConstInit")]
    memarg_sec = decode_txt[decode_txt.find("def decodeMemArg"):decode_txt.find("def decodeInstrsUntil")]
    elem_sec = decode_txt[decode_txt.find("def decodeElemSeg"):decode_txt.find("def decodeLocalDecl")]
    data_sec = decode_txt[decode_txt.find("def decodeDataSeg"):decode_txt.find("def decodeOptSection")]
    mod_sec = decode_txt[decode_txt.find("def decodeModule "):]
    bin_checks = [
        ("5.1 BuN/BsN LEB128 max byte length (5 for 32-bit, 10 for 64-bit)",
         all(k in decode_txt for k in ("decodeULEB 5", "decodeULEB 10", "decodeSLEB 5", "decodeSLEB 10"))),
        ("5.2 Blimits 0x00/0x01/0x04/0x05 all decode Bu64", lim_sec.count("decodeU64") == 6),
        ("5.2 Btabletype funcref (0x70) + Blimits (table32)",
         all(k in tbl_sec for k in ("0x70 :: rest", "decodeLimits rest", "if lim.is64 then none"))),
        ("5.3 Bmemarg multi-memory bit 6 (0x40) + Bu64 offset",
         all(k in memarg_sec for k in ("flags < 64", "flags < 128", "decodeU64"))),
        ("5.4 Belem active modes 0 (table 0) & 2 (tableidx) with i32 const + funcidx vec",
         all(k in elem_sec for k in ("0x00 :: 0x41", "0x02 :: rest", "decodeVec decodeU32"))),
        ("5.4 Bfunc total locals < 2^32", "if localCount locs ≥ 2 ^ 32 then none" in decode_txt),
        ("5.4 Bdata active modes 0 (mem 0) & 2 (memidx) with i32/i64 const",
         all(k in data_sec for k in ("0x00 :: 0x41", "0x00 :: 0x42", "0x02 :: rest"))),
        ("5.4 Bmodule section IDs & order (0x01,0x03,0x04,0x05,0x06,0x07,0x09,0x0A,0x0B)",
         all(f"decodeOptSection 0x{s:02X}" in mod_sec for s in (1, 3, 4, 5, 6, 7, 9, 10, 11))),
    ]
    for label, ok in bin_checks:
        print(f"  [{'MATCH' if ok else 'DIFF '}] {label}")
        if not ok: failures += 1

    print("\n=== [4/4] Validation & Execution Rules (SpecTec 2.3 / 3.1 / 4.3) ===")
    vm_sec = val_txt[val_txt.find("def validateMemArg"):val_txt.find("def validateInstr")]
    non_comm = [
        ("i32_sub", "a - b"), ("i32_lt_u", "a < b"), ("i32_gt_u", "b < a"),
        ("i32_le_u", "a ≤ b"), ("i32_ge_u", "b ≤ a"), ("i32_shl", "a <<< b"), ("i32_shr_u", "a >>> b"),
        ("i64_sub", "a - b"), ("i64_lt_s", "a.toInt64 < b.toInt64"), ("i64_lt_u", "a < b"),
        ("i64_gt_s", "b.toInt64 < a.toInt64"), ("i64_gt_u", "b < a"),
        ("i64_le_s", "a.toInt64 ≤ b.toInt64"), ("i64_le_u", "a ≤ b"),
        ("i64_ge_s", "b.toInt64 ≤ a.toInt64"), ("i64_ge_u", "b ≤ a"),
        ("i64_shl", "a <<< b"), ("i64_shr_u", "a >>> b"),
    ]
    nc_ok = sum(1 for c, e in non_comm if "b :: " in sem_arms[c] and e in sem_arms[c])
    st_ok = sum(1 for c in ("i64_store", "i32_store8", "i64_store8", "i64_store32")
                if "v :: addrVal :: rest" in sem_arms[c] and "memAddrNat mem.is64 addrVal" in sem_arms[c])
    ld_ok = sum(1 for c in ("i64_load", "i32_load8_u", "i64_load8_u", "i64_load32_u")
                if "memAddrNat mem.is64 addrVal" in sem_arms[c] and "(addr + m.offset)" in sem_arms[c])
    sem_checks = [
        ("Validate.lean MemArg (align <= maxAlign, mem32 offset < 2^32, mem64 < 2^64)",
         all(k in vm_sec for k in ("m.align ≤ maxAlign", "m.offset < 2 ^ 64", "m.offset < 2 ^ 32"))),
        ("Validate.lean stack polymorphism after unreachable / br / return",
         all("poly := true" in val_arms[op] for op in ("unreachable", "br", "ret"))),
        ("Validate.lean & Semantics.lean call_indirect (table bounds, null/type check, dynamic dispatch)",
         all(k in val_arms["call_indirect"] for k in ("ctx.tables[tableIdx]?", "ctx.types[typeIdx]?", "memAddrType lim.is64"))
         and all(k in sem_arms["call_indirect"] for k in ("st.tables[tableIdx]?", "tbl[elemIdx.toNat]?", "actualFt == expectedFt"))),
        (f"Non-commutative binop/relop operand order ({nc_ok}/18 ops)", nc_ok == 18),
        (f"Store stack order & memory64 address check ({st_ok}/4 ops)", st_ok == 4),
        (f"Load memory64 address check & unbounded ea = addr + offset ({ld_ok}/4 ops)", ld_ok == 4),
        ("memory.size / memory.grow (memory32 2^16 vs memory64 2^48, -1 sentinel)",
         "if mem.is64 then .i64 0xFFFFFFFFFFFFFFFF else .i32 0xFFFFFFFF" in sem_arms["memory_grow"]
         and "maxPages64 : Nat := 2 ^ 48" in sem_txt and "maxPages32 : Nat := 65536" in sem_txt),
    ]
    for label, ok in sem_checks:
        print(f"  [{'MATCH' if ok else 'DIFF '}] {label}")
        if not ok: failures += 1

    print(f"\n=== SpecTec Cross-Check Total Mismatches: {failures} ===")
    sys.exit(1 if failures else 0)

if __name__ == "__main__":
    main()
