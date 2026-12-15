import ConAguaWasm.Wasm.Syntax
import ConAguaWasm.Wasm.Semantics

/-!
# WebAssembly 3.0 Binary Decoder (`ConAguaWasm.Wasm.Decode`)

Decodes a raw `.wasm` binary (`List UInt8` / `ByteArray`) into a `Wasm.Module`
according to the WebAssembly 3.0 Core binary format specification (including
multi-memory `memarg`, `memory.size`/`memory.grow` memidx, and multi-memory
active data segments).

Together with `Syntax.lean` and `Semantics.lean`, this file is part of the
minimal WebAssembly TCB. `Roundtrip.lean` proves `decodeModule (encodeModule m) = some m`.
-/

namespace ConAguaWasm.Wasm

/-! ## LEB128 decoding -/

/-- Decode an unsigned LEB128 integer from the prefix of `bs` using at most `maxBytes` bytes
    (matching WebAssembly 3.0 SpecTec `5.1-binary.values`: `ceil(N / 7)` bytes). -/
def decodeULEB : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, _ => none
  | _, [] => none
  | maxBytes + 1, b :: rest =>
    if b.toNat < 128 then
      some (b.toNat, rest)
    else do
      let (hi, rem) ← decodeULEB maxBytes rest
      return (b.toNat - 128 + hi * 128, rem)

/-- Decode a Wasm `u32` (unsigned LEB128 value `< 2^32`, at most 5 bytes). -/
def decodeU32 (bs : List UInt8) : Option (Nat × List UInt8) := do
  let (n, rem) ← decodeULEB 5 bs
  if n < 2 ^ 32 then return (n, rem) else none

/-- Decode a Wasm `u64` (unsigned LEB128 value `< 2^64`, at most 10 bytes). -/
def decodeU64 (bs : List UInt8) : Option (Nat × List UInt8) := do
  let (n, rem) ← decodeULEB 10 bs
  if n < 2 ^ 64 then return (n, rem) else none

/-- Decode a signed LEB128 integer from the prefix of `bs` using at most `maxBytes` bytes
    (matching WebAssembly 3.0 SpecTec `5.1-binary.values`: `ceil(N / 7)` bytes). -/
def decodeSLEB : Nat → List UInt8 → Option (Int × List UInt8)
  | 0, _ => none
  | _, [] => none
  | maxBytes + 1, b :: rest =>
    if b.toNat < 128 then
      let v : Int := if b.toNat < 64 then (b.toNat : Int) else (b.toNat : Int) - 128
      some (v, rest)
    else do
      let (hi, rem) ← decodeSLEB maxBytes rest
      return ((b.toNat - 128 : Int) + 128 * hi, rem)

/-- Decode a signed 32-bit LEB128 into `UInt32` (two's complement, at most 5 bytes). -/
def decodeSLEB32 (bs : List UInt8) : Option (UInt32 × List UInt8) := do
  let (s, rem) ← decodeSLEB 5 bs
  if -((2 ^ 31 : Nat) : Int) ≤ s ∧ s < ((2 ^ 31 : Nat) : Int) then
    let u : Nat := if 0 ≤ s then s.toNat else (s + (2 ^ 32 : Int)).toNat
    return (UInt32.ofNat u, rem)
  else none

/-- Decode a signed 64-bit LEB128 into `UInt64` (two's complement, at most 10 bytes). -/
def decodeSLEB64 (bs : List UInt8) : Option (UInt64 × List UInt8) := do
  let (s, rem) ← decodeSLEB 10 bs
  if -((2 ^ 63 : Nat) : Int) ≤ s ∧ s < ((2 ^ 63 : Nat) : Int) then
    let u : Nat := if 0 ≤ s then s.toNat else (s + (2 ^ 64 : Int)).toNat
    return (UInt64.ofNat u, rem)
  else none

/-! ## Primitive decoders -/

/-- Take exactly `n` bytes from the prefix of `bs`. -/
def takeExact : Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, bs => some ([], bs)
  | _ + 1, [] => none
  | n + 1, b :: bs => do
    let (hd, tl) ← takeExact n bs
    return (b :: hd, tl)

/-- Decode `n` consecutive items using `dec`. -/
def decodeN {α : Type} (dec : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (x, rem1) ← dec bs
    let (xs, rem2) ← decodeN dec n rem1
    return (x :: xs, rem2)

/-- Decode a length-prefixed vector `vec(X)`. -/
def decodeVec {α : Type} (dec : List UInt8 → Option (α × List UInt8)) (bs : List UInt8) :
    Option (List α × List UInt8) := do
  let (n, rem) ← decodeU32 bs
  decodeN dec n rem

/-- Decode a length-prefixed byte vector `vec(byte)`. -/
def decodeBytes (bs : List UInt8) : Option (List UInt8 × List UInt8) := do
  let (n, rem) ← decodeU32 bs
  takeExact n rem

/-- Decode a UTF-8 name. -/
def decodeName (bs : List UInt8) : Option (String × List UInt8) := do
  let (raw, rem) ← decodeBytes bs
  let s ← String.fromUTF8? (ByteArray.mk raw.toArray)
  return (s, rem)

def decodeValType : List UInt8 → Option (ValType × List UInt8)
  | 0x7F :: rest => some (.i32, rest)
  | 0x7E :: rest => some (.i64, rest)
  | _ => none

def decodeBlockType : List UInt8 → Option (BlockType × List UInt8)
  | 0x40 :: rest => some (.empty, rest)
  | 0x7F :: rest => some (.val .i32, rest)
  | 0x7E :: rest => some (.val .i64, rest)
  | _ => none

/-- Decode a Wasm 3.0 `memory64` + `multi-memory` `memarg`. -/
def decodeMemArg (bs : List UInt8) : Option (MemArg × List UInt8) := do
  let (flags, rem1) ← decodeU32 bs
  if flags < 64 then
    let (off, rem2) ← decodeU64 rem1
    return ({ align := flags, memIdx := 0, offset := off }, rem2)
  else if flags < 128 then
    let (midx, rem2) ← decodeU32 rem1
    let (off, rem3) ← decodeU64 rem2
    return ({ align := flags - 64, memIdx := midx, offset := off }, rem3)
  else none

/-! ## Instruction decoding -/

/-- Decode instructions up to terminator `0x0B` (`end`) or, when `allowElse = true`,
    `0x05` (`else`). Returns `(instrs, terminatorByte, remainingBytes)`. -/
def decodeInstrsUntil : Nat → Bool → List UInt8 → Option (List Instr × UInt8 × List UInt8)
  | 0, _, _ => none
  | _, _, [] => none
  | fuel + 1, allowElse, op :: rest =>
    if op == 0x0B then
      some ([], 0x0B, rest)
    else if allowElse && op == 0x05 then
      some ([], 0x05, rest)
    else
      let decOne : Option (Instr × List UInt8) :=
        match op with
        | 0x00 => some (.unreachable, rest)
        | 0x01 => some (.nop, rest)
        | 0x02 => do
          let (bt, r1) ← decodeBlockType rest
          let (body, term, r2) ← decodeInstrsUntil fuel false r1
          if term == 0x0B then return (.block bt body, r2) else none
        | 0x03 => do
          let (bt, r1) ← decodeBlockType rest
          let (body, term, r2) ← decodeInstrsUntil fuel false r1
          if term == 0x0B then return (.loop bt body, r2) else none
        | 0x04 => do
          let (bt, r1) ← decodeBlockType rest
          let (thn, term, r2) ← decodeInstrsUntil fuel true r1
          if term == 0x0B then
            return (.if_ bt thn [], r2)
          else if term == 0x05 then
            let (els, term2, r3) ← decodeInstrsUntil fuel false r2
            if term2 == 0x0B then return (.if_ bt thn els, r3) else none
          else none
        | 0x0C => do let (l, r) ← decodeU32 rest; return (.br l, r)
        | 0x0D => do let (l, r) ← decodeU32 rest; return (.br_if l, r)
        | 0x0F => some (.ret, rest)
        | 0x10 => do let (x, r) ← decodeU32 rest; return (.call x, r)
        | 0x11 => do let (ty, r1) ← decodeU32 rest; let (tbl, r2) ← decodeU32 r1; return (.call_indirect ty tbl, r2)
        | 0x1A => some (.drop, rest)
        | 0x20 => do let (x, r) ← decodeU32 rest; return (.local_get x, r)
        | 0x21 => do let (x, r) ← decodeU32 rest; return (.local_set x, r)
        | 0x22 => do let (x, r) ← decodeU32 rest; return (.local_tee x, r)
        | 0x23 => do let (x, r) ← decodeU32 rest; return (.global_get x, r)
        | 0x24 => do let (x, r) ← decodeU32 rest; return (.global_set x, r)
        | 0x29 => do let (m, r) ← decodeMemArg rest; return (.i64_load m, r)
        | 0x2D => do let (m, r) ← decodeMemArg rest; return (.i32_load8_u m, r)
        | 0x31 => do let (m, r) ← decodeMemArg rest; return (.i64_load8_u m, r)
        | 0x35 => do let (m, r) ← decodeMemArg rest; return (.i64_load32_u m, r)
        | 0x37 => do let (m, r) ← decodeMemArg rest; return (.i64_store m, r)
        | 0x3A => do let (m, r) ← decodeMemArg rest; return (.i32_store8 m, r)
        | 0x3C => do let (m, r) ← decodeMemArg rest; return (.i64_store8 m, r)
        | 0x3E => do let (m, r) ← decodeMemArg rest; return (.i64_store32 m, r)
        | 0x3F => do let (x, r) ← decodeU32 rest; return (.memory_size x, r)
        | 0x40 => do let (x, r) ← decodeU32 rest; return (.memory_grow x, r)
        | 0x41 => do let (v, r) ← decodeSLEB32 rest; return (.i32_const v, r)
        | 0x42 => do let (v, r) ← decodeSLEB64 rest; return (.i64_const v, r)
        | 0x45 => some (.i32_eqz, rest)
        | 0x46 => some (.i32_eq, rest)
        | 0x47 => some (.i32_ne, rest)
        | 0x49 => some (.i32_lt_u, rest)
        | 0x4B => some (.i32_gt_u, rest)
        | 0x4D => some (.i32_le_u, rest)
        | 0x4F => some (.i32_ge_u, rest)
        | 0x50 => some (.i64_eqz, rest)
        | 0x51 => some (.i64_eq, rest)
        | 0x52 => some (.i64_ne, rest)
        | 0x53 => some (.i64_lt_s, rest)
        | 0x54 => some (.i64_lt_u, rest)
        | 0x55 => some (.i64_gt_s, rest)
        | 0x56 => some (.i64_gt_u, rest)
        | 0x57 => some (.i64_le_s, rest)
        | 0x58 => some (.i64_le_u, rest)
        | 0x59 => some (.i64_ge_s, rest)
        | 0x5A => some (.i64_ge_u, rest)
        | 0x6A => some (.i32_add, rest)
        | 0x6B => some (.i32_sub, rest)
        | 0x6C => some (.i32_mul, rest)
        | 0x71 => some (.i32_and, rest)
        | 0x72 => some (.i32_or, rest)
        | 0x74 => some (.i32_shl, rest)
        | 0x76 => some (.i32_shr_u, rest)
        | 0x7C => some (.i64_add, rest)
        | 0x7D => some (.i64_sub, rest)
        | 0x7E => some (.i64_mul, rest)
        | 0x83 => some (.i64_and, rest)
        | 0x84 => some (.i64_or, rest)
        | 0x85 => some (.i64_xor, rest)
        | 0x86 => some (.i64_shl, rest)
        | 0x88 => some (.i64_shr_u, rest)
        | 0xA7 => some (.i32_wrap_i64, rest)
        | 0xAD => some (.i64_extend_i32_u, rest)
        | _ => none
      match decOne with
      | none => none
      | some (instr, r1) => do
        let (more, term, r2) ← decodeInstrsUntil fuel allowElse r1
        return (instr :: more, term, r2)

/-! ## Section decoders -/

def decodeFuncType : List UInt8 → Option (FuncType × List UInt8)
  | 0x60 :: rest => do
    let (params, r1) ← decodeVec decodeValType rest
    let (results, r2) ← decodeVec decodeValType r1
    return ({ params, results }, r2)
  | _ => none

def decodeLimits : List UInt8 → Option (Limits × List UInt8)
  | 0x00 :: rest => do
    let (mn, r1) ← decodeU64 rest
    return ({ min := mn, max := none, is64 := false }, r1)
  | 0x01 :: rest => do
    let (mn, r1) ← decodeU64 rest
    let (mx, r2) ← decodeU64 r1
    return ({ min := mn, max := some mx, is64 := false }, r2)
  | 0x04 :: rest => do
    let (mn, r1) ← decodeU64 rest
    return ({ min := mn, max := none, is64 := true }, r1)
  | 0x05 :: rest => do
    let (mn, r1) ← decodeU64 rest
    let (mx, r2) ← decodeU64 r1
    return ({ min := mn, max := some mx, is64 := true }, r2)
  | _ => none

def decodeTable : List UInt8 → Option (Limits × List UInt8)
  | 0x70 :: rest => do
    let (lim, rem) ← decodeLimits rest
    if lim.is64 then none else return (lim, rem)
  | _ => none

def decodeConstInit : List UInt8 → Option (Val × List UInt8)
  | 0x41 :: rest => do
    let (v, r1) ← decodeSLEB32 rest
    match r1 with
    | 0x0B :: r2 => return (.i32 v, r2)
    | _ => none
  | 0x42 :: rest => do
    let (v, r1) ← decodeSLEB64 rest
    match r1 with
    | 0x0B :: r2 => return (.i64 v, r2)
    | _ => none
  | _ => none

def decodeGlobal (bs : List UInt8) : Option (Global × List UInt8) := do
  let (ty, r1) ← decodeValType bs
  let (mutFlag, r2) ←
    match r1 with
    | 0x00 :: r => some (false, r)
    | 0x01 :: r => some (true, r)
    | _ => none
  let (init, r3) ← decodeConstInit r2
  return ({ ty, mutable := mutFlag, init }, r3)

def decodeExportDesc : List UInt8 → Option (ExportDesc × List UInt8)
  | 0x00 :: rest => do let (idx, r) ← decodeU32 rest; return (.func idx, r)
  | 0x01 :: rest => do let (idx, r) ← decodeU32 rest; return (.table idx, r)
  | 0x02 :: rest => do let (idx, r) ← decodeU32 rest; return (.mem idx, r)
  | 0x03 :: rest => do let (idx, r) ← decodeU32 rest; return (.glob idx, r)
  | _ => none

def decodeExport (bs : List UInt8) : Option (Export × List UInt8) := do
  let (name, r1) ← decodeName bs
  let (desc, r2) ← decodeExportDesc r1
  return ({ name, desc }, r2)

def decodeElemSeg : List UInt8 → Option (ElemSeg × List UInt8)
  | 0x00 :: 0x41 :: rest => do
    let (off, r1) ← decodeSLEB32 rest
    match r1 with
    | 0x0B :: r2 =>
      let (funcs, r3) ← decodeVec decodeU32 r2
      return ({ tableIdx := 0, offset := off, funcs }, r3)
    | _ => none
  | 0x02 :: rest => do
    let (tidx, r1) ← decodeU32 rest
    match r1 with
    | 0x41 :: r2 =>
      let (off, r3) ← decodeSLEB32 r2
      match r3 with
      | 0x0B :: 0x00 :: r4 =>
        let (funcs, r5) ← decodeVec decodeU32 r4
        return ({ tableIdx := tidx, offset := off, funcs }, r5)
      | _ => none
    | _ => none
  | _ => none

def decodeLocalDecl (bs : List UInt8) : Option ((Nat × ValType) × List UInt8) := do
  let (cnt, r1) ← decodeU32 bs
  let (ty, r2) ← decodeValType r1
  return ((cnt, ty), r2)

/-- Total number of locals declared in a function's compressed local list. -/
def localCount (locs : List (Nat × ValType)) : Nat :=
  locs.foldl (fun acc p => acc + p.1) 0

def decodeCodeBody (bs : List UInt8) : Option ((List (Nat × ValType) × List Instr) × List UInt8) := do
  let (sz, r1) ← decodeU32 bs
  let (chunk, r2) ← takeExact sz r1
  let (locs, c1) ← decodeVec decodeLocalDecl chunk
  if localCount locs ≥ 2 ^ 32 then none
  let (body, term, c2) ← decodeInstrsUntil (c1.length + 1) false c1
  if term == 0x0B && c2.isEmpty then
    return ((locs, body), r2)
  else none

def decodeDataSeg : List UInt8 → Option (DataSeg × List UInt8)
  | 0x00 :: 0x41 :: rest => do
    let (off, r1) ← decodeSLEB32 rest
    match r1 with
    | 0x0B :: r2 =>
      let (raw, r3) ← decodeBytes r2
      return ({ memIdx := 0, offset := off.toUInt64, bytes := ByteArray.mk raw.toArray, is64 := false }, r3)
    | _ => none
  | 0x00 :: 0x42 :: rest => do
    let (off, r1) ← decodeSLEB64 rest
    match r1 with
    | 0x0B :: r2 =>
      let (raw, r3) ← decodeBytes r2
      return ({ memIdx := 0, offset := off, bytes := ByteArray.mk raw.toArray, is64 := true }, r3)
    | _ => none
  | 0x02 :: rest => do
    let (midx, r1) ← decodeU32 rest
    match r1 with
    | 0x41 :: r2 =>
      let (off, r3) ← decodeSLEB32 r2
      match r3 with
      | 0x0B :: r4 =>
        let (raw, r5) ← decodeBytes r4
        return ({ memIdx := midx, offset := off.toUInt64, bytes := ByteArray.mk raw.toArray, is64 := false }, r5)
      | _ => none
    | 0x42 :: r2 =>
      let (off, r3) ← decodeSLEB64 r2
      match r3 with
      | 0x0B :: r4 =>
        let (raw, r5) ← decodeBytes r4
        return ({ memIdx := midx, offset := off, bytes := ByteArray.mk raw.toArray, is64 := true }, r5)
      | _ => none
    | _ => none
  | _ => none

/-- Decode an optional section with ID `secId` whose payload is `vec(X)` consuming the whole payload. -/
def decodeOptSection {α : Type} (secId : UInt8) (dec : List UInt8 → Option (α × List UInt8))
    (bs : List UInt8) : Option (List α × List UInt8) :=
  match bs with
  | id :: rest =>
    if id == secId then do
      let (sz, r1) ← decodeU32 rest
      let (payload, r2) ← takeExact sz r1
      let (xs, rem) ← decodeVec dec payload
      if rem.isEmpty then return (xs, r2) else none
    else some ([], bs)
  | [] => some ([], [])

/-- Pair decoded function type indices (Section 3) with decoded code bodies (Section 10). -/
def zipFuncs : List Nat → List (List (Nat × ValType) × List Instr) → Option (List Func)
  | [], [] => some []
  | t :: ts, (locs, body) :: bs => do
    let rest ← zipFuncs ts bs
    return { typeIdx := t, locals := locs, body := body } :: rest
  | _, _ => none

/-- Decode a WebAssembly 3.0 binary module from a list of bytes. -/
def decodeModule (bs : List UInt8) : Option Module :=
  match bs with
  | 0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: r0 => do
    let (types, r1) ← decodeOptSection 0x01 decodeFuncType r0
    let (fnTypes, r2) ← decodeOptSection 0x03 decodeU32 r1
    let (tables, r2t) ← decodeOptSection 0x04 decodeTable r2
    let (mems, r3) ← decodeOptSection 0x05 decodeLimits r2t
    let (globals, r4) ← decodeOptSection 0x06 decodeGlobal r3
    let (exports, r5) ← decodeOptSection 0x07 decodeExport r4
    let (elems, r5e) ← decodeOptSection 0x09 decodeElemSeg r5
    let (codes, r6) ← decodeOptSection 0x0A decodeCodeBody r5e
    let (data, r7) ← decodeOptSection 0x0B decodeDataSeg r6
    if !r7.isEmpty then none
    let funcs ← zipFuncs fnTypes codes
    return { types, funcs, tables, mems, globals, exports, elems, data }
  | _ => none

/-- Decode a WebAssembly 3.0 binary module from a `ByteArray`. -/
def decodeModuleBytes (bs : ByteArray) : Option Module :=
  decodeModule bs.data.toList

/-- Complete end-to-end execution of raw `.wasm` bytes:
    1. Decode the `.wasm` binary with `decodeModuleBytes`.
    2. Instantiate the module (`instantiate`).
    3. Load host byte inputs into memories (`mem 0 = b`, `mem 1 = pb`, optional `mem solIdx = bS`).
    4. Invoke the exported function `exportName` with `args` under arbitrary `GrowOracle` and `fuel`. -/
def runModuleBytes (wasmBytes : ByteArray) (exportName : String) (args : List Val)
    (b pb : ByteArray) (sol : Option (Nat × ByteArray))
    (oracle : GrowOracle) (fuel : Nat) : CallResult :=
  match decodeModuleBytes wasmBytes with
  | none => .trap
  | some mod =>
    match instantiate mod with
    | none => .trap
    | some st0 =>
      match loadHostBytes st0 0 b with
      | none => .trap
      | some st1 =>
        match loadHostBytes st1 1 pb with
        | none => .trap
        | some st2 =>
          let st3? :=
            match sol with
            | none => some st2
            | some (solIdx, bS) => loadHostBytes st2 solIdx bS
          match st3? with
          | none => .trap
          | some st3 => invokeExport mod oracle fuel exportName args st3

end ConAguaWasm.Wasm
