import ConAguaWasm.Wasm.Syntax

/-!
# WebAssembly 3.0 Binary Encoder (`ConAguaWasm.Wasm.Encode`)

Encodes a `Wasm.Module` into the official WebAssembly 3.0 binary format
(including multi-memory `memarg`, `memory.size`/`memory.grow` memidx, and
multi-memory active data segments).

Correctness is NOT trusted: `ConAguaWasm.Wasm.Roundtrip` proves that
`decodeModule (encodeModule m) = some m` for every binary-well-formed module `m`.
-/

namespace ConAguaWasm.Wasm

/-! ## LEB128 integer encodings -/

/-- Structural unsigned LEB128 helper (reduces by `rfl` in the kernel; `k` bytes of continuation). -/
def encodeULEBAux : Nat → Nat → List UInt8
  | 0, n => [UInt8.ofNat (n % 128)]
  | k + 1, n =>
    if n < 128 then [UInt8.ofNat n]
    else UInt8.ofNat (n % 128 + 128) :: encodeULEBAux k (n / 128)

/-- Unsigned LEB128 encoding (exact for all `n < 2^77`, including all `u32` and `u64`). -/
def encodeULEB (n : Nat) : List UInt8 := encodeULEBAux 10 n

/-- Structural signed LEB128 helper (reduces by `rfl` in the kernel). -/
def encodeSLEBAux : Nat → Int → List UInt8
  | 0, s => [UInt8.ofNat (s % 128).toNat]
  | k + 1, s =>
    if -64 ≤ s ∧ s < 64 then [UInt8.ofNat (s % 128).toNat]
    else UInt8.ofNat ((s % 128).toNat + 128) :: encodeSLEBAux k (s / 128)

/-- Signed LEB128 encoding (exact for all `s ∈ [-2^76, 2^76)`, including all `s32` and `s64`). -/
def encodeSLEB (s : Int) : List UInt8 := encodeSLEBAux 10 s

example : encodeSLEB (-1) = [0x7F] := rfl
example : encodeSLEB (-123456) = [0xC0, 0xBB, 0x78] := rfl
example : encodeSLEB 624485 = [0xE5, 0x8E, 0x26] := rfl
example : encodeULEB 624485 = [0xE5, 0x8E, 0x26] := rfl

/-- Signed 32-bit LEB128 encoding of a `UInt32` (interpreted as two's complement `i32`). -/
def encodeSLEB32 (v : UInt32) : List UInt8 :=
  encodeSLEB (if v.toNat < 2 ^ 31 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 32)

/-- Signed 64-bit LEB128 encoding of a `UInt64` (interpreted as two's complement `i64`). -/
def encodeSLEB64 (v : UInt64) : List UInt8 :=
  encodeSLEB (if v.toNat < 2 ^ 63 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 64)

/-! ## Primitive encodings -/

/-- Length-prefixed vector encoding (`vec(X)`). -/
def encodeVec {α : Type} (enc : α → List UInt8) (xs : List α) : List UInt8 :=
  encodeULEB xs.length ++ xs.flatMap enc

/-- Byte vector encoding (`vec(byte)`). -/
def encodeBytes (bs : List UInt8) : List UInt8 :=
  encodeULEB bs.length ++ bs

/-- UTF-8 name encoding (`name = vec(byte)`). -/
def encodeName (s : String) : List UInt8 :=
  encodeBytes s.toUTF8.data.toList

def encodeValType : ValType → List UInt8
  | .i32 => [0x7F]
  | .i64 => [0x7E]

def encodeBlockType : BlockType → List UInt8
  | .empty => [0x40]
  | .val .i32 => [0x7F]
  | .val .i64 => [0x7E]

/-- Wasm 3.0 multi-memory `memarg` encoding:
    - `memIdx = 0`: `align` (bit 6 clear), `offset`
    - `memIdx > 0`: `align | 0x40` (bit 6 set), `memIdx`, `offset` -/
def encodeMemArg (m : MemArg) : List UInt8 :=
  if m.memIdx == 0 then
    encodeULEB m.align ++ encodeULEB m.offset
  else
    encodeULEB (m.align + 64) ++ encodeULEB m.memIdx ++ encodeULEB m.offset

/-! ## Instructions -/

mutual

def encodeInstr : Instr → List UInt8
  | .unreachable => [0x00]
  | .nop => [0x01]
  | .block bt body => [0x02] ++ encodeBlockType bt ++ encodeInstrs body ++ [0x0B]
  | .loop bt body => [0x03] ++ encodeBlockType bt ++ encodeInstrs body ++ [0x0B]
  | .if_ bt thn els =>
    if els.isEmpty then
      [0x04] ++ encodeBlockType bt ++ encodeInstrs thn ++ [0x0B]
    else
      [0x04] ++ encodeBlockType bt ++ encodeInstrs thn ++ [0x05] ++ encodeInstrs els ++ [0x0B]
  | .br l => [0x0C] ++ encodeULEB l
  | .br_if l => [0x0D] ++ encodeULEB l
  | .ret => [0x0F]
  | .call fnIdx => [0x10] ++ encodeULEB fnIdx
  | .call_indirect typeIdx tableIdx => [0x11] ++ encodeULEB typeIdx ++ encodeULEB tableIdx
  | .drop => [0x1A]
  | .local_get idx => [0x20] ++ encodeULEB idx
  | .local_set idx => [0x21] ++ encodeULEB idx
  | .local_tee idx => [0x22] ++ encodeULEB idx
  | .global_get idx => [0x23] ++ encodeULEB idx
  | .global_set idx => [0x24] ++ encodeULEB idx
  | .i64_load m => [0x29] ++ encodeMemArg m
  | .i32_load8_u m => [0x2D] ++ encodeMemArg m
  | .i64_load8_u m => [0x31] ++ encodeMemArg m
  | .i64_load32_u m => [0x35] ++ encodeMemArg m
  | .i64_store m => [0x37] ++ encodeMemArg m
  | .i32_store8 m => [0x3A] ++ encodeMemArg m
  | .i64_store8 m => [0x3C] ++ encodeMemArg m
  | .i64_store32 m => [0x3E] ++ encodeMemArg m
  | .memory_size memIdx => [0x3F] ++ encodeULEB memIdx
  | .memory_grow memIdx => [0x40] ++ encodeULEB memIdx
  | .i32_const v => [0x41] ++ encodeSLEB32 v
  | .i64_const v => [0x42] ++ encodeSLEB64 v
  | .i32_eqz => [0x45]
  | .i32_eq => [0x46]
  | .i32_ne => [0x47]
  | .i32_lt_u => [0x49]
  | .i32_gt_u => [0x4B]
  | .i32_le_u => [0x4D]
  | .i32_ge_u => [0x4F]
  | .i64_eqz => [0x50]
  | .i64_eq => [0x51]
  | .i64_ne => [0x52]
  | .i64_lt_s => [0x53]
  | .i64_lt_u => [0x54]
  | .i64_gt_s => [0x55]
  | .i64_gt_u => [0x56]
  | .i64_le_s => [0x57]
  | .i64_le_u => [0x58]
  | .i64_ge_s => [0x59]
  | .i64_ge_u => [0x5A]
  | .i32_add => [0x6A]
  | .i32_sub => [0x6B]
  | .i32_mul => [0x6C]
  | .i32_and => [0x71]
  | .i32_or => [0x72]
  | .i32_shl => [0x74]
  | .i32_shr_u => [0x76]
  | .i64_add => [0x7C]
  | .i64_sub => [0x7D]
  | .i64_mul => [0x7E]
  | .i64_and => [0x83]
  | .i64_or => [0x84]
  | .i64_xor => [0x85]
  | .i64_shl => [0x86]
  | .i64_shr_u => [0x88]
  | .i32_wrap_i64 => [0xA7]
  | .i64_extend_i32_u => [0xAD]

def encodeInstrs : List Instr → List UInt8
  | [] => []
  | i :: is => encodeInstr i ++ encodeInstrs is

end

/-! ## Module sections -/

def encodeFuncType (ft : FuncType) : List UInt8 :=
  [0x60] ++ encodeVec encodeValType ft.params ++ encodeVec encodeValType ft.results

def encodeLimits (lim : Limits) : List UInt8 :=
  match lim.is64, lim.max with
  | false, none    => [0x00] ++ encodeULEB lim.min
  | false, some mx => [0x01] ++ encodeULEB lim.min ++ encodeULEB mx
  | true,  none    => [0x04] ++ encodeULEB lim.min
  | true,  some mx => [0x05] ++ encodeULEB lim.min ++ encodeULEB mx

def encodeTable (lim : Limits) : List UInt8 :=
  [0x70] ++ encodeLimits lim

def encodeConstInit : Val → List UInt8
  | .i32 v => [0x41] ++ encodeSLEB32 v ++ [0x0B]
  | .i64 v => [0x42] ++ encodeSLEB64 v ++ [0x0B]

def encodeGlobal (g : Global) : List UInt8 :=
  encodeValType g.ty ++ [if g.mutable then 0x01 else 0x00] ++ encodeConstInit g.init

def encodeExportDesc : ExportDesc → List UInt8
  | .func idx => [0x00] ++ encodeULEB idx
  | .table idx => [0x01] ++ encodeULEB idx
  | .mem idx => [0x02] ++ encodeULEB idx
  | .glob idx => [0x03] ++ encodeULEB idx

def encodeExport (e : Export) : List UInt8 :=
  encodeName e.name ++ encodeExportDesc e.desc

/-- Encode an active `funcref` element segment (mode 0 for `tableIdx = 0`, mode 2 for `tableIdx > 0`). -/
def encodeElemSeg (seg : ElemSeg) : List UInt8 :=
  let offExpr := [0x41] ++ encodeSLEB32 seg.offset ++ [0x0B]
  if seg.tableIdx == 0 then
    [0x00] ++ offExpr ++ encodeVec encodeULEB seg.funcs
  else
    [0x02] ++ encodeULEB seg.tableIdx ++ offExpr ++ [0x00] ++ encodeVec encodeULEB seg.funcs

def encodeLocalDecl (p : Nat × ValType) : List UInt8 :=
  encodeULEB p.1 ++ encodeValType p.2

/-- Encode a single code entry (size-prefixed locals + body + `0x0B`). -/
def encodeCode (f : Func) : List UInt8 :=
  let body := encodeVec encodeLocalDecl f.locals ++ encodeInstrs f.body ++ [0x0B]
  encodeULEB body.length ++ body

/-- Encode an active data segment (mode 0 for `memIdx = 0`, mode 2 for `memIdx > 0`;
    `i64.const` offset when `is64 = true`, `i32.const` when `is64 = false`). -/
def encodeDataSeg (seg : DataSeg) : List UInt8 :=
  let hdr :=
    if seg.memIdx == 0 then [0x00]
    else [0x02] ++ encodeULEB seg.memIdx
  let offExpr :=
    if seg.is64 then [0x42] ++ encodeSLEB64 seg.offset ++ [0x0B]
    else [0x41] ++ encodeSLEB32 seg.offset.toUInt32 ++ [0x0B]
  hdr ++ offExpr ++ encodeBytes seg.bytes.data.toList

/-- Wrap a non-empty section payload with its section ID and byte length;
    empty lists omit the section (canonical Wasm binary format). -/
def encodeSection (secId : UInt8) (payload : List UInt8) : List UInt8 :=
  [secId] ++ encodeULEB payload.length ++ payload

def encodeOptSection {α : Type} (secId : UInt8) (xs : List α) (enc : α → List UInt8) : List UInt8 :=
  if xs.isEmpty then [] else encodeSection secId (encodeVec enc xs)

/-- Wasm binary magic header + version 1 (`\0asm\x01\0\0\0`). -/
def wasmHeader : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

/-- Encode a complete `Wasm.Module` to a list of bytes. -/
def encodeModule (m : Module) : List UInt8 :=
  wasmHeader ++
  encodeOptSection 0x01 m.types encodeFuncType ++
  encodeOptSection 0x03 m.funcs (fun f => encodeULEB f.typeIdx) ++
  encodeOptSection 0x04 m.tables encodeTable ++
  encodeOptSection 0x05 m.mems encodeLimits ++
  encodeOptSection 0x06 m.globals encodeGlobal ++
  encodeOptSection 0x07 m.exports encodeExport ++
  encodeOptSection 0x09 m.elems encodeElemSeg ++
  encodeOptSection 0x0A m.funcs encodeCode ++
  encodeOptSection 0x0B m.data encodeDataSeg

/-- Encode a complete `Wasm.Module` to a `ByteArray`. -/
def encodeModuleBytes (m : Module) : ByteArray :=
  ByteArray.mk (encodeModule m).toArray

end ConAguaWasm.Wasm
