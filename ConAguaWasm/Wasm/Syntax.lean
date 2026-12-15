/-!
# WebAssembly 3.0 Core Abstract Syntax (`ConAguaWasm.Wasm.Syntax`)

A self-contained, minimal formalization of the WebAssembly 3.0 Core abstract syntax
with `memory64` (`is64 : Bool` limits and `i64` active data segment offsets) and
`multi-memory` (`memarg` with `memIdx`, `memory.size memIdx`, `memory.grow memIdx`,
and multi-memory active data segments).

This file, together with `ConAguaWasm.Wasm.Semantics` and `ConAguaWasm.Wasm.Decode`,
forms the WebAssembly Trusted Computing Base (TCB) of `con-agua-wasm`.
-/

namespace ConAguaWasm.Wasm

/-- WebAssembly value types used by the checker (`i32`, `i64`). -/
inductive ValType where
  | i32
  | i64
  deriving Repr, DecidableEq, Inhabited

/-- Runtime WebAssembly values. -/
inductive Val where
  | i32 (v : UInt32)
  | i64 (v : UInt64)
  deriving Repr, DecidableEq, Inhabited

/-- Type of a runtime value. -/
def Val.ty : Val → ValType
  | .i32 _ => .i32
  | .i64 _ => .i64

/-- Default zero value of a value type. -/
def ValType.defaultVal : ValType → Val
  | .i32 => .i32 0
  | .i64 => .i64 0

/-- Block result type (`[] -> []` or `[] -> [t]`). -/
inductive BlockType where
  | empty
  | val (t : ValType)
  deriving Repr, DecidableEq, Inhabited

/-- Result types produced by a block. -/
def BlockType.results : BlockType → List ValType
  | .empty => []
  | .val t => [t]

/-- Memory immediate for load/store instructions (Wasm 3.0 multi-memory). -/
structure MemArg where
  /-- Alignment hint (`log2` of alignment in bytes; `< 64`). -/
  align : Nat
  /-- Linear memory index (`0` for default memory; encoded via bit 6 of flags when `> 0`). -/
  memIdx : Nat
  /-- Static byte offset added to dynamic address. -/
  offset : Nat
  deriving Repr, DecidableEq, Inhabited

/-- WebAssembly 3.0 core instructions (exact subset targeted by the compiler). -/
inductive Instr where
  -- Control instructions
  | unreachable
  | nop
  | block (bt : BlockType) (body : List Instr)
  | loop (bt : BlockType) (body : List Instr)
  | if_ (bt : BlockType) (thn : List Instr) (els : List Instr)
  | br (l : Nat)
  | br_if (l : Nat)
  | ret
  | call (fnIdx : Nat)
  | call_indirect (typeIdx tableIdx : Nat)
  -- Parametric instructions
  | drop
  -- Variable instructions
  | local_get (idx : Nat)
  | local_set (idx : Nat)
  | local_tee (idx : Nat)
  | global_get (idx : Nat)
  | global_set (idx : Nat)
  -- Memory instructions (multi-memory)
  | i64_load (m : MemArg)
  | i32_load8_u (m : MemArg)
  | i64_load8_u (m : MemArg)
  | i64_load32_u (m : MemArg)
  | i64_store (m : MemArg)
  | i32_store8 (m : MemArg)
  | i64_store8 (m : MemArg)
  | i64_store32 (m : MemArg)
  | memory_size (memIdx : Nat)
  | memory_grow (memIdx : Nat)
  -- Constant instructions
  | i32_const (v : UInt32)
  | i64_const (v : UInt64)
  -- i32 comparison and arithmetic
  | i32_eqz
  | i32_eq
  | i32_ne
  | i32_lt_u
  | i32_gt_u
  | i32_le_u
  | i32_ge_u
  | i32_add
  | i32_sub
  | i32_mul
  | i32_and
  | i32_or
  | i32_shl
  | i32_shr_u
  -- i64 comparison and arithmetic
  | i64_eqz
  | i64_eq
  | i64_ne
  | i64_lt_s
  | i64_lt_u
  | i64_gt_s
  | i64_gt_u
  | i64_le_s
  | i64_le_u
  | i64_ge_s
  | i64_ge_u
  | i64_add
  | i64_sub
  | i64_mul
  | i64_and
  | i64_or
  | i64_xor
  | i64_shl
  | i64_shr_u
  -- Conversions
  | i32_wrap_i64
  | i64_extend_i32_u
  deriving Repr, Inhabited

mutual
def Instr.beq : Instr → Instr → Bool
  | .unreachable, .unreachable => true
  | .nop, .nop => true
  | .block bt1 b1, .block bt2 b2 => bt1 == bt2 && Instr.beqList b1 b2
  | .loop bt1 b1, .loop bt2 b2 => bt1 == bt2 && Instr.beqList b1 b2
  | .if_ bt1 t1 e1, .if_ bt2 t2 e2 => bt1 == bt2 && Instr.beqList t1 t2 && Instr.beqList e1 e2
  | .br x, .br y => x == y
  | .br_if x, .br_if y => x == y
  | .ret, .ret => true
  | .call x, .call y => x == y
  | .call_indirect t1 tbl1, .call_indirect t2 tbl2 => t1 == t2 && tbl1 == tbl2
  | .drop, .drop => true
  | .local_get x, .local_get y => x == y
  | .local_set x, .local_set y => x == y
  | .local_tee x, .local_tee y => x == y
  | .global_get x, .global_get y => x == y
  | .global_set x, .global_set y => x == y
  | .i64_load x, .i64_load y => x == y
  | .i32_load8_u x, .i32_load8_u y => x == y
  | .i64_load8_u x, .i64_load8_u y => x == y
  | .i64_load32_u x, .i64_load32_u y => x == y
  | .i64_store x, .i64_store y => x == y
  | .i32_store8 x, .i32_store8 y => x == y
  | .i64_store8 x, .i64_store8 y => x == y
  | .i64_store32 x, .i64_store32 y => x == y
  | .memory_size x, .memory_size y => x == y
  | .memory_grow x, .memory_grow y => x == y
  | .i32_const x, .i32_const y => x == y
  | .i64_const x, .i64_const y => x == y
  | .i32_eqz, .i32_eqz => true
  | .i32_eq, .i32_eq => true
  | .i32_ne, .i32_ne => true
  | .i32_lt_u, .i32_lt_u => true
  | .i32_gt_u, .i32_gt_u => true
  | .i32_le_u, .i32_le_u => true
  | .i32_ge_u, .i32_ge_u => true
  | .i32_add, .i32_add => true
  | .i32_sub, .i32_sub => true
  | .i32_mul, .i32_mul => true
  | .i32_and, .i32_and => true
  | .i32_or, .i32_or => true
  | .i32_shl, .i32_shl => true
  | .i32_shr_u, .i32_shr_u => true
  | .i64_eqz, .i64_eqz => true
  | .i64_eq, .i64_eq => true
  | .i64_ne, .i64_ne => true
  | .i64_lt_s, .i64_lt_s => true
  | .i64_lt_u, .i64_lt_u => true
  | .i64_gt_s, .i64_gt_s => true
  | .i64_gt_u, .i64_gt_u => true
  | .i64_le_s, .i64_le_s => true
  | .i64_le_u, .i64_le_u => true
  | .i64_ge_s, .i64_ge_s => true
  | .i64_ge_u, .i64_ge_u => true
  | .i64_add, .i64_add => true
  | .i64_sub, .i64_sub => true
  | .i64_mul, .i64_mul => true
  | .i64_and, .i64_and => true
  | .i64_or, .i64_or => true
  | .i64_xor, .i64_xor => true
  | .i64_shl, .i64_shl => true
  | .i64_shr_u, .i64_shr_u => true
  | .i32_wrap_i64, .i32_wrap_i64 => true
  | .i64_extend_i32_u, .i64_extend_i32_u => true
  | _, _ => false

def Instr.beqList : List Instr → List Instr → Bool
  | [], [] => true
  | x :: xs, y :: ys => Instr.beq x y && Instr.beqList xs ys
  | _, _ => false
end

mutual
theorem Instr.beq_refl : ∀ (a : Instr), Instr.beq a a = true
  | .block _ b => by simp [Instr.beq, Instr.beqList_refl]
  | .loop _ b => by simp [Instr.beq, Instr.beqList_refl]
  | .if_ _ t e => by simp [Instr.beq, Instr.beqList_refl]
  | .unreachable | .nop | .br _ | .br_if _ | .ret | .call _ | .call_indirect _ _ | .drop
  | .local_get _ | .local_set _ | .local_tee _ | .global_get _ | .global_set _
  | .i64_load _ | .i32_load8_u _ | .i64_load8_u _ | .i64_load32_u _
  | .i64_store _ | .i32_store8 _ | .i64_store8 _ | .i64_store32 _
  | .memory_size _ | .memory_grow _ | .i32_const _ | .i64_const _
  | .i32_eqz | .i32_eq | .i32_ne | .i32_lt_u | .i32_gt_u | .i32_le_u | .i32_ge_u
  | .i32_add | .i32_sub | .i32_mul | .i32_and | .i32_or | .i32_shl | .i32_shr_u
  | .i64_eqz | .i64_eq | .i64_ne | .i64_lt_s | .i64_lt_u | .i64_gt_s | .i64_gt_u
  | .i64_le_s | .i64_le_u | .i64_ge_s | .i64_ge_u
  | .i64_add | .i64_sub | .i64_mul | .i64_and | .i64_or | .i64_xor | .i64_shl | .i64_shr_u
  | .i32_wrap_i64 | .i64_extend_i32_u => by simp [Instr.beq]

theorem Instr.beqList_refl : ∀ (xs : List Instr), Instr.beqList xs xs = true
  | [] => rfl
  | x :: xs => by simp [Instr.beqList, Instr.beq_refl x, Instr.beqList_refl xs]
end

mutual
theorem Instr.eq_of_beq : ∀ {a b : Instr}, Instr.beq a b = true → a = b
  | .unreachable, .unreachable, _ => rfl
  | .nop, .nop, _ => rfl
  | .block _ _, .block _ _, h => by
    simp only [Instr.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, Instr.eq_of_beqList h.2]
  | .loop _ _, .loop _ _, h => by
    simp only [Instr.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, Instr.eq_of_beqList h.2]
  | .if_ _ _ _, .if_ _ _ _, h => by
    simp only [Instr.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, Instr.eq_of_beqList h.1.2, Instr.eq_of_beqList h.2]
  | .br _, .br _, h => by simpa [Instr.beq] using h
  | .br_if _, .br_if _, h => by simpa [Instr.beq] using h
  | .ret, .ret, _ => rfl
  | .call _, .call _, h => by simpa [Instr.beq] using h
  | .call_indirect _ _, .call_indirect _ _, h => by
    simp only [Instr.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  | .drop, .drop, _ => rfl
  | .local_get _, .local_get _, h => by simpa [Instr.beq] using h
  | .local_set _, .local_set _, h => by simpa [Instr.beq] using h
  | .local_tee _, .local_tee _, h => by simpa [Instr.beq] using h
  | .global_get _, .global_get _, h => by simpa [Instr.beq] using h
  | .global_set _, .global_set _, h => by simpa [Instr.beq] using h
  | .i64_load _, .i64_load _, h => by simpa [Instr.beq] using h
  | .i32_load8_u _, .i32_load8_u _, h => by simpa [Instr.beq] using h
  | .i64_load8_u _, .i64_load8_u _, h => by simpa [Instr.beq] using h
  | .i64_load32_u _, .i64_load32_u _, h => by simpa [Instr.beq] using h
  | .i64_store _, .i64_store _, h => by simpa [Instr.beq] using h
  | .i32_store8 _, .i32_store8 _, h => by simpa [Instr.beq] using h
  | .i64_store8 _, .i64_store8 _, h => by simpa [Instr.beq] using h
  | .i64_store32 _, .i64_store32 _, h => by simpa [Instr.beq] using h
  | .memory_size _, .memory_size _, h => by simpa [Instr.beq] using h
  | .memory_grow _, .memory_grow _, h => by simpa [Instr.beq] using h
  | .i32_const _, .i32_const _, h => by simpa [Instr.beq] using h
  | .i64_const _, .i64_const _, h => by simpa [Instr.beq] using h
  | .i32_eqz, .i32_eqz, _ => rfl
  | .i32_eq, .i32_eq, _ => rfl
  | .i32_ne, .i32_ne, _ => rfl
  | .i32_lt_u, .i32_lt_u, _ => rfl
  | .i32_gt_u, .i32_gt_u, _ => rfl
  | .i32_le_u, .i32_le_u, _ => rfl
  | .i32_ge_u, .i32_ge_u, _ => rfl
  | .i32_add, .i32_add, _ => rfl
  | .i32_sub, .i32_sub, _ => rfl
  | .i32_mul, .i32_mul, _ => rfl
  | .i32_and, .i32_and, _ => rfl
  | .i32_or, .i32_or, _ => rfl
  | .i32_shl, .i32_shl, _ => rfl
  | .i32_shr_u, .i32_shr_u, _ => rfl
  | .i64_eqz, .i64_eqz, _ => rfl
  | .i64_eq, .i64_eq, _ => rfl
  | .i64_ne, .i64_ne, _ => rfl
  | .i64_lt_s, .i64_lt_s, _ => rfl
  | .i64_lt_u, .i64_lt_u, _ => rfl
  | .i64_gt_s, .i64_gt_s, _ => rfl
  | .i64_gt_u, .i64_gt_u, _ => rfl
  | .i64_le_s, .i64_le_s, _ => rfl
  | .i64_le_u, .i64_le_u, _ => rfl
  | .i64_ge_s, .i64_ge_s, _ => rfl
  | .i64_ge_u, .i64_ge_u, _ => rfl
  | .i64_add, .i64_add, _ => rfl
  | .i64_sub, .i64_sub, _ => rfl
  | .i64_mul, .i64_mul, _ => rfl
  | .i64_and, .i64_and, _ => rfl
  | .i64_or, .i64_or, _ => rfl
  | .i64_xor, .i64_xor, _ => rfl
  | .i64_shl, .i64_shl, _ => rfl
  | .i64_shr_u, .i64_shr_u, _ => rfl
  | .i32_wrap_i64, .i32_wrap_i64, _ => rfl
  | .i64_extend_i32_u, .i64_extend_i32_u, _ => rfl

theorem Instr.eq_of_beqList : ∀ {xs ys : List Instr}, Instr.beqList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [Instr.beqList, Bool.and_eq_true] at h
    rw [Instr.eq_of_beq h.1, Instr.eq_of_beqList h.2]
end

theorem Instr.beq_iff (a b : Instr) : Instr.beq a b = true ↔ a = b :=
  ⟨Instr.eq_of_beq, fun h => h ▸ Instr.beq_refl a⟩

instance : DecidableEq Instr := fun a b => decidable_of_iff (Instr.beq a b = true) (Instr.beq_iff a b)

/-- Function type signature. -/
structure FuncType where
  params : List ValType
  results : List ValType
  deriving Repr, DecidableEq, Inhabited

/-- Function definition (`locals` is run-length compressed `(count, type)` matching Wasm binary). -/
structure Func where
  typeIdx : Nat
  locals : List (Nat × ValType)
  body : List Instr
  deriving Repr, DecidableEq, Inhabited

/-- Expand run-length compressed local declarations to a flat list of types. -/
def Func.flatLocals (f : Func) : List ValType :=
  f.locals.flatMap fun (n, t) => List.replicate n t

/-- Linear memory limits (in 64 KiB pages; Wasm 3.0 `memory32` or `memory64`). -/
structure Limits where
  min : Nat
  max : Option Nat
  is64 : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Global variable definition (constant initializer value). -/
structure Global where
  ty : ValType
  mutable : Bool
  init : Val
  deriving Repr, DecidableEq, Inhabited

/-- Export descriptor. -/
inductive ExportDesc where
  | func (idx : Nat)
  | table (idx : Nat)
  | mem (idx : Nat)
  | glob (idx : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Module export entry. -/
structure Export where
  name : String
  desc : ExportDesc
  deriving Repr, DecidableEq, Inhabited

/-- Active element segment populating a `funcref` table (`tableIdx`) starting at `i32` `offset`. -/
structure ElemSeg where
  tableIdx : Nat
  offset : UInt32
  funcs : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- Active data segment initialized at a constant byte offset (`i32` if `is64 = false`,
    `i64` if `is64 = true`) in `memIdx`. -/
structure DataSeg where
  memIdx : Nat
  offset : UInt64
  bytes : ByteArray
  is64 : Bool := false
  deriving Inhabited

instance : DecidableEq DataSeg := fun a b =>
  if h1 : a.memIdx = b.memIdx then
    if h2 : a.offset = b.offset then
      if h3 : a.bytes.data = b.bytes.data then
        if h4 : a.is64 = b.is64 then
          isTrue (by
            cases a; cases b; simp at h1 h2 h3 h4; subst h1 h2 h4
            congr; cases ‹ByteArray›; cases ‹ByteArray›; simp_all)
        else isFalse (fun h => h4 (by cases h; rfl))
      else isFalse (fun h => h3 (by cases h; rfl))
    else isFalse (fun h => h2 (by cases h; rfl))
  else isFalse (fun h => h1 (by cases h; rfl))

/-- A WebAssembly 3.0 module. -/
structure Module where
  types : List FuncType
  funcs : List Func
  tables : List Limits := []
  mems : List Limits
  globals : List Global
  exports : List Export
  elems : List ElemSeg := []
  data : List DataSeg
  deriving Inhabited

instance : DecidableEq Module := fun a b =>
  if h1 : a.types = b.types then
    if h2 : a.funcs = b.funcs then
      if h2t : a.tables = b.tables then
        if h3 : a.mems = b.mems then
          if h4 : a.globals = b.globals then
            if h5 : a.exports = b.exports then
              if h5e : a.elems = b.elems then
                if h6 : a.data = b.data then
                  isTrue (by cases a; cases b; simp_all)
                else isFalse (fun h => h6 (by cases h; rfl))
              else isFalse (fun h => h5e (by cases h; rfl))
            else isFalse (fun h => h5 (by cases h; rfl))
          else isFalse (fun h => h4 (by cases h; rfl))
        else isFalse (fun h => h3 (by cases h; rfl))
      else isFalse (fun h => h2t (by cases h; rfl))
    else isFalse (fun h => h2 (by cases h; rfl))
  else isFalse (fun h => h1 (by cases h; rfl))

end ConAguaWasm.Wasm
