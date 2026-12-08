import ConAguaWasm.Wasm.Syntax

/-!
# WebAssembly 3.0 Core Operational Semantics (`ConAguaWasm.Wasm.Semantics`)

Direct, human-auditable formalization of the WebAssembly 3.0 Core operational
semantics (`memory64` + `multi-memory`, `i32`/`i64` arithmetic & comparisons,
little-endian linear memories, non-deterministic `memory.grow`, structured
control flow, and module instantiation).

Key properties:
- Every out-of-bounds memory access, `unreachable`, or runtime type/index mismatch
  (including `i32` vs `i64` address mismatch against `memory32`/`memory64`)
  yields `.trap` (never an accepting return).
- Non-deterministic host OOM in `memory.grow` is modeled via an arbitrary
  `GrowOracle`; all soundness theorems quantify universally over all oracles.
- Step fuel bounds `call` depth and `loop` back-edges; running out of interpreter
  fuel yields `.exhausted` (never an accepting return).
-/

namespace ConAguaWasm.Wasm

/-- WebAssembly linear memory page size: 64 KiB = 65,536 bytes. -/
def pageSize : Nat := 65536

/-- Maximum pages of a 32-bit WebAssembly linear memory: 65,536 pages = 4 GiB. -/
def maxPages32 : Nat := 65536

/-- Maximum pages of a 64-bit WebAssembly linear memory (Wasm 3.0 `memory64`): `2^48` pages = `2^64` bytes. -/
def maxPages64 : Nat := 2 ^ 48

/-- Architectural page limit for a linear memory (`memory64` vs `memory32`). -/
def maxPagesOf (is64 : Bool) : Nat :=
  if is64 then maxPages64 else maxPages32

/-- Non-deterministic host oracle for `memory.grow`:
    given `(growSeqNum, memIdx, deltaPages)`, returns whether the host permits
    the growth (`false` models host OOM, returning `-1` = `0xFFFFFFFF` for `memory32`
    or `0xFFFFFFFFFFFFFFFF` for `memory64`). -/
abbrev GrowOracle := Nat → Nat → Nat → Bool

/-- Runtime instance of a linear memory (`memory32` when `is64 = false`, `memory64` when `is64 = true`). -/
structure MemInst where
  pages : Nat
  max : Option Nat
  data : Array UInt8
  is64 : Bool := false
  deriving Repr, Inhabited

/-- Well-formedness of a linear memory instance (`data.size = pages * 65536`). -/
def MemInst.Wf (m : MemInst) : Prop :=
  m.data.size = m.pages * pageSize ∧
  m.pages ≤ maxPagesOf m.is64 ∧
  ∀ mx, m.max = some mx → m.pages ≤ mx

/-- Extract a dynamic memory address/page-delta matching the memory's index type
    (`i64` for `memory64`, `i32` for `memory32`). -/
def memAddrNat (is64 : Bool) : Val → Option Nat
  | .i64 a => if is64 then some a.toNat else none
  | .i32 a => if is64 then none else some a.toNat

/-- Runtime store: all linear memories, all global variables, and grow counter. -/
structure Store where
  mems : Array MemInst
  globals : Array Val
  growCount : Nat := 0
  deriving Inhabited

/-- Read 1 byte at byte address `addr`. -/
def readU8 (data : Array UInt8) (addr : Nat) : Option UInt8 :=
  if h : addr < data.size then some data[addr] else none

/-- Read 4 bytes little-endian at byte address `addr`. -/
def readU32LE (data : Array UInt8) (addr : Nat) : Option UInt32 :=
  if h : addr + 4 ≤ data.size then
    let b0 := data[addr].toNat
    let b1 := data[addr + 1].toNat
    let b2 := data[addr + 2].toNat
    let b3 := data[addr + 3].toNat
    some (UInt32.ofNat (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216))
  else none

/-- Read 8 bytes little-endian at byte address `addr`. -/
def readU64LE (data : Array UInt8) (addr : Nat) : Option UInt64 :=
  if h : addr + 8 ≤ data.size then
    let b0 := data[addr].toNat
    let b1 := data[addr + 1].toNat
    let b2 := data[addr + 2].toNat
    let b3 := data[addr + 3].toNat
    let b4 := data[addr + 4].toNat
    let b5 := data[addr + 5].toNat
    let b6 := data[addr + 6].toNat
    let b7 := data[addr + 7].toNat
    some (UInt64.ofNat (
      b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 +
      b4 * 4294967296 + b5 * 1099511627776 +
      b6 * 281474976710656 + b7 * 72057594037927936))
  else none

/-- Write 1 byte at byte address `addr`. -/
def writeU8 (data : Array UInt8) (addr : Nat) (v : UInt8) : Option (Array UInt8) :=
  if h : addr < data.size then some (data.set addr v) else none

/-- Write 4 bytes little-endian at byte address `addr`. -/
def writeU32LE (data : Array UInt8) (addr : Nat) (v : UInt32) : Option (Array UInt8) :=
  if addr + 4 ≤ data.size then
    let n := v.toNat
    let d0 := data.set! addr (UInt8.ofNat (n % 256))
    let d1 := d0.set! (addr + 1) (UInt8.ofNat ((n / 256) % 256))
    let d2 := d1.set! (addr + 2) (UInt8.ofNat ((n / 65536) % 256))
    let d3 := d2.set! (addr + 3) (UInt8.ofNat ((n / 16777216) % 256))
    some d3
  else none

/-- Write 8 bytes little-endian at byte address `addr`. -/
def writeU64LE (data : Array UInt8) (addr : Nat) (v : UInt64) : Option (Array UInt8) :=
  if addr + 8 ≤ data.size then
    let n := v.toNat
    let d0 := data.set! addr (UInt8.ofNat (n % 256))
    let d1 := d0.set! (addr + 1) (UInt8.ofNat ((n / 256) % 256))
    let d2 := d1.set! (addr + 2) (UInt8.ofNat ((n / 65536) % 256))
    let d3 := d2.set! (addr + 3) (UInt8.ofNat ((n / 16777216) % 256))
    let d4 := d3.set! (addr + 4) (UInt8.ofNat ((n / 4294967296) % 256))
    let d5 := d4.set! (addr + 5) (UInt8.ofNat ((n / 1099511627776) % 256))
    let d6 := d5.set! (addr + 6) (UInt8.ofNat ((n / 281474976710656) % 256))
    let d7 := d6.set! (addr + 7) (UInt8.ofNat ((n / 72057594037927936) % 256))
    some d7
  else none

/-- Helper: encode a `Bool` as Wasm `i32` (`1` or `0`). -/
def boolToI32 (b : Bool) : Val := .i32 (if b then 1 else 0)

/-- Check that a list of values (in bottom-to-top order) matches a list of types. -/
def valsMatchTypes : List Val → List ValType → Bool
  | [], [] => true
  | v :: vs, t :: ts => (v.ty == t) && valsMatchTypes vs ts
  | _, _ => false

/-- Outcome of evaluating a Wasm instruction sequence inside a function frame.
    Operand stack `stk` has the top of stack at the head (`top :: rest`). -/
inductive Outcome where
  | normal (stk : List Val) (locs : Array Val) (st : Store)
  | br (depth : Nat) (vals : List Val) (locs : Array Val) (st : Store)
  | ret (vals : List Val) (st : Store)
  | trap
  | exhausted
  deriving Inhabited

/-- Result of a top-level Wasm function invocation. -/
inductive CallResult where
  | ok (vals : List Val) (st : Store)
  | trap
  | exhausted
  deriving Inhabited

/-- Pop `n` values from top of stack, returning `(poppedTopFirst, remaining)`. -/
def popN (n : Nat) (stk : List Val) : Option (List Val × List Val) :=
  if stk.length ≥ n then some (stk.take n, stk.drop n) else none

-- Execute one instruction or instruction list using continuations `kLoop` and `kCall`
-- (which consume one unit of interpreter fuel).
mutual

def stepInstr (mod : Module) (oracle : GrowOracle)
    (kLoop : BlockType → List Instr → Nat → List Nat → Array Val → Store → Outcome)
    (kCall : Nat → List Val → Store → CallResult)
    (fnRet : Nat) (lbls : List Nat) (instr : Instr)
    (stk : List Val) (locs : Array Val) (st : Store) : Outcome :=
  match instr with
  | .unreachable => .trap
  | .nop => .normal stk locs st
  | .block bt body =>
    let ar := bt.results.length
    match stepInstrs mod oracle kLoop kCall fnRet (ar :: lbls) body [] locs st with
    | .normal inner locs' st' =>
      if inner.length == ar && valsMatchTypes inner.reverse bt.results then
        .normal (inner ++ stk) locs' st'
      else .trap
    | .br 0 vals locs' st' =>
      if vals.length == ar && valsMatchTypes vals.reverse bt.results then
        .normal (vals ++ stk) locs' st'
      else .trap
    | .br (d + 1) vals locs' st' => .br d vals locs' st'
    | .ret vals st' => .ret vals st'
    | .trap => .trap
    | .exhausted => .exhausted
  | .loop bt body =>
    let ar := bt.results.length
    -- Loop label arity is 0 (empty-param loop: `br 0` re-enters the loop).
    match stepInstrs mod oracle kLoop kCall fnRet (0 :: lbls) body [] locs st with
    | .normal inner locs' st' =>
      if inner.length == ar && valsMatchTypes inner.reverse bt.results then
        .normal (inner ++ stk) locs' st'
      else .trap
    | .br 0 _ locs' st' =>
      match kLoop bt body fnRet lbls locs' st' with
      | .normal inner locs'' st'' => .normal (inner ++ stk) locs'' st''
      | .br d vals locs'' st'' => .br d vals locs'' st''
      | .ret vals st'' => .ret vals st''
      | .trap => .trap
      | .exhausted => .exhausted
    | .br (d + 1) vals locs' st' => .br d vals locs' st'
    | .ret vals st' => .ret vals st'
    | .trap => .trap
    | .exhausted => .exhausted
  | .if_ bt thn els =>
    match stk with
    | .i32 c :: rest =>
      let ar := bt.results.length
      let res :=
        if c != 0 then stepInstrs mod oracle kLoop kCall fnRet (ar :: lbls) thn [] locs st
        else stepInstrs mod oracle kLoop kCall fnRet (ar :: lbls) els [] locs st
      match res with
      | .normal inner locs' st' =>
        if inner.length == ar && valsMatchTypes inner.reverse bt.results then
          .normal (inner ++ rest) locs' st'
        else .trap
      | .br 0 vals locs' st' =>
        if vals.length == ar && valsMatchTypes vals.reverse bt.results then
          .normal (vals ++ rest) locs' st'
        else .trap
      | .br (d + 1) vals locs' st' => .br d vals locs' st'
      | .ret vals st' => .ret vals st'
      | .trap => .trap
      | .exhausted => .exhausted
    | _ => .trap
  | .br l =>
    match lbls[l]? with
    | some ar =>
      match popN ar stk with
      | some (vals, _) => .br l vals locs st
      | none => .trap
    | none => .trap
  | .br_if l =>
    match stk with
    | .i32 c :: rest =>
      if c != 0 then
        match lbls[l]? with
        | some ar =>
          match popN ar rest with
          | some (vals, _) => .br l vals locs st
          | none => .trap
        | none => .trap
      else .normal rest locs st
    | _ => .trap
  | .ret =>
    match popN fnRet stk with
    | some (vals, _) => .ret vals st
    | none => .trap
  | .call fnIdx =>
    match mod.funcs[fnIdx]? with
    | some fn =>
      match mod.types[fn.typeIdx]? with
      | some ft =>
        match popN ft.params.length stk with
        | some (revArgs, rest) =>
          let args := revArgs.reverse
          if valsMatchTypes args ft.params then
            match kCall fnIdx args st with
            | .ok resVals st' =>
              -- `resVals` is in bottom-to-top order (`[r0, ..., r_{m-1}]`),
              -- so pushing onto stack puts `r_{m-1}` at head (`resVals.reverse ++ rest`).
              .normal (resVals.reverse ++ rest) locs st'
            | .trap => .trap
            | .exhausted => .exhausted
          else .trap
        | none => .trap
      | none => .trap
    | none => .trap
  | .drop =>
    match stk with
    | _ :: rest => .normal rest locs st
    | [] => .trap
  | .local_get idx =>
    match locs[idx]? with
    | some v => .normal (v :: stk) locs st
    | none => .trap
  | .local_set idx =>
    match stk with
    | v :: rest =>
      if h : idx < locs.size then
        if locs[idx].ty == v.ty then .normal rest (locs.set idx v) st
        else .trap
      else .trap
    | [] => .trap
  | .local_tee idx =>
    match stk with
    | v :: rest =>
      if h : idx < locs.size then
        if locs[idx].ty == v.ty then .normal (v :: rest) (locs.set idx v) st
        else .trap
      else .trap
    | [] => .trap
  | .global_get idx =>
    match st.globals[idx]? with
    | some v => .normal (v :: stk) locs st
    | none => .trap
  | .global_set idx =>
    match stk with
    | v :: rest =>
      match mod.globals[idx]? with
      | some gdecl =>
        if gdecl.mutable then
          if h : idx < st.globals.size then
            if st.globals[idx].ty == v.ty then
              .normal rest locs { st with globals := st.globals.set idx v }
            else .trap
          else .trap
        else .trap
      | none => .trap
    | [] => .trap
  | .i64_load m =>
    match stk with
    | addrVal :: rest =>
      match st.mems[m.memIdx]? with
      | some mem =>
        match memAddrNat mem.is64 addrVal with
        | some addr =>
          match readU64LE mem.data (addr + m.offset) with
          | some v => .normal (.i64 v :: rest) locs st
          | none => .trap
        | none => .trap
      | none => .trap
    | _ => .trap
  | .i32_load8_u m =>
    match stk with
    | addrVal :: rest =>
      match st.mems[m.memIdx]? with
      | some mem =>
        match memAddrNat mem.is64 addrVal with
        | some addr =>
          match readU8 mem.data (addr + m.offset) with
          | some b => .normal (.i32 b.toUInt32 :: rest) locs st
          | none => .trap
        | none => .trap
      | none => .trap
    | _ => .trap
  | .i64_load8_u m =>
    match stk with
    | addrVal :: rest =>
      match st.mems[m.memIdx]? with
      | some mem =>
        match memAddrNat mem.is64 addrVal with
        | some addr =>
          match readU8 mem.data (addr + m.offset) with
          | some b => .normal (.i64 b.toUInt64 :: rest) locs st
          | none => .trap
        | none => .trap
      | none => .trap
    | _ => .trap
  | .i64_load32_u m =>
    match stk with
    | addrVal :: rest =>
      match st.mems[m.memIdx]? with
      | some mem =>
        match memAddrNat mem.is64 addrVal with
        | some addr =>
          match readU32LE mem.data (addr + m.offset) with
          | some w => .normal (.i64 w.toUInt64 :: rest) locs st
          | none => .trap
        | none => .trap
      | none => .trap
    | _ => .trap
  | .i64_store m =>
    match stk with
    | .i64 v :: addrVal :: rest =>
      if h : m.memIdx < st.mems.size then
        let mem := st.mems[m.memIdx]
        match memAddrNat mem.is64 addrVal with
        | some addr =>
          match writeU64LE mem.data (addr + m.offset) v with
          | some data' =>
            .normal rest locs { st with mems := st.mems.set m.memIdx { mem with data := data' } }
          | none => .trap
        | none => .trap
      else .trap
    | _ => .trap
  | .i32_store8 m =>
    match stk with
    | .i32 v :: addrVal :: rest =>
      if h : m.memIdx < st.mems.size then
        let mem := st.mems[m.memIdx]
        match memAddrNat mem.is64 addrVal with
        | some addr =>
          match writeU8 mem.data (addr + m.offset) v.toUInt8 with
          | some data' =>
            .normal rest locs { st with mems := st.mems.set m.memIdx { mem with data := data' } }
          | none => .trap
        | none => .trap
      else .trap
    | _ => .trap
  | .i64_store8 m =>
    match stk with
    | .i64 v :: addrVal :: rest =>
      if h : m.memIdx < st.mems.size then
        let mem := st.mems[m.memIdx]
        match memAddrNat mem.is64 addrVal with
        | some addr =>
          match writeU8 mem.data (addr + m.offset) v.toUInt8 with
          | some data' =>
            .normal rest locs { st with mems := st.mems.set m.memIdx { mem with data := data' } }
          | none => .trap
        | none => .trap
      else .trap
    | _ => .trap
  | .i64_store32 m =>
    match stk with
    | .i64 v :: addrVal :: rest =>
      if h : m.memIdx < st.mems.size then
        let mem := st.mems[m.memIdx]
        match memAddrNat mem.is64 addrVal with
        | some addr =>
          match writeU32LE mem.data (addr + m.offset) v.toUInt32 with
          | some data' =>
            .normal rest locs { st with mems := st.mems.set m.memIdx { mem with data := data' } }
          | none => .trap
        | none => .trap
      else .trap
    | _ => .trap
  | .memory_size memIdx =>
    match st.mems[memIdx]? with
    | some mem =>
      let szVal := if mem.is64 then .i64 (UInt64.ofNat mem.pages) else .i32 (UInt32.ofNat mem.pages)
      .normal (szVal :: stk) locs st
    | none => .trap
  | .memory_grow memIdx =>
    match stk with
    | deltaVal :: rest =>
      if h : memIdx < st.mems.size then
        let mem := st.mems[memIdx]
        match memAddrNat mem.is64 deltaVal with
        | some delta =>
          let maxP := maxPagesOf mem.is64
          let newPages := mem.pages + delta
          let limit := mem.max.getD maxP
          let ok := oracle st.growCount memIdx delta &&
                    decide (newPages ≤ maxP) &&
                    decide (newPages ≤ limit)
          if ok then
            let mem' : MemInst := { mem with
              pages := newPages
              data := mem.data ++ Array.replicate (delta * pageSize) 0 }
            let st' := { st with
              mems := st.mems.set memIdx mem'
              growCount := st.growCount + 1 }
            let retVal := if mem.is64 then .i64 (UInt64.ofNat mem.pages) else .i32 (UInt32.ofNat mem.pages)
            .normal (retVal :: rest) locs st'
          else
            let st' := { st with growCount := st.growCount + 1 }
            let errVal := if mem.is64 then .i64 0xFFFFFFFFFFFFFFFF else .i32 0xFFFFFFFF
            .normal (errVal :: rest) locs st'
        | none => .trap
      else .trap
    | _ => .trap
  | .i32_const v => .normal (.i32 v :: stk) locs st
  | .i64_const v => .normal (.i64 v :: stk) locs st
  | .i32_eqz =>
    match stk with
    | .i32 a :: rest => .normal (boolToI32 (a == 0) :: rest) locs st
    | _ => .trap
  | .i32_eq =>
    match stk with
    | .i32 b :: .i32 a :: rest => .normal (boolToI32 (a == b) :: rest) locs st
    | _ => .trap
  | .i32_ne =>
    match stk with
    | .i32 b :: .i32 a :: rest => .normal (boolToI32 (a != b) :: rest) locs st
    | _ => .trap
  | .i32_lt_u =>
    match stk with
    | .i32 b :: .i32 a :: rest => .normal (boolToI32 (decide (a < b)) :: rest) locs st
    | _ => .trap
  | .i32_gt_u =>
    match stk with
    | .i32 b :: .i32 a :: rest => .normal (boolToI32 (decide (b < a)) :: rest) locs st
    | _ => .trap
  | .i32_le_u =>
    match stk with
    | .i32 b :: .i32 a :: rest => .normal (boolToI32 (decide (a ≤ b)) :: rest) locs st
    | _ => .trap
  | .i32_ge_u =>
    match stk with
    | .i32 b :: .i32 a :: rest => .normal (boolToI32 (decide (b ≤ a)) :: rest) locs st
    | _ => .trap
  | .i32_add =>
    match stk with
    | .i32 b :: .i32 a :: rest => .normal (.i32 (a + b) :: rest) locs st
    | _ => .trap
  | .i32_sub =>
    match stk with
    | .i32 b :: .i32 a :: rest => .normal (.i32 (a - b) :: rest) locs st
    | _ => .trap
  | .i32_mul =>
    match stk with
    | .i32 b :: .i32 a :: rest => .normal (.i32 (a * b) :: rest) locs st
    | _ => .trap
  | .i32_and =>
    match stk with
    | .i32 b :: .i32 a :: rest => .normal (.i32 (a &&& b) :: rest) locs st
    | _ => .trap
  | .i32_or =>
    match stk with
    | .i32 b :: .i32 a :: rest => .normal (.i32 (a ||| b) :: rest) locs st
    | _ => .trap
  | .i32_shl =>
    match stk with
    | .i32 b :: .i32 a :: rest => .normal (.i32 (a <<< b) :: rest) locs st
    | _ => .trap
  | .i32_shr_u =>
    match stk with
    | .i32 b :: .i32 a :: rest => .normal (.i32 (a >>> b) :: rest) locs st
    | _ => .trap
  | .i64_eqz =>
    match stk with
    | .i64 a :: rest => .normal (boolToI32 (a == 0) :: rest) locs st
    | _ => .trap
  | .i64_eq =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (boolToI32 (a == b) :: rest) locs st
    | _ => .trap
  | .i64_ne =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (boolToI32 (a != b) :: rest) locs st
    | _ => .trap
  | .i64_lt_s =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (boolToI32 (decide (a.toInt64 < b.toInt64)) :: rest) locs st
    | _ => .trap
  | .i64_lt_u =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (boolToI32 (decide (a < b)) :: rest) locs st
    | _ => .trap
  | .i64_gt_s =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (boolToI32 (decide (b.toInt64 < a.toInt64)) :: rest) locs st
    | _ => .trap
  | .i64_gt_u =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (boolToI32 (decide (b < a)) :: rest) locs st
    | _ => .trap
  | .i64_le_s =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (boolToI32 (decide (a.toInt64 ≤ b.toInt64)) :: rest) locs st
    | _ => .trap
  | .i64_le_u =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (boolToI32 (decide (a ≤ b)) :: rest) locs st
    | _ => .trap
  | .i64_ge_s =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (boolToI32 (decide (b.toInt64 ≤ a.toInt64)) :: rest) locs st
    | _ => .trap
  | .i64_ge_u =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (boolToI32 (decide (b ≤ a)) :: rest) locs st
    | _ => .trap
  | .i64_add =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (.i64 (a + b) :: rest) locs st
    | _ => .trap
  | .i64_sub =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (.i64 (a - b) :: rest) locs st
    | _ => .trap
  | .i64_mul =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (.i64 (a * b) :: rest) locs st
    | _ => .trap
  | .i64_and =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (.i64 (a &&& b) :: rest) locs st
    | _ => .trap
  | .i64_or =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (.i64 (a ||| b) :: rest) locs st
    | _ => .trap
  | .i64_xor =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (.i64 (a ^^^ b) :: rest) locs st
    | _ => .trap
  | .i64_shl =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (.i64 (a <<< b) :: rest) locs st
    | _ => .trap
  | .i64_shr_u =>
    match stk with
    | .i64 b :: .i64 a :: rest => .normal (.i64 (a >>> b) :: rest) locs st
    | _ => .trap
  | .i32_wrap_i64 =>
    match stk with
    | .i64 a :: rest => .normal (.i32 a.toUInt32 :: rest) locs st
    | _ => .trap
  | .i64_extend_i32_u =>
    match stk with
    | .i32 a :: rest => .normal (.i64 a.toUInt64 :: rest) locs st
    | _ => .trap

def stepInstrs (mod : Module) (oracle : GrowOracle)
    (kLoop : BlockType → List Instr → Nat → List Nat → Array Val → Store → Outcome)
    (kCall : Nat → List Val → Store → CallResult)
    (fnRet : Nat) (lbls : List Nat) (instrs : List Instr)
    (stk : List Val) (locs : Array Val) (st : Store) : Outcome :=
  match instrs with
  | [] => .normal stk locs st
  | i :: is =>
    match stepInstr mod oracle kLoop kCall fnRet lbls i stk locs st with
    | .normal stk' locs' st' => stepInstrs mod oracle kLoop kCall fnRet lbls is stk' locs' st'
    | other => other

end

-- Fuel-indexed execution of a Wasm function call and loop re-entry.
mutual

def evalLoop (mod : Module) (oracle : GrowOracle) :
    Nat → BlockType → List Instr → Nat → List Nat → Array Val → Store → Outcome
  | 0, _, _, _, _, _, _ => .exhausted
  | fuel + 1, bt, body, fnRet, lbls, locs, st =>
    stepInstr mod oracle (evalLoop mod oracle fuel) (evalCall mod oracle fuel)
      fnRet lbls (.loop bt body) [] locs st

def evalCall (mod : Module) (oracle : GrowOracle) :
    Nat → Nat → List Val → Store → CallResult
  | 0, _, _, _ => .exhausted
  | fuel + 1, fnIdx, args, st =>
    match mod.funcs[fnIdx]? with
    | none => .trap
    | some fn =>
      match mod.types[fn.typeIdx]? with
      | none => .trap
      | some ft =>
        if valsMatchTypes args ft.params then
          let locs := (args ++ fn.flatLocals.map ValType.defaultVal).toArray
          let ar := ft.results.length
          -- The function frame itself acts as an outermost label of arity `ar`.
          match stepInstrs mod oracle (evalLoop mod oracle fuel) (evalCall mod oracle fuel)
              ar [ar] fn.body [] locs st with
          | .normal stk _ st' =>
            if stk.length == ar && valsMatchTypes stk.reverse ft.results then
              .ok stk.reverse st'
            else .trap
          | .br 0 vals _ st' =>
            if vals.length == ar && valsMatchTypes vals.reverse ft.results then
              .ok vals.reverse st'
            else .trap
          | .br (_ + 1) _ _ _ => .trap
          | .ret vals st' =>
            if vals.length == ar && valsMatchTypes vals.reverse ft.results then
              .ok vals.reverse st'
            else .trap
          | .trap => .trap
          | .exhausted => .exhausted
        else .trap

end

/-- Convenience wrapper for executing an instruction sequence at a given interpreter fuel. -/
def evalInstrs (mod : Module) (oracle : GrowOracle) (fuel : Nat)
    (fnRet : Nat) (lbls : List Nat) (instrs : List Instr)
    (stk : List Val) (locs : Array Val) (st : Store) : Outcome :=
  stepInstrs mod oracle (evalLoop mod oracle fuel) (evalCall mod oracle fuel)
    fnRet lbls instrs stk locs st

/-- Convenience wrapper for executing a single instruction at a given interpreter fuel. -/
def evalInstr (mod : Module) (oracle : GrowOracle) (fuel : Nat)
    (fnRet : Nat) (lbls : List Nat) (instr : Instr)
    (stk : List Val) (locs : Array Val) (st : Store) : Outcome :=
  stepInstr mod oracle (evalLoop mod oracle fuel) (evalCall mod oracle fuel)
    fnRet lbls instr stk locs st

/-! ## Module instantiation -/

/-- Copy `bytes` into `mem` starting at `offset` (bounds checked). -/
def copyBytesInto (data : Array UInt8) (offset : Nat) (bytes : ByteArray) : Option (Array UInt8) :=
  if offset + bytes.size ≤ data.size then
    some <| (List.range bytes.size).foldl (fun acc i => acc.set! (offset + i) bytes.data[i]!) data
  else none

/-- Apply a single active data segment to the store. -/
def applyDataSeg (st : Store) (seg : DataSeg) : Option Store :=
  if h : seg.memIdx < st.mems.size then
    let mem := st.mems[seg.memIdx]
    if seg.is64 == mem.is64 then
      match copyBytesInto mem.data seg.offset.toNat seg.bytes with
      | some data' => some { st with mems := st.mems.set seg.memIdx { mem with data := data' } }
      | none => none
    else none
  else none

/-- Instantiate a WebAssembly module: allocate memories and globals, apply active data segments. -/
def instantiate (mod : Module) : Option Store := do
  let mut mems : Array MemInst := #[]
  for lim in mod.mems do
    let maxP := maxPagesOf lim.is64
    if lim.min > maxP then none
    if let some mx := lim.max then
      if lim.min > mx || mx > maxP then none
    mems := mems.push {
      pages := lim.min
      max := lim.max
      data := Array.replicate (lim.min * pageSize) 0
      is64 := lim.is64
    }
  let mut globals : Array Val := #[]
  for g in mod.globals do
    if g.init.ty != g.ty then none
    globals := globals.push g.init
  let mut st : Store := { mems, globals, growCount := 0 }
  for seg in mod.data do
    st ← applyDataSeg st seg
  return st

/-- Find an exported function index by export name. -/
def findExportFunc (mod : Module) (name : String) : Option Nat :=
  mod.exports.findSome? fun e =>
    if e.name == name then
      match e.desc with
      | .func idx => some idx
      | _ => none
    else none

/-- Host helper: write raw input bytes `bs` into linear memory `memIdx` at offset 0,
    growing the memory to `ceil(bs.size / 65536)` pages if needed. -/
def loadHostBytes (st : Store) (memIdx : Nat) (bs : ByteArray) : Option Store :=
  if h : memIdx < st.mems.size then
    let mem := st.mems[memIdx]
    let maxP := maxPagesOf mem.is64
    let needPages := (bs.size + pageSize - 1) / pageSize
    let pages := max mem.pages needPages
    let limit := mem.max.getD maxP
    if pages ≤ maxP && pages ≤ limit then
      let extra := (pages - mem.pages) * pageSize
      let grown := mem.data ++ Array.replicate extra 0
      match copyBytesInto grown 0 bs with
      | some data' =>
        some { st with mems := st.mems.set memIdx { mem with pages, data := data' } }
      | none => none
    else none
  else none

/-- Host helper: invoke an exported function of an instantiated module. -/
def invokeExport (mod : Module) (oracle : GrowOracle) (fuel : Nat)
    (name : String) (args : List Val) (st : Store) : CallResult :=
  match findExportFunc mod name with
  | some fnIdx => evalCall mod oracle fuel fnIdx args st
  | none => .trap

/-! ## Basic algebraic lemmas for `stepInstrs` / `evalInstrs` -/

theorem stepInstrs_nil (mod : Module) (oracle : GrowOracle) kLoop kCall fnRet lbls stk locs st :
    stepInstrs mod oracle kLoop kCall fnRet lbls [] stk locs st = .normal stk locs st := rfl

theorem stepInstrs_cons (mod : Module) (oracle : GrowOracle) kLoop kCall fnRet lbls i is stk locs st :
    stepInstrs mod oracle kLoop kCall fnRet lbls (i :: is) stk locs st =
      match stepInstr mod oracle kLoop kCall fnRet lbls i stk locs st with
      | .normal stk' locs' st' => stepInstrs mod oracle kLoop kCall fnRet lbls is stk' locs' st'
      | other => other := rfl

theorem stepInstrs_append (mod : Module) (oracle : GrowOracle) kLoop kCall fnRet lbls :
    ∀ (xs ys : List Instr) (stk : List Val) (locs : Array Val) (st : Store),
      stepInstrs mod oracle kLoop kCall fnRet lbls (xs ++ ys) stk locs st =
        match stepInstrs mod oracle kLoop kCall fnRet lbls xs stk locs st with
        | .normal stk' locs' st' => stepInstrs mod oracle kLoop kCall fnRet lbls ys stk' locs' st'
        | other => other
  | [], ys, stk, locs, st => by simp [stepInstrs_nil]
  | x :: xs, ys, stk, locs, st => by
    simp only [List.cons_append, stepInstrs_cons]
    cases stepInstr mod oracle kLoop kCall fnRet lbls x stk locs st with
    | normal stk' locs' st' => exact stepInstrs_append mod oracle kLoop kCall fnRet lbls xs ys stk' locs' st'
    | br d vals locs' st' => rfl
    | ret vals st' => rfl
    | trap => rfl
    | exhausted => rfl

theorem evalInstrs_append (mod : Module) (oracle : GrowOracle) (fuel : Nat) (fnRet : Nat)
    (lbls : List Nat) (xs ys : List Instr) (stk : List Val) (locs : Array Val) (st : Store) :
    evalInstrs mod oracle fuel fnRet lbls (xs ++ ys) stk locs st =
      match evalInstrs mod oracle fuel fnRet lbls xs stk locs st with
      | .normal stk' locs' st' => evalInstrs mod oracle fuel fnRet lbls ys stk' locs' st'
      | other => other :=
  stepInstrs_append mod oracle (evalLoop mod oracle fuel) (evalCall mod oracle fuel) fnRet lbls xs ys stk locs st

end ConAguaWasm.Wasm
