import ConAguaWasm.Compiler.Layout

/-!
# Runtime Helper Functions for Compiled L (`ConAguaWasm.Compiler.Helpers`)

Generates the Wasm 3.0 helper functions shared by all compiled L functions:
- `fnMulhi`: exact 128-bit unsigned high-word multiply (`mulhi`).
- `fnLdRom`, `fnLdRom8x8`: bounds-checked constant ROM byte and 8-byte LE loads.
- `fnLd8`, `fnSt8`, `fnLd8x8`: bounds-checked byte-array loads/stores.
- `fnLd64`, `fnSt64`, `fnLd32`, `fnSt32`, `fnLd32h`: bounds-checked,
  demand-grown, zero-tailed multi-memory word-array operations.
- `fnLd64t`, `fnSt64t`, `fnLd32t`, `fnSt32t`, `fnLd32ht`, `fnLen64t`:
  tiered dispatchers (`tierA a t`).

Every out-of-bounds access or OOM `memory.grow` failure traps via `unreachable`.
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

namespace WasmLayout

variable (Lyt : WasmLayout)

/-- Helper 0: exact 128-bit unsigned multiply high word `(a, b) -> (a * b) / 2^64`. -/
def mkFnMulhi : Func where
  typeIdx := Lyt.tyI64I64ToI64
  locals := [(8, .i64)]
  body := [
    -- local 2 = a_lo = a & 0xFFFFFFFF; local 3 = a_hi = a >>> 32
    .local_get 0, .i64_const 0xFFFFFFFF, .i64_and, .local_set 2,
    .local_get 0, .i64_const 32, .i64_shr_u, .local_set 3,
    -- local 4 = b_lo = b & 0xFFFFFFFF; local 5 = b_hi = b >>> 32
    .local_get 1, .i64_const 0xFFFFFFFF, .i64_and, .local_set 4,
    .local_get 1, .i64_const 32, .i64_shr_u, .local_set 5,
    -- local 6 = p0 = a_lo * b_lo; local 7 = p1 = a_lo * b_hi; local 8 = p2 = a_hi * b_lo
    .local_get 2, .local_get 4, .i64_mul, .local_set 6,
    .local_get 2, .local_get 5, .i64_mul, .local_set 7,
    .local_get 3, .local_get 4, .i64_mul, .local_set 8,
    -- local 9 = mid = (p0 >>> 32) + (p1 & 0xFFFFFFFF) + (p2 & 0xFFFFFFFF)
    .local_get 6, .i64_const 32, .i64_shr_u,
    .local_get 7, .i64_const 0xFFFFFFFF, .i64_and, .i64_add,
    .local_get 8, .i64_const 0xFFFFFFFF, .i64_and, .i64_add,
    .local_set 9,
    -- result = (a_hi * b_hi) + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)
    .local_get 3, .local_get 5, .i64_mul,
    .local_get 7, .i64_const 32, .i64_shr_u, .i64_add,
    .local_get 8, .i64_const 32, .i64_shr_u, .i64_add,
    .local_get 9, .i64_const 32, .i64_shr_u, .i64_add
  ]

/-- Helper 1: bounds-checked ROM byte load `(idx) -> u64`. -/
def mkFnLdRom : Func where
  typeIdx := Lyt.tyI64ToI64
  locals := []
  body := [
    .local_get 0, .i64_const (UInt64.ofNat Lyt.romLen), .i64_ge_u,
    .if_ .empty [.unreachable] [],
    .local_get 0,
    .i64_load8_u { align := 0, memIdx := Lyt.memRom, offset := 0 }
  ]

/-- Helper 2: bounds-checked ROM 8-byte little-endian load `(idx) -> u64`. -/
def mkFnLdRom8x8 : Func where
  typeIdx := Lyt.tyI64ToI64
  locals := []
  body :=
    if Lyt.romLen < 8 then
      [.unreachable]
    else
      [ .local_get 0, .i64_const (UInt64.ofNat (Lyt.romLen - 8)), .i64_gt_u,
        .if_ .empty [.unreachable] [],
        .local_get 0,
        .i64_load { align := 0, memIdx := Lyt.memRom, offset := 0 } ]

/-- Helper 3: bounds-checked ROM slice byte load `(off, len, idx) -> u64`. -/
def mkFnLdRomSlice : Func where
  typeIdx := Lyt.tyI64I64I64ToI64
  locals := []
  body := [
    .local_get 2, .local_get 1, .i64_ge_u,
    .if_ .empty [.unreachable] [],
    .local_get 0, .local_get 2, .i64_add,
    .call Lyt.fnLdRom
  ]

/-- Helper 4: bounds-checked ROM slice 8-byte LE load `(off, len, idx) -> u64`. -/
def mkFnLdRom8x8Slice : Func where
  typeIdx := Lyt.tyI64I64I64ToI64
  locals := []
  body := [
    .local_get 1, .i64_const 8, .i64_lt_u,
    .if_ .empty [.unreachable] [],
    .local_get 2, .local_get 1, .i64_const 8, .i64_sub, .i64_gt_u,
    .if_ .empty [.unreachable] [],
    .local_get 0, .local_get 2, .i64_add,
    .call Lyt.fnLdRom8x8
  ]

/-- Byte array `p` load `(idx) -> u64`. -/
def mkFnLd8 (p : Nat) : Func where
  typeIdx := Lyt.tyI64ToI64
  locals := []
  body := [
    .local_get 0, .global_get (Lyt.gLen p), .i64_ge_u,
    .if_ .empty [.unreachable] [],
    .local_get 0,
    .i64_load8_u { align := 0, memIdx := Lyt.memByte p, offset := 0 }
  ]

/-- Byte array `p` store `(idx, val) -> ()`. -/
def mkFnSt8 (p : Nat) : Func where
  typeIdx := Lyt.tyVoid 2
  locals := []
  body := [
    .local_get 0, .global_get (Lyt.gLen p), .i64_ge_u,
    .if_ .empty [.unreachable] [],
    .local_get 0,
    .local_get 1,
    .i64_store8 { align := 0, memIdx := Lyt.memByte p, offset := 0 }
  ]

/-- Byte array `p` little-endian 8-byte load `(idx) -> u64`. -/
def mkFnLd8x8 (p : Nat) : Func where
  typeIdx := Lyt.tyI64ToI64
  locals := []
  body := [
    .global_get (Lyt.gLen p), .i64_const 8, .i64_lt_u,
    .if_ .empty [.unreachable] [],
    .local_get 0, .global_get (Lyt.gLen p), .i64_const 8, .i64_sub, .i64_gt_u,
    .if_ .empty [.unreachable] [],
    .local_get 0,
    .i64_load { align := 0, memIdx := Lyt.memByte p, offset := 0 }
  ]

/-- Emit amortized on-demand `memory.grow` for `memory64` linear memory `memIdx` so that
    word index in `wordIdxLoc : i64` (`< capWords`) is in bounds.
    Precondition: `curLoc : i64` holds `memory.size memIdx` and `curLoc * 8192 ≤ wordIdxLoc`.
    Uses `needLoc : i64` and `wantLoc : i64` as scratch locals.
    Traps via `unreachable` if even the minimal growth fails (host OOM). -/
def emitGrowToWord (memIdx wordIdxLoc curLoc needLoc wantLoc : Nat) : List Instr := [
  -- needLoc = (wordIdx >> 13) + 1  (<= capPages = 262144)
  .local_get wordIdxLoc, .i64_const 13, .i64_shr_u,
  .i64_const 1, .i64_add, .local_set needLoc,
  -- amortized target: wantLoc = cur + min(cur, 256)
  .local_get curLoc,
  .local_get curLoc, .i64_const 256, .i64_lt_u,
  .if_ (.val .i64) [.local_get curLoc] [.i64_const 256],
  .i64_add, .local_set wantLoc,
  -- clamp wantLoc <= capPages
  .local_get wantLoc, .i64_const (UInt64.ofNat capPages), .i64_gt_u,
  .if_ .empty [.i64_const (UInt64.ofNat capPages), .local_set wantLoc] [],
  -- ensure wantLoc >= needLoc
  .local_get wantLoc, .local_get needLoc, .i64_lt_u,
  .if_ .empty [.local_get needLoc, .local_set wantLoc] [],
  -- try amortized grow first; on -1i64 fall back to minimal grow; on -1i64 trap
  .local_get wantLoc, .local_get curLoc, .i64_sub,
  .memory_grow memIdx,
  .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
  .if_ .empty [
    .local_get needLoc, .local_get curLoc, .i64_sub,
    .memory_grow memIdx,
    .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
    .if_ .empty [.unreachable] []
  ] []
]

/-- Word array `j` (`mem = nb + j`) 64-bit load `(idx) -> u64`.
    Returns `0` without allocating if `idx` lies in the implicit zero tail. -/
def mkFnLd64 (j : Nat) : Func :=
  let m := Lyt.memWord j
  { typeIdx := Lyt.tyI64ToI64
    locals := []
    body := [
      .local_get 0, .global_get (Lyt.gLen m), .i64_ge_u,
      .if_ .empty [.unreachable] [],
      .local_get 0, .memory_size m, .i64_const 13, .i64_shl, .i64_ge_u,
      .if_ .empty [.i64_const 0, .ret] [],
      .local_get 0, .i64_const 3, .i64_shl,
      .i64_load { align := 3, memIdx := m, offset := 0 }
    ] }

/-- Read-only trap guard emitted at the start of `st64`/`st32` helpers for frozen arrays. -/
def frozenGuard (j : Nat) : List Instr :=
  if Lyt.frozenW.contains j then
    [.global_get Lyt.gFrozenRO, .if_ .empty [.unreachable] []]
  else []

/-- Word array `j` (`mem = nb + j`) 64-bit store `(idx, val) -> ()`.
    Skips growth when storing `0` into the implicit zero tail; otherwise grows on demand. -/
def mkFnSt64 (j : Nat) : Func :=
  let m := Lyt.memWord j
  { typeIdx := Lyt.tyVoid 2
    locals := [(3, .i64)]
    body := Lyt.frozenGuard j ++ [
      .local_get 0, .global_get (Lyt.gLen m), .i64_ge_u,
      .if_ .empty [.unreachable] [],
      .memory_size m, .local_tee 2, .i64_const 13, .i64_shl,
      .local_get 0, .i64_le_u,
      .if_ .empty (
        [.local_get 1, .i64_eqz, .if_ .empty [.ret] []] ++
        emitGrowToWord m 0 2 3 4
      ) [],
      .local_get 0, .i64_const 3, .i64_shl,
      .local_get 1,
      .i64_store { align := 3, memIdx := m, offset := 0 }
    ] }

/-- Word array `j` packed 32-bit element load `(idx) -> u64` (`L.ld32`). -/
def mkFnLd32 (j : Nat) : Func :=
  let m := Lyt.memWord j
  { typeIdx := Lyt.tyI64ToI64
    locals := [(1, .i64)]
    body := [
      -- local 1 = word index = idx >> 1
      .local_get 0, .i64_const 1, .i64_shr_u, .local_tee 1,
      .global_get (Lyt.gLen m), .i64_ge_u,
      .if_ .empty [.unreachable] [],
      .local_get 1, .memory_size m, .i64_const 13, .i64_shl, .i64_ge_u,
      .if_ .empty [.i64_const 0, .ret] [],
      .local_get 0, .i64_const 2, .i64_shl,
      .i64_load32_u { align := 2, memIdx := m, offset := 0 }
    ] }

/-- Word array `j` packed 32-bit element store `(idx, val) -> ()` (`L.st32`). -/
def mkFnSt32 (j : Nat) : Func :=
  let m := Lyt.memWord j
  { typeIdx := Lyt.tyVoid 2
    locals := [(4, .i64)]
    body := Lyt.frozenGuard j ++ [
      -- local 2 = word index = idx >> 1
      .local_get 0, .i64_const 1, .i64_shr_u, .local_tee 2,
      .global_get (Lyt.gLen m), .i64_ge_u,
      .if_ .empty [.unreachable] [],
      .memory_size m, .local_tee 3, .i64_const 13, .i64_shl,
      .local_get 2, .i64_le_u,
      .if_ .empty (
        [.local_get 1, .i64_const 0xFFFFFFFF, .i64_and, .i64_eqz, .if_ .empty [.ret] []] ++
        emitGrowToWord m 2 3 4 5
      ) [],
      .local_get 0, .i64_const 2, .i64_shl,
      .local_get 1,
      .i64_store32 { align := 2, memIdx := m, offset := 0 }
    ] }

/-- Word array `j` 32-bit half load `(idx, hi) -> u64` (`L.half32b hi (ld64 idx)`). -/
def mkFnLd32h (j : Nat) : Func :=
  let m := Lyt.memWord j
  { typeIdx := Lyt.tyI64I32ToI64
    locals := []
    body := [
      .local_get 0, .global_get (Lyt.gLen m), .i64_ge_u,
      .if_ .empty [.unreachable] [],
      .local_get 0, .memory_size m, .i64_const 13, .i64_shl, .i64_ge_u,
      .if_ .empty [.i64_const 0, .ret] [],
      .local_get 0, .i64_const 3, .i64_shl,
      .local_get 1, .i64_extend_i32_u, .i64_const 2, .i64_shl, .i64_add,
      .i64_load32_u { align := 2, memIdx := m, offset := 0 }
    ] }

/-! ## Tiered dispatchers (tier 0 = `j`, tier 1 = `j + 1`) -/

def tier1Idx (j : Nat) : Nat := if j + 1 < Lyt.nw then j + 1 else j

def mkFnLd64t (j : Nat) : Func where
  typeIdx := Lyt.tyI64I64ToI64
  locals := []
  body := [
    .local_get 0, .i64_const 1, .i64_and, .i32_wrap_i64,
    .if_ (.val .i64)
      [.local_get 1, .call (Lyt.fnLd64 (Lyt.tier1Idx j))]
      [.local_get 1, .call (Lyt.fnLd64 j)]
  ]

def mkFnSt64t (j : Nat) : Func where
  typeIdx := Lyt.tyVoid 3
  locals := []
  body := [
    .local_get 0, .i64_const 1, .i64_and, .i32_wrap_i64,
    .if_ .empty
      [.local_get 1, .local_get 2, .call (Lyt.fnSt64 (Lyt.tier1Idx j))]
      [.local_get 1, .local_get 2, .call (Lyt.fnSt64 j)]
  ]

def mkFnLd32t (j : Nat) : Func where
  typeIdx := Lyt.tyI64I64ToI64
  locals := []
  body := [
    .local_get 0, .i64_const 1, .i64_and, .i32_wrap_i64,
    .if_ (.val .i64)
      [.local_get 1, .call (Lyt.fnLd32 (Lyt.tier1Idx j))]
      [.local_get 1, .call (Lyt.fnLd32 j)]
  ]

def mkFnSt32t (j : Nat) : Func where
  typeIdx := Lyt.tyVoid 3
  locals := []
  body := [
    .local_get 0, .i64_const 1, .i64_and, .i32_wrap_i64,
    .if_ .empty
      [.local_get 1, .local_get 2, .call (Lyt.fnSt32 (Lyt.tier1Idx j))]
      [.local_get 1, .local_get 2, .call (Lyt.fnSt32 j)]
  ]

def mkFnLd32ht (j : Nat) : Func where
  typeIdx := Lyt.tyI64I64I32ToI64
  locals := []
  body := [
    .local_get 0, .i64_const 1, .i64_and, .i32_wrap_i64,
    .if_ (.val .i64)
      [.local_get 1, .local_get 2, .call (Lyt.fnLd32h (Lyt.tier1Idx j))]
      [.local_get 1, .local_get 2, .call (Lyt.fnLd32h j)]
  ]

def mkFnLen64t (j : Nat) : Func where
  typeIdx := Lyt.tyI64ToI64
  locals := []
  body := [
    .local_get 0, .i64_const 1, .i64_and, .i32_wrap_i64,
    .if_ (.val .i64)
      [.global_get (Lyt.gLen (Lyt.memWord (Lyt.tier1Idx j)))]
      [.global_get (Lyt.gLen (Lyt.memWord j))]
  ]

/-- Demand-grow `memStack` to hold at least `needWords` (`local 0`) 64-bit words.
    Sets `gStatus := 1` (clean resource exhaustion) if `needWords > capWords` or host `memory.grow` fails. -/
def mkFnStackGrow : Func where
  typeIdx := Lyt.tyVoid 1
  locals := [(3, .i64)]
  -- local 0 = needWords, local 1 = curPages, local 2 = needPages, local 3 = wantPages
  body := [
    .local_get 0, .i64_const (UInt64.ofNat capWords), .i64_gt_u,
    .if_ .empty [.i32_const 1, .global_set Lyt.gStatus, .ret] [],
    .memory_size Lyt.memStack, .local_tee 1,
    .i64_const 13, .i64_shl,
    .local_get 0, .i64_ge_u,
    .if_ .empty [.ret] [],
    -- Here curPages * 8192 < needWords <= capWords, so needWords >= 1
    .local_get 0, .i64_const 1, .i64_sub, .i64_const 13, .i64_shr_u,
    .i64_const 1, .i64_add, .local_set 2,
    -- Amortized target: wantPages = curPages + min(curPages, 256)
    .local_get 1,
    .local_get 1, .i64_const 256, .i64_lt_u,
    .if_ (.val .i64) [.local_get 1] [.i64_const 256],
    .i64_add, .local_set 3,
    -- Clamp wantPages <= capPages
    .local_get 3, .i64_const (UInt64.ofNat capPages), .i64_gt_u,
    .if_ .empty [.i64_const (UInt64.ofNat capPages), .local_set 3] [],
    -- Ensure wantPages >= needPages
    .local_get 3, .local_get 2, .i64_lt_u,
    .if_ .empty [.local_get 2, .local_set 3] [],
    -- Try amortized grow; on -1 fall back to minimal grow; on -1 set gStatus := 1
    .local_get 3, .local_get 1, .i64_sub,
    .memory_grow Lyt.memStack,
    .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
    .if_ .empty [
      .local_get 2, .local_get 1, .i64_sub,
      .memory_grow Lyt.memStack,
      .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
      .if_ .empty [.i32_const 1, .global_set Lyt.gStatus] []
    ] []
  ]

/-- Iterative `call_indirect` trampoline `(entryIdx : i64) -> ()`.
    Pushes a root activation frame of `3 + Lyt.maxLocals` words onto `memStack` (leaving
    argument slots `[3 ..]` intact for callers that pre-populated parameters) and loops
    dispatching frames through `table 0` in strictly O(1) host Wasm call-stack depth. -/
def mkFnTrampoline : Func where
  typeIdx := Lyt.tyVoid 1
  locals := [(2, .i64)]
  -- local 0 = entryIdx, local 1 = fpBytes (gFP << 3), local 2 = callerFn
  body := [
    -- Grow memStack to hold root frame (3 + Lyt.maxLocals words)
    .i64_const (UInt64.ofNat (3 + Lyt.maxLocals)), .call Lyt.fnStackGrow,
    .global_get Lyt.gStatus, .if_ .empty [.ret] [],
    -- Write root sentinel header at memStack[0..2]
    .i64_const 0, .i64_const 0xFFFFFFFFFFFFFFFF,
    .i64_store { align := 3, memIdx := Lyt.memStack, offset := 0 },
    .i64_const 0, .i64_const 0,
    .i64_store { align := 3, memIdx := Lyt.memStack, offset := 8 },
    .i64_const 0, .i64_const 0,
    .i64_store { align := 3, memIdx := Lyt.memStack, offset := 16 },
    -- Initialize trampoline frame registers
    .i64_const 0, .global_set Lyt.gFP,
    .i64_const (UInt64.ofNat (3 + Lyt.maxLocals)), .global_set Lyt.gSP,
    .local_get 0, .global_set Lyt.gCurFn,
    .i64_const 0, .global_set Lyt.gCurPC,
    -- Iterative dispatch loop: O(1) host Wasm call stack depth
    .block .empty [
      .loop .empty [
        .i64_const 0, .global_set Lyt.gAction,
        .global_get Lyt.gCurFn, .i32_wrap_i64,
        .call_indirect (Lyt.tyVoid 0) 0,
        -- Propagate abort (2) or exhaustion (1) immediately in O(1)
        .global_get Lyt.gStatus, .if_ .empty [.ret] [],
        -- If callee suspended on a child call (gAction != 0), dispatch child
        .global_get Lyt.gAction, .i64_const 0, .i64_ne, .br_if 0,
        -- Otherwise current frame returned: read caller header at memStack[gFP * 8]
        .global_get Lyt.gFP, .i64_const 3, .i64_shl, .local_tee 1,
        .i64_load { align := 3, memIdx := Lyt.memStack, offset := 0 },
        .local_tee 2,
        -- Sentinel 0xFFFFFFFFFFFFFFFF means root frame returned -> exit loop
        .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq, .br_if 1,
        -- Pop frame and resume caller
        .local_get 2, .global_set Lyt.gCurFn,
        .local_get 1,
        .i64_load { align := 3, memIdx := Lyt.memStack, offset := 8 },
        .global_set Lyt.gCurPC,
        .global_get Lyt.gFP, .global_set Lyt.gSP,
        .local_get 1,
        .i64_load { align := 3, memIdx := Lyt.memStack, offset := 16 },
        .global_set Lyt.gFP,
        .br 0
      ]
    ]
  ]

/-- Complete list of helper functions (indices `0 .. Lyt.helperCount - 1`). -/
def helperFuncs : List Func :=
  [Lyt.mkFnMulhi, Lyt.mkFnLdRom, Lyt.mkFnLdRom8x8, Lyt.mkFnLdRomSlice, Lyt.mkFnLdRom8x8Slice] ++
  (List.range Lyt.nb).map Lyt.mkFnLd8 ++
  (List.range Lyt.nb).map Lyt.mkFnSt8 ++
  (List.range Lyt.nb).map Lyt.mkFnLd8x8 ++
  (List.range Lyt.nw).map Lyt.mkFnLd64 ++
  (List.range Lyt.nw).map Lyt.mkFnSt64 ++
  (List.range Lyt.nw).map Lyt.mkFnLd32 ++
  (List.range Lyt.nw).map Lyt.mkFnSt32 ++
  (List.range Lyt.nw).map Lyt.mkFnLd32h ++
  (List.range Lyt.nw).map Lyt.mkFnLd64t ++
  (List.range Lyt.nw).map Lyt.mkFnSt64t ++
  (List.range Lyt.nw).map Lyt.mkFnLd32t ++
  (List.range Lyt.nw).map Lyt.mkFnSt32t ++
  (List.range Lyt.nw).map Lyt.mkFnLd32ht ++
  (List.range Lyt.nw).map Lyt.mkFnLen64t ++
  [Lyt.mkFnStackGrow, Lyt.mkFnTrampoline]

theorem helperFuncs_length : Lyt.helperFuncs.length = Lyt.helperCount := by
  simp [helperFuncs, helperCount, wordFnBase]
  omega

end WasmLayout

end ConAguaWasm.Compiler
