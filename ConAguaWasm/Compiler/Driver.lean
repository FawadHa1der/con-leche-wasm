import ConAguaWasm.Compiler.Wf

/-!
# WebAssembly 3.0 Driver Entries & Module Assembly (`ConAguaWasm.Compiler.Driver`)

Emits the verified WebAssembly driver entry points and assembles the complete `Wasm.Module`:
- `ca_start(in_len, pins_len) -> i64`: sequential single-file checker (modes `3` → `2`).
- `ca_start_c(chal_len, sol_len, pins_len) -> i64`: sequential `--compare` checker
  (modes `4` → copy `mem_sol` → `5` → `6` → `8` → `9`).
- `ca_start_a(in_len, pins_len) -> i64`: parallel single-file Phase A (mode `1`),
  leaving the compacted frozen buffer in `mem_out`.
- `ca_start_ac(chal_len, sol_len, pins_len) -> i64`: parallel `--compare` Phase A
  (modes `4` → `5` → `7`), leaving the 2-header frozen buffer in `mem_out`.
- `ca_check_b(buf_words, job_idx) -> i64`: parallel worker Phase B over `mem_buf`
  (loads frozen arrays once per phase, sets `gFrozenRO := 1`, runs mode `2` on `[j, j+1)`).

The driver is parameterized by `DriverConfig` so this module stays independent of `ConAgua.Checker`.
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-- Concrete L-level constants needed to emit the checker driver entries. -/
structure DriverConfig where
  checkFn : L.FnName
  inArr : L.ArrId
  pbArr : L.ArrId
  outArr : L.ArrId
  hdrfArr : L.ArrId
  ctlfArr : L.ArrId
  hdrHw : Nat
  modeGlob : L.GVar
  ploGlob : L.GVar
  phiGlob : L.GVar
  frozenIds : List L.TieredArray
  ownedIds : List L.TieredArray
  /-- Per-function direct-call rank (`0` = iterative CFG trampoline, `r > 0` = bounded-depth direct Wasm call).
      Defaults to `#[]` (all functions iterative). -/
  directRank : Array Nat := #[]
  deriving Repr, DecidableEq

/-- `ACCEPT` magic word (`0x414343455054 = 71757147230292`). -/
def acceptWord : UInt64 := 71757147230292

/-- High bit `2^63` marking Phase-A job counts (`2^63 + k`). -/
def highBit : UInt64 := 9223372036854775808

/-- Initial L fuel counter (`abiFuel - 2 = 2^62 - 3`), so compiled `checkerProgI` runs with
    L fuel `abiFuel - 1`, which refines `checkerProg` at exact fuel `abiFuel = 2^62 - 1`. -/
def initFuel : UInt64 := UInt64.ofNat (L.abiFuel - 2)

/-- Layout with `frozenW` populated from `cfg.frozenIds`. -/
def driverLayout (tab : L.Tab) (p : L.Prog) (cfg : DriverConfig) : WasmLayout :=
  layoutOf tab p (cfg.frozenIds.map fun a => wordIdx tab a)

namespace Driver

/-- Return early with `gStatus = 1` (exhausted/decline) and result `0`. -/
def emitDeclineRet (Lyt : WasmLayout) : List Instr :=
  [.i32_const 1, .global_set Lyt.gStatus, .i64_const 0, .ret]

/-- Propagate non-zero `gStatus` from a `check` call:
    - `gStatus == 2` (abort): return `gErrcode`.
    - `gStatus != 0` (exhausted): return `0`. -/
def emitCheckStatusRet (Lyt : WasmLayout) : List Instr := [
  .global_get Lyt.gStatus, .i32_const 2, .i32_eq,
  .if_ .empty [.global_get Lyt.gErrcode, .ret] [],
  .global_get Lyt.gStatus,
  .if_ .empty [.i64_const 0, .ret] []
]

/-- Check that byte length in `lenLoc : i64` fits `maxByteLen` and the currently allocated pages
    of `memIdx`; otherwise decline (`gStatus := 1`, return `0`). -/
def emitCheckHostByteBuf (Lyt : WasmLayout) (memIdx lenLoc : Nat) : List Instr := [
  .local_get lenLoc, .i64_const (UInt64.ofNat maxByteLen), .i64_gt_u,
  .if_ .empty (emitDeclineRet Lyt) [],
  .local_get lenLoc, .memory_size memIdx, .i64_const 16, .i64_shl, .i64_gt_u,
  .if_ .empty (emitDeclineRet Lyt) []
]

/-- Initialize `gLen` for `loadMem b pb (fun _ => capWords)`:
    `inPos := inLenLoc`, `pbPos := pbLenLoc`, other byte arrays `:= 0`,
    all word arrays `:= capWords`, and `gFrozenRO := 0`. -/
def emitInitLoadMem (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig)
    (inLenLoc pbLenLoc : Nat) : List Instr :=
  let inPos := tab.pos8 cfg.inArr
  let pbPos := tab.pos8 cfg.pbArr
  emitCheckHostByteBuf Lyt (Lyt.memByte inPos) inLenLoc ++
  emitCheckHostByteBuf Lyt (Lyt.memByte pbPos) pbLenLoc ++
  ((List.range tab.nb).flatMap fun p =>
    if p == inPos then [.local_get inLenLoc, .global_set (Lyt.gLen p)]
    else if p == pbPos then [.local_get pbLenLoc, .global_set (Lyt.gLen p)]
    else [.i64_const 0, .global_set (Lyt.gLen p)]) ++
  ((List.range tab.nw).flatMap fun j =>
    [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (Lyt.memWord j))]) ++
  [.i32_const 0, .global_set Lyt.gFrozenRO]

/-- Invoke L's `check` entry with `mode := modeVal` and fresh fuel `initFuel`
    via the iterative O(1)-stack-depth trampoline `fnTrampoline`. -/
def emitRunCheck (Lyt : WasmLayout) (cfg : DriverConfig) (checkIdx : Nat) (modeVal : UInt64) :
    List Instr := [
  .i64_const modeVal, .global_set (Lyt.gVar cfg.modeGlob.id),
  .i32_const 0, .global_set Lyt.gStatus,
  .i64_const 0, .global_set Lyt.gErrcode,
  .i64_const initFuel, .global_set Lyt.gFuel,
  .i64_const (UInt64.ofNat checkIdx),
  .call Lyt.fnTrampoline
]

/-- Driver fn 0: `copy_in_from_sol (sol_len : i64) -> ()`.
    Grows `mem_in` to hold `sol_len` bytes, sets `gLen inPos := sol_len`,
    and copies bytes `[0, sol_len)` from `memSol` to `mem_in`. -/
def mkFnCopyInFromSol (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) : Func :=
  let inPos := tab.pos8 cfg.inArr
  let inMem := Lyt.memByte inPos
  { typeIdx := Lyt.tyVoid 1
    locals := [(3, .i64)]
    -- local 0 = sol_len : i64
    -- local 1 = k : i64
    -- local 2 = needPages : i64, local 3 = curPages : i64
    body := [
      -- needPages = (sol_len + 65535) >>> 16
      .local_get 0, .i64_const 65535, .i64_add, .i64_const 16, .i64_shr_u,
      .local_set 2,
      .memory_size inMem, .local_tee 3,
      .local_get 2, .i64_lt_u,
      .if_ .empty [
        .local_get 2, .local_get 3, .i64_sub,
        .memory_grow inMem,
        .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
        .if_ .empty [.unreachable] []
      ] [],
      .local_get 0, .global_set (Lyt.gLen inPos),
      .i64_const 0, .local_set 1,
      .block .empty [
        .loop .empty [
          .local_get 1, .local_get 0, .i64_ge_u, .br_if 1,
          .local_get 1,
          .local_get 1,
          .i32_load8_u { align := 0, memIdx := Lyt.memSol, offset := 0 },
          .i32_store8 { align := 0, memIdx := inMem, offset := 0 },
          .local_get 1, .i64_const 1, .i64_add, .local_set 1,
          .br 0
        ]
      ]
    ] }

/-- Driver fn 1: `copy_hdrf_from_out () -> ()`.
    Sets `gLen hdrfPos := hdrHw` and copies `OUT[0 .. hdrHw - 1]` into `HDRF[0 .. hdrHw - 1]`. -/
def mkFnCopyHdrfFromOut (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) : Func :=
  let outW := wordIdx tab ↑cfg.outArr
  let hdrfPos := tab.pos64 ↑cfg.hdrfArr
  let hdrfW := wordIdx tab ↑cfg.hdrfArr
  { typeIdx := Lyt.tyVoid 0
    locals := [(1, .i64)]
    -- local 0 = k : i64
    body := [
      .i32_const 0, .global_set Lyt.gFrozenRO,
      .i64_const (UInt64.ofNat cfg.hdrHw), .global_set (Lyt.gLen hdrfPos),
      .i64_const 0, .local_set 0,
      .block .empty [
        .loop .empty [
          .local_get 0, .i64_const (UInt64.ofNat cfg.hdrHw), .i64_ge_u, .br_if 1,
          .local_get 0,
          .local_get 0, .call (Lyt.fnLd64 outW),
          .call (Lyt.fnSt64 hdrfW),
          .local_get 0, .i64_const 1, .i64_add, .local_set 0,
          .br 0
        ]
      ]
    ] }

/-- Transform live memory into `seqMem0 m OUT HDRF CTLF hdrHw`:
    copy `OUT[0..hdrHw)` into `HDRF`, then set all byte arrays, `OUT`, and `CTLF` to length 0. -/
def emitSeqMem0 (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) : List Instr :=
  [.call Lyt.fnCopyHdrfFromOut] ++
  ((List.range tab.nb).flatMap fun p => [.i64_const 0, .global_set (Lyt.gLen p)]) ++
  [ .i64_const 0, .global_set (Lyt.gLen (tab.pos64 ↑cfg.outArr)),
    .i64_const 0, .global_set (Lyt.gLen (tab.pos64 ↑cfg.ctlfArr)) ]

/-- Driver fn 2: `ca_start (in_len, pins_len : i64) -> i64` (sequential single-file checker). -/
def mkFnCaStart (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) (checkIdx : Nat) : Func where
  typeIdx := Lyt.tyI64I64ToI64
  locals := [(1, .i64)]
  -- local 0 = in_len, local 1 = pins_len, local 2 = r1
  body :=
    emitInitLoadMem tab Lyt cfg 0 1 ++
    emitRunCheck Lyt cfg checkIdx 3 ++
    emitCheckStatusRet Lyt ++
    [ .global_get (Lyt.gRes 0), .local_tee 2,
      .i64_const highBit, .i64_lt_u,
      .if_ .empty (emitDeclineRet Lyt) [] ] ++
    emitSeqMem0 tab Lyt cfg ++
    [ .i64_const 0, .global_set (Lyt.gVar cfg.ploGlob.id),
      .local_get 2, .i64_const highBit, .i64_sub, .global_set (Lyt.gVar cfg.phiGlob.id) ] ++
    emitRunCheck Lyt cfg checkIdx 2 ++
    emitCheckStatusRet Lyt ++
    [.global_get (Lyt.gRes 0)]

/-- Driver fn 3: `ca_start_c (chal_len, sol_len, pins_len : i64) -> i64` (sequential `--compare`). -/
def mkFnCaStartC (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) (checkIdx : Nat) : Func where
  typeIdx := Lyt.tyI64I64I64ToI64
  locals := [(2, .i64)]
  -- local 0 = chal_len, local 1 = sol_len, local 2 = pins_len
  -- local 3 = kS, local 4 = kC
  body :=
    emitCheckHostByteBuf Lyt Lyt.memSol 1 ++
    emitInitLoadMem tab Lyt cfg 0 2 ++
    -- Mode 4: parse challenge
    emitRunCheck Lyt cfg checkIdx 4 ++
    emitCheckStatusRet Lyt ++
    [ .global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
      .if_ .empty (emitDeclineRet Lyt) [],
      .local_get 1, .call Lyt.fnCopyInFromSol ] ++
    -- Mode 5: parse & index solution
    emitRunCheck Lyt cfg checkIdx 5 ++
    emitCheckStatusRet Lyt ++
    [ .global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
      .if_ .empty (emitDeclineRet Lyt) [],
      .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 3 ] ++
    -- Mode 6: prepare & index challenge (header only)
    emitRunCheck Lyt cfg checkIdx 6 ++
    emitCheckStatusRet Lyt ++
    [ .global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
      .if_ .empty (emitDeclineRet Lyt) [],
      .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 4 ] ++
    -- seqMem0 + Mode 8 (solution jobs [0, kS))
    emitSeqMem0 tab Lyt cfg ++
    [ .i64_const 0, .global_set (Lyt.gVar cfg.ploGlob.id),
      .local_get 3, .global_set (Lyt.gVar cfg.phiGlob.id) ] ++
    emitRunCheck Lyt cfg checkIdx 8 ++
    emitCheckStatusRet Lyt ++
    [ .global_get (Lyt.gRes 0), .i64_const acceptWord, .i64_ne,
      .if_ .empty (emitDeclineRet Lyt) [],
      -- Mode 9 (challenge jobs [0, kC))
      .i64_const 0, .global_set (Lyt.gVar cfg.ploGlob.id),
      .local_get 4, .global_set (Lyt.gVar cfg.phiGlob.id) ] ++
    emitRunCheck Lyt cfg checkIdx 9 ++
    emitCheckStatusRet Lyt ++
    [.global_get (Lyt.gRes 0)]

/-- Driver fn 4: `ca_start_a (in_len, pins_len : i64) -> i64` (parallel single-file Phase A). -/
def mkFnCaStartA (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) (checkIdx : Nat) : Func where
  typeIdx := Lyt.tyI64I64ToI64
  locals := []
  body :=
    emitInitLoadMem tab Lyt cfg 0 1 ++
    emitRunCheck Lyt cfg checkIdx 1 ++
    emitCheckStatusRet Lyt ++
    [.global_get (Lyt.gRes 0)]

/-- Driver fn 5: `ca_start_ac (chal_len, sol_len, pins_len : i64) -> i64` (parallel `--compare` Phase A). -/
def mkFnCaStartAC (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) (checkIdx : Nat) : Func where
  typeIdx := Lyt.tyI64I64I64ToI64
  locals := [(2, .i64)]
  -- local 0 = chal_len, local 1 = sol_len, local 2 = pins_len
  -- local 3 = kS, local 4 = kC
  body :=
    emitCheckHostByteBuf Lyt Lyt.memSol 1 ++
    emitInitLoadMem tab Lyt cfg 0 2 ++
    emitRunCheck Lyt cfg checkIdx 4 ++
    emitCheckStatusRet Lyt ++
    [ .global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
      .if_ .empty (emitDeclineRet Lyt) [],
      .local_get 1, .call Lyt.fnCopyInFromSol ] ++
    emitRunCheck Lyt cfg checkIdx 5 ++
    emitCheckStatusRet Lyt ++
    [ .global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
      .if_ .empty (emitDeclineRet Lyt) [],
      .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 3 ] ++
    emitRunCheck Lyt cfg checkIdx 7 ++
    emitCheckStatusRet Lyt ++
    [ .global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u,
      .if_ .empty (emitDeclineRet Lyt) [],
      .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 4,
      -- check kS + kC < 2^63 (i.e. kS < 2^63 - kC)
      .local_get 3, .i64_const highBit, .local_get 4, .i64_sub, .i64_ge_u,
      .if_ .empty (emitDeclineRet Lyt) [],
      .i64_const highBit, .local_get 3, .i64_add, .local_get 4, .i64_add ]

/-- Load frozen array `a` (entry `i` of header at `baseOffLoc`) from `memBuf` into its linear memory.
    Assumes `gFrozenRO = 0`, `baseOffLoc + subLenLoc = bufWords`, `subLenLoc ≥ hdrW`,
    and `bufWords ≤ capWords` and `bufWords ≤ memBuf.pages * 8192`. -/
def emitLoadOneFrozen (tab : L.Tab) (Lyt : WasmLayout) (i : Nat) (a : L.TieredArray)
    (baseOffLoc subLenLoc offLoc lenLoc kLoc : Nat) : List Instr :=
  let wIdx := wordIdx tab a
  let pos := tab.pos64 a
  [ -- off = memBuf[baseOff + 8 + 2*i]
    .local_get baseOffLoc, .i64_const (UInt64.ofNat (8 + 2 * i)), .i64_add,
    .i64_const 3, .i64_shl,
    .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 },
    .local_set offLoc,
    -- len = memBuf[baseOff + 9 + 2*i]
    .local_get baseOffLoc, .i64_const (UInt64.ofNat (9 + 2 * i)), .i64_add,
    .i64_const 3, .i64_shl,
    .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 },
    .local_set lenLoc,
    -- bounds checks: off ≤ subLen ∧ len ≤ subLen - off ∧ len ≤ capWords
    .local_get offLoc, .local_get subLenLoc, .i64_gt_u,
    .if_ .empty (emitDeclineRet Lyt) [],
    .local_get lenLoc, .local_get subLenLoc, .local_get offLoc, .i64_sub, .i64_gt_u,
    .if_ .empty (emitDeclineRet Lyt) [],
    .local_get lenLoc, .i64_const (UInt64.ofNat capWords), .i64_gt_u,
    .if_ .empty (emitDeclineRet Lyt) [],
    -- set logical length and copy words [0, len)
    .local_get lenLoc, .global_set (Lyt.gLen pos),
    .i64_const 0, .local_set kLoc,
    .block .empty [
      .loop .empty [
        .local_get kLoc, .local_get lenLoc, .i64_ge_u, .br_if 1,
        .local_get kLoc,
        .local_get baseOffLoc, .local_get offLoc, .i64_add, .local_get kLoc, .i64_add,
        .i64_const 3, .i64_shl,
        .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 },
        .call (Lyt.fnSt64 wIdx),
        .local_get kLoc, .i64_const 1, .i64_add, .local_set kLoc,
        .br 0
      ]
    ] ]

/-- Driver fn 6: `ca_check_b (buf_words, job_idx : i64) -> i64` (parallel worker Phase B). -/
def mkFnCaCheckB (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) (checkIdx : Nat) : Func :=
  let hdrMinWords := 8 + 2 * cfg.frozenIds.length
  { typeIdx := Lyt.tyI64I64ToI64
    locals := [(7, .i64)]
    -- local 0 = buf_words, local 1 = job_idx
    -- local 2 = j, local 3 = baseOff, local 4 = phase
    -- local 5 = subLen, local 6 = off, local 7 = len, local 8 = k
    body := [
      -- Check buf_words ≤ capWords, buf_words ≤ memBuf.pages * 8192, buf_words ≥ hdrMinWords, job_idx < 2^63
      .local_get 0, .i64_const (UInt64.ofNat capWords), .i64_gt_u,
      .if_ .empty (emitDeclineRet Lyt) [],
      .local_get 0, .memory_size Lyt.memBuf, .i64_const 13, .i64_shl, .i64_gt_u,
      .if_ .empty (emitDeclineRet Lyt) [],
      .local_get 0, .i64_const (UInt64.ofNat hdrMinWords), .i64_lt_u,
      .if_ .empty (emitDeclineRet Lyt) [],
      .local_get 1, .i64_const highBit, .i64_ge_u,
      .if_ .empty (emitDeclineRet Lyt) [],
      -- Phase prologue (2-phase compare buffer check using buf[2] and buf[5])
      .local_get 1, .local_set 2,
      .i64_const 0, .local_set 3,
      .i64_const 1, .local_set 4,
      -- if j ≥ buf[2] && buf[5] ≠ 0: switch to phase 2
      .local_get 2,
      .i64_const 16, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 },
      .i64_ge_u,
      .if_ .empty [
        .i64_const 40, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 },
        .i64_const 0, .i64_ne,
        .if_ .empty [
          .local_get 2,
          .i64_const 16, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 },
          .i64_sub, .local_set 2,
          .i64_const 40, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 },
          .local_set 3,
          .i64_const 2, .local_set 4
        ] []
      ] [],
      -- Check baseOff ≤ buf_words and subLen = buf_words - baseOff ≥ hdrMinWords
      .local_get 3, .local_get 0, .i64_gt_u,
      .if_ .empty (emitDeclineRet Lyt) [],
      .local_get 0, .local_get 3, .i64_sub, .local_tee 5,
      .i64_const (UInt64.ofNat hdrMinWords), .i64_lt_u,
      .if_ .empty (emitDeclineRet Lyt) [],
      -- First call on this worker (`gBufPhase == 0`): initialize owned array lengths to `capWords`
      -- and all other arrays to `0`.
      .global_get Lyt.gBufPhase, .i64_eqz,
      .if_ .empty (
        ((List.range (tab.nb + tab.nw)).flatMap fun p => [.i64_const 0, .global_set (Lyt.gLen p)]) ++
        (cfg.ownedIds.flatMap fun a =>
          [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))])
      ) [],
      -- Load frozen arrays from `memBuf[baseOff..)` whenever `gBufPhase ≠ phase`
      .global_get Lyt.gBufPhase, .local_get 4, .i64_ne,
      .if_ .empty (
        [.i32_const 0, .global_set Lyt.gFrozenRO] ++
        (cfg.frozenIds.zipIdx.flatMap fun (a, i) =>
          emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) ++
        [.local_get 4, .global_set Lyt.gBufPhase]
      ) [],
      -- Lock frozen arrays read-only, set PLO := j, PHI := j + 1, MODE := 2, and run `check`
      .i32_const 1, .global_set Lyt.gFrozenRO,
      .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
      .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id)
    ] ++
    emitRunCheck Lyt cfg checkIdx 2 ++
    emitCheckStatusRet Lyt ++
    [.global_get (Lyt.gRes 0)] }

/-- Complete list of 7 driver functions (`drvBase .. drvBase + 6`). -/
def driverFuncs (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) (checkIdx : Nat) : List Func :=
  [ mkFnCopyInFromSol tab Lyt cfg,
    mkFnCopyHdrfFromOut tab Lyt cfg,
    mkFnCaStart tab Lyt cfg checkIdx,
    mkFnCaStartC tab Lyt cfg checkIdx,
    mkFnCaStartA tab Lyt cfg checkIdx,
    mkFnCaStartAC tab Lyt cfg checkIdx,
    mkFnCaCheckB tab Lyt cfg checkIdx ]

theorem driverFuncs_length (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) (checkIdx : Nat) :
    (driverFuncs tab Lyt cfg checkIdx).length = 7 := rfl

/-- Standard exports for a compiled checker module. -/
def checkerExports (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) : List Export := [
  { name := "ca_start", desc := .func Lyt.fnCaStart },
  { name := "ca_start_c", desc := .func Lyt.fnCaStartC },
  { name := "ca_start_a", desc := .func Lyt.fnCaStartA },
  { name := "ca_start_ac", desc := .func Lyt.fnCaStartAC },
  { name := "ca_check_b", desc := .func Lyt.fnCaCheckB },
  { name := "mem_in", desc := .mem (Lyt.memByte (tab.pos8 cfg.inArr)) },
  { name := "mem_pb", desc := .mem (Lyt.memByte (tab.pos8 cfg.pbArr)) },
  { name := "mem_sol", desc := .mem Lyt.memSol },
  { name := "mem_out", desc := .mem (tab.pos64 ↑cfg.outArr) },
  { name := "mem_buf", desc := .mem Lyt.memBuf },
  { name := "status", desc := .glob Lyt.gStatus },
  { name := "errcode", desc := .glob Lyt.gErrcode }
]

/-- Active `memory64` data segment loading `tab.rom` into `memRom` at `i64` offset 0
    (omitted if `tab.rom` is empty). -/
def romDataSegs (tab : L.Tab) (Lyt : WasmLayout) : List DataSeg :=
  if tab.rom.isEmpty then []
  else [{ memIdx := Lyt.memRom, offset := 0, bytes := ByteArray.mk tab.rom.toArray, is64 := true }]

end Driver

/-- Compile `(tab, fnTree, p, cfg)` into a complete, self-contained Wasm 3.0 `Wasm.Module`. -/
def compileCheckerModule (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig) :
    Module :=
  let Lyt := driverLayout tab p cfg
  let checkIdx := (fnTree.find (L.nameCode cfg.checkFn)).getD 0
  { types := Lyt.typeSection
    funcs := Lyt.helperFuncs ++
      compileProgFnsIter tab Lyt fnTree (progNLocals p) cfg.directRank p ++
      Driver.driverFuncs tab Lyt cfg checkIdx
    tables := Lyt.tableSection
    mems := Lyt.memSection
    globals := Lyt.globalSection
    exports := Driver.checkerExports tab Lyt cfg
    elems := Lyt.elemSection
    data := Driver.romDataSegs tab Lyt }

/-- Compile an arbitrary standalone L program (without checker drivers) into a `Wasm.Module`
    exporting every L function directly plus `"status"`, `"errcode"`, `"mem_b<i>"` (for differential testing).
    Recursive functions execute iteratively through `fnTrampoline` + `memStack` in O(1) host stack depth. -/
def compileSimpleModule (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (arrCap : Nat := capWords) :
    Module :=
  let Lyt := layoutOf tab p []
  let nlocs := progNLocals p
  let rank := computeDirectRank p fnTree
  let entryBase := Lyt.helperCount + p.length
  let wrappers : List Func := p.zipIdx.map fun ((_, fd), idx) =>
    let hasRet := 1 ≤ fd.nparams && fd.nparams ≤ 3
    let initLens : List Instr :=
      (List.range tab.nw).flatMap fun j =>
        [.i64_const (UInt64.ofNat arrCap), .global_set (Lyt.gLen (Lyt.memWord j))]
    let invokeInstrs : List Instr :=
      if 0 < rank.getD idx 0 then
        ((List.range fd.nparams).map fun k => .local_get k) ++ [.call (Lyt.fnOfL idx)]
      else
        [ .i64_const (UInt64.ofNat (3 + Lyt.maxLocals)), .call Lyt.fnStackGrow,
          .global_get Lyt.gStatus,
          .if_ .empty (if hasRet then [.i64_const 0, .ret] else [.ret]) [] ] ++
        ((List.range fd.nparams).flatMap fun k =>
          [ .i64_const 0, .local_get k,
            .i64_store { align := 3, memIdx := Lyt.memStack, offset := 8 * (3 + k) } ]) ++
        [ .i64_const (UInt64.ofNat idx), .call Lyt.fnTrampoline ]
    let callBody : List Instr :=
      initLens ++
      [ .i32_const 0, .global_set Lyt.gStatus,
        .i64_const 0, .global_set Lyt.gErrcode,
        .i64_const initFuel, .global_set Lyt.gFuel ] ++
      invokeInstrs ++
      [ .global_get Lyt.gStatus, .i32_const 2, .i32_eq,
        .if_ .empty (if hasRet then [.global_get Lyt.gErrcode, .ret] else [.ret]) [],
        .global_get (Lyt.gRes 0) ]
    let ty := match fd.nparams with
      | 1 => Lyt.tyI64ToI64
      | 2 => Lyt.tyI64I64ToI64
      | 3 => Lyt.tyI64I64I64ToI64
      | _ => Lyt.tyVoid fd.nparams
    let body := if hasRet then callBody else callBody ++ [.drop]
    { typeIdx := ty, locals := [], body := body }
  let exports : List Export :=
    (p.zipIdx.map fun ((name, _), idx) => { name := name, desc := .func (entryBase + idx) }) ++
    [ { name := "status", desc := .glob Lyt.gStatus },
      { name := "errcode", desc := .glob Lyt.gErrcode } ] ++
    (List.range tab.nb).map fun i => { name := s!"mem_b{i}", desc := .mem i }
  { types := Lyt.typeSection
    funcs := Lyt.helperFuncs ++ compileProgFnsIter tab Lyt fnTree nlocs rank p ++ wrappers
    tables := Lyt.tableSection
    mems := Lyt.memSection
    globals := Lyt.globalSection
    exports := exports
    elems := Lyt.elemSection
    data := Driver.romDataSegs tab Lyt }

end ConAguaWasm.Compiler
