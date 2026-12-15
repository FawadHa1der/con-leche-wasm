import ConAgua.L.Semantics
import ConAguaWasm.Compiler.Driver
import ConAguaWasm.Wasm.Semantics
import ConAguaWasm.Wasm.Roundtrip

/-!
# Differential Test Suite for L → Wasm 3.0 Compiler & Semantics

Builds small L programs exercising every L instruction, compiles them to Wasm 3.0 bytes,
evaluates them under:
1. L's operational semantics (`L.run`)
2. Our formal Wasm 3.0 operational semantics (`Wasm.runModuleBytes`)
and writes `.wasm` binaries + expected JSON vectors so `tests/diff_wasm.mjs` can validate
them with BOTH `wasm-validate --enable-multi-memory` and V8 (`WebAssembly.validate` + execution)!
-/

namespace ConAguaWasm.Test

open ConAguaWasm.Wasm
open ConAguaWasm.Compiler

def testRom : List UInt8 :=
  -- 256-byte scan table: byte 0x0A ('\n') and byte 0x2C (',') marked 1, others 0
  (List.range 256).map fun i => if i == 10 || i == 44 then (1 : UInt8) else 0

def testConstStr : List UInt8 :=
  "Hello, Wasm3.0!\n".toUTF8.data.toList

/-- Build a test program covering all L expressions, conditions, statements, tiers, and edge cases. -/
def testProg : L.Prog := [
  -- 0: arithmetic + mulhi + shifts (>= 64) + signed/unsigned comparisons
  ("arith", {
    nparams := 2, nlocals := 8
    body :=
      -- x0 = a, x1 = b
      .seq (.set 2 (.bin .mulhi (.var 0) (.var 1))) <|
      .seq (.set 3 (.bin .shl (.var 0) (.const 67))) <|  -- shift mod 64 == 3
      .seq (.set 4 (.bin .shr (.var 1) (.const 65))) <|  -- shift mod 64 == 1
      .seq (.set 5 (.cmpw .slt (.var 0) (.var 1))) <|
      .seq (.set 6 (.cmpw .ult (.var 0) (.var 1))) <|
      .seq (.set 7 (.bin .xor (.bin .add (.var 2) (.var 3)) (.bin .add (.var 4) (.bin .add (.var 5) (.bin .shl (.var 6) (.const 4)))))) <|
      .ret [.var 7]
  }),
  -- 1: demand-grown multi-memory word arrays across page boundaries + zero-tail store of 0
  ("mem_grow", {
    nparams := 2, nlocals := 4
    body :=
      -- arr 10 (word array 0): store 0 at huge index 100000 (should NOT grow),
      -- store x0 at 20000 (grows >= 3 pages), store x1 at 20001, read back & read zero tail at 50000
      .seq (.st64 10 (.const 100000) (.const 0)) <|
      .seq (.st64 10 (.const 20000) (.var 0)) <|
      .seq (.st64 10 (.const 20001) (.var 1)) <|
      .seq (.set 2 (.ld64 10 (.const 50000))) <|
      .seq (.set 3 (.bin .add (.ld64 10 (.const 20000)) (.bin .add (.ld64 10 (.const 20001)) (.var 2)))) <|
      .ret [.var 3]
  }),
  -- 2: tiered 64-bit & 32-bit packed loads/stores + ld32h
  ("tiered32", {
    nparams := 2, nlocals := 6
    body :=
      -- arr 11 (tiered): tier 0 and tier 1
      .seq (.st32t 11 (.const 0) (.const 0) (.var 0)) <|
      .seq (.st32t 11 (.const 0) (.const 1) (.var 1)) <|
      .seq (.st32t 11 (.const 1) (.const 5) (.const 0xCAFEBABE)) <|
      .seq (.set 2 (.ld32h 11 (.const 0) (.const 0) false)) <|
      .seq (.set 3 (.ld32h 11 (.const 0) (.const 0) true)) <|
      .seq (.set 4 (.ld32t 11 (.const 1) (.const 5))) <|
      .seq (.set 5 (.bin .add (.var 2) (.bin .add (.bin .shl (.var 3) (.const 1)) (.var 4)))) <|
      .ret [.var 5]
  }),
  -- 3: overlapping copy64 (must copy strictly ascending!) + copy8w (ROM) + ld8x8 (ROM)
  ("blk_ops", {
    nparams := 1, nlocals := 5
    body :=
      -- Fill arr 10[0] = x0, copy64 arr10[1..5] <- arr10[0..4] (overlapping: all become x0!)
      .seq (.st64 10 (.const 0) (.var 0)) <|
      .seq (.copy64 (.plain 10) (.const 1) (.plain 10) (.const 0) (.const 4)) <|
      .seq (.set 1 (.ld64 10 (.const 4))) <|
      -- copy8w from ROM testConstStr into arr 10[10..15]
      .seq (.copy8w (.plain 10) (.const 10) (.rom testConstStr) (.const 0) (.const 5)) <|
      .seq (.set 2 (.ld64 10 (.const 14))) <|  -- 'o' = 111
      -- ld8x8 from ROM testConstStr at offset 0
      .seq (.set 3 (.ld8x8 (.rom testConstStr) (.const 0))) <|
      .seq (.set 4 (.bin .add (.var 1) (.bin .add (.var 2) (.var 3)))) <|
      .ret [.var 4]
  }),
  -- 4: scan8 on ROM + short-circuit cond (RHS would OOB trap if evaluated!)
  ("scan_sc", {
    nparams := 1, nlocals := 4
    body :=
      -- scan testConstStr[x0 .. 16) for ',' or '\n'
      .seq (.scan8 1 (.rom testConstStr) (.var 0) (.const 16) testRom) <|
      -- short-circuit AND: (x0 == 999) && (ld64 10 999999999 == 0) -- must NOT trap when x0 != 999!
      .seq (.ite (.and (.cmp .eq (.var 0) (.const 999)) (.cmp .eq (.ld64 10 (.const 999999999)) (.const 0)))
        (.set 2 (.const 100))
        (.set 2 (.const 1))) <|
      -- short-circuit OR: (x0 < 100) || (ld64 10 999999999 == 0) -- must NOT trap when x0 < 100!
      .seq (.ite (.or (.cmp .ult (.var 0) (.const 100)) (.cmp .eq (.ld64 10 (.const 999999999)) (.const 0)))
        (.set 3 (.const 2))
        (.set 3 (.const 200))) <|
      .ret [.bin .add (.var 1) (.bin .add (.var 2) (.var 3))]
  }),
  -- 5: multi-return helper
  ("pair_fn", {
    nparams := 2, nlocals := 2
    body := .ret [.bin .add (.var 0) (.var 1), .bin .sub (.var 0) (.var 1)]
  }),
  -- 6: while + brk + multi-return call + abort
  ("loop_call", {
    nparams := 2, nlocals := 5
    body :=
      -- If x1 == 42, abort with code 0x12345
      .seq (.ite (.cmp .eq (.var 1) (.const 42)) (.abort (.const 0x12345)) .skip) <|
      .seq (.set 2 (.const 0)) <|
      .seq (.set 3 (.const 0)) <|
      .seq (.while (.cmp .ult (.var 2) (.var 0))
        (.seq (.ite (.cmp .eq (.var 2) (.var 1)) .brk .skip) <|
         .seq (.call [3, 4] "pair_fn" [.var 3, .var 2]) <|
         .set 2 (.bin .add (.var 2) (.const 1)))) <|
      .ret [.bin .add (.var 3) (.var 4)]
  }),
  -- 7: OOB trap test
  ("trap_oob", {
    nparams := 1, nlocals := 1
    body := .ret [.ld64 10 (.var 0)]
  }),
  -- 8: self-recursive sum (exercises iterative trampoline + memStack spill/restore of local 0 across call)
  ("sum_rec", {
    nparams := 1, nlocals := 3
    body :=
      .ite (.cmp .eq (.var 0) (.const 0))
        (.ret [.const 0])
        (.seq (.call [1] "sum_rec" [.bin .sub (.var 0) (.const 1)]) <|
         .ret [.bin .add (.var 0) (.var 1)])
  }),
  -- 9 & 10: mutually recursive parity (exercises call_indirect dispatch across alternating CFG functions)
  ("even_rec", {
    nparams := 1, nlocals := 2
    body :=
      .ite (.cmp .eq (.var 0) (.const 0))
        (.ret [.const 1])
        (.seq (.call [1] "odd_rec" [.bin .sub (.var 0) (.const 1)]) <|
         .ret [.var 1])
  }),
  ("odd_rec", {
    nparams := 1, nlocals := 2
    body :=
      .ite (.cmp .eq (.var 0) (.const 0))
        (.ret [.const 0])
        (.seq (.call [1] "even_rec" [.bin .sub (.var 0) (.const 1)]) <|
         .ret [.var 1])
  }),
  -- 11: mixed direct leaf call (pair_fn) + self-recursion inside while loop + deep abort unwind
  ("rec_mix", {
    nparams := 2, nlocals := 6
    body :=
      .ite (.cmp .eq (.var 0) (.const 0))
        (.ite (.cmp .eq (.var 1) (.const 99))
          (.abort (.const 0xABCD))
          (.ret [.var 1, .const 7]))
        (.seq (.call [2, 3] "pair_fn" [.var 0, .var 1]) <|
         .seq (.set 4 (.const 0)) <|
         .seq (.while (.cmp .ult (.var 4) (.const 1))
           (.seq (.call [5] "rec_mix" [.bin .sub (.var 0) (.const 1), .var 1]) <|
            .set 4 (.bin .add (.var 4) (.const 1)))) <|
         .ret [.bin .add (.var 2) (.var 5), .var 3])
  })
]

def testTab : L.Tab :=
  L.Tab.ofArrs [0] [(10, false), (11, true)] (testProg.rom) 2 4

def testTree : L.NTree := (fnIdxTree testProg).getD .leaf

def testArrCap : Nat := 120000

def testMod : Module := compileSimpleModule testTab testTree testProg testArrCap

def testWasmBytes : ByteArray := encodeModuleBytes testMod

/-- Run one test case in both `L.run` and our formal `Wasm.runModuleBytes` and return JSON line. -/
def runOneCase (fnName : String) (args : List UInt64) : IO String := do
  -- 1. L semantics
  let m0 : L.Mem := {
    bytes := fun _ => #[]
    words := fun s => if testTab.dom64 s then Array.replicate testArrCap 0 else #[]
    glob := fun _ => 0
  }
  let lRes := L.run testProg 10000 fnName args m0
  let lKind := match lRes with
    | .ok (rs, _) => s!"ok:{rs.headD 0}"
    | .error (.abort k) => s!"abort:{k}"
    | .error .oob => "trap"
    | .error e => s!"err:{repr e}"
  -- 2. Formal Wasm 3.0 semantics directly on encoded bytes (with decode!)
  let wArgs := args.map Val.i64
  let wRes := runModuleBytes testWasmBytes fnName wArgs ByteArray.empty ByteArray.empty none
    (fun _ _ _ => true) 500000
  let wKind := match wRes with
    | .ok [Val.i64 v] st =>
      let status := match st.globals[0]? with | some (.i32 s) => s.toNat | _ => 99
      if status == 0 then s!"ok:{v}"
      else if status == 2 then s!"abort:{v}"
      else s!"status:{status}:{v}"
    | .trap => "trap"
    | .exhausted => "exhausted"
    | .ok _ _ => "bad_arity"
  if lKind != wKind then
    throw <| IO.userError s!"MISMATCH on {fnName}({args}): L={lKind} vs WasmSem={wKind}"
  let argsJson := "[" ++ String.intercalate "," (args.map fun x => s!"\"{x}\"") ++ "]"
  return s!"\{\"fn\":\"{fnName}\",\"args\":{argsJson},\"expected\":\"{wKind}\"}"

def main (args : List String) : IO Unit := do
  let outWasm := args.getD 0 "/tmp/diff_test.wasm"
  let outJson := args.getD 1 "/tmp/diff_test.json"
  -- Verify roundtrip in executable test too
  match decodeModuleBytes testWasmBytes with
  | some m' =>
    if m' != testMod then
      throw <| IO.userError "Roundtrip module mismatch!"
  | none =>
    throw <| IO.userError "decodeModuleBytes returned none!"
  IO.FS.writeBinFile outWasm testWasmBytes
  let cases : List (String × List UInt64) := [
    ("arith", [0, 0]),
    ("arith", [0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF]),
    ("arith", [0x8000000000000000, 0x7FFFFFFFFFFFFFFF]),
    ("arith", [0x123456789ABCDEF0, 0xFEDCBA9876543210]),
    ("mem_grow", [42, 100]),
    ("mem_grow", [0xDEADBEEFCAFEBABE, 0x0123456789ABCDEF]),
    ("tiered32", [0x11223344, 0x55667788]),
    ("tiered32", [0xFFFFFFFF12345678, 0xAABBCCDD87654321]),
    ("blk_ops", [77]),
    ("blk_ops", [0xCAFE]),
    ("scan_sc", [0]),
    ("scan_sc", [6]),
    ("scan_sc", [15]),
    ("loop_call", [10, 5]),
    ("loop_call", [10, 20]),
    ("loop_call", [10, 42]),
    ("trap_oob", [UInt64.ofNat testArrCap]),
    ("trap_oob", [0xFFFFFFFFFFFFFFFF]),
    ("sum_rec", [0]),
    ("sum_rec", [50]),
    ("even_rec", [40]),
    ("even_rec", [41]),
    ("odd_rec", [41]),
    ("rec_mix", [20, 3]),
    ("rec_mix", [20, 99])
  ]
  let mut rows : List String := []
  for (fn, a) in cases do
    let r ← runOneCase fn a
    rows := rows ++ [r]
  let json := "[\n" ++ String.intercalate ",\n" rows ++ "\n]\n"
  IO.FS.writeFile outJson json
  IO.println s!"DiffEmit OK: {cases.length} cases matched L.run == Wasm.runModuleBytes ({testWasmBytes.size} bytes)"

end ConAguaWasm.Test

def main := ConAguaWasm.Test.main
