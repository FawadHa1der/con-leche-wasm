import ConAguaWasm.Compiler.Helpers

/-!
# L to WebAssembly 3.0 Compiler (`ConAguaWasm.Compiler.Compile`)

One-pass verified compiler translating L expressions, conditions, statements,
functions, and programs to WebAssembly 3.0 (multi-memory) functions.

Key invariants:
- `compileExpr` uses ZERO scratch locals (stack-only), leaving a single `i64`
  on the operand stack, never mutating globals or memories, and trapping via
  `unreachable` if and only if `L.evalE` throws `.oob`.
- `compileCond` uses ZERO scratch locals, leaving an `i32` (`0`/`1`) on the
  operand stack with exact short-circuit evaluation of `&&` and `||`.
- `compileStmt` has net stack effect `[] -> []`, uses scratch locals
  `scratchBase .. scratchBase + 5` only inside flat block primitives
  (`copy64`, `copy8w`, `scan8`), checks and decrements `$gFuel` on every
  `call` and every `while` back-edge, and propagates `$gStatus != 0` across calls.
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-- Word-array index (`0 .. tab.nw - 1`) for a word array `s`. -/
def wordIdx (tab : L.Tab) (s : L.TieredArray) : Nat :=
  tab.pos64 s - tab.nb

def compileBinOp (Lyt : WasmLayout) : L.BinOp → Instr
  | .add => .i64_add
  | .sub => .i64_sub
  | .mul => .i64_mul
  | .and => .i64_and
  | .or => .i64_or
  | .xor => .i64_xor
  | .shl => .i64_shl
  | .shr => .i64_shr_u
  | .mulhi => .call Lyt.fnMulhi

def compileCmp : L.Cmp → Instr
  | .eq => .i64_eq
  | .ne => .i64_ne
  | .ult => .i64_lt_u
  | .ule => .i64_le_u
  | .slt => .i64_lt_s
  | .sle => .i64_le_s

/-- Compile an L expression to Wasm instructions leaving one `i64` on the operand stack. -/
def compileExpr (tab : L.Tab) (Lyt : WasmLayout) : L.Expr → List Instr
  | .const w => [.i64_const w]
  | .var x => [.local_get x]
  | .bin op a b => compileExpr tab Lyt a ++ compileExpr tab Lyt b ++ [compileBinOp Lyt op]
  | .ld8 a i => compileExpr tab Lyt i ++ [.call (Lyt.fnLd8 (tab.pos8 a))]
  | .ld64 a i => compileExpr tab Lyt i ++ [.call (Lyt.fnLd64 (wordIdx tab ↑a))]
  | .len8 a => [.global_get (Lyt.gLen (tab.pos8 a))]
  | .len64 a => [.global_get (Lyt.gLen (tab.pos64 ↑a))]
  | .cmpw c a b => compileExpr tab Lyt a ++ compileExpr tab Lyt b ++ [compileCmp c, .i64_extend_i32_u]
  | .ldc d i =>
    let off := L.romIdx d tab.rom
    [.i64_const (UInt64.ofNat off), .i64_const (UInt64.ofNat d.length)] ++
    compileExpr tab Lyt i ++ [.call Lyt.fnLdRomSlice]
  | .glob g => [.global_get (Lyt.gVar g.id)]
  | .ld64t a t i =>
    compileExpr tab Lyt t ++ compileExpr tab Lyt i ++ [.call (Lyt.fnLd64t (wordIdx tab ↑a))]
  | .len64t a t =>
    compileExpr tab Lyt t ++ [.call (Lyt.fnLen64t (wordIdx tab ↑a))]
  | .ld8x8 (.arr a) i =>
    compileExpr tab Lyt i ++ [.call (Lyt.fnLd8x8 (tab.pos8 a))]
  | .ld8x8 (.rom d) i =>
    let off := L.romIdx d tab.rom
    [.i64_const (UInt64.ofNat off), .i64_const (UInt64.ofNat d.length)] ++
    compileExpr tab Lyt i ++ [.call Lyt.fnLdRom8x8Slice]
  | .ld32t a t i =>
    compileExpr tab Lyt t ++ compileExpr tab Lyt i ++ [.call (Lyt.fnLd32t (wordIdx tab ↑a))]
  | .ld32h a t i hi =>
    compileExpr tab Lyt t ++ compileExpr tab Lyt i ++
    [.i32_const (if hi then 1 else 0), .call (Lyt.fnLd32ht (wordIdx tab ↑a))]

/-- Compile an L condition to Wasm instructions leaving `i32` (`0`/`1`), short-circuiting `&&`/`||`. -/
def compileCond (tab : L.Tab) (Lyt : WasmLayout) : L.Cond → List Instr
  | .cmp c a b => compileExpr tab Lyt a ++ compileExpr tab Lyt b ++ [compileCmp c]
  | .and p q =>
    compileCond tab Lyt p ++ [.if_ (.val .i32) (compileCond tab Lyt q) [.i32_const 0]]
  | .or p q =>
    compileCond tab Lyt p ++ [.if_ (.val .i32) [.i32_const 1] (compileCond tab Lyt q)]
  | .not p =>
    compileCond tab Lyt p ++ [.i32_eqz]

/-- Zero return globals `gRes start .. gRes (nres - 1)`. -/
def zeroResFrom (Lyt : WasmLayout) (start : Nat) : List Instr :=
  (List.range (Lyt.nres - start)).flatMap fun k =>
    [.i64_const 0, .global_set (Lyt.gRes (start + k))]

/-- Emit instructions pushing the logical length of a `WArr` given its evaluated tier in `tierLoc`. -/
def emitWArrLen (tab : L.Tab) (Lyt : WasmLayout) (w : L.WArr) (tierLoc : Nat) : List Instr :=
  match w with
  | .plain a => [.global_get (Lyt.gLen (tab.pos64 ↑a))]
  | .tier a _ => [.local_get tierLoc, .call (Lyt.fnLen64t (wordIdx tab ↑a))]

/-- Emit instructions loading word at `idxInstrs` from `w` given evaluated tier in `tierLoc`. -/
def emitWArrLd (tab : L.Tab) (Lyt : WasmLayout) (w : L.WArr) (tierLoc : Nat)
    (idxInstrs : List Instr) : List Instr :=
  match w with
  | .plain a => idxInstrs ++ [.call (Lyt.fnLd64 (wordIdx tab ↑a))]
  | .tier a _ => [.local_get tierLoc] ++ idxInstrs ++ [.call (Lyt.fnLd64t (wordIdx tab ↑a))]

/-- Emit instructions storing `valInstrs` at `idxInstrs` in `w` given evaluated tier in `tierLoc`. -/
def emitWArrSt (tab : L.Tab) (Lyt : WasmLayout) (w : L.WArr) (tierLoc : Nat)
    (idxInstrs valInstrs : List Instr) : List Instr :=
  match w with
  | .plain a => idxInstrs ++ valInstrs ++ [.call (Lyt.fnSt64 (wordIdx tab ↑a))]
  | .tier a _ => [.local_get tierLoc] ++ idxInstrs ++ valInstrs ++ [.call (Lyt.fnSt64t (wordIdx tab ↑a))]

/-- Emit instructions pushing the logical length of a `BSrc`. -/
def emitBSrcLen (tab : L.Tab) (Lyt : WasmLayout) : L.BSrc → List Instr
  | .arr a => [.global_get (Lyt.gLen (tab.pos8 a))]
  | .rom d => [.i64_const (UInt64.ofNat d.length)]

/-- Emit instructions loading byte at `idxInstrs` from a `BSrc` (zero-extended `i64`). -/
def emitBSrcLd (tab : L.Tab) (Lyt : WasmLayout) (s : L.BSrc) (idxInstrs : List Instr) :
    List Instr :=
  match s with
  | .arr a => idxInstrs ++ [.call (Lyt.fnLd8 (tab.pos8 a))]
  | .rom d =>
    let off := L.romIdx d tab.rom
    [.i64_const (UInt64.ofNat off), .i64_const (UInt64.ofNat d.length)] ++
    idxInstrs ++ [.call Lyt.fnLdRomSlice]

/-- Emit overflow-free bounds check `idx.toNat + len.toNat ≤ cap.toNat`; traps if false.
    Expects `capLoc` to hold `cap`, `idxLoc` to hold `idx`, `lenLoc` to hold `len`. -/
def emitSliceCheck (idxLoc lenLoc capLoc : Nat) : List Instr := [
  .local_get idxLoc, .local_get capLoc, .i64_gt_u,
  .if_ .empty [.unreachable] [],
  .local_get lenLoc, .local_get capLoc, .local_get idxLoc, .i64_sub, .i64_gt_u,
  .if_ .empty [.unreachable] []
]

/-- Emit tier selector expression for an `L.WArr` (`0` for `.plain`, compiled `t` for `.tier`). -/
def emitWArrTier (tab : L.Tab) (Lyt : WasmLayout) : L.WArr → List Instr
  | .plain _ => [.i64_const 0]
  | .tier _ t => compileExpr tab Lyt t

/-- Compile an L statement with `brkDepth` tracking the Wasm label depth of the enclosing `while`.
    `sBase` is the first scratch `i64` local (`sBase .. sBase + 5` are reserved scratch locals). -/
def compileStmt (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree) (sBase : Nat)
    (brkDepth : Option Nat) : L.Stmt → List Instr
  | .skip => []
  | .set x e => compileExpr tab Lyt e ++ [.local_set x]
  | .st8 a i e =>
    compileExpr tab Lyt i ++ compileExpr tab Lyt e ++ [.call (Lyt.fnSt8 (tab.pos8 a))]
  | .st64 a i e =>
    compileExpr tab Lyt i ++ compileExpr tab Lyt e ++ [.call (Lyt.fnSt64 (wordIdx tab ↑a))]
  | .st64t a t i e =>
    compileExpr tab Lyt t ++ compileExpr tab Lyt i ++ compileExpr tab Lyt e ++
    [.call (Lyt.fnSt64t (wordIdx tab ↑a))]
  | .st32t a t i e =>
    compileExpr tab Lyt t ++ compileExpr tab Lyt i ++ compileExpr tab Lyt e ++
    [.call (Lyt.fnSt32t (wordIdx tab ↑a))]
  | .gset g e =>
    compileExpr tab Lyt e ++ [.global_set (Lyt.gVar g.id)]
  | .seq s t =>
    compileStmt tab Lyt fnTree sBase brkDepth s ++ compileStmt tab Lyt fnTree sBase brkDepth t
  | .ite c s t =>
    let bd := brkDepth.map (· + 1)
    compileCond tab Lyt c ++
    [.if_ .empty (compileStmt tab Lyt fnTree sBase bd s) (compileStmt tab Lyt fnTree sBase bd t)]
  | .while c s =>
    [.block .empty [
      .loop .empty (
        compileCond tab Lyt c ++
        [.i32_eqz, .br_if 1] ++
        compileStmt tab Lyt fnTree sBase (some 1) s ++
        [ .global_get Lyt.gFuel, .i64_eqz,
          .if_ .empty [.i32_const 1, .global_set Lyt.gStatus, .ret] [],
          .global_get Lyt.gFuel, .i64_const 1, .i64_sub, .global_set Lyt.gFuel,
          .br 0 ]
      )
    ]]
  | .brk =>
    match brkDepth with
    | some d => [.br d]
    | none => zeroResFrom Lyt 0 ++ [.ret]
  | .ret es =>
    let k := min es.length Lyt.nres
    -- Evaluate all expressions left-to-right, then drop excess (if any) and store into gRes[0..k-1]
    es.flatMap (compileExpr tab Lyt) ++
    List.replicate (es.length - Lyt.nres) .drop ++
    (List.range k).reverse.map (fun i => .global_set (Lyt.gRes i)) ++
    zeroResFrom Lyt k ++
    [.ret]
  | .abort e =>
    compileExpr tab Lyt e ++ [
      .global_set Lyt.gErrcode,
      .i32_const 2, .global_set Lyt.gStatus,
      .ret
    ]
  | .call xs f args =>
    match fnTree.find (L.nameCode f) with
    | none => [.unreachable]
    | some idx =>
      args.flatMap (compileExpr tab Lyt) ++
      [ .global_get Lyt.gFuel, .i64_eqz,
        .if_ .empty [.i32_const 1, .global_set Lyt.gStatus, .ret] [],
        .global_get Lyt.gFuel, .i64_const 1, .i64_sub, .global_set Lyt.gFuel,
        .call (Lyt.fnOfL idx),
        .global_get Lyt.gStatus,
        .if_ .empty [.ret] [] ] ++
      xs.zipIdx.flatMap fun (x, i) =>
        if i < Lyt.nres then [.global_get (Lyt.gRes i), .local_set x]
        else [.i64_const 0, .local_set x]
  | .copy64 d di s si n =>
    let s0 := sBase     -- dtier
    let s1 := sBase + 1 -- di
    let s2 := sBase + 2 -- stier
    let s3 := sBase + 3 -- si
    let s4 := sBase + 4 -- n
    let s5 := sBase + 5 -- cap (during checks) / loop counter j
    emitWArrTier tab Lyt d ++ compileExpr tab Lyt di ++ emitWArrTier tab Lyt s ++
    compileExpr tab Lyt si ++ compileExpr tab Lyt n ++
    [.local_set s4, .local_set s3, .local_set s2, .local_set s1, .local_set s0] ++
    emitWArrLen tab Lyt d s0 ++ [.local_set s5] ++ emitSliceCheck s1 s4 s5 ++
    emitWArrLen tab Lyt s s2 ++ [.local_set s5] ++ emitSliceCheck s3 s4 s5 ++
    [ .i64_const 0, .local_set s5,
      .block .empty [
        .loop .empty (
          [.local_get s5, .local_get s4, .i64_ge_u, .br_if 1] ++
          emitWArrSt tab Lyt d s0 [.local_get s1, .local_get s5, .i64_add]
            (emitWArrLd tab Lyt s s2 [.local_get s3, .local_get s5, .i64_add]) ++
          [.local_get s5, .i64_const 1, .i64_add, .local_set s5, .br 0]
        )
      ] ]
  | .copy8w d di s si n =>
    let s0 := sBase     -- dtier
    let s1 := sBase + 1 -- di
    let s2 := sBase + 2 -- si
    let s3 := sBase + 3 -- n
    let s4 := sBase + 4 -- cap (during checks) / loop counter j
    emitWArrTier tab Lyt d ++ compileExpr tab Lyt di ++ compileExpr tab Lyt si ++ compileExpr tab Lyt n ++
    [.local_set s3, .local_set s2, .local_set s1, .local_set s0] ++
    emitWArrLen tab Lyt d s0 ++ [.local_set s4] ++ emitSliceCheck s1 s3 s4 ++
    emitBSrcLen tab Lyt s ++ [.local_set s4] ++ emitSliceCheck s2 s3 s4 ++
    [ .i64_const 0, .local_set s4,
      .block .empty [
        .loop .empty (
          [.local_get s4, .local_get s3, .i64_ge_u, .br_if 1] ++
          emitWArrSt tab Lyt d s0 [.local_get s1, .local_get s4, .i64_add]
            (emitBSrcLd tab Lyt s [.local_get s2, .local_get s4, .i64_add]) ++
          [.local_get s4, .i64_const 1, .i64_add, .local_set s4, .br 0]
        )
      ] ]
  | .scan8 x s i e c =>
    let s0 := sBase     -- cur i
    let s1 := sBase + 1 -- end e
    let s2 := sBase + 2 -- cap
    let cOff := L.romIdx c tab.rom
    compileExpr tab Lyt i ++ compileExpr tab Lyt e ++
    [.local_set s1, .local_set s0] ++
    emitBSrcLen tab Lyt s ++ [.local_set s2] ++
    [ .local_get s0, .local_get s1, .i64_gt_u, .if_ .empty [.unreachable] [],
      .local_get s1, .local_get s2, .i64_gt_u, .if_ .empty [.unreachable] [],
      .block .empty [
        .loop .empty (
          [.local_get s0, .local_get s1, .i64_ge_u, .br_if 1] ++
          [.i64_const (UInt64.ofNat cOff), .i64_const (UInt64.ofNat c.length)] ++
          emitBSrcLd tab Lyt s [.local_get s0] ++
          [ .call Lyt.fnLdRomSlice,
            .i64_const 0, .i64_ne, .br_if 1,
            .local_get s0, .i64_const 1, .i64_add, .local_set s0,
            .br 0 ]
        )
      ],
      .local_get s0, .local_set x ]

/-- Compile one L function declaration to a Wasm function (`(i64 × nparams) -> ()`). -/
def compileFn (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree) (fd : L.FunDecl) : Func :=
  let extra := (fd.nlocals - fd.nparams) + 6
  { typeIdx := Lyt.tyVoid fd.nparams
    locals := [(extra, .i64)]
    body := compileStmt tab Lyt fnTree fd.nlocals none fd.body ++ zeroResFrom Lyt 0 }

/-- Compile all functions of an L program. -/
def compileProgFns (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree) (p : L.Prog) : List Func :=
  p.map fun (_, fd) => compileFn tab Lyt fnTree fd

end ConAguaWasm.Compiler
