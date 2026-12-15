import ConAguaWasm.Compiler.Compile

/-!
# Iterative CFG Lowering & Direct-Call Stratification (`ConAguaWasm.Compiler.IterCfg`)

Eliminates unbounded host WebAssembly call-stack recursion while preserving full
native speed for non-recursive helper functions:

1. **Bottom-DAG Stratification (`directRank`):**
   - Functions with `rank[i] = r > 0` (`1 ≤ r ≤ maxDirectRank`) only call functions
     with `0 < rank[j] < r`. They have statically bounded call depth (`≤ maxDirectRank`)
     and compile to direct native Wasm functions (`compileFn`).
   - Functions with `rank[i] = 0` (all recursive SCCs and all callers reaching them,
     including `"check"`) compile to iterative CFG step functions (`compileCfgFn`)
     dispatched by `fnTrampoline` via `call_indirect` over `table 0` with activation
     frames stored in the dedicated 16 GiB `memory64` stack (`memStack`).
2. **Minimal CFG Splitting (`lowerStmtToCfg`):**
   - Inside a trampoline function, any statement subtree containing only direct calls
     (`stmtOnlyDirect = true`) stays a single atomic native Wasm block compiled verbatim
     by `compileStmt` — keeping tight inner loops, arithmetic, array accesses, `copy64`,
     `copy8w`, and `scan8` at 100% native speed.
   - Only paths reaching a non-direct `.call` are lowered to `CfgBlock` transitions,
     dispatched through a balanced binary `if` tree (`depth ≤ ⌈log₂ N⌉`).
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-- Maximum direct-call rank allowed for native Wasm `call` functions.
    Guarantees total host Wasm call-stack depth `≤ maxDirectRank + 5` (`≤ 18` frames). -/
def maxDirectRank : Nat := 13

/-- Local variable count array of a program `p`. -/
def progNLocals (p : L.Prog) : Array Nat :=
  (p.map fun (_, fd) => fd.nlocals).toArray

theorem progNLocals_getElem? (p : L.Prog) (i : Nat) :
    (progNLocals p)[i]? = (p[i]?).map (·.2.nlocals) := by
  simp [progNLocals]

/-! ## Direct-call rank predicates & heuristic fixed-point computation -/

/-- True iff every `.call` inside `s` resolves in `fnTree` to a function with `0 < rank[idx] ≤ bound`. -/
def stmtCallsBelow (fnTree : L.NTree) (rank : Array Nat) (bound : Nat) : L.Stmt → Bool
  | .seq s t => stmtCallsBelow fnTree rank bound s && stmtCallsBelow fnTree rank bound t
  | .ite _ s t => stmtCallsBelow fnTree rank bound s && stmtCallsBelow fnTree rank bound t
  | .while _ s => stmtCallsBelow fnTree rank bound s
  | .call _ f _ =>
    match fnTree.find (L.nameCode f) with
    | some idx =>
      let r := rank.getD idx 0
      decide (0 < r ∧ r ≤ bound)
    | none => false
  | _ => true

/-- True iff every `.call` inside `s` resolves in `fnTree` to a direct function (`rank[idx] > 0`). -/
def stmtOnlyDirect (fnTree : L.NTree) (rank : Array Nat) : L.Stmt → Bool
  | .seq s t => stmtOnlyDirect fnTree rank s && stmtOnlyDirect fnTree rank t
  | .ite _ s t => stmtOnlyDirect fnTree rank s && stmtOnlyDirect fnTree rank t
  | .while _ s => stmtOnlyDirect fnTree rank s
  | .call _ f _ =>
    match fnTree.find (L.nameCode f) with
    | some idx => decide (0 < rank.getD idx 0)
    | none => false
  | _ => true

theorem stmtOnlyDirect_of_callsBelow {fnTree : L.NTree} {rank : Array Nat} {bound : Nat} :
    ∀ s : L.Stmt, stmtCallsBelow fnTree rank bound s = true → stmtOnlyDirect fnTree rank s = true
  | .seq s t, h => by
    simp only [stmtCallsBelow, Bool.and_eq_true] at h
    simp [stmtOnlyDirect, stmtOnlyDirect_of_callsBelow s h.1, stmtOnlyDirect_of_callsBelow t h.2]
  | .ite _ s t, h => by
    simp only [stmtCallsBelow, Bool.and_eq_true] at h
    simp [stmtOnlyDirect, stmtOnlyDirect_of_callsBelow s h.1, stmtOnlyDirect_of_callsBelow t h.2]
  | .while _ s, h => stmtOnlyDirect_of_callsBelow s h
  | .call _ f _, h => by
    simp only [stmtCallsBelow] at h
    simp only [stmtOnlyDirect]
    cases hf : fnTree.find (L.nameCode f) with
    | none => rw [hf] at h; cases h
    | some idx =>
      rw [hf] at h
      simp only [decide_eq_true_eq] at h ⊢
      exact h.1
  | .skip, _ => rfl
  | .set _ _, _ => rfl
  | .st8 _ _ _, _ => rfl
  | .st64 _ _ _, _ => rfl
  | .st64t _ _ _ _, _ => rfl
  | .st32t _ _ _ _, _ => rfl
  | .gset _ _, _ => rfl
  | .brk, _ => rfl
  | .ret _, _ => rfl
  | .abort _, _ => rfl
  | .copy64 _ _ _ _ _, _ => rfl
  | .copy8w _ _ _ _ _, _ => rfl
  | .scan8 _ _ _ _ _, _ => rfl

/-- Structural node count of a statement `s`, used to bound CFG block count `< 2 ^ 32`. -/
def stmtNodeCount : L.Stmt → Nat
  | .seq s t => 1 + stmtNodeCount s + stmtNodeCount t
  | .ite _ s t => 1 + stmtNodeCount s + stmtNodeCount t
  | .while _ s => 1 + stmtNodeCount s
  | _ => 1

theorem stmtNodeCount_pos (s : L.Stmt) : 1 ≤ stmtNodeCount s := by
  cases s <;> simp [stmtNodeCount] <;> omega

/-- Decidable certificate check for one function `(idx, fd)`:
    if `rank[idx] = r > 0`, then `r ≤ maxR` and every call in `fd.body` has `0 < rank[j] ≤ r - 1`;
    if `rank[idx] = 0`, then `stmtNodeCount fd.body < 2 ^ 30` (bounding CFG blocks `< 2 ^ 32`). -/
def fnDirectRankWf (fnTree : L.NTree) (rank : Array Nat) (maxR : Nat)
    (idx : Nat) (fd : L.FunDecl) : Bool :=
  let r := rank.getD idx 0
  if r == 0 then decide (stmtNodeCount fd.body < 2 ^ 30)
  else decide (r ≤ maxR) && stmtCallsBelow fnTree rank (r - 1) fd.body

/-- Program-wide certificate check that `rank` witnesses an acyclic bottom-DAG stratification
    of depth `≤ maxR` and bounded CFG size on all trampoline functions. -/
def directRankWf (p : L.Prog) (fnTree : L.NTree) (rank : Array Nat)
    (maxR : Nat := maxDirectRank) : Bool :=
  p.zipIdx.all fun ((_, fd), idx) => fnDirectRankWf fnTree rank maxR idx fd

/-- Collect call target indices (or `none` if an unknown function is called) from a statement. -/
private def stmtCallTargets (fnTree : L.NTree) : L.Stmt → Option (List Nat)
  | .seq s t => do return (← stmtCallTargets fnTree s) ++ (← stmtCallTargets fnTree t)
  | .ite _ s t => do return (← stmtCallTargets fnTree s) ++ (← stmtCallTargets fnTree t)
  | .while _ s => stmtCallTargets fnTree s
  | .call _ f _ => do return [← fnTree.find (L.nameCode f)]
  | _ => some []

/-- Compute a bottom-DAG direct-call rank assignment up to `maxR` rounds.
    Untrusted heuristic: soundness depends solely on the kernel-checked `directRankWf` predicate. -/
def computeDirectRank (p : L.Prog) (fnTree : L.NTree) (maxR : Nat := maxDirectRank) : Array Nat :=
  let targets : Array (Option (List Nat)) :=
    (p.map fun (_, fd) => stmtCallTargets fnTree fd.body).toArray
  let init : Array Nat := Array.replicate p.length 0
  (List.range maxR).foldl (fun rank roundIdx =>
    let r := roundIdx + 1
    Array.ofFn (n := p.length) fun i =>
      let cur := rank.getD i.val 0
      if cur != 0 then cur
      else
        match targets[i.val]? with
        | some (some cs) =>
          if cs.all (fun j => let rj := rank.getD j 0; decide (0 < rj ∧ rj < r)) then r else 0
        | _ => 0
  ) init

/-! ## Minimal CFG IR & lowering for trampoline functions -/

/-- Control-flow block inside an iterative trampoline function (`compileCfgFn`). -/
inductive CfgBlock where
  /-- Direct-only statement subtree compiled verbatim by `compileStmt`,
      jumping to `nextPC` on normal exit or `brkPC` on `.brk`. -/
  | atom (s : L.Stmt) (nextPC : Nat) (brkPC : Option Nat)
  /-- Conditional branch on `c`. -/
  | branch (c : L.Cond) (thenPC elsePC : Nat)
  /-- Split-`while` back-edge fuel tick: exhausts if `gFuel = 0`, else decrements `gFuel` and jumps to `hdrPC`. -/
  | whileTick (hdrPC : Nat)
  /-- Suspend current frame on a non-direct (trampoline) call to `calleeIdx` (with `calleeNLocals` locals),
      storing header + args at `memStack[gSP ..]`, setting `gAction := 1`, and jumping to spill epilogue. -/
  | call (calleeIdx calleeNLocals : Nat) (args : List L.Expr) (retPC : Nat)
  /-- Resume after a trampoline call: copy `gRes[0 ..]` into locals `xs` and jump to `nextPC`. -/
  | recv (xs : List L.Var) (nextPC : Nat)
  /-- Fallthrough function exit: zero all `gRes` slots and return (`gAction = 0`). -/
  | exit
  deriving Repr

/-- Lower statement `s` with normal continuation `nextPC` and optional break target `brkPC`,
    appending blocks to `blocks` and returning `(entryPC, blocks')`. -/
def lowerStmtToCfg (fnTree : L.NTree) (nlocalsArr directRank : Array Nat)
    (nextPC : Nat) (brkPC : Option Nat) (s : L.Stmt) (blocks : Array CfgBlock) :
    Nat × Array CfgBlock :=
  if stmtOnlyDirect fnTree directRank s then
    let pc := blocks.size
    (pc, blocks.push (.atom s nextPC brkPC))
  else
    match s with
    | .seq s1 s2 =>
      let (pc2, b1) := lowerStmtToCfg fnTree nlocalsArr directRank nextPC brkPC s2 blocks
      lowerStmtToCfg fnTree nlocalsArr directRank pc2 brkPC s1 b1
    | .ite c s1 s2 =>
      let (pc1, b1) := lowerStmtToCfg fnTree nlocalsArr directRank nextPC brkPC s1 blocks
      let (pc2, b2) := lowerStmtToCfg fnTree nlocalsArr directRank nextPC brkPC s2 b1
      let pc := b2.size
      (pc, b2.push (.branch c pc1 pc2))
    | .while c body =>
      let hdrPC := blocks.size
      let b0 := blocks.push .exit
      let tickPC := b0.size
      let b1 := b0.push (.whileTick hdrPC)
      let (bodyPC, b2) := lowerStmtToCfg fnTree nlocalsArr directRank tickPC (some nextPC) body b1
      let b3 := b2.setIfInBounds hdrPC (.branch c bodyPC nextPC)
      (hdrPC, b3)
    | .call xs f args =>
      match fnTree.find (L.nameCode f) with
      | some calleeIdx =>
        let retPC := blocks.size
        let b1 := blocks.push (.recv xs nextPC)
        let callPC := b1.size
        let calleeNLocals := nlocalsArr.getD calleeIdx 0
        (callPC, b1.push (.call calleeIdx calleeNLocals args retPC))
      | none =>
        let pc := blocks.size
        (pc, blocks.push (.atom (.call xs f args) nextPC brkPC))
    | other =>
      let pc := blocks.size
      (pc, blocks.push (.atom other nextPC brkPC))

/-- Lower a full L function body into `(entryPC, blocks)` with `blocks[0] = .exit`
    (so every `retPC` allocated by `.call` is guaranteed `≥ 1`, distinct from fresh entry `gCurPC = 0`). -/
def lowerFnToCfg (fnTree : L.NTree) (nlocalsArr directRank : Array Nat) (fd : L.FunDecl) :
    Nat × Array CfgBlock :=
  lowerStmtToCfg fnTree nlocalsArr directRank 0 none fd.body #[.exit]

theorem lowerStmtToCfg_size_le (fnTree : L.NTree) (nlocalsArr directRank : Array Nat) :
    ∀ (s : L.Stmt) (nextPC : Nat) (brkPC : Option Nat) (blocks : Array CfgBlock),
      (lowerStmtToCfg fnTree nlocalsArr directRank nextPC brkPC s blocks).2.size ≤
        blocks.size + 2 * stmtNodeCount s := by
  intro s
  induction s with
  | seq s1 s2 ih1 ih2 =>
    intro nextPC brkPC blocks
    unfold lowerStmtToCfg
    split
    · have := stmtNodeCount_pos (.seq s1 s2); simp; omega
    · simp only [stmtNodeCount]
      have h2 := ih2 nextPC brkPC blocks
      have h1 := ih1 (lowerStmtToCfg fnTree nlocalsArr directRank nextPC brkPC s2 blocks).1 brkPC
        (lowerStmtToCfg fnTree nlocalsArr directRank nextPC brkPC s2 blocks).2
      omega
  | ite c s1 s2 ih1 ih2 =>
    intro nextPC brkPC blocks
    unfold lowerStmtToCfg
    split
    · have := stmtNodeCount_pos (.ite c s1 s2); simp; omega
    · simp only [stmtNodeCount, Array.size_push]
      have h1 := ih1 nextPC brkPC blocks
      have h2 := ih2 nextPC brkPC (lowerStmtToCfg fnTree nlocalsArr directRank nextPC brkPC s1 blocks).2
      omega
  | «while» c body ih =>
    intro nextPC brkPC blocks
    unfold lowerStmtToCfg
    split
    · have := stmtNodeCount_pos (.while c body); simp; omega
    · simp only [stmtNodeCount, Array.size_setIfInBounds]
      have h := ih (blocks.push .exit).size (some nextPC) ((blocks.push .exit).push (.whileTick blocks.size))
      simp only [Array.size_push] at h ⊢
      omega
  | call xs f args =>
    intro nextPC brkPC blocks
    unfold lowerStmtToCfg
    split
    · simp [stmtNodeCount]
    · simp only [stmtNodeCount]
      cases fnTree.find (L.nameCode f) <;> simp
  | _ =>
    intro nextPC brkPC blocks
    unfold lowerStmtToCfg
    split <;> simp [stmtNodeCount]

theorem lowerFnToCfg_size_le (fnTree : L.NTree) (nlocalsArr directRank : Array Nat) (fd : L.FunDecl) :
    (lowerFnToCfg fnTree nlocalsArr directRank fd).2.size ≤ 1 + 2 * stmtNodeCount fd.body :=
  lowerStmtToCfg_size_le fnTree nlocalsArr directRank fd.body 0 none #[.exit]

/-! ## CFG → WebAssembly 3.0 code generation -/

/-- Load `count` locals `0 .. count - 1` from `memStack[gFP + 3 + k]`, using `fpBytesLoc` as scratch. -/
def emitLoadLocals (Lyt : WasmLayout) (fpBytesLoc count : Nat) : List Instr :=
  if count == 0 then []
  else
    [.global_get Lyt.gFP, .i64_const 3, .i64_shl, .local_set fpBytesLoc] ++
    (List.range count).flatMap fun k =>
      [ .local_get fpBytesLoc,
        .i64_load { align := 3, memIdx := Lyt.memStack, offset := 8 * (3 + k) },
        .local_set k ]

/-- Spill `count` locals `0 .. count - 1` into `memStack[gFP + 3 + k]`, using `fpBytesLoc` as scratch. -/
def emitSpillLocals (Lyt : WasmLayout) (fpBytesLoc count : Nat) : List Instr :=
  if count == 0 then []
  else
    [.global_get Lyt.gFP, .i64_const 3, .i64_shl, .local_set fpBytesLoc] ++
    (List.range count).flatMap fun k =>
      [ .local_get fpBytesLoc, .local_get k,
        .i64_store { align := 3, memIdx := Lyt.memStack, offset := 8 * (3 + k) } ]

/-- Compile one `CfgBlock` at dispatch-tree nesting depth `depth`.
    Inside the dispatch loop, `br (depth + 1)` exits `block $callExit` to the shared spill epilogue,
    while normal completion falls through to the single `br 0` at the end of `loop $dispatch`. -/
def compileCfgBlock (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree)
    (selfIdx sBase : Nat) (depth : Nat) : CfgBlock → List Instr
  | .atom s nextPC none =>
    let pcLoc := sBase + 6
    compileStmt tab Lyt fnTree sBase none s ++
    [.i64_const (UInt64.ofNat nextPC), .local_set pcLoc]
  | .atom s nextPC (some bpc) =>
    let pcLoc := sBase + 6
    [ .block .empty [
        .block .empty (
          compileStmt tab Lyt fnTree sBase (some 0) s ++
          [.i64_const (UInt64.ofNat nextPC), .local_set pcLoc, .br 1]
        ),
        .i64_const (UInt64.ofNat bpc), .local_set pcLoc
      ] ]
  | .branch c thenPC elsePC =>
    let pcLoc := sBase + 6
    compileCond tab Lyt c ++
    [ .if_ .empty
        [.i64_const (UInt64.ofNat thenPC), .local_set pcLoc]
        [.i64_const (UInt64.ofNat elsePC), .local_set pcLoc] ]
  | .whileTick hdrPC =>
    let pcLoc := sBase + 6
    [ .global_get Lyt.gFuel, .i64_eqz,
      .if_ .empty [.i32_const 1, .global_set Lyt.gStatus, .ret] [],
      .global_get Lyt.gFuel, .i64_const 1, .i64_sub, .global_set Lyt.gFuel,
      .i64_const (UInt64.ofNat hdrPC), .local_set pcLoc ]
  | .call calleeIdx calleeNLocals args retPC =>
    [ .global_get Lyt.gSP, .i64_const (UInt64.ofNat (3 + calleeNLocals)), .i64_add,
      .call Lyt.fnStackGrow,
      .global_get Lyt.gStatus, .if_ .empty [.ret] [] ] ++
    (args.zipIdx.flatMap fun (e, k) =>
      [.global_get Lyt.gSP, .i64_const 3, .i64_shl] ++
      compileExpr tab Lyt e ++
      [.i64_store { align := 3, memIdx := Lyt.memStack, offset := 8 * (3 + k) }]) ++
    [ .global_get Lyt.gFuel, .i64_eqz,
      .if_ .empty [.i32_const 1, .global_set Lyt.gStatus, .ret] [],
      .global_get Lyt.gFuel, .i64_const 1, .i64_sub, .global_set Lyt.gFuel,
      .global_get Lyt.gSP, .i64_const 3, .i64_shl, .local_tee sBase,
      .i64_const (UInt64.ofNat selfIdx),
      .i64_store { align := 3, memIdx := Lyt.memStack, offset := 0 },
      .local_get sBase, .i64_const (UInt64.ofNat retPC),
      .i64_store { align := 3, memIdx := Lyt.memStack, offset := 8 },
      .local_get sBase, .global_get Lyt.gFP,
      .i64_store { align := 3, memIdx := Lyt.memStack, offset := 16 },
      .i64_const (UInt64.ofNat calleeIdx), .global_set Lyt.gCurFn,
      .i64_const 0, .global_set Lyt.gCurPC,
      .i64_const 1, .global_set Lyt.gAction,
      .i64_const (UInt64.ofNat (3 + calleeNLocals)), .local_set sBase,
      .br (depth + 1) ]
  | .recv xs nextPC =>
    let pcLoc := sBase + 6
    (xs.zipIdx.flatMap fun (x, i) =>
      if i < Lyt.nres then [.global_get (Lyt.gRes i), .local_set x]
      else [.i64_const 0, .local_set x]) ++
    [.i64_const (UInt64.ofNat nextPC), .local_set pcLoc]
  | .exit =>
    zeroResFrom Lyt 0 ++ [.ret]

/-- Balanced binary `if` dispatch tree over `blocks[lo .. hi)` with nesting depth `≤ ⌈log₂ (hi - lo)⌉`. -/
def compileCfgDispatch (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree)
    (selfIdx sBase : Nat) (blocks : Array CfgBlock) (lo hi depth : Nat) : List Instr :=
  if h : hi - lo ≤ 1 then
    match blocks[lo]? with
    | some blk => compileCfgBlock tab Lyt fnTree selfIdx sBase depth blk
    | none => [.unreachable]
  else
    let mid := lo + (hi - lo) / 2
    let pcLoc := sBase + 6
    [ .local_get pcLoc, .i64_const (UInt64.ofNat mid), .i64_lt_u,
      .if_ .empty
        (compileCfgDispatch tab Lyt fnTree selfIdx sBase blocks lo mid (depth + 1))
        (compileCfgDispatch tab Lyt fnTree selfIdx sBase blocks mid hi (depth + 1)) ]
termination_by hi - lo
decreasing_by all_goals omega

/-- Compile a non-direct L function into an iterative trampoline CFG step function (`() -> ()`). -/
def compileCfgFn (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree)
    (nlocalsArr directRank : Array Nat) (selfIdx : Nat) (fd : L.FunDecl) : Func :=
  let (entryPC, blocks) := lowerFnToCfg fnTree nlocalsArr directRank fd
  let sBase := fd.nlocals
  let pcLoc := sBase + 6
  { typeIdx := Lyt.tyVoid 0
    locals := [(fd.nlocals + 7, .i64)]
    body :=
      [ .global_get Lyt.gCurPC, .i64_eqz,
        .if_ .empty
          (emitLoadLocals Lyt sBase fd.nparams ++ [.i64_const (UInt64.ofNat entryPC), .local_set pcLoc])
          (emitLoadLocals Lyt sBase fd.nlocals ++ [.global_get Lyt.gCurPC, .local_set pcLoc]),
        .block .empty [
          .loop .empty (
            compileCfgDispatch tab Lyt fnTree selfIdx sBase blocks 0 blocks.size 0 ++
            [.br 0]
          )
        ] ] ++
      -- Shared spill epilogue (reached only via `br (depth + 1)` from `CfgBlock.call` with `sBase = 3 + calleeNLocals`)
      emitSpillLocals Lyt (sBase + 1) fd.nlocals ++
      [ .global_get Lyt.gSP, .local_tee (sBase + 1),
        .global_set Lyt.gFP,
        .local_get (sBase + 1), .local_get sBase, .i64_add,
        .global_set Lyt.gSP ] }

/-- Compile one L function: direct native Wasm function if `directRank[idx] > 0`,
    otherwise iterative trampoline CFG function. -/
def compileOneFn (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree)
    (nlocalsArr directRank : Array Nat) (idx : Nat) (fd : L.FunDecl) : Func :=
  if 0 < directRank.getD idx 0 then
    compileFn tab Lyt fnTree fd
  else
    compileCfgFn tab Lyt fnTree nlocalsArr directRank idx fd

/-- Compile all functions of an L program using bottom-DAG stratification `directRank`. -/
def compileProgFnsIter (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree)
    (nlocalsArr directRank : Array Nat) (p : L.Prog) : List Func :=
  p.zipIdx.map fun ((_, fd), idx) => compileOneFn tab Lyt fnTree nlocalsArr directRank idx fd

theorem compileProgFnsIter_length (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree)
    (nlocalsArr directRank : Array Nat) (p : L.Prog) :
    (compileProgFnsIter tab Lyt fnTree nlocalsArr directRank p).length = p.length := by
  simp [compileProgFnsIter]

theorem compileProgFnsIter_getElem? (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree)
    (nlocalsArr directRank : Array Nat) (p : L.Prog) (i : Nat) :
    (compileProgFnsIter tab Lyt fnTree nlocalsArr directRank p)[i]? =
      (p[i]?).map (fun (_, fd) => compileOneFn tab Lyt fnTree nlocalsArr directRank i fd) := by
  simp only [compileProgFnsIter, List.getElem?_map, List.getElem?_zipIdx]
  cases p[i]? <;> simp

end ConAguaWasm.Compiler
