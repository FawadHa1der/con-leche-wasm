import ConAguaWasm.Wasm.Semantics

/-!
# WebAssembly 3.0 Static Type Validator (`ConAguaWasm.Wasm.Validate`)

Clean, auditable implementation of the WebAssembly 3.0 Core validation algorithm
(supporting `memory32`, `memory64`, and `multi-memory`) over `ConAguaWasm.Wasm.Module`:

- **Limits validation**: `min ≤ maxPagesOf is64` and `max.all (fun mx => min ≤ mx ∧ mx ≤ maxPagesOf is64)`.
- **Globals validation**: initializer value type matches declared `Global.ty`.
- **Exports validation**: unique export names and in-bounds function / memory / global indices.
- **Data segments validation**: in-bounds `memIdx`, `DataSeg.is64 == mem.is64`, and 32-bit offset
  bound for `memory32`.
- **Function & instruction validation**: standard Wasm 3.0 operand-stack type checker with
  polymorphic unreachable stacks (`unreachable`, `br`, `ret`), block/loop/if label stacks,
  local/global index & mutability checks, function call signature matching, natural alignment
  bounds (`2^align ≤ width/8`), and `memory64` (`i64`) vs `memory32` (`i32`) addressing checks.
-/

namespace ConAguaWasm.Wasm

/-- Address/index value type of a linear memory (`i64` for `memory64`, `i32` for `memory32`). -/
def memAddrType (is64 : Bool) : ValType :=
  if is64 then .i64 else .i32

/-- Static validation context for checking a function body. -/
structure ValidCtx where
  types : Array FuncType := #[]
  funcTypes : Array FuncType
  tables : Array Limits := #[]
  mems : Array Limits
  globals : Array Global
  locals : Array ValType
  results : List ValType
  labels : List (List ValType)

/-- Operand stack state during Wasm 3.0 validation (top of stack at head of `vals`).
    When `poly = true`, the current control frame is unreachable (stack-polymorphic bottom). -/
structure StackState where
  vals : List ValType
  poly : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Push a single value type onto the operand stack. -/
def StackState.push (t : ValType) (s : StackState) : StackState :=
  { s with vals := t :: s.vals }

/-- Push a list of value types (in bottom-to-top Wasm order) onto the operand stack. -/
def StackState.pushAll (ts : List ValType) (s : StackState) : StackState :=
  { s with vals := ts.reverse ++ s.vals }

/-- Pop a single value of expected type `t` from the operand stack. -/
def StackState.pop (t : ValType) (s : StackState) : Option StackState :=
  match s.vals with
  | v :: vs => if v == t then some { s with vals := vs } else none
  | [] => if s.poly then some s else none

/-- Pop one value of any type (`drop`). -/
def StackState.popAny (s : StackState) : Option StackState :=
  match s.vals with
  | _ :: vs => some { s with vals := vs }
  | [] => if s.poly then some s else none

/-- Pop a list of expected types (given in top-to-bottom order). -/
def StackState.popRev : List ValType → StackState → Option StackState
  | [], s => some s
  | t :: ts, s =>
    match s.pop t with
    | some s' => StackState.popRev ts s'
    | none => none

/-- Pop a list of expected types (given in bottom-to-top Wasm order, e.g. `FuncType.params`). -/
def StackState.popAll (ts : List ValType) (s : StackState) : Option StackState :=
  StackState.popRev ts.reverse s

/-- Verify that the stack at the end of a block/function matches `expected` exactly. -/
def StackState.checkEnd (expected : List ValType) (s : StackState) : Bool :=
  match s.popAll expected with
  | some s' => s'.vals.isEmpty
  | none => false

/-- Validate a `MemArg` for a load/store with maximum `log2` natural alignment `maxAlign`,
    returning the required address type (`i64` for `memory64`, `i32` for `memory32`). -/
def validateMemArg (ctx : ValidCtx) (maxAlign : Nat) (m : MemArg) : Option ValType :=
  match ctx.mems[m.memIdx]? with
  | none => none
  | some lim =>
    let offOk := if lim.is64 then decide (m.offset < 2 ^ 64) else decide (m.offset < 2 ^ 32)
    if m.align ≤ maxAlign && offOk then
      some (memAddrType lim.is64)
    else
      none

mutual

/-- Validate a single WebAssembly 3.0 instruction under `ctx`, updating the operand stack. -/
def validateInstr (ctx : ValidCtx) (instr : Instr) (s : StackState) : Option StackState :=
  match instr with
  | .unreachable => some { vals := [], poly := true }
  | .nop => some s
  | .block bt body =>
    let res := bt.results
    let bodyCtx := { ctx with labels := res :: ctx.labels }
    match validateInstrs bodyCtx body { vals := [], poly := false } with
    | some sEnd =>
      if sEnd.checkEnd res then some (s.pushAll res) else none
    | none => none
  | .loop bt body =>
    let res := bt.results
    -- Loop label carries loop parameter types (`[]` for `BlockType.empty`/`val`).
    let bodyCtx := { ctx with labels := [] :: ctx.labels }
    match validateInstrs bodyCtx body { vals := [], poly := false } with
    | some sEnd =>
      if sEnd.checkEnd res then some (s.pushAll res) else none
    | none => none
  | .if_ bt thn els =>
    match s.pop .i32 with
    | none => none
    | some s1 =>
      let res := bt.results
      let bodyCtx := { ctx with labels := res :: ctx.labels }
      match validateInstrs bodyCtx thn { vals := [], poly := false },
            validateInstrs bodyCtx els { vals := [], poly := false } with
      | some sT, some sE =>
        if sT.checkEnd res && sE.checkEnd res then some (s1.pushAll res) else none
      | _, _ => none
  | .br l =>
    match ctx.labels[l]? with
    | none => none
    | some lts =>
      match s.popAll lts with
      | some _ => some { vals := [], poly := true }
      | none => none
  | .br_if l =>
    match ctx.labels[l]? with
    | none => none
    | some lts =>
      match s.pop .i32 with
      | none => none
      | some s1 =>
        match s1.popAll lts with
        | some s2 => some (s2.pushAll lts)
        | none => none
  | .ret =>
    match s.popAll ctx.results with
    | some _ => some { vals := [], poly := true }
    | none => none
  | .call fnIdx =>
    match ctx.funcTypes[fnIdx]? with
    | none => none
    | some ft =>
      match s.popAll ft.params with
      | some s1 => some (s1.pushAll ft.results)
      | none => none
  | .call_indirect typeIdx tableIdx =>
    match ctx.tables[tableIdx]? with
    | none => none
    | some lim =>
      match ctx.types[typeIdx]? with
      | none => none
      | some ft =>
        match s.pop (memAddrType lim.is64) with
        | none => none
        | some s0 =>
          match s0.popAll ft.params with
          | some s1 => some (s1.pushAll ft.results)
          | none => none
  | .drop => s.popAny
  | .local_get idx =>
    match ctx.locals[idx]? with
    | some t => some (s.push t)
    | none => none
  | .local_set idx =>
    match ctx.locals[idx]? with
    | some t => s.pop t
    | none => none
  | .local_tee idx =>
    match ctx.locals[idx]? with
    | some t =>
      match s.pop t with
      | some s1 => some (s1.push t)
      | none => none
    | none => none
  | .global_get idx =>
    match ctx.globals[idx]? with
    | some g => some (s.push g.ty)
    | none => none
  | .global_set idx =>
    match ctx.globals[idx]? with
    | some g => if g.mutable then s.pop g.ty else none
    | none => none
  | .i64_load m =>
    match validateMemArg ctx 3 m with
    | some addrTy => (s.pop addrTy).map (·.push .i64)
    | none => none
  | .i32_load8_u m =>
    match validateMemArg ctx 0 m with
    | some addrTy => (s.pop addrTy).map (·.push .i32)
    | none => none
  | .i64_load8_u m =>
    match validateMemArg ctx 0 m with
    | some addrTy => (s.pop addrTy).map (·.push .i64)
    | none => none
  | .i64_load32_u m =>
    match validateMemArg ctx 2 m with
    | some addrTy => (s.pop addrTy).map (·.push .i64)
    | none => none
  | .i64_store m =>
    match validateMemArg ctx 3 m with
    | some addrTy => (s.pop .i64).bind (·.pop addrTy)
    | none => none
  | .i32_store8 m =>
    match validateMemArg ctx 0 m with
    | some addrTy => (s.pop .i32).bind (·.pop addrTy)
    | none => none
  | .i64_store8 m =>
    match validateMemArg ctx 0 m with
    | some addrTy => (s.pop .i64).bind (·.pop addrTy)
    | none => none
  | .i64_store32 m =>
    match validateMemArg ctx 2 m with
    | some addrTy => (s.pop .i64).bind (·.pop addrTy)
    | none => none
  | .memory_size memIdx =>
    match ctx.mems[memIdx]? with
    | some lim => some (s.push (memAddrType lim.is64))
    | none => none
  | .memory_grow memIdx =>
    match ctx.mems[memIdx]? with
    | some lim =>
      let addrTy := memAddrType lim.is64
      (s.pop addrTy).map (·.push addrTy)
    | none => none
  | .i32_const _ => some (s.push .i32)
  | .i64_const _ => some (s.push .i64)
  | .i32_eqz => (s.pop .i32).map (·.push .i32)
  | .i32_eq | .i32_ne | .i32_lt_u | .i32_gt_u | .i32_le_u | .i32_ge_u
  | .i32_add | .i32_sub | .i32_mul | .i32_and | .i32_or | .i32_shl | .i32_shr_u =>
    ((s.pop .i32).bind (·.pop .i32)).map (·.push .i32)
  | .i64_eqz => (s.pop .i64).map (·.push .i32)
  | .i64_eq | .i64_ne | .i64_lt_s | .i64_lt_u | .i64_gt_s | .i64_gt_u
  | .i64_le_s | .i64_le_u | .i64_ge_s | .i64_ge_u =>
    ((s.pop .i64).bind (·.pop .i64)).map (·.push .i32)
  | .i64_add | .i64_sub | .i64_mul | .i64_and | .i64_or | .i64_xor | .i64_shl | .i64_shr_u =>
    ((s.pop .i64).bind (·.pop .i64)).map (·.push .i64)
  | .i32_wrap_i64 => (s.pop .i64).map (·.push .i32)
  | .i64_extend_i32_u => (s.pop .i32).map (·.push .i64)

/-- Validate a sequence of WebAssembly 3.0 instructions left-to-right. -/
def validateInstrs (ctx : ValidCtx) (instrs : List Instr) (s : StackState) : Option StackState :=
  match instrs with
  | [] => some s
  | i :: is =>
    match validateInstr ctx i s with
    | some s' => validateInstrs ctx is s'
    | none => none

end

/-- Validate linear memory limits (`min ≤ max ≤ maxPagesOf is64`). -/
def validateLimits (lim : Limits) : Bool :=
  let cap := maxPagesOf lim.is64
  decide (lim.min ≤ cap) &&
  match lim.max with
  | none => true
  | some mx => decide (lim.min ≤ mx) && decide (mx ≤ cap)

/-- Validate `funcref` table limits (`!is64`, `min ≤ max < 2^32`). -/
def validateTableLimits (lim : Limits) : Bool :=
  !lim.is64 && decide (lim.min < 2 ^ 32) &&
  match lim.max with
  | none => true
  | some mx => decide (lim.min ≤ mx) && decide (mx < 2 ^ 32)

/-- Validate a global definition (initializer value type matches declared type). -/
def validateGlobal (g : Global) : Bool :=
  g.init.ty == g.ty

/-- Validate a module export entry against section counts. -/
def validateExport (nFuncs nTables nMems nGlobs : Nat) (e : Export) : Bool :=
  match e.desc with
  | .func i => decide (i < nFuncs)
  | .table i => decide (i < nTables)
  | .mem i => decide (i < nMems)
  | .glob i => decide (i < nGlobs)

/-- Check that a list of export names has no duplicates. -/
def exportNamesUnique : List String → Bool
  | [] => true
  | n :: ns => !ns.contains n && exportNamesUnique ns

/-- Validate an active element segment against declared tables and functions. -/
def validateElemSeg (nTables nFuncs : Nat) (e : ElemSeg) : Bool :=
  decide (e.tableIdx < nTables) &&
  e.funcs.all (fun fnIdx => decide (fnIdx < nFuncs))

/-- Validate an active data segment against the declared memories. -/
def validateDataSeg (mems : Array Limits) (d : DataSeg) : Bool :=
  match mems[d.memIdx]? with
  | none => false
  | some lim =>
    (d.is64 == lim.is64) &&
    (if d.is64 then true else decide (d.offset.toNat < 2 ^ 32))

/-- Resolve the `FuncType` array for all functions in `mod`, returning `none` if any `typeIdx` is OOB. -/
def resolveFuncTypes (types : Array FuncType) (funcs : List Func) : Option (Array FuncType) :=
  funcs.foldlM (init := #[]) fun acc f =>
    match types[f.typeIdx]? with
    | some ft => some (acc.push ft)
    | none => none

/-- Validate a single function definition under the module's resolved tables. -/
def validateFunc (types funcTypes : Array FuncType) (tables mems : Array Limits) (globals : Array Global)
    (f : Func) : Bool :=
  match types[f.typeIdx]? with
  | none => false
  | some ft =>
    let ctx : ValidCtx := {
      types := types
      funcTypes := funcTypes
      tables := tables
      mems := mems
      globals := globals
      locals := (ft.params ++ f.flatLocals).toArray
      results := ft.results
      labels := [ft.results]
    }
    match validateInstrs ctx f.body { vals := [], poly := false } with
    | some sEnd => sEnd.checkEnd ft.results
    | none => false

/-- Complete static WebAssembly 3.0 (`memory32` + `memory64` + `multi-memory`) module validator. -/
def validateModule (mod : Module) : Bool :=
  let types := mod.types.toArray
  let tables := mod.tables.toArray
  let mems := mod.mems.toArray
  let globals := mod.globals.toArray
  let nFuncs := mod.funcs.length
  let nTables := mod.tables.length
  let nMems := mod.mems.length
  let nGlobs := mod.globals.length
  match resolveFuncTypes types mod.funcs with
  | none => false
  | some funcTypes =>
    mod.tables.all validateTableLimits &&
    mod.mems.all validateLimits &&
    mod.globals.all validateGlobal &&
    mod.exports.all (validateExport nFuncs nTables nMems nGlobs) &&
    exportNamesUnique (mod.exports.map (·.name)) &&
    mod.elems.all (validateElemSeg nTables nFuncs) &&
    mod.data.all (validateDataSeg mems) &&
    mod.funcs.all (validateFunc types funcTypes tables mems globals)

/-! ## Composition lemmas for `validateInstrs` -/

theorem validateInstrs_nil (ctx : ValidCtx) (s : StackState) :
    validateInstrs ctx [] s = some s := rfl

theorem validateInstrs_cons (ctx : ValidCtx) (i : Instr) (is : List Instr) (s : StackState) :
    validateInstrs ctx (i :: is) s =
      match validateInstr ctx i s with
      | some s' => validateInstrs ctx is s'
      | none => none := rfl

theorem validateInstrs_append (ctx : ValidCtx) (xs ys : List Instr) (s : StackState) :
    validateInstrs ctx (xs ++ ys) s =
      match validateInstrs ctx xs s with
      | some s' => validateInstrs ctx ys s'
      | none => none := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, validateInstrs_cons]
    cases validateInstr ctx x s with
    | none => rfl
    | some s' => exact ih s'

theorem validateInstrs_singleton (ctx : ValidCtx) (i : Instr) (s : StackState) :
    validateInstrs ctx [i] s = validateInstr ctx i s := by
  simp only [validateInstrs_cons, validateInstrs_nil]
  cases validateInstr ctx i s <;> rfl

theorem StackState.popAll_append (xs ys : List ValType) (s : StackState) :
    s.popAll (xs ++ ys) = (s.popAll ys).bind (·.popAll xs) := by
  unfold StackState.popAll
  rw [List.reverse_append]
  induction ys.reverse generalizing s with
  | nil => rfl
  | cons y yr ih =>
    simp only [List.cons_append, StackState.popRev]
    cases s.pop y with
    | none => rfl
    | some s' => exact ih s'

theorem StackState.popRev_replicate_i64 (n : Nat) (ts : List ValType) (p : Bool) :
    StackState.popRev (List.replicate n .i64) { vals := List.replicate n .i64 ++ ts, poly := p } =
      some { vals := ts, poly := p } := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, StackState.popRev, StackState.pop, beq_self_eq_true, ↓reduceIte]
    exact ih

theorem StackState.popAll_replicate_i64 (n : Nat) (ts : List ValType) (p : Bool) :
    StackState.popAll (List.replicate n .i64) { vals := List.replicate n .i64 ++ ts, poly := p } =
      some { vals := ts, poly := p } := by
  unfold StackState.popAll
  rw [List.reverse_replicate]
  exact StackState.popRev_replicate_i64 n ts p

theorem resolveFuncTypes_map (types : Array FuncType) (funcs : List Func)
    (h : ∀ f ∈ funcs, f.typeIdx < types.size) :
    resolveFuncTypes types funcs = some (funcs.map (fun f => types[f.typeIdx]!)).toArray := by
  unfold resolveFuncTypes
  suffices ∀ (acc : Array FuncType) (fs : List Func), (∀ f ∈ fs, f.typeIdx < types.size) →
      fs.foldlM (init := acc) (fun a f => match types[f.typeIdx]? with | some ft => some (a.push ft) | none => none) =
      some (acc ++ (fs.map fun f => types[f.typeIdx]!).toArray) by
    simpa using this #[] funcs h
  intro acc fs
  induction fs generalizing acc with
  | nil => intro _; simp
  | cons f fs ih =>
    intro hfs
    have hf : f.typeIdx < types.size := hfs f List.mem_cons_self
    simp only [List.foldlM_cons, Array.getElem?_eq_getElem hf]
    change fs.foldlM _ (acc.push types[f.typeIdx]) = _
    rw [ih (acc.push types[f.typeIdx]) (fun x hx => hfs x (List.mem_cons_of_mem _ hx))]
    congr 1
    apply Array.ext'
    simp [Array.toList_append, (getElem!_pos types f.typeIdx hf).symm]

end ConAguaWasm.Wasm
