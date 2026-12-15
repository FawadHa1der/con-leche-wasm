import Lean
import ConAguaWasm.Bridge.WfSplit
import ConAguaWasm.Compiler.Driver

/-!
# Kernel-Checked Elaborators for `checker.wasm` (`ConAguaWasm.Bridge.Meta`)

Provides trusted-nothing meta commands that evaluate literals and construct pure
kernel-checked proof terms (ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms):
- `fn_idx_tree name : prog`
- `param_arity_lit name : prog`
- `layout_lit name : tab prog cfg`
- `wasm_wf_part name : tab fnTree arity prog lo hi`
- `include_wasm_file name : "path" helperCount cuts...`
- `wasm_code_part name partIdx : tab lyt fnTree prog lo hi batch`

Every generated theorem is submitted to Lean's kernel via `addDecl (.thmDecl ...)`
using only `Eq.refl` and pure structural combinators.
-/

namespace ConAguaWasm.Bridge

open Lean Elab Command Meta
open ConAguaWasm.Wasm ConAguaWasm.Compiler

/-! ## Expression constructors (matching `ConAgua.L.Lits`) -/

def ntreeToExpr : L.NTree → Lean.Expr
  | .leaf => mkConst ``L.NTree.leaf
  | .node l k v r => mkApp4 (mkConst ``L.NTree.node) (ntreeToExpr l) (mkNatLit k) (mkNatLit v) (ntreeToExpr r)

/-- Exact mirror of `ConAgua.L.bytesToExpr` (256-byte chunks inside `List.flatten`,
    balanced `++` above 512 chunks) so `checkerWasm.rom = checkerTab.rom` is structural `rfl`. -/
partial def bytesToExpr (bs : Array UInt8) : Lean.Expr :=
  let ty := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
  let k := 256
  let n := (bs.size + k - 1) / k
  if n ≤ 512 then
    let chunks := (List.range n).map fun i => toExpr (bs.extract (i * k) ((i + 1) * k)).toList
    mkApp2 (mkConst ``List.flatten [0]) (mkConst ``UInt8)
      (chunks.foldr (fun c acc => mkApp3 (mkConst ``List.cons [0]) ty c acc) (mkApp (mkConst ``List.nil [0]) ty))
  else
    let h := (n + 1) / 2 * k
    mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) ty ty ty
      (mkApp2 (mkConst ``instHAppendOfAppend [0]) ty (mkApp (mkConst ``List.instAppend [0]) (mkConst ``UInt8)))
      (bytesToExpr (bs.extract 0 h)) (bytesToExpr (bs.extract h bs.size))

/-- Structural length proof for `bytesToExpr bs` with O(1) kernel recursion depth (≤ 256). -/
partial def bytesLenPf (bs : Array UInt8) : Lean.Expr :=
  let bytesTy := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
  let natTy := mkConst ``Nat
  let k := 256
  let n := (bs.size + k - 1) / k
  if n ≤ 512 then
    let chunks := (List.range n).map fun i =>
      let sl := bs.extract (i * k) ((i + 1) * k)
      (toExpr sl.toList, sl.size)
    let (pf, _, _) := chunks.foldr
      (fun (ce, clen) (accPf, accList, accLen) =>
        let pfChunk := mkApp2 (mkConst ``Eq.refl [1]) natTy (mkNatLit clen)
        let pf' := mkAppN (mkConst ``list_length_flatten_cons_of)
          #[mkConst ``UInt8, ce, accList, mkNatLit clen, mkNatLit accLen, pfChunk, accPf]
        let list' := mkApp3 (mkConst ``List.cons [0]) bytesTy ce accList
        (pf', list', clen + accLen))
      (mkApp (mkConst ``list_length_flatten_nil) (mkConst ``UInt8),
       mkApp (mkConst ``List.nil [0]) bytesTy, 0)
    pf
  else
    let h := (n + 1) / 2 * k
    let lhsBs := bs.extract 0 h
    let rhsBs := bs.extract h bs.size
    mkAppN (mkConst ``list_length_append_of)
      #[mkConst ``UInt8, bytesToExpr lhsBs, bytesToExpr rhsBs,
        mkNatLit lhsBs.size, mkNatLit rhsBs.size, bytesLenPf lhsBs, bytesLenPf rhsBs]

def natListToExpr (l : List Nat) : Lean.Expr :=
  let ty := mkConst ``Nat
  l.foldr (fun n acc => mkApp3 (mkConst ``List.cons [0]) ty (mkNatLit n) acc) (mkApp (mkConst ``List.nil [0]) ty)

def natArrayToExpr (a : Array Nat) : Lean.Expr :=
  mkApp2 (mkConst ``Array.mk [0]) (mkConst ``Nat) (natListToExpr a.toList)

def layoutToExpr (lyt : WasmLayout) : Lean.Expr :=
  mkAppN (mkConst ``WasmLayout.mk)
    #[mkNatLit lyt.nb, mkNatLit lyt.nw, mkNatLit lyt.nres, mkNatLit lyt.ng,
      mkNatLit lyt.romLen, mkNatLit lyt.nFns, mkNatLit lyt.maxParams,
      mkNatLit lyt.maxLocals, natListToExpr lyt.frozenW]

partial def listElems (e : Lean.Expr) (acc : Array Lean.Expr := #[]) : MetaM (Array Lean.Expr) := do
  let e ← whnfD e
  if e.isAppOfArity ``List.cons 3 then listElems e.appArg! (acc.push e.appFn!.appArg!)
  else if e.isAppOfArity ``List.nil 1 then return acc
  else throwError "not a list literal (after whnf): {e}"

def addThm (n : Name) (ty pf : Lean.Expr) : MetaM Unit :=
  addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := pf })

def addSafeDef (n : Name) (ty val : Lean.Expr) (compile : Bool := true) : MetaM Unit := do
  let decl := Declaration.defnDecl (mkDefinitionValEx n [] ty val .abbrev .safe [])
  if compile then addAndCompile decl else addDecl decl

/-! ## Meta-only evaluators (used solely to guess literals; kernel checks every equation) -/

unsafe def evalOptNTreeU (e : Lean.Expr) : MetaM (Option L.NTree) :=
  evalExpr (Option L.NTree) (mkApp (mkConst ``Option [0]) (mkConst ``L.NTree)) e
@[implemented_by evalOptNTreeU] opaque evalOptNTree (e : Lean.Expr) : MetaM (Option L.NTree)

unsafe def evalNatArrayU (e : Lean.Expr) : MetaM (Array Nat) :=
  evalExpr (Array Nat) (mkApp (mkConst ``Array [0]) (mkConst ``Nat)) e
@[implemented_by evalNatArrayU] opaque evalNatArray (e : Lean.Expr) : MetaM (Array Nat)

unsafe def evalLayoutU (e : Lean.Expr) : MetaM WasmLayout :=
  evalExpr WasmLayout (mkConst ``WasmLayout) e
@[implemented_by evalLayoutU] opaque evalLayout (e : Lean.Expr) : MetaM WasmLayout

unsafe def evalNatListU (e : Lean.Expr) : MetaM (List Nat) :=
  evalExpr (List Nat) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) e
@[implemented_by evalNatListU] opaque evalNatList (e : Lean.Expr) : MetaM (List Nat)

/-! ## `fn_idx_tree`, `param_arity_lit`, `nlocals_lit`, `direct_rank_lit`, `layout_lit` -/

syntax (name := fnIdxTreeCmd) "fn_idx_tree " ident " : " term:max : command

@[command_elab fnIdxTreeCmd] def elabFnIdxTree : CommandElab := fun stx => do
  let `(fn_idx_tree $n:ident : $progS) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 200000, maxHeartbeats := 0 }) do
    let pE ← Term.elabTermEnsuringType progS (mkConst ``L.Prog)
    Term.synthesizeSyntheticMVarsNoPostponing
    let pE ← instantiateMVars pE
    let lhs := mkApp (mkConst ``fnIdxTree) pE
    let some t ← evalOptNTree lhs | throwError "fn_idx_tree: duplicate function names in program"
    let treeTy := mkConst ``L.NTree
    let optTreeTy := mkApp (mkConst ``Option [0]) treeTy
    addSafeDef name treeTy (ntreeToExpr t) true
    let rhs := mkApp2 (mkConst ``Option.some [0]) treeTy (mkConst name)
    addThm (name.appendAfter "_eq") (mkApp3 (mkConst ``Eq [1]) optTreeTy lhs rhs)
      (mkApp2 (mkConst ``Eq.refl [1]) optTreeTy rhs)

syntax (name := paramArityLitCmd) "param_arity_lit " ident " : " term:max : command

@[command_elab paramArityLitCmd] def elabParamArityLit : CommandElab := fun stx => do
  let `(param_arity_lit $n:ident : $progS) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 200000, maxHeartbeats := 0 }) do
    let pE ← Term.elabTermEnsuringType progS (mkConst ``L.Prog)
    Term.synthesizeSyntheticMVarsNoPostponing
    let pE ← instantiateMVars pE
    let lhs := mkApp (mkConst ``progParamArity) pE
    let arr ← evalNatArray lhs
    let arrTy := mkApp (mkConst ``Array [0]) (mkConst ``Nat)
    addSafeDef name arrTy (natArrayToExpr arr) true
    addThm (name.appendAfter "_eq") (mkApp3 (mkConst ``Eq [1]) arrTy lhs (mkConst name))
      (mkApp2 (mkConst ``Eq.refl [1]) arrTy (mkConst name))

syntax (name := nlocalsLitCmd) "nlocals_lit " ident " : " term:max : command

@[command_elab nlocalsLitCmd] def elabNLocalsLit : CommandElab := fun stx => do
  let `(nlocals_lit $n:ident : $progS) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 200000, maxHeartbeats := 0 }) do
    let pE ← Term.elabTermEnsuringType progS (mkConst ``L.Prog)
    Term.synthesizeSyntheticMVarsNoPostponing
    let pE ← instantiateMVars pE
    let lhs := mkApp (mkConst ``progNLocals) pE
    let arr ← evalNatArray lhs
    let arrTy := mkApp (mkConst ``Array [0]) (mkConst ``Nat)
    addSafeDef name arrTy (natArrayToExpr arr) true
    addThm (name.appendAfter "_eq") (mkApp3 (mkConst ``Eq [1]) arrTy lhs (mkConst name))
      (mkApp2 (mkConst ``Eq.refl [1]) arrTy (mkConst name))

syntax (name := directRankLitCmd) "direct_rank_lit " ident " : " term:max term:max : command

@[command_elab directRankLitCmd] def elabDirectRankLit : CommandElab := fun stx => do
  let `(direct_rank_lit $n:ident : $progS $treeS) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 200000, maxHeartbeats := 0 }) do
    let pE ← Term.elabTermEnsuringType progS (mkConst ``L.Prog)
    let treeE ← Term.elabTermEnsuringType treeS (mkConst ``L.NTree)
    Term.synthesizeSyntheticMVarsNoPostponing
    let pE ← instantiateMVars pE
    let treeE ← instantiateMVars treeE
    let lhs := mkApp3 (mkConst ``computeDirectRank) pE treeE (mkConst ``maxDirectRank)
    let arr ← evalNatArray lhs
    let arrTy := mkApp (mkConst ``Array [0]) (mkConst ``Nat)
    addSafeDef name arrTy (natArrayToExpr arr) true

syntax (name := layoutLitCmd) "layout_lit " ident " : " term:max term:max term:max : command

@[command_elab layoutLitCmd] def elabLayoutLit : CommandElab := fun stx => do
  let `(layout_lit $n:ident : $tabS $progS $cfgS) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 200000, maxHeartbeats := 0 }) do
    let tabE ← Term.elabTermEnsuringType tabS (mkConst ``L.Tab)
    let pE ← Term.elabTermEnsuringType progS (mkConst ``L.Prog)
    let cfgE ← Term.elabTermEnsuringType cfgS (mkConst ``DriverConfig)
    Term.synthesizeSyntheticMVarsNoPostponing
    let tabE ← instantiateMVars tabE
    let pE ← instantiateMVars pE
    let cfgE ← instantiateMVars cfgE
    let lhs := mkApp3 (mkConst ``driverLayout) tabE pE cfgE
    let lyt ← evalLayout lhs
    let lytTy := mkConst ``WasmLayout
    addSafeDef name lytTy (layoutToExpr lyt) true
    addThm (name.appendAfter "_eq") (mkApp3 (mkConst ``Eq [1]) lytTy lhs (mkConst name))
      (mkApp2 (mkConst ``Eq.refl [1]) lytTy (mkConst name))

/-! ## Split WF checking (`wasm_wf_part`) -/

def progStmtRomCounts (p : L.Prog) : List Nat :=
  p.map fun x => (stmtRoms x.2.body).length

syntax (name := wasmWfPartCmd) "wasm_wf_part " ident " : " term:max term:max term:max term:max num num : command

@[command_elab wasmWfPartCmd] def elabWasmWfPart : CommandElab := fun stx => do
  let `(wasm_wf_part $n:ident : $tabS $treeS $arityS $progS $lo $hi) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  let loN := lo.getNat
  let hiN := hi.getNat
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 200000, maxHeartbeats := 0 }) do
    let tabE ← Term.elabTermEnsuringType tabS (mkConst ``L.Tab)
    let treeE ← Term.elabTermEnsuringType treeS (mkConst ``L.NTree)
    let arityE ← Term.elabTermEnsuringType arityS (mkApp (mkConst ``Array [0]) (mkConst ``Nat))
    let pE ← Term.elabTermEnsuringType progS (mkConst ``L.Prog)
    Term.synthesizeSyntheticMVarsNoPostponing
    let tabE ← instantiateMVars tabE
    let treeE ← instantiateMVars treeE
    let arityE ← instantiateMVars arityE
    let pE ← instantiateMVars pE
    let elems ← listElems pE
    let hiN := min hiN elems.size
    let elemTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``L.FunDecl)
    let progTy := mkApp (mkConst ``List [0]) elemTy
    let bytesTy := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
    let boolTy := mkConst ``Bool
    let bTrue := mkConst ``Bool.true
    let romTab := mkApp (mkConst ``L.Tab.rom) tabE
    let snd (x : Lean.Expr) := mkApp3 (mkConst ``Prod.snd [0, 0]) (mkConst ``String) (mkConst ``L.FunDecl) x
    -- Count ROMs per function to skip functions with 0 ROMs quickly
    let sliceList ← mkListLit elemTy (elems.extract loN hiN).toList
    let nroms ← evalNatList (mkApp (mkConst ``progStmtRomCounts) sliceList)
    let mut dist : Array Lean.Expr := #[]
    let mut fnRomIdxs : Array (Array Nat) := #[]
    for j in [0:(hiN - loN)] do
      if nroms.getD j 0 == 0 then
        fnRomIdxs := fnRomIdxs.push #[]
      else
        let x := elems[loN + j]!
        let ds ← listElems (mkApp (mkConst ``stmtRoms) (mkApp (mkConst ``L.FunDecl.body) (snd x)))
        let mut idxs : Array Nat := #[]
        for d in ds do
          let idx ← match dist.idxOf? d with
            | some k => pure k
            | none =>
              let k := dist.size
              dist := dist.push d
              pure k
          idxs := idxs.push idx
        fnRomIdxs := fnRomIdxs.push idxs
    -- Check each distinct ROM string ONCE in Lean's kernel
    let mut romThms : Array Lean.Expr := #[]
    let Pd ← withLocalDeclD `d bytesTy fun d =>
      mkLambdaFVars #[d] (mkApp3 (mkConst ``Eq [1]) boolTy (mkApp2 (mkConst ``romHas) d romTab) bTrue)
    for r in [0:dist.size] do
      let rN := name ++ Name.mkSimple s!"p{loN}_rom{r}"
      let ty := Pd.beta #[dist[r]!]
      addThm rN ty (mkApp2 (mkConst ``Eq.refl [1]) boolTy bTrue)
      romThms := romThms.push (mkConst rN)
    -- Predicate `P x := fnWf tab tree arity x.2 = true`
    let Pfn ← withLocalDeclD `x elemTy fun x =>
      mkLambdaFVars #[x] (mkApp3 (mkConst ``Eq [1]) boolTy (mkApp4 (mkConst ``fnWf) tabE treeE arityE (snd x)) bTrue)
    let PromFn ← withLocalDeclD `x elemTy fun x => do
      let body := mkApp (mkConst ``L.FunDecl.body) (snd x)
      let inner ← withLocalDeclD `d bytesTy fun d => do
        let mem ← mkAppM ``Membership.mem #[mkApp (mkConst ``stmtRoms) body, d]
        mkForallFVars #[d] (← mkArrow mem
          (mkApp3 (mkConst ``Eq [1]) boolTy (mkApp2 (mkConst ``romHas) d romTab) bTrue))
      mkLambdaFVars #[x] inner
    -- Build per-chunk proofs (32 functions per chunk)
    let chunkSize := 32
    let mut chunkExprs : Array Lean.Expr := #[]
    let mut chunkPfs : Array Lean.Expr := #[]
    let mut cStart := loN
    while cStart < hiN do
      let cEnd := min (cStart + chunkSize) hiN
      let cSlice := elems.extract cStart cEnd
      let cList ← mkListLit elemTy cSlice.toList
      let fnPred ← withLocalDeclD `x elemTy fun x =>
        mkLambdaFVars #[x] (mkApp4 (mkConst ``fnWfNoRom) tabE treeE arityE (snd x))
      let hnoTy := mkApp3 (mkConst ``Eq [1]) boolTy (mkApp3 (mkConst ``List.all [0]) elemTy cList fnPred) bTrue
      let hnoN := name ++ Name.mkSimple s!"c{cStart}_no"
      addThm hnoN hnoTy (mkApp2 (mkConst ``Eq.refl [1]) boolTy bTrue)
      -- Build `hroms : ∀ x ∈ cList, ∀ d ∈ stmtRoms x.2.body, romHas d tab.rom = true`
      let mut hromsPf := mkApp2 (mkConst ``forall_mem_nil) elemTy PromFn
      let mut tailList := mkApp (mkConst ``List.nil [0]) elemTy
      for j in (List.range cSlice.size).reverse do
        let gIdx := cStart + j
        let x := elems[gIdx]!
        let idxs := fnRomIdxs[gIdx - loN]!
        let mut fRomPf := mkApp2 (mkConst ``forall_mem_nil) bytesTy Pd
        let mut dTail := mkApp (mkConst ``List.nil [0]) bytesTy
        for r in (List.range idxs.size).reverse do
          let k := idxs[r]!
          fRomPf := mkAppN (mkConst ``forall_mem_cons_of) #[bytesTy, Pd, dist[k]!, dTail, romThms[k]!, fRomPf]
          dTail := mkApp3 (mkConst ``List.cons [0]) bytesTy dist[k]! dTail
        hromsPf := mkAppN (mkConst ``forall_mem_cons_of) #[elemTy, PromFn, x, tailList, fRomPf, hromsPf]
        tailList := mkApp3 (mkConst ``List.cons [0]) elemTy x tailList
      let cPf := mkAppN (mkConst ``chunk_fnWf_of_parts) #[tabE, treeE, arityE, cList, mkConst hnoN, hromsPf]
      let cThmN := name ++ Name.mkSimple s!"c{cStart}"
      let cTy ← withLocalDeclD `x elemTy fun x => do
        mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[cList, x]) (Pfn.beta #[x]))
      addThm cThmN cTy cPf
      chunkExprs := chunkExprs.push cList
      chunkPfs := chunkPfs.push (mkConst cThmN)
      cStart := cEnd
    -- Combine chunks in `[loN, hiN)` into `name.p<loN>_<hiN>`
    let Pchunk ← withLocalDeclD `c progTy fun c => do
      let inner ← withLocalDeclD `x elemTy fun x => do
        mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[c, x]) (Pfn.beta #[x]))
      mkLambdaFVars #[c] inner
    let mut allChunksPf := mkApp2 (mkConst ``forall_mem_nil) progTy Pchunk
    let mut chunksTail := mkApp (mkConst ``List.nil [0]) progTy
    for j in (List.range chunkExprs.size).reverse do
      allChunksPf := mkAppN (mkConst ``forall_mem_cons_of)
        #[progTy, Pchunk, chunkExprs[j]!, chunksTail, chunkPfs[j]!, allChunksPf]
      chunksTail := mkApp3 (mkConst ``List.cons [0]) progTy chunkExprs[j]! chunksTail
    let partPf := mkAppN (mkConst ``forall_mem_flatten_of) #[elemTy, Pfn, chunksTail, allChunksPf]
    let partTy ← withLocalDeclD `x elemTy fun x => do
      mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[sliceList, x]) (Pfn.beta #[x]))
    addThm (name ++ Name.mkSimple s!"p{loN}_{hiN}") partTy partPf

syntax (name := wasmWfAssembleCmd)
  "wasm_wf_assemble " ident " : " term:max term:max term:max term:max "[" num,* "]" : command

@[command_elab wasmWfAssembleCmd] def elabWasmWfAssemble : CommandElab := fun stx => do
  let `(wasm_wf_assemble $n:ident : $tabS $treeS $arityS $progS [$cutsS,*]) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  let cuts := cutsS.getElems.map (·.getNat)
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 200000, maxHeartbeats := 0 }) do
    let tabE ← Term.elabTermEnsuringType tabS (mkConst ``L.Tab)
    let treeE ← Term.elabTermEnsuringType treeS (mkConst ``L.NTree)
    let arityE ← Term.elabTermEnsuringType arityS (mkApp (mkConst ``Array [0]) (mkConst ``Nat))
    let pE ← Term.elabTermEnsuringType progS (mkConst ``L.Prog)
    Term.synthesizeSyntheticMVarsNoPostponing
    let tabE ← instantiateMVars tabE
    let treeE ← instantiateMVars treeE
    let arityE ← instantiateMVars arityE
    let pE ← instantiateMVars pE
    let elems ← listElems pE
    if cuts.size < 2 || cuts[0]! != 0 || cuts.back! != elems.size then
      throwError "wasm_wf_assemble: cuts must start at 0 and end at {elems.size}"
    let elemTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``L.FunDecl)
    let progTy := mkApp (mkConst ``List [0]) elemTy
    let boolTy := mkConst ``Bool
    let bTrue := mkConst ``Bool.true
    let snd (x : Lean.Expr) := mkApp3 (mkConst ``Prod.snd [0, 0]) (mkConst ``String) (mkConst ``L.FunDecl) x
    let Pfn ← withLocalDeclD `x elemTy fun x =>
      mkLambdaFVars #[x] (mkApp3 (mkConst ``Eq [1]) boolTy (mkApp4 (mkConst ``fnWf) tabE treeE arityE (snd x)) bTrue)
    let Pchunk ← withLocalDeclD `c progTy fun c => do
      let inner ← withLocalDeclD `x elemTy fun x => do
        mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[c, x]) (Pfn.beta #[x]))
      mkLambdaFVars #[c] inner
    let mut partSlices : Array Lean.Expr := #[]
    let mut partPfs : Array Lean.Expr := #[]
    for k in [0:(cuts.size - 1)] do
      let lo := cuts[k]!
      let hi := cuts[k + 1]!
      let sliceList ← mkListLit elemTy (elems.extract lo hi).toList
      partSlices := partSlices.push sliceList
      partPfs := partPfs.push (mkConst (name ++ Name.mkSimple s!"p{lo}_{hi}"))
    let mut allPf := mkApp2 (mkConst ``forall_mem_nil) progTy Pchunk
    let mut chunksTail := mkApp (mkConst ``List.nil [0]) progTy
    for j in (List.range partSlices.size).reverse do
      allPf := mkAppN (mkConst ``forall_mem_cons_of)
        #[progTy, Pchunk, partSlices[j]!, chunksTail, partPfs[j]!, allPf]
      chunksTail := mkApp3 (mkConst ``List.cons [0]) progTy partSlices[j]! chunksTail
    let fullPf := mkAppN (mkConst ``forall_mem_flatten_of) #[elemTy, Pfn, chunksTail, allPf]
    let fullTy ← withLocalDeclD `x elemTy fun x => do
      mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[pE, x]) (Pfn.beta #[x]))
    addThm (name.appendAfter "_all") fullTy fullPf

/-! ## Chunked kernel-checked `directRankWf` verification (`direct_rank_wf_check`) -/

syntax (name := directRankWfCheckCmd)
  "direct_rank_wf_check " ident " : " term:max term:max term:max term:max : command

@[command_elab directRankWfCheckCmd] def elabDirectRankWfCheck : CommandElab := fun stx => do
  let `(direct_rank_wf_check $n:ident : $progS $treeS $rankS $maxRS) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 200000, maxHeartbeats := 0 }) do
    let pE ← Term.elabTermEnsuringType progS (mkConst ``L.Prog)
    let treeE ← Term.elabTermEnsuringType treeS (mkConst ``L.NTree)
    let rankE ← Term.elabTermEnsuringType rankS (mkApp (mkConst ``Array [0]) (mkConst ``Nat))
    let maxRE ← Term.elabTermEnsuringType maxRS (mkConst ``Nat)
    Term.synthesizeSyntheticMVarsNoPostponing
    let pE ← instantiateMVars pE
    let treeE ← instantiateMVars treeE
    let rankE ← instantiateMVars rankE
    let maxRE ← instantiateMVars maxRE
    let elems ← listElems pE
    let elemTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``L.FunDecl)
    let progTy := mkApp (mkConst ``List [0]) elemTy
    let pairTy := mkApp2 (mkConst ``Prod [0, 0]) elemTy (mkConst ``Nat)
    let natTy := mkConst ``Nat
    let boolTy := mkConst ``Bool
    let bTrue := mkConst ``Bool.true
    let pred ← withLocalDeclD `x pairTy fun x => do
      let x1 := mkApp3 (mkConst ``Prod.fst [0, 0]) elemTy natTy x
      let fd := mkApp3 (mkConst ``Prod.snd [0, 0]) (mkConst ``String) (mkConst ``L.FunDecl) x1
      let idx := mkApp3 (mkConst ``Prod.snd [0, 0]) elemTy natTy x
      mkLambdaFVars #[x] (mkAppN (mkConst ``fnDirectRankWf) #[treeE, rankE, maxRE, idx, fd])
    let chunkSize := 64
    let mut chunks : Array (Nat × Nat × Lean.Expr × Name) := #[]
    let mut cStart := 0
    while cStart < elems.size do
      let cEnd := min (cStart + chunkSize) elems.size
      let cList ← mkListLit elemTy (elems.extract cStart cEnd).toList
      let zipped := mkApp3 (mkConst ``List.zipIdx [0]) elemTy cList (mkNatLit cStart)
      let cLhs := mkApp3 (mkConst ``List.all [0]) pairTy zipped pred
      let cThmN := name ++ Name.mkSimple s!"c{cStart}"
      addThm cThmN (mkApp3 (mkConst ``Eq [1]) boolTy cLhs bTrue) (mkApp2 (mkConst ``Eq.refl [1]) boolTy bTrue)
      chunks := chunks.push (cStart, cEnd, cList, cThmN)
      cStart := cEnd
    let mut pf := mkApp3 (mkConst ``all_zipIdx_nil) elemTy pred (mkNatLit elems.size)
    let mut restList := mkApp (mkConst ``List.nil [0]) elemTy
    for k in (List.range chunks.size).reverse do
      let (lo, hi, cList, cThmN) := chunks[k]!
      let hlenPf := mkApp2 (mkConst ``Eq.refl [1]) natTy (mkNatLit hi)
      pf := mkAppN (mkConst ``all_zipIdx_append_of)
        #[elemTy, pred, mkNatLit lo, mkNatLit hi, cList, restList, hlenPf, mkConst cThmN, pf]
      restList := mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) progTy progTy progTy
        (mkApp2 (mkConst ``instHAppendOfAppend [0]) progTy (mkApp (mkConst ``List.instAppend [0]) elemTy))
        cList restList
    let fullLhs := mkApp4 (mkConst ``directRankWf) pE treeE rankE maxRE
    addThm name (mkApp3 (mkConst ``Eq [1]) boolTy fullLhs bTrue) pf

/-! ## Committed `checker.wasm` binary embedding (`include_wasm_file`) -/

/-- Decode an unsigned LEB128 integer at byte offset `pos` of `bs`, returning `(val, nextPos)`. -/
partial def readULEBAt (bs : ByteArray) (pos : Nat) (shift : Nat := 0) (acc : Nat := 0) :
    Except String (Nat × Nat) := do
  if pos ≥ bs.size then throw s!"unexpected EOF reading ULEB at {pos}"
  let b := bs[pos]!.toNat
  let acc' := acc + (b &&& 0x7F) * (2 ^ shift)
  if b < 0x80 then return (acc', pos + 1)
  else readULEBAt bs (pos + 1) (shift + 7) acc'

/-- Slice a committed Wasm binary file into:
    - `hdr`: magic + version + sections 1..7 + section 10 id/len/count
    - `helpers`: encoded bytes of the first `nHelpers` code entries
    - `userFns`: encoded bytes of the next `nUser` code entries
    - `drivers`: encoded bytes of the remaining code entries (`7` driver functions)
    - `dataHdr`: section 11 id/len/count/mode/memIdx/offsetExpr/romLenULEB
    - `rom`: raw ROM payload bytes through EOF -/
def parseWasmSlices (bs : ByteArray) (nHelpers nUser : Nat) :
    Except String (ByteArray × Array ByteArray × Array ByteArray × ByteArray × ByteArray × ByteArray) := do
  if bs.size < 8 then throw "wasm file too short (< 8 bytes)"
  if bs.extract 0 8 != ByteArray.mk #[0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] then
    throw "bad wasm magic/version"
  let mut pos := 8
  -- Skip sections until 0x0A (Code)
  while pos < bs.size && bs[pos]! != 0x0A do
    let (secLen, nextPos) ← readULEBAt bs (pos + 1)
    pos := nextPos + secLen
  if pos ≥ bs.size || bs[pos]! != 0x0A then throw "missing code section (0x0A)"
  let (codeSecLen, p0) ← readULEBAt bs (pos + 1)
  let codeSecEnd := p0 + codeSecLen
  let (nFuncs, hdrEnd) ← readULEBAt bs p0
  if nFuncs < nHelpers + nUser then
    throw s!"code section has {nFuncs} funcs, expected at least {nHelpers + nUser}"
  -- Read all code entry spans
  let mut cur := hdrEnd
  let mut spans : Array (Nat × Nat) := #[]
  for _ in [0:nFuncs] do
    let entryStart := cur
    let (bodyLen, bodyStart) ← readULEBAt bs cur
    let entryEnd := bodyStart + bodyLen
    if entryEnd > codeSecEnd then throw s!"code entry overflows code section at {entryStart}"
    spans := spans.push (entryStart, entryEnd)
    cur := entryEnd
  if cur != codeSecEnd then throw s!"code section trailing bytes: {cur} != {codeSecEnd}"
  let mut helperFns : Array ByteArray := #[]
  for i in [0:nHelpers] do
    let (s, e) := spans[i]!
    helperFns := helperFns.push (bs.extract s e)
  let helpersEnd := if nHelpers == 0 then hdrEnd else spans[nHelpers - 1]!.2
  let mut userFns : Array ByteArray := #[]
  for i in [0:nUser] do
    let (s, e) := spans[nHelpers + i]!
    userFns := userFns.push (bs.extract s e)
  let driversStart := if nUser == 0 then helpersEnd else spans[nHelpers + nUser - 1]!.2
  -- Data section (0x0B)
  if codeSecEnd ≥ bs.size || bs[codeSecEnd]! != 0x0B then
    throw "missing data section (0x0B)"
  let (dataSecLen, d0) ← readULEBAt bs (codeSecEnd + 1)
  let dataSecEnd := d0 + dataSecLen
  if dataSecEnd != bs.size then throw s!"trailing bytes after data section: {dataSecEnd} != {bs.size}"
  let (nSegs, d1) ← readULEBAt bs d0
  if nSegs != 1 then throw s!"expected 1 data segment, got {nSegs}"
  if d1 ≥ bs.size then throw "EOF in data segment"
  let mode := bs[d1]!
  let mut d2 := d1 + 1
  if mode == 0x02 then
    let (_, d2') ← readULEBAt bs d2
    d2 := d2'
  else if mode != 0x00 then
    throw s!"unexpected data segment mode {mode}"
  -- Expect `0x42 0x00 0x0B` (`i64.const 0; end`) for Wasm64 `memory64` data segment
  if d2 + 3 > bs.size || bs[d2]! != 0x42 || bs[d2 + 1]! != 0x00 || bs[d2 + 2]! != 0x0B then
    throw s!"unexpected data offset expr at {d2}"
  let (romLen, romStart) ← readULEBAt bs (d2 + 3)
  if romStart + romLen != bs.size then
    throw s!"rom payload length mismatch: {romStart} + {romLen} != {bs.size}"
  return (bs.extract 0 hdrEnd,
          helperFns,
          userFns,
          bs.extract driversStart codeSecEnd,
          bs.extract codeSecEnd romStart,
          bs.extract romStart bs.size)

syntax (name := includeWasmFileCmd) "include_wasm_file " ident " : " str num num "[" num,* "]" : command

@[command_elab includeWasmFileCmd] def elabIncludeWasmFile : CommandElab := fun stx => do
  let `(include_wasm_file $n:ident : $pathS $nHelpersS $nUserS [$cutsS,*]) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  let path := pathS.getString
  let nHelpers := nHelpersS.getNat
  let nUser := nUserS.getNat
  let cuts := cutsS.getElems.map (·.getNat)
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 200000, maxHeartbeats := 0 }) do
    let bs ← IO.FS.readBinFile path
    let (hdr, helperFns, userFns, drivers, dataHdr, rom) ← match parseWasmSlices bs nHelpers nUser with
      | .ok r => pure r
      | .error e => throwError "include_wasm_file {path}: {e}"
    -- Sanity check exact reconstruction
    let mut recon := hdr
    for h in helperFns do recon := recon ++ h
    for f in userFns do recon := recon ++ f
    recon := recon ++ drivers ++ dataHdr ++ rom
    if recon != bs then
      throwError "include_wasm_file {path}: internal slice reconstruction mismatch"
    if cuts.size < 2 || cuts[0]! != 0 || cuts.back! != nUser then
      throwError "include_wasm_file: cuts must start at 0 and end at {nUser}"
    let bytesTy := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
    let natTy := mkConst ``Nat
    let addBytes (suf : String) (b : ByteArray) : MetaM Name := do
      let nm := name ++ Name.mkSimple suf
      addSafeDef nm bytesTy (bytesToExpr b.data) false
      return nm
    let addBytesLenThm (nm : Name) (b : ByteArray) : MetaM Unit := do
      let lhs := mkApp2 (mkConst ``List.length [0]) (mkConst ``UInt8) (mkConst nm)
      let rhs := mkNatLit b.size
      addThm (nm.appendAfter "_len") (mkApp3 (mkConst ``Eq [1]) natTy lhs rhs) (bytesLenPf b.data)
    let hdrN ← addBytes "hdr" hdr
    addBytesLenThm hdrN hdr
    -- Group helper functions into chunks of 32 (`h0 .. h<K>`) so `wasm_helpers_eq` verifies in seconds
    let hChunkSz := 32
    let mut hChunkNames : Array Name := #[]
    let mut hChunkLens : Array Nat := #[]
    let mut hStart := 0
    let mut hIdx := 0
    while hStart < nHelpers do
      let hEnd := min (hStart + hChunkSz) nHelpers
      let mut hBuf := ByteArray.empty
      for i in [hStart:hEnd] do hBuf := hBuf ++ helperFns[i]!
      let hN ← addBytes s!"h{hIdx}" hBuf
      addBytesLenThm hN hBuf
      hChunkNames := hChunkNames.push hN
      hChunkLens := hChunkLens.push hBuf.size
      hStart := hEnd
      hIdx := hIdx + 1
    let helpersList ← mkListLit bytesTy (hChunkNames.toList.map mkConst)
    let helpersVal := mkApp2 (mkConst ``List.flatten [0]) (mkConst ``UInt8) helpersList
    let helpersN := name ++ Name.mkSimple "helpers"
    addSafeDef helpersN bytesTy helpersVal false
    let mut hPf := mkApp (mkConst ``list_length_flatten_nil) (mkConst ``UInt8)
    let mut hTail := mkApp (mkConst ``List.nil [0]) bytesTy
    let mut hAccLen := 0
    for j in (List.range hChunkNames.size).reverse do
      let hN := hChunkNames[j]!
      let hlen := hChunkLens[j]!
      hPf := mkAppN (mkConst ``list_length_flatten_cons_of)
        #[mkConst ``UInt8, mkConst hN, hTail, mkNatLit hlen, mkNatLit hAccLen,
          mkConst (hN.appendAfter "_len"), hPf]
      hTail := mkApp3 (mkConst ``List.cons [0]) bytesTy (mkConst hN) hTail
      hAccLen := hlen + hAccLen
    addThm (helpersN.appendAfter "_len")
      (mkApp3 (mkConst ``Eq [1]) natTy (mkApp2 (mkConst ``List.length [0]) (mkConst ``UInt8) (mkConst helpersN))
        (mkNatLit hAccLen)) hPf
    let driversN ← addBytes "drivers" drivers
    addBytesLenThm driversN drivers
    let dataHdrN ← addBytes "dataHdr" dataHdr
    addBytesLenThm dataHdrN dataHdr
    let romN ← addBytes "rom" rom
    addBytesLenThm romN rom
    let mut fnNames : Array Name := #[]
    for i in [0:nUser] do
      let fnN ← addBytes s!"fn{i}" userFns[i]!
      addBytesLenThm fnN userFns[i]!
      fnNames := fnNames.push fnN
    -- Group user functions into `part0 .. part{cuts.size - 2}`
    let mut partNames : Array Name := #[]
    for k in [0:(cuts.size - 1)] do
      let lo := cuts[k]!
      let hi := cuts[k + 1]!
      let partElems := (List.range (hi - lo)).map fun d => mkConst fnNames[lo + d]!
      let partList ← mkListLit bytesTy partElems
      let partVal := mkApp2 (mkConst ``List.flatten [0]) (mkConst ``UInt8) partList
      let partN := name ++ Name.mkSimple s!"part{k}"
      addSafeDef partN bytesTy partVal false
      let mut partPf := mkApp (mkConst ``list_length_flatten_nil) (mkConst ``UInt8)
      let mut tailBs := mkApp (mkConst ``List.nil [0]) bytesTy
      let mut accLen := 0
      for d in (List.range (hi - lo)).reverse do
        let idx := lo + d
        let flen := userFns[idx]!.size
        let fN := fnNames[idx]!
        partPf := mkAppN (mkConst ``list_length_flatten_cons_of)
          #[mkConst ``UInt8, mkConst fN, tailBs, mkNatLit flen, mkNatLit accLen,
            mkConst (fN.appendAfter "_len"), partPf]
        tailBs := mkApp3 (mkConst ``List.cons [0]) bytesTy (mkConst fN) tailBs
        accLen := flen + accLen
      let partLenLhs := mkApp2 (mkConst ``List.length [0]) (mkConst ``UInt8) (mkConst partN)
      addThm (partN.appendAfter "_len")
        (mkApp3 (mkConst ``Eq [1]) natTy partLenLhs (mkNatLit accLen)) partPf
      partNames := partNames.push partN
    -- Whole byte list & ByteArray (proof-only defs: verified directly in Lean's kernel)
    let topList ← mkListLit bytesTy
      ([mkConst hdrN, mkConst helpersN] ++ partNames.toList.map mkConst ++ [mkConst driversN, mkConst dataHdrN, mkConst romN])
    let allListVal := mkApp2 (mkConst ``List.flatten [0]) (mkConst ``UInt8) topList
    let listN := name.appendAfter "List"
    addSafeDef listN bytesTy allListVal false
    let bytesVal := mkApp (mkConst ``ByteArray.mk) (mkApp2 (mkConst ``List.toArray [0]) (mkConst ``UInt8) (mkConst listN))
    addSafeDef (name.appendAfter "Bytes") (mkConst ``ByteArray) bytesVal false

/-! ## Parallel kernel-checked Wasm code-entry verification (`wasm_code_part`) -/

/-- Prove a batch of equations `lhsᵢ = rhsᵢ` in a single kernel check via conjunction + projections
    (mirrors `ConAgua.Compiler.AsmLit.declEqBatch` so shared `L.romIdx` calls evaluate once per batch). -/
def declEqBatch (batchName : Name) (ty : Lean.Expr) (eqs : Array (Name × Lean.Expr × Lean.Expr)) :
    MetaM Unit := do
  if eqs.isEmpty then return
  let tys := eqs.map fun (_, lhs, rhs) => mkApp3 (mkConst ``Eq [1]) ty lhs rhs
  let pfs := eqs.map fun (_, _, rhs) => mkApp2 (mkConst ``Eq.refl [1]) ty rhs
  let k := eqs.size - 1
  let mut conj := tys[k]!
  let mut pf := pfs[k]!
  let mut tails : Array Lean.Expr := #[conj]
  for j in (List.range k).reverse do
    pf := mkApp4 (mkConst ``And.intro) tys[j]! conj pfs[j]! pf
    conj := mkApp2 (mkConst ``And) tys[j]! conj
    tails := tails.push conj
  addThm batchName conj pf
  let tail (j : Nat) : Lean.Expr := tails[k - j]!
  let mut h := mkConst batchName
  for j in List.range (k + 1) do
    let pj := if j == k then h else mkApp3 (mkConst ``And.left) tys[j]! (tail (j + 1)) h
    addThm eqs[j]!.1 tys[j]! pj
    if j < k then h := mkApp3 (mkConst ``And.right) tys[j]! (tail (j + 1)) h

syntax (name := wasmCodePartCmd)
  "wasm_code_part " ident num " : " term:max term:max term:max term:max term:max term:max num num num : command

@[command_elab wasmCodePartCmd] def elabWasmCodePart : CommandElab := fun stx => do
  let `(wasm_code_part $n:ident $partIdxS : $tabS $lytS $treeS $nlocsS $rankS $progS $loS $hiS $batchS) := stx
    | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  let partIdx := partIdxS.getNat
  let loN := loS.getNat
  let hiN := hiS.getNat
  let batchN := max 1 batchS.getNat
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 200000, maxHeartbeats := 0 }) do
    let tabE ← Term.elabTermEnsuringType tabS (mkConst ``L.Tab)
    let lytE ← Term.elabTermEnsuringType lytS (mkConst ``WasmLayout)
    let treeE ← Term.elabTermEnsuringType treeS (mkConst ``L.NTree)
    let nlocsE ← Term.elabTermEnsuringType nlocsS (mkApp (mkConst ``Array [0]) (mkConst ``Nat))
    let rankE ← Term.elabTermEnsuringType rankS (mkApp (mkConst ``Array [0]) (mkConst ``Nat))
    let pE ← Term.elabTermEnsuringType progS (mkConst ``L.Prog)
    Term.synthesizeSyntheticMVarsNoPostponing
    let tabE ← instantiateMVars tabE
    let lytE ← instantiateMVars lytE
    let treeE ← instantiateMVars treeE
    let nlocsE ← instantiateMVars nlocsE
    let rankE ← instantiateMVars rankE
    let pE ← instantiateMVars pE
    let elems ← listElems pE
    let hiN := min hiN elems.size
    let elemTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``L.FunDecl)
    let natTy := mkConst ``Nat
    let pairTy := mkApp2 (mkConst ``Prod [0, 0]) elemTy natTy
    let bytesTy := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
    let snd (x : Lean.Expr) := mkApp3 (mkConst ``Prod.snd [0, 0]) (mkConst ``String) (mkConst ``L.FunDecl) x
    let encFn ← withLocalDeclD `x pairTy fun x => do
      let x1 := mkApp3 (mkConst ``Prod.fst [0, 0]) elemTy natTy x
      let idx := mkApp3 (mkConst ``Prod.snd [0, 0]) elemTy natTy x
      mkLambdaFVars #[x]
        (mkApp (mkConst ``encodeCode)
          (mkAppN (mkConst ``compileOneFn) #[tabE, lytE, treeE, nlocsE, rankE, idx, snd x1]))
    -- Prove `encodeCode (compileOneFn tab lyt tree nlocs rank i fd_i) = name.fn<i>` in batches
    let mut batch : Array (Name × Lean.Expr × Lean.Expr) := #[]
    for i in [loN:hiN] do
      let fnN := name ++ Name.mkSimple s!"fn{i}"
      let lhs := mkApp (mkConst ``encodeCode)
        (mkAppN (mkConst ``compileOneFn) #[tabE, lytE, treeE, nlocsE, rankE, mkNatLit i, snd elems[i]!])
      batch := batch.push (fnN.appendAfter "_eq", lhs, mkConst fnN)
      if batch.size ≥ batchN then
        declEqBatch (name ++ Name.mkSimple s!"p{partIdx}_b{i}") bytesTy batch
        batch := #[]
    if !batch.isEmpty then
      declEqBatch (name ++ Name.mkSimple s!"p{partIdx}_blast") bytesTy batch
    -- Assemble `((chunk.zipIdx loN).map encFn).flatten = name.part<partIdx>`
    let mut pf := mkAppN (mkConst ``map_zipIdx_flatten_nil)
      #[elemTy, mkConst ``UInt8, encFn, mkNatLit hiN]
    let mut xsTail := mkApp (mkConst ``List.nil [0]) elemTy
    let mut bsTail := mkApp (mkConst ``List.nil [0]) bytesTy
    for i in (List.range (hiN - loN)).reverse do
      let idx := loN + i
      let fnN := name ++ Name.mkSimple s!"fn{idx}"
      pf := mkAppN (mkConst ``map_zipIdx_flatten_cons_of)
        #[elemTy, mkConst ``UInt8, encFn, mkNatLit idx, elems[idx]!, xsTail, mkConst fnN, bsTail,
          mkConst (fnN.appendAfter "_eq"), pf]
      xsTail := mkApp3 (mkConst ``List.cons [0]) elemTy elems[idx]! xsTail
      bsTail := mkApp3 (mkConst ``List.cons [0]) bytesTy (mkConst fnN) bsTail
    let partN := name ++ Name.mkSimple s!"part{partIdx}"
    let eqLhs := mkApp2 (mkConst ``List.flatten [0]) (mkConst ``UInt8)
      (mkApp4 (mkConst ``List.map [0, 0]) pairTy bytesTy encFn
        (mkApp3 (mkConst ``List.zipIdx [0]) elemTy xsTail (mkNatLit loN)))
    addThm (partN.appendAfter "_eq") (mkApp3 (mkConst ``Eq [1]) bytesTy eqLhs (mkConst partN)) pf

syntax (name := wasmCodeAssembleCmd)
  "wasm_code_assemble " ident " : " term:max term:max term:max term:max term:max term:max "[" num,* "]" : command

@[command_elab wasmCodeAssembleCmd] def elabWasmCodeAssemble : CommandElab := fun stx => do
  let `(wasm_code_assemble $n:ident : $tabS $lytS $treeS $nlocsS $rankS $progS [$cutsS,*]) := stx
    | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  let cuts := cutsS.getElems.map (·.getNat)
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 200000, maxHeartbeats := 0 }) do
    let tabE ← Term.elabTermEnsuringType tabS (mkConst ``L.Tab)
    let lytE ← Term.elabTermEnsuringType lytS (mkConst ``WasmLayout)
    let treeE ← Term.elabTermEnsuringType treeS (mkConst ``L.NTree)
    let nlocsE ← Term.elabTermEnsuringType nlocsS (mkApp (mkConst ``Array [0]) (mkConst ``Nat))
    let rankE ← Term.elabTermEnsuringType rankS (mkApp (mkConst ``Array [0]) (mkConst ``Nat))
    let pE ← Term.elabTermEnsuringType progS (mkConst ``L.Prog)
    Term.synthesizeSyntheticMVarsNoPostponing
    let tabE ← instantiateMVars tabE
    let lytE ← instantiateMVars lytE
    let treeE ← instantiateMVars treeE
    let nlocsE ← instantiateMVars nlocsE
    let rankE ← instantiateMVars rankE
    let pE ← instantiateMVars pE
    let elems ← listElems pE
    if cuts.size < 2 || cuts[0]! != 0 || cuts.back! != elems.size then
      throwError "wasm_code_assemble: cuts must start at 0 and end at {elems.size}"
    let elemTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``L.FunDecl)
    let progTy := mkApp (mkConst ``List [0]) elemTy
    let natTy := mkConst ``Nat
    let pairTy := mkApp2 (mkConst ``Prod [0, 0]) elemTy natTy
    let bytesTy := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
    let snd (x : Lean.Expr) := mkApp3 (mkConst ``Prod.snd [0, 0]) (mkConst ``String) (mkConst ``L.FunDecl) x
    let encFn ← withLocalDeclD `x pairTy fun x => do
      let x1 := mkApp3 (mkConst ``Prod.fst [0, 0]) elemTy natTy x
      let idx := mkApp3 (mkConst ``Prod.snd [0, 0]) elemTy natTy x
      mkLambdaFVars #[x]
        (mkApp (mkConst ``encodeCode)
          (mkAppN (mkConst ``compileOneFn) #[tabE, lytE, treeE, nlocsE, rankE, idx, snd x1]))
    let mut pf := mkAppN (mkConst ``map_zipIdx_flatten_nil)
      #[elemTy, mkConst ``UInt8, encFn, mkNatLit elems.size]
    let mut restList := mkApp (mkConst ``List.nil [0]) elemTy
    let mut bsTail := mkApp (mkConst ``List.nil [0]) bytesTy
    let numParts := cuts.size - 1
    for k in (List.range numParts).reverse do
      let lo := cuts[k]!
      let hi := cuts[k + 1]!
      let sliceList ← mkListLit elemTy (elems.extract lo hi).toList
      let partN := name ++ Name.mkSimple s!"part{k}"
      let hlenPf := mkApp2 (mkConst ``Eq.refl [1]) natTy (mkNatLit hi)
      pf := mkAppN (mkConst ``map_zipIdx_flatten_append_of)
        #[elemTy, mkConst ``UInt8, encFn, mkNatLit lo, mkNatLit hi, sliceList, restList,
          mkConst partN, bsTail, hlenPf, mkConst (partN.appendAfter "_eq"), pf]
      restList := mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) progTy progTy progTy
        (mkApp2 (mkConst ``instHAppendOfAppend [0]) progTy (mkApp (mkConst ``List.instAppend [0]) elemTy))
        sliceList restList
      bsTail := mkApp3 (mkConst ``List.cons [0]) bytesTy (mkConst partN) bsTail
    let eqLhs := mkApp2 (mkConst ``List.flatten [0]) (mkConst ``UInt8)
      (mkApp4 (mkConst ``List.map [0, 0]) pairTy bytesTy encFn
        (mkApp3 (mkConst ``List.zipIdx [0]) elemTy pE (mkNatLit 0)))
    let eqRhs := mkApp2 (mkConst ``List.flatten [0]) (mkConst ``UInt8) bsTail
    addThm (name.appendAfter "_userCode_eq") (mkApp3 (mkConst ``Eq [1]) bytesTy eqLhs eqRhs) pf

syntax (name := wasmHelpersEqCmd) "wasm_helpers_eq " ident " : " term:max : command

@[command_elab wasmHelpersEqCmd] def elabWasmHelpersEq : CommandElab := fun stx => do
  let `(wasm_helpers_eq $n:ident : $lytS) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 200000, maxHeartbeats := 0 }) do
    let lytE ← Term.elabTermEnsuringType lytS (mkConst ``WasmLayout)
    Term.synthesizeSyntheticMVarsNoPostponing
    let lytE ← instantiateMVars lytE
    let hListE := mkApp (mkConst ``WasmLayout.helperFuncs) lytE
    let hElems ← listElems hListE
    let fnTy := mkConst ``Wasm.Func
    let fnListTy := mkApp (mkConst ``List [0]) fnTy
    let bytesTy := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
    let encFn := mkConst ``encodeCode
    let hChunkSz := 32
    let mut chunks : Array Lean.Expr := #[]
    let mut hNames : Array Name := #[]
    let mut hStart := 0
    let mut hIdx := 0
    while hStart < hElems.size do
      let hEnd := min (hStart + hChunkSz) hElems.size
      let cList ← mkListLit fnTy (hElems.extract hStart hEnd).toList
      let hN := name ++ Name.mkSimple s!"h{hIdx}"
      let lhs := mkApp2 (mkConst ``List.flatten [0]) (mkConst ``UInt8)
        (mkApp4 (mkConst ``List.map [0, 0]) fnTy bytesTy encFn cList)
      addThm (hN.appendAfter "_eq") (mkApp3 (mkConst ``Eq [1]) bytesTy lhs (mkConst hN))
        (mkApp2 (mkConst ``Eq.refl [1]) bytesTy (mkConst hN))
      chunks := chunks.push cList
      hNames := hNames.push hN
      hStart := hEnd
      hIdx := hIdx + 1
    let mut pf := mkApp3 (mkConst ``map_flatten_chunks_nil) fnTy (mkConst ``UInt8) encFn
    let mut csTail := mkApp (mkConst ``List.nil [0]) fnListTy
    let mut bsTail := mkApp (mkConst ``List.nil [0]) bytesTy
    for k in (List.range chunks.size).reverse do
      let hN := hNames[k]!
      pf := mkAppN (mkConst ``map_flatten_chunks_cons)
        #[fnTy, mkConst ``UInt8, encFn, chunks[k]!, csTail, mkConst hN, bsTail,
          mkConst (hN.appendAfter "_eq"), pf]
      csTail := mkApp3 (mkConst ``List.cons [0]) fnListTy chunks[k]! csTail
      bsTail := mkApp3 (mkConst ``List.cons [0]) bytesTy (mkConst hN) bsTail
    let eqLhs := mkApp2 (mkConst ``List.flatten [0]) (mkConst ``UInt8)
      (mkApp4 (mkConst ``List.map [0, 0]) fnTy bytesTy encFn hListE)
    let helpersC := mkConst (name ++ Name.mkSimple "helpers")
    addThm (name.appendAfter "_helpers_eq") (mkApp3 (mkConst ``Eq [1]) bytesTy eqLhs helpersC) pf

end ConAguaWasm.Bridge
