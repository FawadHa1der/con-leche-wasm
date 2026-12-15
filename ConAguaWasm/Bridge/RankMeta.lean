import ConAguaWasm.Bridge.Meta
import ConAguaWasm.Bridge.EncodeSplit

/-!
# Parallel Kernel-Checked `directRankWf` Verifier (`ConAguaWasm.Bridge.RankMeta`)

Splits `directRankWf` across parallel shard files (`direct_rank_wf_part`) and stitches
them via `all_zipIdx_append_of` + `directRankWf_eq` (`direct_rank_wf_assemble`), using
only `Eq.refl` and structural combinators (ZERO `native_decide`, ZERO `sorry`).
-/

namespace ConAguaWasm.Bridge

open Lean Elab Command Meta
open ConAguaWasm.Wasm ConAguaWasm.Compiler

syntax (name := directRankWfPartCmd)
  "direct_rank_wf_part " ident " : " term:max term:max term:max term:max num num : command

@[command_elab directRankWfPartCmd] def elabDirectRankWfPart : CommandElab := fun stx => do
  let `(direct_rank_wf_part $n:ident : $progS $treeS $rankS $maxRS $loS $hiS) := stx
    | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  let loN := loS.getNat
  let hiN := hiS.getNat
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
    let hiN := min hiN elems.size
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
    let chunkSize := 32
    let mut chunks : Array (Nat × Nat × Lean.Expr × Name) := #[]
    let mut cStart := loN
    while cStart < hiN do
      let cEnd := min (cStart + chunkSize) hiN
      let cList ← mkListLit elemTy (elems.extract cStart cEnd).toList
      let zipped := mkApp3 (mkConst ``List.zipIdx [0]) elemTy cList (mkNatLit cStart)
      let cLhs := mkApp3 (mkConst ``List.all [0]) pairTy zipped pred
      let cThmN := name ++ Name.mkSimple s!"c{cStart}"
      addThm cThmN (mkApp3 (mkConst ``Eq [1]) boolTy cLhs bTrue) (mkApp2 (mkConst ``Eq.refl [1]) boolTy bTrue)
      chunks := chunks.push (cStart, cEnd, cList, cThmN)
      cStart := cEnd
    let mut pf := mkApp3 (mkConst ``all_zipIdx_nil) elemTy pred (mkNatLit hiN)
    let mut restList := mkApp (mkConst ``List.nil [0]) elemTy
    for k in (List.range chunks.size).reverse do
      let (lo, hi, cList, cThmN) := chunks[k]!
      let hlenPf := mkApp2 (mkConst ``Eq.refl [1]) natTy (mkNatLit hi)
      pf := mkAppN (mkConst ``all_zipIdx_append_of)
        #[elemTy, pred, mkNatLit lo, mkNatLit hi, cList, restList, hlenPf, mkConst cThmN, pf]
      restList := mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) progTy progTy progTy
        (mkApp2 (mkConst ``instHAppendOfAppend [0]) progTy (mkApp (mkConst ``List.instAppend [0]) elemTy))
        cList restList
    let sliceList ← mkListLit elemTy (elems.extract loN hiN).toList
    let partLhs := mkApp3 (mkConst ``List.all [0]) pairTy
      (mkApp3 (mkConst ``List.zipIdx [0]) elemTy sliceList (mkNatLit loN)) pred
    addThm (name ++ Name.mkSimple s!"p{loN}_{hiN}") (mkApp3 (mkConst ``Eq [1]) boolTy partLhs bTrue) pf

syntax (name := directRankWfAssembleCmd)
  "direct_rank_wf_assemble " ident " : " term:max term:max term:max term:max "[" num,* "]" : command

@[command_elab directRankWfAssembleCmd] def elabDirectRankWfAssemble : CommandElab := fun stx => do
  let `(direct_rank_wf_assemble $n:ident : $progS $treeS $rankS $maxRS [$cutsS,*]) := stx
    | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  let cuts := cutsS.getElems.map (·.getNat)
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
    if cuts.size < 2 || cuts[0]! != 0 || cuts.back! != elems.size then
      throwError "direct_rank_wf_assemble: cuts must start at 0 and end at {elems.size}"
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
    let mut pf := mkApp3 (mkConst ``all_zipIdx_nil) elemTy pred (mkNatLit elems.size)
    let mut restList := mkApp (mkConst ``List.nil [0]) elemTy
    let numParts := cuts.size - 1
    for k in (List.range numParts).reverse do
      let lo := cuts[k]!
      let hi := cuts[k + 1]!
      let sliceList ← mkListLit elemTy (elems.extract lo hi).toList
      let hlenPf := mkApp2 (mkConst ``Eq.refl [1]) natTy (mkNatLit hi)
      let pThm := mkConst (name ++ Name.mkSimple s!"p{lo}_{hi}")
      pf := mkAppN (mkConst ``all_zipIdx_append_of)
        #[elemTy, pred, mkNatLit lo, mkNatLit hi, sliceList, restList, hlenPf, pThm, pf]
      restList := mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) progTy progTy progTy
        (mkApp2 (mkConst ``instHAppendOfAppend [0]) progTy (mkApp (mkConst ``List.instAppend [0]) elemTy))
        sliceList restList
    let fullLhs := mkApp4 (mkConst ``directRankWf) pE treeE rankE maxRE
    let midLhs := mkApp3 (mkConst ``List.all [0]) pairTy
      (mkApp3 (mkConst ``List.zipIdx [0]) elemTy pE (mkNatLit 0)) pred
    let hEq := mkApp4 (mkConst ``directRankWf_eq) pE treeE rankE maxRE
    let finalPf := mkApp6 (mkConst ``Eq.trans [1]) boolTy fullLhs midLhs bTrue hEq pf
    addThm name (mkApp3 (mkConst ``Eq [1]) boolTy fullLhs bTrue) finalPf

end ConAguaWasm.Bridge
