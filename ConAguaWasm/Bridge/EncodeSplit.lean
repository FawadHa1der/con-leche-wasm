import ConAguaWasm.Compiler.Driver
import ConAguaWasm.Wasm.Encode

/-!
# Structural Decomposition of `Wasm.encodeModule (compileCheckerModule ...)`

Decomposes `encodeModule (compileCheckerModule tab fnTree p cfg)` into:
  `hdrB ++ helpersB ++ userB ++ driversB ++ dataHdrB ++ romB`
so Lean's kernel can verify `checkerWasmBytes = Wasm.encodeModuleBytes checkerModule`
in parallel across `CheckerWasmPart0..17` without ever evaluating all 2,021 function
bodies or walking `checkerTab.rom` inside a single kernel check.
-/

namespace ConAguaWasm.Bridge

open ConAguaWasm.Wasm ConAguaWasm.Compiler

/-- Linear-time O(n) Section 3 type-index encoder for user functions, matching
    `directRank.getD idx 0` without O(n^2) list indexing inside Lean's kernel. -/
def sec3UserTypes (Lyt : WasmLayout) : List Nat → List Nat → List (List UInt8)
  | [], _ => []
  | _ :: ks, [] => encodeULEB (Lyt.tyVoid 0) :: sec3UserTypes Lyt ks []
  | k :: ks, r :: rs =>
    encodeULEB (if 0 < r then Lyt.tyVoid k else Lyt.tyVoid 0) :: sec3UserTypes Lyt ks rs

private theorem sec3UserTypes_eq_zipIdx (Lyt : WasmLayout) (rank : Array Nat) :
    ∀ (ks : List Nat) (off : Nat),
      sec3UserTypes Lyt ks (rank.toList.drop off) =
      (ks.zipIdx off).map (fun (k, idx) =>
        encodeULEB (if 0 < rank.getD idx 0 then Lyt.tyVoid k else Lyt.tyVoid 0))
  | [], _ => rfl
  | k :: ks, off => by
    simp only [List.zipIdx_cons, List.map_cons]
    have hdrop : rank.toList.drop off =
        match rank.toList[off]? with
        | none => []
        | some r => r :: rank.toList.drop (off + 1) := by
      cases h : rank.toList[off]? with
      | none =>
        have hge : rank.toList.length ≤ off := Nat.le_of_not_lt fun hlt => by
          rw [List.getElem?_eq_getElem hlt] at h; cases h
        exact List.drop_eq_nil_of_le hge
      | some r =>
        have hlt : off < rank.toList.length := (List.getElem?_eq_some_iff.mp h).1
        have heq : rank.toList[off]'hlt = r := (List.getElem?_eq_some_iff.mp h).2
        rw [List.drop_eq_getElem_cons hlt, heq]
    have hgetD : rank.getD off 0 = (rank.toList[off]?).getD 0 := by
      simp only [Array.getD]
      split
      · rename_i hlt
        have hlt' : off < rank.toList.length := by simpa using hlt
        rw [List.getElem?_eq_getElem hlt']; rfl
      · rename_i hge
        have hge' : rank.toList.length ≤ off := by simpa using Nat.le_of_not_lt hge
        rw [List.getElem?_eq_none hge']; rfl
    rw [hdrop, hgetD]
    cases h : rank.toList[off]? with
    | none =>
      have hge : rank.toList.length ≤ off := Nat.le_of_not_lt fun hlt => by
        rw [List.getElem?_eq_getElem hlt] at h; cases h
      have hdrop1 : rank.toList.drop (off + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simp only [sec3UserTypes, Option.getD_none, Nat.lt_irrefl, ↓reduceIte]
      congr 1
      have ih := sec3UserTypes_eq_zipIdx Lyt rank ks (off + 1)
      rw [hdrop1] at ih; exact ih
    | some r =>
      simp only [sec3UserTypes, Option.getD_some]
      congr 1
      exact sec3UserTypes_eq_zipIdx Lyt rank ks (off + 1)

theorem map_typeIdx_compileProgFnsIter (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree)
    (nlocalsArr directRank : Array Nat) (p : L.Prog) :
    (compileProgFnsIter tab Lyt fnTree nlocalsArr directRank p).map (fun f => encodeULEB f.typeIdx) =
    sec3UserTypes Lyt (progParamArity p).toList directRank.toList := by
  have h1 : (compileProgFnsIter tab Lyt fnTree nlocalsArr directRank p).map (fun f => encodeULEB f.typeIdx) =
      (progParamArity p).toList.zipIdx.map (fun (k, idx) =>
        encodeULEB (if 0 < directRank.getD idx 0 then Lyt.tyVoid k else Lyt.tyVoid 0)) := by
    simp only [compileProgFnsIter, progParamArity, List.map_map, List.toList_toArray]
    have h : ∀ (l : L.Prog) (off : Nat),
        (l.zipIdx off).map (fun ((_, fd), idx) =>
          encodeULEB (compileOneFn tab Lyt fnTree nlocalsArr directRank idx fd).typeIdx) =
        ((l.map fun (_, fd) => fd.nparams).zipIdx off).map (fun (k, idx) =>
          encodeULEB (if 0 < directRank.getD idx 0 then Lyt.tyVoid k else Lyt.tyVoid 0)) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons hd tl ih =>
        intro off
        simp only [List.zipIdx_cons, List.map_cons, compileOneFn]
        congr 1
        · split <;> rfl
        · exact ih (off + 1)
    exact h p 0
  rw [h1]
  simpa using (sec3UserTypes_eq_zipIdx Lyt directRank (progParamArity p).toList 0).symm

theorem directRankWf_eq (p : L.Prog) (fnTree : L.NTree) (rank : Array Nat) (maxR : Nat) :
    directRankWf p fnTree rank maxR =
    (p.zipIdx 0).all (fun x => fnDirectRankWf fnTree rank maxR x.2 x.1.2) := by
  rfl

theorem map_encodeCode_compileProgFnsIter (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree)
    (nlocalsArr directRank : Array Nat) (p : L.Prog) :
    (compileProgFnsIter tab Lyt fnTree nlocalsArr directRank p).map encodeCode =
    (p.zipIdx 0).map (fun x =>
      encodeCode (compileOneFn tab Lyt fnTree nlocalsArr directRank x.2 x.1.2)) := by
  simp only [compileProgFnsIter, List.map_map]; rfl

/-- Compute the Section 3 (Function) bytes directly from `arity : Array Nat` and `cfg.directRank`
    in linear O(n) time without touching `p`. -/
def sec3FromArity (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) (checkIdx : Nat)
    (arity : Array Nat) : List UInt8 :=
  let h := Lyt.helperFuncs.map (fun f => encodeULEB f.typeIdx)
  let u := sec3UserTypes Lyt arity.toList cfg.directRank.toList
  let d := (Driver.driverFuncs tab Lyt cfg checkIdx).map (fun f => encodeULEB f.typeIdx)
  let nFuncs := Lyt.helperCount + arity.size + 7
  encodeSection 0x03 (encodeULEB nFuncs ++ (h.flatten ++ u.flatten ++ d.flatten))

/-- Compute the Section 11 (Data) header bytes (everything before raw `tab.rom`) using only `tab.romLen`. -/
def dataHdrFromLen (memRom romLen : Nat) : List UInt8 :=
  let hdr := if memRom == 0 then [0x00] else [0x02] ++ encodeULEB memRom
  let segHdr := hdr ++ [0x42] ++ encodeSLEB64 0 ++ [0x0B] ++ encodeULEB romLen
  let payload := encodeULEB 1 ++ segHdr
  [0x0B] ++ encodeULEB (payload.length + romLen) ++ payload

/-- Compute the complete Wasm prefix (magic + version + sections 1..9 + section 10 header)
    from `arity` and `codeSecLen` without touching `p`'s function bodies or `tab.rom`. -/
def wasmHdrFromParts (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) (checkIdx : Nat)
    (arity : Array Nat) (codeSecLen : Nat) : List UInt8 :=
  let nFuncs := Lyt.helperCount + arity.size + 7
  wasmHeader ++
  encodeOptSection 0x01 Lyt.typeSection encodeFuncType ++
  sec3FromArity tab Lyt cfg checkIdx arity ++
  encodeOptSection 0x04 Lyt.tableSection encodeTable ++
  encodeOptSection 0x05 Lyt.memSection encodeLimits ++
  encodeOptSection 0x06 Lyt.globalSection encodeGlobal ++
  encodeOptSection 0x07 (Driver.checkerExports tab Lyt cfg) encodeExport ++
  encodeOptSection 0x09 Lyt.elemSection encodeElemSeg ++
  [0x0A] ++ encodeULEB codeSecLen ++ encodeULEB nFuncs

theorem encodeModule_compileCheckerModule_split
    {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {Lyt : WasmLayout} {arity nlocalsArr : Array Nat} {checkIdx codeSecLen : Nat}
    {hdrB helpersB userB driversB dataHdrB romB : List UInt8}
    (hLyt : driverLayout tab p cfg = Lyt)
    (hArity : progParamArity p = arity)
    (hNLocals : progNLocals p = nlocalsArr)
    (hck : (fnTree.find (L.nameCode cfg.checkFn)).getD 0 = checkIdx)
    (hromNe : tab.rom.isEmpty = false)
    (hhelpers : (Lyt.helperFuncs.map encodeCode).flatten = helpersB)
    (huser : ((p.zipIdx 0).map fun x =>
        encodeCode (compileOneFn tab Lyt fnTree nlocalsArr cfg.directRank x.2 x.1.2)).flatten = userB)
    (hdrivers : ((Driver.driverFuncs tab Lyt cfg checkIdx).map encodeCode).flatten = driversB)
    (hcodeLen : (encodeULEB (Lyt.helperCount + arity.size + 7)).length +
        helpersB.length + userB.length + driversB.length = codeSecLen)
    (hhdr : wasmHdrFromParts tab Lyt cfg checkIdx arity codeSecLen = hdrB)
    (hdataHdr : dataHdrFromLen Lyt.memRom tab.romLen = dataHdrB)
    (hromEq : tab.rom = romB) :
    encodeModule (compileCheckerModule tab fnTree p cfg) =
      hdrB ++ helpersB ++ userB ++ driversB ++ dataHdrB ++ romB := by
  have hAritySz : arity.size = p.length := by
    rw [← hArity]; simp [progParamArity]
  let funcs := Lyt.helperFuncs ++
    compileProgFnsIter tab Lyt fnTree nlocalsArr cfg.directRank p ++
    Driver.driverFuncs tab Lyt cfg checkIdx
  have hFuncsLen : funcs.length = Lyt.helperCount + arity.size + 7 := by
    simp only [funcs, List.length_append, WasmLayout.helperFuncs_length,
      compileProgFnsIter_length, Driver.driverFuncs_length, hAritySz]
  have hFuncsNe : funcs.isEmpty = false := by
    cases h : funcs with
    | nil =>
      have : funcs.length = 0 := by simp [h]
      omega
    | cons _ _ => rfl
  have hSec3Body : (funcs.map (fun f => encodeULEB f.typeIdx)).flatten =
      (Lyt.helperFuncs.map (fun f => encodeULEB f.typeIdx)).flatten ++
      (sec3UserTypes Lyt arity.toList cfg.directRank.toList).flatten ++
      ((Driver.driverFuncs tab Lyt cfg checkIdx).map (fun f => encodeULEB f.typeIdx)).flatten := by
    simp only [funcs, List.map_append, List.flatten_append, map_typeIdx_compileProgFnsIter, hArity]
  have flatMap_eq : ∀ {α β : Type} (f : α → List β) (l : List α), l.flatMap f = (l.map f).flatten := by
    intro α β f l; induction l with | nil => rfl | cons a tl ih => simp [ih]
  have hSec3 : encodeOptSection 0x03 funcs (fun f => encodeULEB f.typeIdx) =
      sec3FromArity tab Lyt cfg checkIdx arity := by
    simp only [encodeOptSection, hFuncsNe, Bool.false_eq_true, ↓reduceIte,
      encodeVec, flatMap_eq, hFuncsLen, hSec3Body, sec3FromArity]
  have hCodeBody : (funcs.map encodeCode).flatten = helpersB ++ userB ++ driversB := by
    simp only [funcs, List.map_append, List.flatten_append,
      map_encodeCode_compileProgFnsIter, hhelpers, huser, hdrivers]
  have hSec10 : encodeOptSection 0x0A funcs encodeCode =
      ([0x0A] ++ encodeULEB codeSecLen ++ encodeULEB (Lyt.helperCount + arity.size + 7)) ++
      helpersB ++ userB ++ driversB := by
    simp only [encodeOptSection, hFuncsNe, Bool.false_eq_true, ↓reduceIte,
      encodeSection, encodeVec, flatMap_eq, hFuncsLen, hCodeBody]
    have hplen : (encodeULEB (Lyt.helperCount + arity.size + 7) ++ (helpersB ++ userB ++ driversB)).length =
        codeSecLen := by
      simp only [List.length_append]
      omega
    rw [hplen]
    simp only [List.append_assoc]
  have hSec11 : encodeOptSection 0x0B (Driver.romDataSegs tab Lyt) encodeDataSeg =
      dataHdrB ++ romB := by
    rw [← hdataHdr, ← hromEq]
    unfold Driver.romDataSegs
    simp only [hromNe, Bool.false_eq_true, ↓reduceIte]
    unfold encodeOptSection
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    unfold encodeSection encodeVec encodeDataSeg encodeBytes dataHdrFromLen
    simp only [List.length_singleton, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, tab.romLen_eq, ↓reduceIte]
    have hlen11 : (encodeULEB 1 ++
        ((if Lyt.memRom == 0 then [0x00] else [0x02] ++ encodeULEB Lyt.memRom) ++
          ([0x42] ++ encodeSLEB64 0 ++ [0x0B]) ++ (encodeULEB tab.rom.length ++ tab.rom))).length =
        (encodeULEB 1 ++
        ((if Lyt.memRom == 0 then [0x00] else [0x02] ++ encodeULEB Lyt.memRom) ++
          [0x42] ++ encodeSLEB64 0 ++ [0x0B] ++ encodeULEB tab.rom.length)).length + tab.rom.length := by
      simp only [List.length_append]; omega
    rw [hlen11]
    simp only [List.append_assoc]
  unfold encodeModule compileCheckerModule
  dsimp only []
  rw [hLyt, hNLocals, hck]
  change wasmHeader ++
    encodeOptSection 0x01 Lyt.typeSection encodeFuncType ++
    encodeOptSection 0x03 funcs (fun f => encodeULEB f.typeIdx) ++
    encodeOptSection 0x04 Lyt.tableSection encodeTable ++
    encodeOptSection 0x05 Lyt.memSection encodeLimits ++
    encodeOptSection 0x06 Lyt.globalSection encodeGlobal ++
    encodeOptSection 0x07 (Driver.checkerExports tab Lyt cfg) encodeExport ++
    encodeOptSection 0x09 Lyt.elemSection encodeElemSeg ++
    encodeOptSection 0x0A funcs encodeCode ++
    encodeOptSection 0x0B (Driver.romDataSegs tab Lyt) encodeDataSeg = _
  rw [hSec3, hSec10, hSec11, ← hhdr]
  unfold wasmHdrFromParts
  simp only [List.append_assoc]

end ConAguaWasm.Bridge
