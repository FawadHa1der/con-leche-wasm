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

theorem map_typeIdx_compileProgFns (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree) (p : L.Prog) :
    (compileProgFns tab Lyt fnTree p).map (fun f => encodeULEB f.typeIdx) =
    (progParamArity p).toList.map (fun k => encodeULEB (Lyt.tyVoid k)) := by
  simp [compileProgFns, compileFn, progParamArity, List.map_map, Function.comp]

theorem map_encodeCode_compileProgFns (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree) (p : L.Prog) :
    (compileProgFns tab Lyt fnTree p).map encodeCode =
    p.map (fun x => encodeCode (compileFn tab Lyt fnTree x.2)) := by
  simp [compileProgFns, List.map_map, Function.comp]

/-- Compute the Section 3 (Function) bytes directly from `arity : Array Nat` without touching `p`. -/
def sec3FromArity (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) (checkIdx : Nat)
    (arity : Array Nat) : List UInt8 :=
  let h := Lyt.helperFuncs.map (fun f => encodeULEB f.typeIdx)
  let u := arity.toList.map (fun k => encodeULEB (Lyt.tyVoid k))
  let d := (Driver.driverFuncs tab Lyt cfg checkIdx).map (fun f => encodeULEB f.typeIdx)
  let nFuncs := Lyt.helperCount + arity.size + 7
  encodeSection 0x03 (encodeULEB nFuncs ++ (h.flatten ++ u.flatten ++ d.flatten))

/-- Compute the Section 11 (Data) header bytes (everything before raw `tab.rom`) using only `tab.romLen`. -/
def dataHdrFromLen (memRom romLen : Nat) : List UInt8 :=
  let hdr := if memRom == 0 then [0x00] else [0x02] ++ encodeULEB memRom
  let segHdr := hdr ++ [0x42] ++ encodeSLEB64 0 ++ [0x0B] ++ encodeULEB romLen
  let payload := encodeULEB 1 ++ segHdr
  [0x0B] ++ encodeULEB (payload.length + romLen) ++ payload

/-- Compute the complete Wasm prefix (magic + version + sections 1..7 + section 10 header)
    from `arity` and `codeSecLen` without touching `p`'s function bodies or `tab.rom`. -/
def wasmHdrFromParts (tab : L.Tab) (Lyt : WasmLayout) (cfg : DriverConfig) (checkIdx : Nat)
    (arity : Array Nat) (codeSecLen : Nat) : List UInt8 :=
  let nFuncs := Lyt.helperCount + arity.size + 7
  wasmHeader ++
  encodeOptSection 0x01 Lyt.typeSection encodeFuncType ++
  sec3FromArity tab Lyt cfg checkIdx arity ++
  encodeOptSection 0x05 Lyt.memSection encodeLimits ++
  encodeOptSection 0x06 Lyt.globalSection encodeGlobal ++
  encodeOptSection 0x07 (Driver.checkerExports tab Lyt cfg) encodeExport ++
  [0x0A] ++ encodeULEB codeSecLen ++ encodeULEB nFuncs

theorem encodeModule_compileCheckerModule_split
    {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {Lyt : WasmLayout} {arity : Array Nat} {checkIdx codeSecLen : Nat}
    {hdrB helpersB userB driversB dataHdrB romB : List UInt8}
    (hLyt : driverLayout tab p cfg = Lyt)
    (hArity : progParamArity p = arity)
    (hck : (fnTree.find (L.nameCode cfg.checkFn)).getD 0 = checkIdx)
    (hromNe : tab.rom.isEmpty = false)
    (hhelpers : (Lyt.helperFuncs.map encodeCode).flatten = helpersB)
    (huser : (p.map fun x => encodeCode (compileFn tab Lyt fnTree x.2)).flatten = userB)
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
  let funcs := Lyt.helperFuncs ++ compileProgFns tab Lyt fnTree p ++ Driver.driverFuncs tab Lyt cfg checkIdx
  have hFuncsLen : funcs.length = Lyt.helperCount + arity.size + 7 := by
    simp only [funcs, List.length_append, WasmLayout.helperFuncs_length,
      compileProgFns, List.length_map, Driver.driverFuncs_length, hAritySz]
  have hFuncsNe : funcs.isEmpty = false := by
    cases h : funcs with
    | nil =>
      have : funcs.length = 0 := by simp [h]
      omega
    | cons _ _ => rfl
  have hSec3Body : (funcs.map (fun f => encodeULEB f.typeIdx)).flatten =
      (Lyt.helperFuncs.map (fun f => encodeULEB f.typeIdx)).flatten ++
      (arity.toList.map (fun k => encodeULEB (Lyt.tyVoid k))).flatten ++
      ((Driver.driverFuncs tab Lyt cfg checkIdx).map (fun f => encodeULEB f.typeIdx)).flatten := by
    simp only [funcs, List.map_append, List.flatten_append, map_typeIdx_compileProgFns, hArity]
  have flatMap_eq : ∀ {α β : Type} (f : α → List β) (l : List α), l.flatMap f = (l.map f).flatten := by
    intro α β f l; induction l with | nil => rfl | cons a tl ih => simp [ih]
  have hSec3 : encodeOptSection 0x03 funcs (fun f => encodeULEB f.typeIdx) =
      sec3FromArity tab Lyt cfg checkIdx arity := by
    simp only [encodeOptSection, hFuncsNe, Bool.false_eq_true, ↓reduceIte,
      encodeVec, flatMap_eq, hFuncsLen, hSec3Body, sec3FromArity]
  have hCodeBody : (funcs.map encodeCode).flatten = helpersB ++ userB ++ driversB := by
    simp only [funcs, List.map_append, List.flatten_append,
      map_encodeCode_compileProgFns, hhelpers, huser, hdrivers]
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
  rw [hLyt, hck]
  change wasmHeader ++
    encodeOptSection 0x01 Lyt.typeSection encodeFuncType ++
    encodeOptSection 0x03 funcs (fun f => encodeULEB f.typeIdx) ++
    encodeOptSection 0x05 Lyt.memSection encodeLimits ++
    encodeOptSection 0x06 Lyt.globalSection encodeGlobal ++
    encodeOptSection 0x07 (Driver.checkerExports tab Lyt cfg) encodeExport ++
    encodeOptSection 0x0A funcs encodeCode ++
    encodeOptSection 0x0B (Driver.romDataSegs tab Lyt) encodeDataSeg = _
  rw [hSec3, hSec10, hSec11, ← hhdr]
  unfold wasmHdrFromParts
  simp only [List.append_assoc]

end ConAguaWasm.Bridge
