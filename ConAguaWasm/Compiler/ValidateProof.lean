import ConAguaWasm.Wasm.Validate
import ConAguaWasm.Compiler.BinWfProof

/-!
# Parametric Static Validation Proof (`ConAguaWasm.Compiler.ValidateProof`)

Proves parametrically in Lean's kernel (ZERO `sorry`, ZERO `native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`):

```lean
theorem validateModule_compileCheckerModule
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg)
    (hnres : 1 ≤ tab.nres) :
    Wasm.validateModule (compileCheckerModule tab fnTree p cfg) = true
```

Combined with `CheckerWf.lean`, this immediately certifies in O(1) kernel time that the
compiled `checkerModule` (and hence the committed 1,073,073-byte Wasm64 `checker.wasm`
binary via `checkerWasm_decode`) satisfies WebAssembly 3.0's static type, limit, export,
mutability, alignment, and `memory64` addressing rules.
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-! ## Structural lookup helpers for `compileCheckerModule` -/

private theorem replicate_add_eq {α : Type} (m n : Nat) (a : α) :
    List.replicate m a ++ List.replicate n a = List.replicate (m + n) a := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih, Nat.succ_add]

private theorem typeSection_length (Lyt : WasmLayout) :
    Lyt.typeSection.length = Lyt.maxParams + 6 := by
  simp [WasmLayout.typeSection]

private theorem typeSection_get_void (Lyt : WasmLayout) {k : Nat} (hk : k ≤ Lyt.maxParams) :
    Lyt.typeSection[Lyt.tyVoid k]? = some { params := List.replicate k .i64, results := [] } := by
  simp only [WasmLayout.typeSection, WasmLayout.tyVoid]
  rw [List.getElem?_append_left (by simp; omega)]
  simp [List.getElem?_map, List.getElem?_range (by omega : k < Lyt.maxParams + 1)]

private theorem typeSection_get_1 (Lyt : WasmLayout) :
    Lyt.typeSection[Lyt.tyI64ToI64]? = some { params := [.i64], results := [.i64] } := by
  simp only [WasmLayout.typeSection, WasmLayout.tyI64ToI64]
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem typeSection_get_2 (Lyt : WasmLayout) :
    Lyt.typeSection[Lyt.tyI64I64ToI64]? = some { params := [.i64, .i64], results := [.i64] } := by
  simp only [WasmLayout.typeSection, WasmLayout.tyI64I64ToI64]
  rw [List.getElem?_append_right (by simp)]
  have : Lyt.maxParams + 2 - (Lyt.maxParams + 1) = 1 := by omega
  simp [this]

private theorem typeSection_get_1i32 (Lyt : WasmLayout) :
    Lyt.typeSection[Lyt.tyI64I32ToI64]? = some { params := [.i64, .i32], results := [.i64] } := by
  simp only [WasmLayout.typeSection, WasmLayout.tyI64I32ToI64]
  rw [List.getElem?_append_right (by simp)]
  have : Lyt.maxParams + 3 - (Lyt.maxParams + 1) = 2 := by omega
  simp [this]

private theorem typeSection_get_2i32 (Lyt : WasmLayout) :
    Lyt.typeSection[Lyt.tyI64I64I32ToI64]? = some { params := [.i64, .i64, .i32], results := [.i64] } := by
  simp only [WasmLayout.typeSection, WasmLayout.tyI64I64I32ToI64]
  rw [List.getElem?_append_right (by simp)]
  have : Lyt.maxParams + 4 - (Lyt.maxParams + 1) = 3 := by omega
  simp [this]

private theorem typeSection_get_3 (Lyt : WasmLayout) :
    Lyt.typeSection[Lyt.tyI64I64I64ToI64]? = some { params := [.i64, .i64, .i64], results := [.i64] } := by
  simp only [WasmLayout.typeSection, WasmLayout.tyI64I64I64ToI64]
  rw [List.getElem?_append_right (by simp)]
  have : Lyt.maxParams + 5 - (Lyt.maxParams + 1) = 4 := by omega
  simp [this]

private theorem memSection_length (Lyt : WasmLayout) :
    Lyt.memSection.length = Lyt.totalMems := by
  simp [WasmLayout.memSection, WasmLayout.totalMems]

private theorem memSection_is64 (Lyt : WasmLayout) {idx : Nat} (h : idx < Lyt.totalMems) :
    ∃ lim, Lyt.memSection[idx]? = some lim ∧ lim.is64 = true := by
  simp only [WasmLayout.memSection, WasmLayout.totalMems] at h ⊢
  by_cases h1 : idx < Lyt.nb + Lyt.nw
  · rw [List.getElem?_append_left (by simp; omega)]
    exact ⟨{ min := 0, max := some capPages, is64 := true }, by simp [h1], rfl⟩
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rcases (show idx - (Lyt.nb + Lyt.nw) = 0 ∨ idx - (Lyt.nb + Lyt.nw) = 1 ∨ idx - (Lyt.nb + Lyt.nw) = 2 by omega) with
      h0 | h0 | h0 <;> rw [h0]
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩

private theorem globalSection_length (Lyt : WasmLayout) :
    Lyt.globalSection.length = Lyt.totalGlobals := by
  simp [WasmLayout.globalSection, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]
  omega

private theorem globalSection_get_0 (Lyt : WasmLayout) :
    Lyt.globalSection[Lyt.gStatus]? = some { ty := .i32, mutable := true, init := .i32 0 } := rfl

private theorem globalSection_get_1 (Lyt : WasmLayout) :
    Lyt.globalSection[Lyt.gFrozenRO]? = some { ty := .i32, mutable := true, init := .i32 0 } := rfl

private theorem globalSection_get_i64 (Lyt : WasmLayout) {idx : Nat} (h1 : 2 ≤ idx) (h2 : idx < Lyt.totalGlobals) :
    Lyt.globalSection[idx]? = some { ty := .i64, mutable := true, init := .i64 0 } := by
  simp only [WasmLayout.globalSection]
  by_cases hlt : idx < 4
  · rcases (show idx = 2 ∨ idx = 3 by omega) with rfl | rfl <;> rfl
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_nil]
    rw [List.getElem?_replicate]
    have hlt2 : idx - 4 < Lyt.nres + Lyt.ng + Lyt.nb + Lyt.nw + 3 := by
      simp [WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen] at h2; omega
    simp [hlt2]

private theorem validateMemArg_mem64 {Lyt : WasmLayout} {ctx : ValidCtx}
    (hmems : ctx.mems = Lyt.memSection.toArray) {maxAlign al memIdx : Nat}
    (hidx : memIdx < Lyt.totalMems) (hal : al ≤ maxAlign) :
    validateMemArg ctx maxAlign { align := al, memIdx := memIdx, offset := 0 } = some .i64 := by
  obtain ⟨lim, hget, his64⟩ := memSection_is64 Lyt hidx
  have h0 : 0 < 2 ^ 64 := by decide
  simp [validateMemArg, hmems, hget, his64, hal, h0, memAddrType]

private theorem locals_replicate_i64 {n idx : Nat} (h : idx < n) :
    (List.replicate n ValType.i64).toArray[idx]? = some .i64 := by
  simp [h]

private theorem all_typeIdx_lt {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (checkIdx : Nat) :
    let Lyt := driverLayout tab p cfg
    let funcs := Lyt.helperFuncs ++ compileProgFns tab Lyt fnTree p ++ Driver.driverFuncs tab Lyt cfg checkIdx
    ∀ f ∈ funcs, f.typeIdx < Lyt.typeSection.toArray.size := by
  intro Lyt funcs f hf
  have hts : Lyt.typeSection.toArray.size = Lyt.maxParams + 6 := by
    simpa using typeSection_length Lyt
  have hmp : 4 ≤ Lyt.maxParams := progMaxParams_ge p
  rw [hts]
  simp only [funcs, List.mem_append] at hf
  rcases hf with (hh | hp') | hd
  · simp only [WasmLayout.helperFuncs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hh
    rcases hh with ((((((((((((((rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
      ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
      ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
    simp only [WasmLayout.mkFnMulhi, WasmLayout.mkFnLdRom, WasmLayout.mkFnLdRom8x8, WasmLayout.mkFnLdRomSlice,
      WasmLayout.mkFnLdRom8x8Slice, WasmLayout.mkFnLd8, WasmLayout.mkFnSt8, WasmLayout.mkFnLd8x8,
      WasmLayout.mkFnLd64, WasmLayout.mkFnSt64, WasmLayout.mkFnLd32, WasmLayout.mkFnSt32,
      WasmLayout.mkFnLd32h, WasmLayout.mkFnLd64t, WasmLayout.mkFnSt64t, WasmLayout.mkFnLd32t,
      WasmLayout.mkFnSt32t, WasmLayout.mkFnLd32ht, WasmLayout.mkFnLen64t,
      WasmLayout.tyVoid, WasmLayout.tyI64ToI64, WasmLayout.tyI64I64ToI64, WasmLayout.tyI64I32ToI64,
      WasmLayout.tyI64I64I32ToI64, WasmLayout.tyI64I64I64ToI64] <;> omega
  · simp only [compileProgFns, List.mem_map] at hp'
    obtain ⟨⟨name, fd⟩, hmem, rfl⟩ := hp'
    have hle : fd.nparams ≤ Lyt.maxParams := progMaxParams_ge_mem hmem
    simp only [compileFn, WasmLayout.tyVoid]; omega
  · simp only [Driver.driverFuncs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Driver.mkFnCopyInFromSol, Driver.mkFnCopyHdrfFromOut, Driver.mkFnCaStart, Driver.mkFnCaStartC,
      Driver.mkFnCaStartA, Driver.mkFnCaStartAC, Driver.mkFnCaCheckB,
      WasmLayout.tyVoid, WasmLayout.tyI64I64ToI64, WasmLayout.tyI64I64I64ToI64] <;> omega

/-! ## Resolved `funcTypes` specification for `compileCheckerModule` -/

private structure ModCtxWf (tab : L.Tab) (Lyt : WasmLayout) (p : L.Prog) (checkIdx : Nat)
    (funcTypes : Array FuncType) : Prop where
  fnMulhi : funcTypes[Lyt.fnMulhi]? = some { params := [.i64, .i64], results := [.i64] }
  fnLdRom : funcTypes[Lyt.fnLdRom]? = some { params := [.i64], results := [.i64] }
  fnLdRom8x8 : funcTypes[Lyt.fnLdRom8x8]? = some { params := [.i64], results := [.i64] }
  fnLdRomSlice : funcTypes[Lyt.fnLdRomSlice]? = some { params := [.i64, .i64, .i64], results := [.i64] }
  fnLdRom8x8Slice : funcTypes[Lyt.fnLdRom8x8Slice]? = some { params := [.i64, .i64, .i64], results := [.i64] }
  fnLd8 : ∀ q < Lyt.nb, funcTypes[Lyt.fnLd8 q]? = some { params := [.i64], results := [.i64] }
  fnSt8 : ∀ q < Lyt.nb, funcTypes[Lyt.fnSt8 q]? = some { params := [.i64, .i64], results := [] }
  fnLd8x8 : ∀ q < Lyt.nb, funcTypes[Lyt.fnLd8x8 q]? = some { params := [.i64], results := [.i64] }
  fnLd64 : ∀ j < Lyt.nw, funcTypes[Lyt.fnLd64 j]? = some { params := [.i64], results := [.i64] }
  fnSt64 : ∀ j < Lyt.nw, funcTypes[Lyt.fnSt64 j]? = some { params := [.i64, .i64], results := [] }
  fnLd32 : ∀ j < Lyt.nw, funcTypes[Lyt.fnLd32 j]? = some { params := [.i64], results := [.i64] }
  fnSt32 : ∀ j < Lyt.nw, funcTypes[Lyt.fnSt32 j]? = some { params := [.i64, .i64], results := [] }
  fnLd32h : ∀ j < Lyt.nw, funcTypes[Lyt.fnLd32h j]? = some { params := [.i64, .i32], results := [.i64] }
  fnLd64t : ∀ j < Lyt.nw, funcTypes[Lyt.fnLd64t j]? = some { params := [.i64, .i64], results := [.i64] }
  fnSt64t : ∀ j < Lyt.nw, funcTypes[Lyt.fnSt64t j]? = some { params := [.i64, .i64, .i64], results := [] }
  fnLd32t : ∀ j < Lyt.nw, funcTypes[Lyt.fnLd32t j]? = some { params := [.i64, .i64], results := [.i64] }
  fnSt32t : ∀ j < Lyt.nw, funcTypes[Lyt.fnSt32t j]? = some { params := [.i64, .i64, .i64], results := [] }
  fnLd32ht : ∀ j < Lyt.nw, funcTypes[Lyt.fnLd32ht j]? = some { params := [.i64, .i64, .i32], results := [.i64] }
  fnLen64t : ∀ j < Lyt.nw, funcTypes[Lyt.fnLen64t j]? = some { params := [.i64], results := [.i64] }
  fnOfL : ∀ idx name fd, p[idx]? = some (name, fd) →
    funcTypes[Lyt.fnOfL idx]? = some { params := List.replicate fd.nparams .i64, results := [] }
  fnCopyInFromSol : funcTypes[Lyt.fnCopyInFromSol]? = some { params := [.i64], results := [] }
  fnCopyHdrfFromOut : funcTypes[Lyt.fnCopyHdrfFromOut]? = some { params := [], results := [] }
  fnCheck : funcTypes[Lyt.fnOfL checkIdx]? = some { params := [], results := [] }

private theorem funcTypes_getElem?_of_func {types : List FuncType} {funcs : List Func} {i : Nat} {f : Func}
    (hf : funcs[i]? = some f) {ft : FuncType} (hft : types[f.typeIdx]? = some ft) :
    (funcs.map fun g => types.toArray[g.typeIdx]!).toArray[i]? = some ft := by
  have hlt : f.typeIdx < types.toArray.size := by
    simpa using (List.getElem?_eq_some_iff.mp hft).1
  have hget : types.toArray[f.typeIdx]! = ft := by
    rw [getElem!_pos types.toArray f.typeIdx hlt]
    simpa using (List.getElem?_eq_some_iff.mp hft).2
  rw [List.getElem?_toArray, List.getElem?_map, hf]
  simp only [Option.map_some, hget]

private theorem modCtxWf_of {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hcfg : DriverCfgWf tab fnTree p cfg) :
    let Lyt := driverLayout tab p cfg
    let checkIdx := (fnTree.find (L.nameCode cfg.checkFn)).getD 0
    let funcs := Lyt.helperFuncs ++ compileProgFns tab Lyt fnTree p ++ Driver.driverFuncs tab Lyt cfg checkIdx
    let funcTypes := (funcs.map fun f => Lyt.typeSection.toArray[f.typeIdx]!).toArray
    ModCtxWf tab Lyt p checkIdx funcTypes := by
  intro Lyt checkIdx funcs funcTypes
  have hmp : 4 ≤ Lyt.maxParams := progMaxParams_ge p
  have hHelperLen : Lyt.helperFuncs.length = Lyt.helperCount := Lyt.helperFuncs_length
  have hProgLen : (compileProgFns tab Lyt fnTree p).length = p.length := by simp [compileProgFns]
  have hLookupH : ∀ (i : Nat) (f : Func), Lyt.helperFuncs[i]? = some f → funcs[i]? = some f := by
    intro i f hi
    have hlt : i < Lyt.helperFuncs.length := (List.getElem?_eq_some_iff.mp hi).1
    simp only [funcs, List.append_assoc]
    rw [List.getElem?_append_left hlt]; exact hi
  have hHelpPre : ∀ {l r : List Func} {i : Nat} {f : Func},
      l[i]? = some f → (l ++ r)[i]? = some f := fun {l r i f} h => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  have hHelpLast : ∀ (offset n : Nat) (mk : Nat → Func) (xs : List Func) (i : Nat),
      xs.length = offset → i < n →
      (xs ++ (List.range n).map mk)[offset + i]? = some (mk i) := by
    intro offset n mk xs i hxs hi
    rw [← hxs, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp [hi]
  have hGetL : ∀ (idx : Nat) (name : L.FnName) (fd : L.FunDecl), p[idx]? = some (name, fd) →
      funcs[Lyt.fnOfL idx]? = some (compileFn tab Lyt fnTree fd) := by
    intro idx name fd hget
    have hidx : idx < p.length := (List.getElem?_eq_some_iff.mp hget).1
    simp only [funcs, WasmLayout.fnOfL]
    rw [List.getElem?_append_left (by rw [List.length_append, hHelperLen, hProgLen]; omega)]
    rw [List.getElem?_append_right (by rw [hHelperLen]; exact Nat.le_add_right _ _)]
    simp [hHelperLen, compileProgFns, List.getElem?_map, hget]
  have hGetD : ∀ (k : Nat), k < 7 →
      funcs[Lyt.drvBase + k]? = (Driver.driverFuncs tab Lyt cfg checkIdx)[k]? := by
    intro k hk
    have hlen : (Lyt.helperFuncs ++ compileProgFns tab Lyt fnTree p).length = Lyt.drvBase := by
      rw [List.length_append, hHelperLen, hProgLen]; rfl
    simp only [funcs]
    rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _)]
    simp [hlen]
  obtain ⟨cIdx, cFd, hfind, hcget, _, hcnp⟩ := hcfg.checkIdx
  have hchkEq : checkIdx = cIdx := by simp [checkIdx, hfind]
  refine {
    fnMulhi := funcTypes_getElem?_of_func (hLookupH 0 Lyt.mkFnMulhi (by simp [WasmLayout.helperFuncs])) (typeSection_get_2 Lyt)
    fnLdRom := funcTypes_getElem?_of_func (hLookupH 1 Lyt.mkFnLdRom (by simp [WasmLayout.helperFuncs])) (typeSection_get_1 Lyt)
    fnLdRom8x8 := funcTypes_getElem?_of_func (hLookupH 2 Lyt.mkFnLdRom8x8 (by simp [WasmLayout.helperFuncs])) (typeSection_get_1 Lyt)
    fnLdRomSlice := funcTypes_getElem?_of_func (hLookupH 3 Lyt.mkFnLdRomSlice (by simp [WasmLayout.helperFuncs])) (typeSection_get_3 Lyt)
    fnLdRom8x8Slice := funcTypes_getElem?_of_func (hLookupH 4 Lyt.mkFnLdRom8x8Slice (by simp [WasmLayout.helperFuncs])) (typeSection_get_3 Lyt)
    fnLd8 := fun q hq => funcTypes_getElem?_of_func (hLookupH _ _ (by
      simp only [WasmLayout.helperFuncs, WasmLayout.fnLd8]
      exact hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre
        (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre
          (hHelpLast 5 Lyt.nb Lyt.mkFnLd8 _ q (by simp) hq))))))))))))))) (typeSection_get_1 Lyt)
    fnSt8 := fun q hq => funcTypes_getElem?_of_func (hLookupH _ _ (by
      simp only [WasmLayout.helperFuncs, WasmLayout.fnSt8]
      exact hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre
        (hHelpPre (hHelpPre (hHelpPre (hHelpPre
          (hHelpLast (5 + Lyt.nb) Lyt.nb Lyt.mkFnSt8 _ q (by simp; omega) hq)))))))))))))) (typeSection_get_void Lyt (k := 2) (by omega))
    fnLd8x8 := fun q hq => funcTypes_getElem?_of_func (hLookupH _ _ (by
      simp only [WasmLayout.helperFuncs, WasmLayout.fnLd8x8]
      exact hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre
        (hHelpPre (hHelpPre (hHelpPre
          (hHelpLast (5 + 2 * Lyt.nb) Lyt.nb Lyt.mkFnLd8x8 _ q (by simp; omega) hq))))))))))))) (typeSection_get_1 Lyt)
    fnLd64 := fun j hj => funcTypes_getElem?_of_func (hLookupH _ _ (by
      simp only [WasmLayout.helperFuncs, WasmLayout.fnLd64, WasmLayout.wordFnBase]
      exact hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre
        (hHelpPre (hHelpPre
          (hHelpLast (5 + 3 * Lyt.nb) Lyt.nw Lyt.mkFnLd64 _ j (by simp; omega) hj)))))))))))) (typeSection_get_1 Lyt)
    fnSt64 := fun j hj => funcTypes_getElem?_of_func (hLookupH _ _ (by
      simp only [WasmLayout.helperFuncs, WasmLayout.fnSt64, WasmLayout.wordFnBase]
      exact hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre
        (hHelpPre
          (hHelpLast (5 + 3 * Lyt.nb + Lyt.nw) Lyt.nw Lyt.mkFnSt64 _ j (by simp; omega) hj))))))))))) (typeSection_get_void Lyt (k := 2) (by omega))
    fnLd32 := fun j hj => funcTypes_getElem?_of_func (hLookupH _ _ (by
      simp only [WasmLayout.helperFuncs, WasmLayout.fnLd32, WasmLayout.wordFnBase]
      exact hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre
        (hHelpLast (5 + 3 * Lyt.nb + 2 * Lyt.nw) Lyt.nw Lyt.mkFnLd32 _ j (by simp; omega) hj)))))))))) (typeSection_get_1 Lyt)
    fnSt32 := fun j hj => funcTypes_getElem?_of_func (hLookupH _ _ (by
      simp only [WasmLayout.helperFuncs, WasmLayout.fnSt32, WasmLayout.wordFnBase]
      exact hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre
        (hHelpLast (5 + 3 * Lyt.nb + 3 * Lyt.nw) Lyt.nw Lyt.mkFnSt32 _ j (by simp; omega) hj))))))))) (typeSection_get_void Lyt (k := 2) (by omega))
    fnLd32h := fun j hj => funcTypes_getElem?_of_func (hLookupH _ _ (by
      simp only [WasmLayout.helperFuncs, WasmLayout.fnLd32h, WasmLayout.wordFnBase]
      exact hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre
        (hHelpLast (5 + 3 * Lyt.nb + 4 * Lyt.nw) Lyt.nw Lyt.mkFnLd32h _ j (by simp; omega) hj)))))))) (typeSection_get_1i32 Lyt)
    fnLd64t := fun j hj => funcTypes_getElem?_of_func (hLookupH _ _ (by
      simp only [WasmLayout.helperFuncs, WasmLayout.fnLd64t, WasmLayout.wordFnBase]
      exact hHelpPre (hHelpPre (hHelpPre (hHelpPre (hHelpPre
        (hHelpLast (5 + 3 * Lyt.nb + 5 * Lyt.nw) Lyt.nw Lyt.mkFnLd64t _ j (by simp; omega) hj))))))) (typeSection_get_2 Lyt)
    fnSt64t := fun j hj => funcTypes_getElem?_of_func (hLookupH _ _ (by
      simp only [WasmLayout.helperFuncs, WasmLayout.fnSt64t, WasmLayout.wordFnBase]
      exact hHelpPre (hHelpPre (hHelpPre (hHelpPre
        (hHelpLast (5 + 3 * Lyt.nb + 6 * Lyt.nw) Lyt.nw Lyt.mkFnSt64t _ j (by simp; omega) hj)))))) (typeSection_get_void Lyt (k := 3) (by omega))
    fnLd32t := fun j hj => funcTypes_getElem?_of_func (hLookupH _ _ (by
      simp only [WasmLayout.helperFuncs, WasmLayout.fnLd32t, WasmLayout.wordFnBase]
      exact hHelpPre (hHelpPre (hHelpPre
        (hHelpLast (5 + 3 * Lyt.nb + 7 * Lyt.nw) Lyt.nw Lyt.mkFnLd32t _ j (by simp; omega) hj))))) (typeSection_get_2 Lyt)
    fnSt32t := fun j hj => funcTypes_getElem?_of_func (hLookupH _ _ (by
      simp only [WasmLayout.helperFuncs, WasmLayout.fnSt32t, WasmLayout.wordFnBase]
      exact hHelpPre (hHelpPre
        (hHelpLast (5 + 3 * Lyt.nb + 8 * Lyt.nw) Lyt.nw Lyt.mkFnSt32t _ j (by simp; omega) hj)))) (typeSection_get_void Lyt (k := 3) (by omega))
    fnLd32ht := fun j hj => funcTypes_getElem?_of_func (hLookupH _ _ (by
      simp only [WasmLayout.helperFuncs, WasmLayout.fnLd32ht, WasmLayout.wordFnBase]
      exact hHelpPre
        (hHelpLast (5 + 3 * Lyt.nb + 9 * Lyt.nw) Lyt.nw Lyt.mkFnLd32ht _ j (by simp; omega) hj))) (typeSection_get_2i32 Lyt)
    fnLen64t := fun j hj => funcTypes_getElem?_of_func (hLookupH _ _ (by
      simp only [WasmLayout.helperFuncs, WasmLayout.fnLen64t, WasmLayout.wordFnBase]
      exact hHelpLast (5 + 3 * Lyt.nb + 10 * Lyt.nw) Lyt.nw Lyt.mkFnLen64t _ j (by simp; omega) hj)) (typeSection_get_1 Lyt)
    fnOfL := fun idx name fd hget =>
      funcTypes_getElem?_of_func (hGetL idx name fd hget)
        (typeSection_get_void Lyt (k := fd.nparams) (progMaxParams_ge_mem (List.mem_of_getElem? hget)))
    fnCopyInFromSol :=
      funcTypes_getElem?_of_func (hGetD 0 (by decide)) (typeSection_get_void Lyt (k := 1) (by omega))
    fnCopyHdrfFromOut :=
      funcTypes_getElem?_of_func (hGetD 1 (by decide)) (typeSection_get_void Lyt (k := 0) (by omega))
    fnCheck := by
      rw [hchkEq]
      have h := funcTypes_getElem?_of_func (hGetL cIdx cfg.checkFn cFd hcget)
        (typeSection_get_void Lyt (k := cFd.nparams) (progMaxParams_ge_mem (List.mem_of_getElem? hcget)))
      rw [hcnp] at h
      exact h
  }

/-! ## Part 1: Validation of helper functions (`Lyt.helperFuncs`) -/

private theorem validate_emitGrowToWord {ctx : ValidCtx} {Lyt : WasmLayout}
    (hmems : ctx.mems = Lyt.memSection.toArray)
    {memIdx wLoc cLoc nLoc waLoc : Nat}
    (hm : memIdx < Lyt.totalMems)
    (hw : ctx.locals[wLoc]? = some .i64)
    (hc : ctx.locals[cLoc]? = some .i64)
    (hn : ctx.locals[nLoc]? = some .i64)
    (hwa : ctx.locals[waLoc]? = some .i64)
    (s : StackState) :
    validateInstrs ctx (WasmLayout.emitGrowToWord memIdx wLoc cLoc nLoc waLoc) s = some s := by
  obtain ⟨lim, hmem, his64⟩ := memSection_is64 Lyt hm
  simp [WasmLayout.emitGrowToWord, validateInstrs, validateInstr, hmems, hmem, his64, memAddrType,
    hw, hc, hn, hwa, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll,
    StackState.popRev, StackState.checkEnd, BlockType.results]

private theorem validate_frozenGuard {ctx : ValidCtx} {Lyt : WasmLayout}
    (hglobs : ctx.globals = Lyt.globalSection.toArray) (j : Nat) (s : StackState) :
    validateInstrs ctx (Lyt.frozenGuard j) s = some s := by
  unfold WasmLayout.frozenGuard
  split
  · simp [validateInstrs, validateInstr, hglobs, globalSection_get_1,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll,
      StackState.popRev, StackState.checkEnd, BlockType.results]
  · rfl

private theorem validate_helperFuncs {tab : L.Tab} {Lyt : WasmLayout} {p : L.Prog} {checkIdx : Nat}
    {funcTypes : Array FuncType} (hft : ModCtxWf tab Lyt p checkIdx funcTypes)
    (hmp : 4 ≤ Lyt.maxParams) :
    ∀ f ∈ Lyt.helperFuncs,
      validateFunc Lyt.typeSection.toArray funcTypes Lyt.memSection.toArray Lyt.globalSection.toArray f = true := by
  have hmemByte : ∀ q < Lyt.nb, Lyt.memByte q < Lyt.totalMems := fun q hq => by
    simp [WasmLayout.memByte, WasmLayout.totalMems]; omega
  have hmemWord : ∀ j < Lyt.nw, Lyt.memWord j < Lyt.totalMems := fun j hj => by
    simp [WasmLayout.memWord, WasmLayout.totalMems]; omega
  have hmemRom : Lyt.memRom < Lyt.totalMems := by simp [WasmLayout.memRom, WasmLayout.totalMems]
  have hgLen : ∀ k < Lyt.nb + Lyt.nw, Lyt.globalSection[Lyt.gLen k]? =
      some { ty := .i64, mutable := true, init := .i64 0 } := fun k hk =>
    globalSection_get_i64 Lyt (by simp [WasmLayout.gLen]; omega)
      (by simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
  have htier : ∀ j < Lyt.nw, Lyt.tier1Idx j < Lyt.nw := fun j hj => by
    unfold WasmLayout.tier1Idx; split <;> omega
  intro f hf
  simp only [WasmLayout.helperFuncs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hf
  rcases hf with ((((((((((((((rfl | rfl | rfl | rfl | rfl) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) |
    ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) |
    ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · -- mkFnMulhi
    simp [validateFunc, WasmLayout.mkFnMulhi, typeSection_get_2, Func.flatLocals,
      validateInstrs, validateInstr, StackState.push, StackState.pop, StackState.popAll,
      StackState.popRev, StackState.checkEnd]
  · -- mkFnLdRom
    have hm := fun (ctx : ValidCtx) (h : ctx.mems = Lyt.memSection.toArray) =>
      validateMemArg_mem64 h (maxAlign := 0) (al := 0) hmemRom (by decide)
    simp [validateFunc, WasmLayout.mkFnLdRom, typeSection_get_1, Func.flatLocals,
      validateInstrs, validateInstr, hm, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnLdRom8x8
    have hm := fun (ctx : ValidCtx) (h : ctx.mems = Lyt.memSection.toArray) =>
      validateMemArg_mem64 h (maxAlign := 3) (al := 0) hmemRom (by decide)
    by_cases h8 : Lyt.romLen < 8
    · simp [h8, validateFunc, WasmLayout.mkFnLdRom8x8, typeSection_get_1, Func.flatLocals,
        validateInstrs, validateInstr, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
    · simp [h8, validateFunc, WasmLayout.mkFnLdRom8x8, typeSection_get_1, Func.flatLocals,
        validateInstrs, validateInstr, hm, StackState.push, StackState.pushAll, StackState.pop,
        StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnLdRomSlice
    simp [validateFunc, WasmLayout.mkFnLdRomSlice, typeSection_get_3, Func.flatLocals, hft.fnLdRom,
      validateInstrs, validateInstr, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnLdRom8x8Slice
    simp [validateFunc, WasmLayout.mkFnLdRom8x8Slice, typeSection_get_3, Func.flatLocals, hft.fnLdRom8x8,
      validateInstrs, validateInstr, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnLd8
    have hm := fun (ctx : ValidCtx) (h : ctx.mems = Lyt.memSection.toArray) =>
      validateMemArg_mem64 h (maxAlign := 0) (al := 0) (hmemByte q hq) (by decide)
    simp [validateFunc, WasmLayout.mkFnLd8, typeSection_get_1, Func.flatLocals, hgLen q (by omega), hm,
      validateInstrs, validateInstr, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnSt8
    have hm := fun (ctx : ValidCtx) (h : ctx.mems = Lyt.memSection.toArray) =>
      validateMemArg_mem64 h (maxAlign := 0) (al := 0) (hmemByte q hq) (by decide)
    simp [validateFunc, WasmLayout.mkFnSt8, typeSection_get_void Lyt (k := 2) (by omega), Func.flatLocals,
      hgLen q (by omega), hm, validateInstrs, validateInstr, StackState.push, StackState.pushAll,
      StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnLd8x8
    have hm := fun (ctx : ValidCtx) (h : ctx.mems = Lyt.memSection.toArray) =>
      validateMemArg_mem64 h (maxAlign := 3) (al := 0) (hmemByte q hq) (by decide)
    simp [validateFunc, WasmLayout.mkFnLd8x8, typeSection_get_1, Func.flatLocals, hgLen q (by omega), hm,
      validateInstrs, validateInstr, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnLd64
    obtain ⟨lim, hmem, his64⟩ := memSection_is64 Lyt (hmemWord j hj)
    have hm := fun (ctx : ValidCtx) (h : ctx.mems = Lyt.memSection.toArray) =>
      validateMemArg_mem64 h (maxAlign := 3) (al := 3) (hmemWord j hj) (by decide)
    simp [validateFunc, WasmLayout.mkFnLd64, typeSection_get_1, Func.flatLocals,
      hgLen (Lyt.memWord j) (by simp [WasmLayout.memWord]; omega), hmem, his64, memAddrType, hm,
      validateInstrs, validateInstr, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnSt64
    obtain ⟨lim, hmem, his64⟩ := memSection_is64 Lyt (hmemWord j hj)
    have hm := fun (ctx : ValidCtx) (h : ctx.mems = Lyt.memSection.toArray) =>
      validateMemArg_mem64 h (maxAlign := 3) (al := 3) (hmemWord j hj) (by decide)
    simp only [validateFunc, WasmLayout.mkFnSt64, List.getElem?_toArray,
      typeSection_get_void Lyt (k := 2) (by omega), Func.flatLocals]
    rw [validateInstrs_append, validate_frozenGuard rfl j]
    let ctxInner : ValidCtx := {
      funcTypes := funcTypes, mems := Lyt.memSection.toArray, globals := Lyt.globalSection.toArray,
      locals := #[.i64, .i64, .i64, .i64, .i64], results := [], labels := [[], []] }
    have hgrow := validate_emitGrowToWord (Lyt := Lyt) (ctx := ctxInner) rfl (hmemWord j hj)
      (wLoc := 0) (cLoc := 2) (nLoc := 3) (waLoc := 4) rfl rfl rfl rfl
    have hbody : validateInstrs ctxInner
        ([.local_get 1, .i64_eqz, .if_ .empty [.ret] []] ++ WasmLayout.emitGrowToWord (Lyt.memWord j) 0 2 3 4)
        { vals := [], poly := false } = some { vals := [], poly := false } := by
      rw [validateInstrs_append]
      simp [validateInstrs, validateInstr, ctxInner, StackState.push, StackState.pushAll, StackState.pop,
        StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results, hgrow]
    simp only [List.cons_append, List.nil_append, ctxInner] at hbody
    simp [List.replicate, validateInstrs, validateInstr, hgLen (Lyt.memWord j) (by simp [WasmLayout.memWord]; omega),
      hmem, his64, memAddrType, hm, hbody, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnLd32
    obtain ⟨lim, hmem, his64⟩ := memSection_is64 Lyt (hmemWord j hj)
    have hm := fun (ctx : ValidCtx) (h : ctx.mems = Lyt.memSection.toArray) =>
      validateMemArg_mem64 h (maxAlign := 2) (al := 2) (hmemWord j hj) (by decide)
    simp [validateFunc, WasmLayout.mkFnLd32, typeSection_get_1, Func.flatLocals,
      hgLen (Lyt.memWord j) (by simp [WasmLayout.memWord]; omega), hmem, his64, memAddrType, hm,
      validateInstrs, validateInstr, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnSt32
    obtain ⟨lim, hmem, his64⟩ := memSection_is64 Lyt (hmemWord j hj)
    have hm := fun (ctx : ValidCtx) (h : ctx.mems = Lyt.memSection.toArray) =>
      validateMemArg_mem64 h (maxAlign := 2) (al := 2) (hmemWord j hj) (by decide)
    simp only [validateFunc, WasmLayout.mkFnSt32, List.getElem?_toArray,
      typeSection_get_void Lyt (k := 2) (by omega), Func.flatLocals]
    rw [validateInstrs_append, validate_frozenGuard rfl j]
    let ctxInner : ValidCtx := {
      funcTypes := funcTypes, mems := Lyt.memSection.toArray, globals := Lyt.globalSection.toArray,
      locals := #[.i64, .i64, .i64, .i64, .i64, .i64], results := [], labels := [[], []] }
    have hgrow := validate_emitGrowToWord (Lyt := Lyt) (ctx := ctxInner) rfl (hmemWord j hj)
      (wLoc := 2) (cLoc := 3) (nLoc := 4) (waLoc := 5) rfl rfl rfl rfl
    have hbody : validateInstrs ctxInner
        ([.local_get 1, .i64_const 0xFFFFFFFF, .i64_and, .i64_eqz, .if_ .empty [.ret] []] ++
          WasmLayout.emitGrowToWord (Lyt.memWord j) 2 3 4 5)
        { vals := [], poly := false } = some { vals := [], poly := false } := by
      rw [validateInstrs_append]
      simp [validateInstrs, validateInstr, ctxInner, StackState.push, StackState.pushAll, StackState.pop,
        StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results, hgrow]
    simp only [List.cons_append, List.nil_append, ctxInner] at hbody
    simp [List.replicate, validateInstrs, validateInstr, hgLen (Lyt.memWord j) (by simp [WasmLayout.memWord]; omega),
      hmem, his64, memAddrType, hm, hbody, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnLd32h
    obtain ⟨lim, hmem, his64⟩ := memSection_is64 Lyt (hmemWord j hj)
    have hm := fun (ctx : ValidCtx) (h : ctx.mems = Lyt.memSection.toArray) =>
      validateMemArg_mem64 h (maxAlign := 2) (al := 2) (hmemWord j hj) (by decide)
    simp [validateFunc, WasmLayout.mkFnLd32h, typeSection_get_1i32, Func.flatLocals,
      hgLen (Lyt.memWord j) (by simp [WasmLayout.memWord]; omega), hmem, his64, memAddrType, hm,
      validateInstrs, validateInstr, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnLd64t
    simp [validateFunc, WasmLayout.mkFnLd64t, typeSection_get_2, Func.flatLocals,
      hft.fnLd64 j hj, hft.fnLd64 (Lyt.tier1Idx j) (htier j hj),
      validateInstrs, validateInstr, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnSt64t
    simp [validateFunc, WasmLayout.mkFnSt64t, typeSection_get_void Lyt (k := 3) (by omega), Func.flatLocals,
      hft.fnSt64 j hj, hft.fnSt64 (Lyt.tier1Idx j) (htier j hj),
      validateInstrs, validateInstr, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnLd32t
    simp [validateFunc, WasmLayout.mkFnLd32t, typeSection_get_2, Func.flatLocals,
      hft.fnLd32 j hj, hft.fnLd32 (Lyt.tier1Idx j) (htier j hj),
      validateInstrs, validateInstr, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnSt32t
    simp [validateFunc, WasmLayout.mkFnSt32t, typeSection_get_void Lyt (k := 3) (by omega), Func.flatLocals,
      hft.fnSt32 j hj, hft.fnSt32 (Lyt.tier1Idx j) (htier j hj),
      validateInstrs, validateInstr, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnLd32ht
    simp [validateFunc, WasmLayout.mkFnLd32ht, typeSection_get_2i32, Func.flatLocals,
      hft.fnLd32h j hj, hft.fnLd32h (Lyt.tier1Idx j) (htier j hj),
      validateInstrs, validateInstr, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]
  · -- mkFnLen64t
    simp [validateFunc, WasmLayout.mkFnLen64t, typeSection_get_1, Func.flatLocals,
      hgLen (Lyt.memWord j) (by simp [WasmLayout.memWord]; omega),
      hgLen (Lyt.memWord (Lyt.tier1Idx j)) (by have := htier j hj; simp [WasmLayout.memWord]; omega),
      validateInstrs, validateInstr, StackState.push, StackState.pushAll, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd, BlockType.results]

/-! ## Part 2: Validation of compiled L functions (`compileProgFns`) -/

private theorem wordIdx_lt_nw {tab : L.Tab} {Lyt : WasmLayout} (_hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw)
    {s : L.TieredArray} (hs : tab.dom64 s = true) : wordIdx tab s < Lyt.nw := by
  have ⟨hge, hlt⟩ := tab.pos64_lt hs
  simp only [wordIdx]; omega

private theorem validate_compileExpr {tab : L.Tab} {Lyt : WasmLayout} {p : L.Prog} {checkIdx : Nat}
    {ctx : ValidCtx} (hft : ModCtxWf tab Lyt p checkIdx ctx.funcTypes)
    (hglobs : ctx.globals = Lyt.globalSection.toArray)
    (hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw) (hng : Lyt.ng = tab.ng)
    {nloc : Nat} (hloc : ∀ x < nloc, ctx.locals[x]? = some .i64) :
    ∀ (e : L.Expr), exprWf tab nloc e = true → ∀ (s : StackState),
      validateInstrs ctx (compileExpr tab Lyt e) s = some (s.push .i64) := by
  intro e
  induction e with
  | const w =>
    intro _ s; simp [compileExpr, validateInstrs, validateInstr]
  | var x =>
    intro hwf s
    simp only [exprWf, decide_eq_true_eq] at hwf
    simp [compileExpr, validateInstrs, validateInstr, hloc x hwf]
  | bin op a b iha ihb =>
    intro hwf s
    simp only [exprWf, Bool.and_eq_true] at hwf
    simp only [compileExpr, validateInstrs_append, iha hwf.1, ihb hwf.2, validateInstrs_singleton]
    cases op <;> simp [compileBinOp, validateInstr, hft.fnMulhi, StackState.push, StackState.pushAll,
      StackState.pop, StackState.popAll, StackState.popRev]
  | ld8 a i ih =>
    intro hwf s
    simp only [exprWf, Bool.and_eq_true] at hwf
    have hlt : tab.pos8 a < Lyt.nb := by rw [hnb]; exact tab.pos8_lt hwf.1
    simp [compileExpr, validateInstrs_append, ih hwf.2, validateInstrs_singleton, validateInstr,
      hft.fnLd8 _ hlt, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
  | ld64 a i ih =>
    intro hwf s
    simp only [exprWf, Bool.and_eq_true] at hwf
    have hlt := wordIdx_lt_nw hnb hnw hwf.1
    simp [compileExpr, validateInstrs_append, ih hwf.2, validateInstrs_singleton, validateInstr,
      hft.fnLd64 _ hlt, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
  | len8 a =>
    intro hwf s
    have hlt := tab.pos8_lt hwf
    have hg := globalSection_get_i64 Lyt (idx := Lyt.gLen (tab.pos8 a)) (by simp [WasmLayout.gLen]; omega)
      (by simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
    simp [compileExpr, validateInstrs, validateInstr, hglobs, hg]
  | len64 a =>
    intro hwf s
    have ⟨_, hlt⟩ := tab.pos64_lt hwf
    have hg := globalSection_get_i64 Lyt (idx := Lyt.gLen (tab.pos64 ↑a)) (by simp [WasmLayout.gLen]; omega)
      (by simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
    simp [compileExpr, validateInstrs, validateInstr, hglobs, hg]
  | cmpw c a b iha ihb =>
    intro hwf s
    simp only [exprWf, Bool.and_eq_true] at hwf
    simp only [compileExpr, validateInstrs_append, iha hwf.1, ihb hwf.2]
    cases c <;> simp [compileCmp, validateInstrs, validateInstr, StackState.push, StackState.pop]
  | ldc d i ih =>
    intro hwf s
    simp only [exprWf, Bool.and_eq_true] at hwf
    simp [compileExpr, validateInstrs_append, validateInstrs, validateInstr, ih hwf.2, hft.fnLdRomSlice,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
  | glob g =>
    intro hwf s
    simp only [exprWf, decide_eq_true_eq] at hwf
    have hg := globalSection_get_i64 Lyt (idx := Lyt.gVar g.id) (by simp [WasmLayout.gVar]; omega)
      (by simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
    simp [compileExpr, validateInstrs, validateInstr, hglobs, hg]
  | ld64t a t i iht ihi =>
    intro hwf s
    simp only [exprWf, Bool.and_eq_true] at hwf
    have hlt := wordIdx_lt_nw hnb hnw (tab.adj64 a hwf.1.1).1
    simp [compileExpr, validateInstrs_append, iht hwf.1.2, ihi hwf.2, validateInstrs_singleton, validateInstr,
      hft.fnLd64t _ hlt, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
  | len64t a t iht =>
    intro hwf s
    simp only [exprWf, Bool.and_eq_true] at hwf
    have hlt := wordIdx_lt_nw hnb hnw (tab.adj64 a hwf.1).1
    simp [compileExpr, validateInstrs_append, iht hwf.2, validateInstrs_singleton, validateInstr,
      hft.fnLen64t _ hlt, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
  | ld8x8 src i ih =>
    intro hwf s
    simp only [exprWf, Bool.and_eq_true] at hwf
    cases src with
    | arr a =>
      have hlt : tab.pos8 a < Lyt.nb := by rw [hnb]; exact tab.pos8_lt hwf.1
      simp [compileExpr, validateInstrs_append, ih hwf.2, validateInstrs_singleton, validateInstr,
        hft.fnLd8x8 _ hlt, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
    | rom d =>
      simp [compileExpr, validateInstrs_append, validateInstrs, validateInstr, ih hwf.2, hft.fnLdRom8x8Slice,
        StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
  | ld32t a t i iht ihi =>
    intro hwf s
    simp only [exprWf, Bool.and_eq_true] at hwf
    have hlt := wordIdx_lt_nw hnb hnw (tier32Dom_dom0 hwf.1.1)
    simp [compileExpr, validateInstrs_append, iht hwf.1.2, ihi hwf.2, validateInstrs_singleton, validateInstr,
      hft.fnLd32t _ hlt, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
  | ld32h a t i hi iht ihi =>
    intro hwf s
    simp only [exprWf, Bool.and_eq_true] at hwf
    have hlt := wordIdx_lt_nw hnb hnw (tab.adj64 a hwf.1.1).1
    simp [compileExpr, validateInstrs_append, iht hwf.1.2, ihi hwf.2, validateInstrs, validateInstr,
      hft.fnLd32ht _ hlt, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]

private theorem validate_compileCond {tab : L.Tab} {Lyt : WasmLayout} {p : L.Prog} {checkIdx : Nat}
    (hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw) (hng : Lyt.ng = tab.ng) {nloc : Nat} :
    ∀ (c : L.Cond) (ctx : ValidCtx),
      ModCtxWf tab Lyt p checkIdx ctx.funcTypes →
      ctx.globals = Lyt.globalSection.toArray →
      (∀ x < nloc, ctx.locals[x]? = some .i64) →
      condWf tab nloc c = true → ∀ (s : StackState),
      validateInstrs ctx (compileCond tab Lyt c) s = some (s.push .i32) := by
  intro c
  induction c with
  | cmp op a b =>
    intro ctx hft hglobs hloc hwf s
    simp only [condWf, Bool.and_eq_true] at hwf
    simp only [compileCond, validateInstrs_append,
      validate_compileExpr hft hglobs hnb hnw hng hloc a hwf.1,
      validate_compileExpr hft hglobs hnb hnw hng hloc b hwf.2, validateInstrs_singleton]
    cases op <;> simp [compileCmp, validateInstr, StackState.push, StackState.pop]
  | and c1 c2 ih1 ih2 =>
    intro ctx hft hglobs hloc hwf s
    simp only [condWf, Bool.and_eq_true] at hwf
    simp only [compileCond, validateInstrs_append, ih1 ctx hft hglobs hloc hwf.1, validateInstrs_singleton]
    have h2 := ih2 { ctx with labels := [.i32] :: ctx.labels } hft hglobs hloc hwf.2 { vals := [], poly := false }
    simp [validateInstr, validateInstrs, h2, BlockType.results, StackState.push, StackState.pushAll,
      StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
  | or c1 c2 ih1 ih2 =>
    intro ctx hft hglobs hloc hwf s
    simp only [condWf, Bool.and_eq_true] at hwf
    simp only [compileCond, validateInstrs_append, ih1 ctx hft hglobs hloc hwf.1, validateInstrs_singleton]
    have h2 := ih2 { ctx with labels := [.i32] :: ctx.labels } hft hglobs hloc hwf.2 { vals := [], poly := false }
    simp [validateInstr, validateInstrs, h2, BlockType.results, StackState.push, StackState.pushAll,
      StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
  | not c1 ih1 =>
    intro ctx hft hglobs hloc hwf s
    simp [compileCond, validateInstrs_append, ih1 ctx hft hglobs hloc hwf, validateInstrs_singleton,
      validateInstr, StackState.push, StackState.pop]

private theorem validate_zeroResFrom {ctx : ValidCtx} {Lyt : WasmLayout}
    (hglobs : ctx.globals = Lyt.globalSection.toArray) (start : Nat) (s : StackState) :
    validateInstrs ctx (zeroResFrom Lyt start) s = some s := by
  unfold zeroResFrom
  by_cases hle : start ≤ Lyt.nres
  · suffices ∀ (n : Nat) (s : StackState), start + n ≤ Lyt.nres →
        validateInstrs ctx ((List.range n).flatMap fun k => [.i64_const 0, .global_set (Lyt.gRes (start + k))]) s = some s by
      exact this (Lyt.nres - start) s (by omega)
    intro n
    induction n with
    | zero => intro s _; rfl
    | succ n ih =>
      intro s hle'
      rw [List.range_succ, List.flatMap_append, validateInstrs_append, ih s (by omega)]
      have hg := globalSection_get_i64 Lyt (idx := Lyt.gRes (start + n)) (by simp [WasmLayout.gRes]; omega)
        (by simp [WasmLayout.gRes, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
      simp [validateInstrs, validateInstr, hglobs, hg, StackState.push, StackState.pop]
  · have h0 : Lyt.nres - start = 0 := by omega
    rw [h0]; rfl

private theorem validate_flatMap_exprs {tab : L.Tab} {Lyt : WasmLayout} {p : L.Prog} {checkIdx : Nat}
    {ctx : ValidCtx} (hft : ModCtxWf tab Lyt p checkIdx ctx.funcTypes)
    (hglobs : ctx.globals = Lyt.globalSection.toArray)
    (hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw) (hng : Lyt.ng = tab.ng)
    {nloc : Nat} (hloc : ∀ x < nloc, ctx.locals[x]? = some .i64) :
    ∀ (es : List L.Expr), es.all (exprWf tab nloc) = true → ∀ (s : StackState),
      validateInstrs ctx (es.flatMap (compileExpr tab Lyt)) s =
        some { s with vals := List.replicate es.length .i64 ++ s.vals } := by
  intro es
  induction es with
  | nil => intro _ s; rfl
  | cons e es ih =>
    intro hwf s
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    rw [List.flatMap_cons, validateInstrs_append,
      validate_compileExpr hft hglobs hnb hnw hng hloc e hwf.1 s]
    dsimp only []
    rw [ih hwf.2]
    have hrep : List.replicate es.length ValType.i64 ++ [ValType.i64] =
        ValType.i64 :: List.replicate es.length ValType.i64 := by
      have h1 := replicate_add_eq es.length 1 ValType.i64
      have h2 := replicate_add_eq 1 es.length ValType.i64
      rw [Nat.add_comm] at h2
      simpa using h1.trans h2.symm
    simp only [StackState.push, List.length_cons, List.replicate_succ, Option.some.injEq, StackState.mk.injEq, and_true]
    simpa [List.append_assoc] using congrArg (· ++ s.vals) hrep

private theorem validate_setRes_reverse {ctx : ValidCtx} {Lyt : WasmLayout}
    (hglobs : ctx.globals = Lyt.globalSection.toArray) :
    ∀ (k : Nat), k ≤ Lyt.nres → ∀ (ts : List ValType) (poly : Bool),
      validateInstrs ctx ((List.range k).reverse.map fun i => .global_set (Lyt.gRes i))
        { vals := List.replicate k .i64 ++ ts, poly := poly } =
        some { vals := ts, poly := poly } := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro hle ts poly
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append, validateInstrs_append]
    have hg := globalSection_get_i64 Lyt (idx := Lyt.gRes k) (by simp [WasmLayout.gRes]; omega)
      (by simp [WasmLayout.gRes, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
    simp only [List.map_cons, List.map_nil, validateInstrs_singleton, validateInstr, hglobs, List.getElem?_toArray, hg,
      List.replicate_succ, List.cons_append, StackState.pop, beq_self_eq_true, ↓reduceIte]
    exact ih (by omega) ts poly

private theorem validate_popCallRes {ctx : ValidCtx} {Lyt : WasmLayout}
    (hglobs : ctx.globals = Lyt.globalSection.toArray)
    {nloc : Nat} (hloc : ∀ x < nloc, ctx.locals[x]? = some .i64) :
    ∀ (xs : List Nat) (i0 : Nat), xs.all (fun x => decide (x < nloc)) = true → ∀ (s : StackState),
      validateInstrs ctx ((xs.zipIdx i0).flatMap fun (x, i) =>
        if i < Lyt.nres then [.global_get (Lyt.gRes i), .local_set x] else [.i64_const 0, .local_set x]) s = some s := by
  intro xs
  induction xs with
  | nil => intro _ _ _; rfl
  | cons x xs ih =>
    intro i0 hwf s
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rw [List.zipIdx_cons, List.flatMap_cons, validateInstrs_append]
    by_cases hlt : i0 < Lyt.nres
    · have hg := globalSection_get_i64 Lyt (idx := Lyt.gRes i0) (by simp [WasmLayout.gRes]; omega)
        (by simp [WasmLayout.gRes, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
      have h1 : validateInstrs ctx (if i0 < Lyt.nres then [.global_get (Lyt.gRes i0), .local_set x]
          else [.i64_const 0, .local_set x]) s = some s := by
        simp [hlt, validateInstrs, validateInstr, hglobs, hg, hloc x hwf.1, StackState.push, StackState.pop]
      rw [h1]; exact ih (i0 + 1) hwf.2 s
    · have h1 : validateInstrs ctx (if i0 < Lyt.nres then [.global_get (Lyt.gRes i0), .local_set x]
          else [.i64_const 0, .local_set x]) s = some s := by
        simp [hlt, validateInstrs, validateInstr, hloc x hwf.1, StackState.push, StackState.pop]
      rw [h1]; exact ih (i0 + 1) hwf.2 s

private theorem validate_emitSliceCheck {ctx : ValidCtx} {iLoc lLoc cLoc : Nat}
    (hi : ctx.locals[iLoc]? = some .i64) (hl : ctx.locals[lLoc]? = some .i64) (hc : ctx.locals[cLoc]? = some .i64)
    (s : StackState) :
    validateInstrs ctx (emitSliceCheck iLoc lLoc cLoc) s = some s := by
  simp [emitSliceCheck, validateInstrs, validateInstr, hi, hl, hc,
    StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev,
    StackState.checkEnd, BlockType.results]

private theorem validate_emitWArrTier {tab : L.Tab} {Lyt : WasmLayout} {p : L.Prog} {checkIdx : Nat}
    {ctx : ValidCtx} (hft : ModCtxWf tab Lyt p checkIdx ctx.funcTypes)
    (hglobs : ctx.globals = Lyt.globalSection.toArray)
    (hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw) (hng : Lyt.ng = tab.ng)
    {nloc : Nat} (hloc : ∀ x < nloc, ctx.locals[x]? = some .i64)
    {w : L.WArr} (hw : warrWf tab nloc w = true) (s : StackState) :
    validateInstrs ctx (emitWArrTier tab Lyt w) s = some (s.push .i64) := by
  cases w with
  | plain a => simp [emitWArrTier, validateInstrs, validateInstr]
  | tier a t =>
    simp only [warrWf, Bool.and_eq_true] at hw
    exact validate_compileExpr hft hglobs hnb hnw hng hloc t hw.2 s

private theorem validate_emitWArrLen {tab : L.Tab} {Lyt : WasmLayout} {p : L.Prog} {checkIdx : Nat}
    {ctx : ValidCtx} (hft : ModCtxWf tab Lyt p checkIdx ctx.funcTypes)
    (hglobs : ctx.globals = Lyt.globalSection.toArray)
    (hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw)
    {nloc tLoc : Nat} (ht : ctx.locals[tLoc]? = some .i64)
    {w : L.WArr} (hw : warrWf tab nloc w = true) (s : StackState) :
    validateInstrs ctx (emitWArrLen tab Lyt w tLoc) s = some (s.push .i64) := by
  cases w with
  | plain a =>
    have ⟨_, hlt⟩ := tab.pos64_lt hw
    have hg := globalSection_get_i64 Lyt (idx := Lyt.gLen (tab.pos64 ↑a)) (by simp [WasmLayout.gLen]; omega)
      (by simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
    simp [emitWArrLen, validateInstrs, validateInstr, hglobs, hg]
  | tier a t =>
    simp only [warrWf, Bool.and_eq_true] at hw
    have hlt := wordIdx_lt_nw hnb hnw (tab.adj64 a hw.1).1
    simp [emitWArrLen, validateInstrs, validateInstr, ht, hft.fnLen64t _ hlt,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]

private theorem validate_emitWArrLd {tab : L.Tab} {Lyt : WasmLayout} {p : L.Prog} {checkIdx : Nat}
    {ctx : ValidCtx} (hft : ModCtxWf tab Lyt p checkIdx ctx.funcTypes)
    (hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw)
    {nloc tLoc : Nat} (ht : ctx.locals[tLoc]? = some .i64)
    {w : L.WArr} (hw : warrWf tab nloc w = true) {idxInstrs : List Instr}
    (hidx : ∀ s, validateInstrs ctx idxInstrs s = some (s.push .i64)) (s : StackState) :
    validateInstrs ctx (emitWArrLd tab Lyt w tLoc idxInstrs) s = some (s.push .i64) := by
  cases w with
  | plain a =>
    have hlt := wordIdx_lt_nw hnb hnw hw
    simp [emitWArrLd, validateInstrs_append, hidx, validateInstrs_singleton, validateInstr,
      hft.fnLd64 _ hlt, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
  | tier a t =>
    simp only [warrWf, Bool.and_eq_true] at hw
    have hlt := wordIdx_lt_nw hnb hnw (tab.adj64 a hw.1).1
    simp [emitWArrLd, validateInstrs_append, validateInstrs, validateInstr, ht, hidx,
      hft.fnLd64t _ hlt, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]

private theorem validate_emitWArrSt {tab : L.Tab} {Lyt : WasmLayout} {p : L.Prog} {checkIdx : Nat}
    {ctx : ValidCtx} (hft : ModCtxWf tab Lyt p checkIdx ctx.funcTypes)
    (hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw)
    {nloc tLoc : Nat} (ht : ctx.locals[tLoc]? = some .i64)
    {w : L.WArr} (hw : warrWf tab nloc w = true) {idxInstrs valInstrs : List Instr}
    (hidx : ∀ s, validateInstrs ctx idxInstrs s = some (s.push .i64))
    (hval : ∀ s, validateInstrs ctx valInstrs s = some (s.push .i64)) (s : StackState) :
    validateInstrs ctx (emitWArrSt tab Lyt w tLoc idxInstrs valInstrs) s = some s := by
  cases w with
  | plain a =>
    have hlt := wordIdx_lt_nw hnb hnw hw
    simp [emitWArrSt, validateInstrs_append, hidx, hval, validateInstrs_singleton, validateInstr,
      hft.fnSt64 _ hlt, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
  | tier a t =>
    simp only [warrWf, Bool.and_eq_true] at hw
    have hlt := wordIdx_lt_nw hnb hnw (tab.adj64 a hw.1).1
    simp [emitWArrSt, validateInstrs_append, validateInstrs, validateInstr, ht, hidx, hval,
      hft.fnSt64t _ hlt, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]

private theorem validate_emitBSrcLen {tab : L.Tab} {Lyt : WasmLayout}
    {ctx : ValidCtx} (hglobs : ctx.globals = Lyt.globalSection.toArray)
    (hnb : Lyt.nb = tab.nb) {src : L.BSrc} (hsrc : bsrcWf tab src = true) (s : StackState) :
    validateInstrs ctx (emitBSrcLen tab Lyt src) s = some (s.push .i64) := by
  cases src with
  | arr a =>
    have hlt := tab.pos8_lt hsrc
    have hg := globalSection_get_i64 Lyt (idx := Lyt.gLen (tab.pos8 a)) (by simp [WasmLayout.gLen]; omega)
      (by simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
    simp [emitBSrcLen, validateInstrs, validateInstr, hglobs, hg]
  | rom d =>
    simp [emitBSrcLen, validateInstrs, validateInstr]

private theorem validate_emitBSrcLd {tab : L.Tab} {Lyt : WasmLayout} {p : L.Prog} {checkIdx : Nat}
    {ctx : ValidCtx} (hft : ModCtxWf tab Lyt p checkIdx ctx.funcTypes)
    (hnb : Lyt.nb = tab.nb) {src : L.BSrc} (hsrc : bsrcWf tab src = true) {idxInstrs : List Instr}
    (hidx : ∀ s, validateInstrs ctx idxInstrs s = some (s.push .i64)) (s : StackState) :
    validateInstrs ctx (emitBSrcLd tab Lyt src idxInstrs) s = some (s.push .i64) := by
  cases src with
  | arr a =>
    have hlt : tab.pos8 a < Lyt.nb := by rw [hnb]; exact tab.pos8_lt hsrc
    simp [emitBSrcLd, validateInstrs_append, hidx, validateInstrs_singleton, validateInstr,
      hft.fnLd8 _ hlt, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
  | rom d =>
    simp [emitBSrcLd, validateInstrs_append, validateInstrs, validateInstr, hidx, hft.fnLdRomSlice,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]

private theorem validate_compileStmt {tab : L.Tab} {fnTree : L.NTree} {Lyt : WasmLayout} {p : L.Prog} {checkIdx : Nat}
    (htree : fnIdxTree p = some fnTree)
    (hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw) (hng : Lyt.ng = tab.ng) (hnres : Lyt.nres = tab.nres)
    {nloc : Nat} :
    ∀ (stmt : L.Stmt) (ctx : ValidCtx) (brkDepth : Option Nat),
      ModCtxWf tab Lyt p checkIdx ctx.funcTypes →
      ctx.globals = Lyt.globalSection.toArray →
      ctx.results = [] →
      (∀ l ∈ ctx.labels, l = []) →
      (∀ d, brkDepth = some d → d < ctx.labels.length) →
      (∀ x < nloc + 6, ctx.locals[x]? = some .i64) →
      stmtWf tab fnTree (progParamArity p) nloc stmt = true →
      ∀ (poly : Bool),
        ∃ poly', validateInstrs ctx (compileStmt tab Lyt fnTree nloc brkDepth stmt) { vals := [], poly := poly } =
          some { vals := [], poly := poly' } := by
  intro stmt
  have hgFuel := globalSection_get_i64 Lyt (idx := Lyt.gFuel) (by simp [WasmLayout.gFuel])
    (by simp [WasmLayout.gFuel, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
  have hgErr := globalSection_get_i64 Lyt (idx := Lyt.gErrcode) (by simp [WasmLayout.gErrcode])
    (by simp [WasmLayout.gErrcode, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen])
  have hgStat := globalSection_get_0 Lyt
  induction stmt with
  | skip =>
    intro ctx brk _ _ _ _ _ _ _ poly
    exact ⟨poly, rfl⟩
  | set x e =>
    intro ctx brk hft hgl _ _ _ hloc hwf poly
    simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨poly, ?_⟩
    simp [compileStmt, validateInstrs_append,
      validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) e hwf.2,
      validateInstrs_singleton, validateInstr, hloc x (Nat.lt_trans hwf.1 (by omega)), StackState.push, StackState.pop]
  | st8 a i e =>
    intro ctx brk hft hgl _ _ _ hloc hwf poly
    simp only [stmtWf, Bool.and_eq_true] at hwf
    have hlt : tab.pos8 a < Lyt.nb := by rw [hnb]; exact tab.pos8_lt hwf.1.1
    refine ⟨poly, ?_⟩
    simp [compileStmt, validateInstrs_append,
      validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) i hwf.1.2,
      validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) e hwf.2,
      validateInstrs_singleton, validateInstr, hft.fnSt8 _ hlt,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
  | st64 a i e =>
    intro ctx brk hft hgl _ _ _ hloc hwf poly
    simp only [stmtWf, Bool.and_eq_true] at hwf
    have hlt := wordIdx_lt_nw hnb hnw hwf.1.1
    refine ⟨poly, ?_⟩
    simp [compileStmt, validateInstrs_append,
      validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) i hwf.1.2,
      validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) e hwf.2,
      validateInstrs_singleton, validateInstr, hft.fnSt64 _ hlt,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
  | st64t a t i e =>
    intro ctx brk hft hgl _ _ _ hloc hwf poly
    simp only [stmtWf, Bool.and_eq_true] at hwf
    have hlt := wordIdx_lt_nw hnb hnw (tab.adj64 a hwf.1.1.1).1
    refine ⟨poly, ?_⟩
    simp [compileStmt, validateInstrs_append,
      validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) t hwf.1.1.2,
      validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) i hwf.1.2,
      validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) e hwf.2,
      validateInstrs_singleton, validateInstr, hft.fnSt64t _ hlt,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
  | st32t a t i e =>
    intro ctx brk hft hgl _ _ _ hloc hwf poly
    simp only [stmtWf, Bool.and_eq_true] at hwf
    have hlt := wordIdx_lt_nw hnb hnw (tier32Dom_dom0 hwf.1.1.1)
    refine ⟨poly, ?_⟩
    simp [compileStmt, validateInstrs_append,
      validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) t hwf.1.1.2,
      validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) i hwf.1.2,
      validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) e hwf.2,
      validateInstrs_singleton, validateInstr, hft.fnSt32t _ hlt,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]
  | gset g e =>
    intro ctx brk hft hgl _ _ _ hloc hwf poly
    simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hg := globalSection_get_i64 Lyt (idx := Lyt.gVar g.id) (by simp [WasmLayout.gVar]; omega)
      (by simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
    refine ⟨poly, ?_⟩
    simp [compileStmt, validateInstrs_append,
      validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) e hwf.2,
      validateInstrs_singleton, validateInstr, hgl, hg, StackState.push, StackState.pop]
  | seq s1 s2 ih1 ih2 =>
    intro ctx brk hft hgl hres hlbls hbrk hloc hwf poly
    simp only [stmtWf, Bool.and_eq_true] at hwf
    obtain ⟨p1, h1⟩ := ih1 ctx brk hft hgl hres hlbls hbrk hloc hwf.1 poly
    obtain ⟨p2, h2⟩ := ih2 ctx brk hft hgl hres hlbls hbrk hloc hwf.2 p1
    exact ⟨p2, by simp [compileStmt, validateInstrs_append, h1, h2]⟩
  | ite c s1 s2 ih1 ih2 =>
    intro ctx brk hft hgl hres hlbls hbrk hloc hwf poly
    simp only [stmtWf, Bool.and_eq_true] at hwf
    let ctx' : ValidCtx := { ctx with labels := [] :: ctx.labels }
    have hlbls' : ∀ l ∈ ctx'.labels, l = [] := fun l hl => by
      rcases List.mem_cons.mp hl with rfl | htl; exact rfl; exact hlbls l htl
    have hbrk' : ∀ d, brk.map (· + 1) = some d → d < ctx'.labels.length := fun d hd => by
      cases brk with
      | none => simp at hd
      | some d0 =>
        simp only [Option.map_some, Option.some.injEq] at hd; subst hd
        have := hbrk d0 rfl; simp [ctx']; omega
    obtain ⟨p1, h1⟩ := ih1 ctx' (brk.map (· + 1)) hft hgl hres hlbls' hbrk' hloc hwf.1.2 false
    obtain ⟨p2, h2⟩ := ih2 ctx' (brk.map (· + 1)) hft hgl hres hlbls' hbrk' hloc hwf.2 false
    refine ⟨poly, ?_⟩
    simp [compileStmt, validateInstrs_append,
      validate_compileCond hnb hnw hng c ctx hft hgl (fun y hy => hloc y (by omega)) hwf.1.1,
      validateInstrs_singleton, validateInstr, BlockType.results, ctx', h1, h2,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
  | «while» c body ih =>
    intro ctx brk hft hgl hres hlbls _ hloc hwf poly
    simp only [stmtWf, Bool.and_eq_true] at hwf
    let ctxB : ValidCtx := { ctx with labels := [] :: ctx.labels }
    let ctxL : ValidCtx := { ctxB with labels := [] :: ctxB.labels }
    have hlblsL : ∀ l ∈ ctxL.labels, l = [] := fun l hl => by
      rcases List.mem_cons.mp hl with rfl | h1
      · rfl
      · rcases List.mem_cons.mp h1 with rfl | h2; rfl; exact hlbls l h2
    have hbrkL : ∀ d, some 1 = some d → d < ctxL.labels.length := fun d hd => by
      cases hd; simp [ctxL, ctxB]
    obtain ⟨pB, hB⟩ := ih ctxL (some 1) hft hgl hres hlblsL hbrkL hloc hwf.2 false
    have hLoopBody :
        validateInstrs ctxL
          (compileCond tab Lyt c ++ [.i32_eqz, .br_if 1] ++
            compileStmt tab Lyt fnTree nloc (some 1) body ++
            [.global_get Lyt.gFuel, .i64_eqz,
             .if_ .empty [.i32_const 1, .global_set Lyt.gStatus, .ret] [],
             .global_get Lyt.gFuel, .i64_const 1, .i64_sub, .global_set Lyt.gFuel, .br 0])
          { vals := [], poly := false } = some { vals := [], poly := true } := by
      rw [validateInstrs_append, validateInstrs_append, validateInstrs_append]
      rw [validate_compileCond hnb hnw hng c ctxL hft hgl (fun y hy => hloc y (by omega)) hwf.1]
      dsimp only []
      have hbr1 : validateInstrs ctxL [.i32_eqz, .br_if 1] (({ vals := [], poly := false } : StackState).push .i32) =
          some { vals := [], poly := false } := by
        simp [validateInstrs, validateInstr, ctxL, ctxB, StackState.push, StackState.pushAll,
          StackState.pop, StackState.popAll, StackState.popRev]
      rw [hbr1]; dsimp only []; rw [hB]; dsimp only []
      simp [validateInstrs, validateInstr, hgl, hres, hgFuel, hgStat, ctxL, ctxB, BlockType.results,
        StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
    simp only [List.append_assoc, List.cons_append, List.nil_append, ctxL, ctxB] at hLoopBody
    refine ⟨poly, ?_⟩
    simp [compileStmt, validateInstrs, validateInstr, BlockType.results, hLoopBody,
      StackState.pushAll, StackState.popAll, StackState.popRev, StackState.checkEnd]
  | brk =>
    intro ctx brk _ hgl hres hlbls hbrk _ _ poly
    cases hbd : brk with
    | some d =>
      have hd := hbrk d hbd
      have hget : ctx.labels[d]? = some [] := by
        rw [List.getElem?_eq_getElem hd, hlbls _ (List.getElem_mem hd)]
      exact ⟨true, by simp [compileStmt, validateInstrs, validateInstr, hget, StackState.popAll, StackState.popRev]⟩
    | none =>
      refine ⟨true, ?_⟩
      simp [compileStmt, validateInstrs_append, validate_zeroResFrom hgl,
        validateInstrs_singleton, validateInstr, hres, StackState.popAll, StackState.popRev]
  | ret es =>
    intro ctx brk hft hgl hres _ _ hloc hwf poly
    simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hle : es.length ≤ Lyt.nres := by omega
    have hmin : min es.length Lyt.nres = es.length := Nat.min_eq_left hle
    have hsub : es.length - Lyt.nres = 0 := Nat.sub_eq_zero_of_le hle
    refine ⟨true, ?_⟩
    simp only [compileStmt, hmin, hsub, List.replicate_zero, List.append_nil]
    rw [validateInstrs_append, validateInstrs_append, validateInstrs_append]
    rw [validate_flatMap_exprs hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) es hwf.2]
    dsimp only []
    rw [validate_setRes_reverse hgl es.length hle [] poly]
    dsimp only []
    rw [validate_zeroResFrom hgl es.length]
    simp [validateInstrs, validateInstr, hres, StackState.popAll, StackState.popRev]
  | abort e =>
    intro ctx brk hft hgl hres _ _ hloc hwf poly
    refine ⟨true, ?_⟩
    simp [compileStmt, validateInstrs_append,
      validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) e hwf,
      validateInstrs, validateInstr, hgl, hres, hgErr, hgStat,
      StackState.push, StackState.pop, StackState.popAll, StackState.popRev]
  | call xs f args =>
    intro ctx brk hft hgl hres _ _ hloc hwf poly
    simp only [stmtWf, Bool.and_eq_true] at hwf
    cases hfind : fnTree.find (L.nameCode f) with
    | none => simp [hfind] at hwf
    | some idx =>
      simp only [hfind, beq_iff_eq] at hwf
      obtain ⟨fd, hget, _, _⟩ := fnTree_find_spec htree hfind
      have harity : fd.nparams = args.length := by
        have hpa := hwf.2
        rw [progParamArity_getElem?, hget] at hpa
        exact Option.some.inj hpa
      have hfnTy := hft.fnOfL idx f fd hget
      rw [harity] at hfnTy
      refine ⟨poly, ?_⟩
      simp only [compileStmt, hfind]
      rw [validateInstrs_append, validateInstrs_append]
      rw [validate_flatMap_exprs hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) args hwf.1.2]
      dsimp only []
      have hpopRev : StackState.popRev (List.replicate args.length .i64)
          { vals := List.replicate args.length .i64, poly := poly } = some { vals := [], poly := poly } := by
        simpa [StackState.popAll, List.reverse_replicate] using StackState.popAll_replicate_i64 args.length [] poly
      have hmid :
          validateInstrs ctx
            [.global_get Lyt.gFuel, .i64_eqz,
             .if_ .empty [.i32_const 1, .global_set Lyt.gStatus, .ret] [],
             .global_get Lyt.gFuel, .i64_const 1, .i64_sub, .global_set Lyt.gFuel,
             .call (Lyt.fnOfL idx),
             .global_get Lyt.gStatus, .if_ .empty [.ret] []]
            { vals := List.replicate args.length .i64 ++ [], poly := poly } =
          some { vals := [], poly := poly } := by
        simp [validateInstrs, validateInstr, hgl, hres, hgFuel, hgStat, hfnTy, BlockType.results,
          StackState.push, StackState.pushAll, StackState.pop, hpopRev,
          StackState.popAll, StackState.popRev, StackState.checkEnd]
      rw [hmid]; dsimp only []
      exact validate_popCallRes hgl (fun y hy => hloc y (by omega)) xs 0 hwf.1.1.2 { vals := [], poly := poly }
  | copy64 d di s si n =>
    intro ctx brk hft hgl _ _ _ hloc hwf poly
    simp only [stmtWf, Bool.and_eq_true] at hwf
    have hs0 : ctx.locals[nloc]? = some .i64 := hloc nloc (by omega)
    have hs1 : ctx.locals[nloc + 1]? = some .i64 := hloc (nloc + 1) (by omega)
    have hs2 : ctx.locals[nloc + 2]? = some .i64 := hloc (nloc + 2) (by omega)
    have hs3 : ctx.locals[nloc + 3]? = some .i64 := hloc (nloc + 3) (by omega)
    have hs4 : ctx.locals[nloc + 4]? = some .i64 := hloc (nloc + 4) (by omega)
    have hs5 : ctx.locals[nloc + 5]? = some .i64 := hloc (nloc + 5) (by omega)
    let ctxL : ValidCtx := { ctx with labels := [] :: [] :: ctx.labels }
    have hloopTail :
        validateInstrs ctxL
          (emitWArrSt tab Lyt d nloc [.local_get (nloc + 1), .local_get (nloc + 5), .i64_add]
             (emitWArrLd tab Lyt s (nloc + 2) [.local_get (nloc + 3), .local_get (nloc + 5), .i64_add]) ++
           [.local_get (nloc + 5), .i64_const 1, .i64_add, .local_set (nloc + 5), .br 0])
          { vals := [], poly := false } = some { vals := [], poly := true } := by
      rw [validateInstrs_append]
      have h2 := validate_emitWArrSt (ctx := ctxL) hft hnb hnw hs0 hwf.1.1.1.1
        (idxInstrs := [.local_get (nloc + 1), .local_get (nloc + 5), .i64_add])
        (valInstrs := emitWArrLd tab Lyt s (nloc + 2) [.local_get (nloc + 3), .local_get (nloc + 5), .i64_add])
        (fun st => by simp [validateInstrs, validateInstr, ctxL, hs1, hs5, StackState.push, StackState.pop])
        (fun st => validate_emitWArrLd (ctx := ctxL) hft hnb hnw hs2 hwf.1.1.2
          (idxInstrs := [.local_get (nloc + 3), .local_get (nloc + 5), .i64_add])
          (fun st' => by simp [validateInstrs, validateInstr, ctxL, hs3, hs5, StackState.push, StackState.pop]) st)
        { vals := [], poly := false }
      rw [h2]; dsimp only []
      simp [validateInstrs, validateInstr, ctxL, hs5, StackState.push, StackState.pop, StackState.popAll, StackState.popRev]
    dsimp only [ctxL] at hloopTail
    refine ⟨poly, ?_⟩
    simp only [compileStmt]
    repeat rw [validateInstrs_append]
    rw [validate_emitWArrTier hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) hwf.1.1.1.1]; dsimp only []
    rw [validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) di hwf.1.1.1.2]; dsimp only []
    rw [validate_emitWArrTier hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) hwf.1.1.2]; dsimp only []
    rw [validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) si hwf.1.2]; dsimp only []
    rw [validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) n hwf.2]; dsimp only []
    have hsets : validateInstrs ctx [.local_set (nloc + 4), .local_set (nloc + 3), .local_set (nloc + 2),
        .local_set (nloc + 1), .local_set nloc]
        ((((((({ vals := [], poly := poly } : StackState).push .i64).push .i64).push .i64).push .i64).push .i64)) =
        some { vals := [], poly := poly } := by
      simp [validateInstrs, validateInstr, hs0, hs1, hs2, hs3, hs4, StackState.push, StackState.pop]
    rw [hsets]; dsimp only []
    rw [validate_emitWArrLen hft hgl hnb hnw hs0 hwf.1.1.1.1]; dsimp only []
    have hset5 : validateInstrs ctx [.local_set (nloc + 5)] (({ vals := [], poly := poly } : StackState).push .i64) =
        some { vals := [], poly := poly } := by
      simp [validateInstrs, validateInstr, hs5, StackState.push, StackState.pop]
    rw [hset5]; dsimp only []; rw [validate_emitSliceCheck hs1 hs4 hs5]; dsimp only []
    rw [validate_emitWArrLen hft hgl hnb hnw hs2 hwf.1.1.2]; dsimp only []
    rw [hset5]; dsimp only []; rw [validate_emitSliceCheck hs3 hs4 hs5]; dsimp only []
    simp [validateInstrs, validateInstr, hs4, hs5, BlockType.results, hloopTail,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
  | copy8w d di s si n =>
    intro ctx brk hft hgl _ _ _ hloc hwf poly
    simp only [stmtWf, Bool.and_eq_true] at hwf
    have hs0 : ctx.locals[nloc]? = some .i64 := hloc nloc (by omega)
    have hs1 : ctx.locals[nloc + 1]? = some .i64 := hloc (nloc + 1) (by omega)
    have hs2 : ctx.locals[nloc + 2]? = some .i64 := hloc (nloc + 2) (by omega)
    have hs3 : ctx.locals[nloc + 3]? = some .i64 := hloc (nloc + 3) (by omega)
    have hs4 : ctx.locals[nloc + 4]? = some .i64 := hloc (nloc + 4) (by omega)
    let ctxL : ValidCtx := { ctx with labels := [] :: [] :: ctx.labels }
    have hloopTail :
        validateInstrs ctxL
          (emitWArrSt tab Lyt d nloc [.local_get (nloc + 1), .local_get (nloc + 4), .i64_add]
             (emitBSrcLd tab Lyt s [.local_get (nloc + 2), .local_get (nloc + 4), .i64_add]) ++
           [.local_get (nloc + 4), .i64_const 1, .i64_add, .local_set (nloc + 4), .br 0])
          { vals := [], poly := false } = some { vals := [], poly := true } := by
      rw [validateInstrs_append]
      have h2 := validate_emitWArrSt (ctx := ctxL) hft hnb hnw hs0 hwf.1.1.1.1
        (idxInstrs := [.local_get (nloc + 1), .local_get (nloc + 4), .i64_add])
        (valInstrs := emitBSrcLd tab Lyt s [.local_get (nloc + 2), .local_get (nloc + 4), .i64_add])
        (fun st => by simp [validateInstrs, validateInstr, ctxL, hs1, hs4, StackState.push, StackState.pop])
        (fun st => validate_emitBSrcLd (ctx := ctxL) hft hnb hwf.1.1.2
          (idxInstrs := [.local_get (nloc + 2), .local_get (nloc + 4), .i64_add])
          (fun st' => by simp [validateInstrs, validateInstr, ctxL, hs2, hs4, StackState.push, StackState.pop]) st)
        { vals := [], poly := false }
      rw [h2]; dsimp only []
      simp [validateInstrs, validateInstr, ctxL, hs4, StackState.push, StackState.pop, StackState.popAll, StackState.popRev]
    dsimp only [ctxL] at hloopTail
    refine ⟨poly, ?_⟩
    simp only [compileStmt]
    repeat rw [validateInstrs_append]
    rw [validate_emitWArrTier hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) hwf.1.1.1.1]; dsimp only []
    rw [validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) di hwf.1.1.1.2]; dsimp only []
    rw [validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) si hwf.1.2]; dsimp only []
    rw [validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) n hwf.2]; dsimp only []
    have hsets : validateInstrs ctx [.local_set (nloc + 3), .local_set (nloc + 2),
        .local_set (nloc + 1), .local_set nloc]
        (((((({ vals := [], poly := poly } : StackState).push .i64).push .i64).push .i64).push .i64)) =
        some { vals := [], poly := poly } := by
      simp [validateInstrs, validateInstr, hs0, hs1, hs2, hs3, StackState.push, StackState.pop]
    rw [hsets]; dsimp only []
    rw [validate_emitWArrLen hft hgl hnb hnw hs0 hwf.1.1.1.1]; dsimp only []
    have hset4 : validateInstrs ctx [.local_set (nloc + 4)] (({ vals := [], poly := poly } : StackState).push .i64) =
        some { vals := [], poly := poly } := by
      simp [validateInstrs, validateInstr, hs4, StackState.push, StackState.pop]
    rw [hset4]; dsimp only []; rw [validate_emitSliceCheck hs1 hs3 hs4]; dsimp only []
    rw [validate_emitBSrcLen hgl hnb hwf.1.1.2]; dsimp only []
    rw [hset4]; dsimp only []; rw [validate_emitSliceCheck hs2 hs3 hs4]; dsimp only []
    simp [validateInstrs, validateInstr, hs3, hs4, BlockType.results, hloopTail,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
  | scan8 x s i e c =>
    intro ctx brk hft hgl _ _ _ hloc hwf poly
    simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hs0 : ctx.locals[nloc]? = some .i64 := hloc nloc (by omega)
    have hs1 : ctx.locals[nloc + 1]? = some .i64 := hloc (nloc + 1) (by omega)
    have hs2 : ctx.locals[nloc + 2]? = some .i64 := hloc (nloc + 2) (by omega)
    let ctxL : ValidCtx := { ctx with labels := [] :: [] :: ctx.labels }
    have hloopTail :
        validateInstrs ctxL
          (emitBSrcLd tab Lyt s [.local_get nloc] ++
           [.call Lyt.fnLdRomSlice, .i64_const 0, .i64_ne, .br_if 1,
            .local_get nloc, .i64_const 1, .i64_add, .local_set nloc, .br 0])
          { vals := [.i64, .i64], poly := false } = some { vals := [], poly := true } := by
      rw [validateInstrs_append]
      rw [validate_emitBSrcLd (ctx := ctxL) hft hnb hwf.1.1.1.1.2
        (idxInstrs := [.local_get nloc])
        (fun st => by simp [validateInstrs, validateInstr, ctxL, hs0, StackState.push])]
      dsimp only []
      simp [validateInstrs, validateInstr, ctxL, hs0, hft.fnLdRomSlice, StackState.push, StackState.pushAll,
        StackState.pop, StackState.popAll, StackState.popRev]
    dsimp only [ctxL] at hloopTail
    refine ⟨poly, ?_⟩
    simp only [compileStmt]
    repeat rw [validateInstrs_append]
    rw [validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) i hwf.1.1.1.2]; dsimp only []
    rw [validate_compileExpr hft hgl hnb hnw hng (fun y hy => hloc y (by omega)) e hwf.1.1.2]; dsimp only []
    have hsets : validateInstrs ctx [.local_set (nloc + 1), .local_set nloc]
        ((({ vals := [], poly := poly } : StackState).push .i64).push .i64) = some { vals := [], poly := poly } := by
      simp [validateInstrs, validateInstr, hs0, hs1, StackState.push, StackState.pop]
    rw [hsets]; dsimp only []
    rw [validate_emitBSrcLen hgl hnb hwf.1.1.1.1.2]; dsimp only []
    have hset2 : validateInstrs ctx [.local_set (nloc + 2)] (({ vals := [], poly := poly } : StackState).push .i64) =
        some { vals := [], poly := poly } := by
      simp [validateInstrs, validateInstr, hs2, StackState.push, StackState.pop]
    rw [hset2]; dsimp only []
    simp [validateInstrs, validateInstr, hs0, hs1, hs2, hloc x (Nat.lt_trans hwf.1.1.1.1.1 (by omega)),
      BlockType.results, hloopTail,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]

private theorem validate_compileProgFns {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {checkIdx : Nat} {funcTypes : Array FuncType}
    (hp : ProgWasmWf tab fnTree p)
    (hft : ModCtxWf tab (driverLayout tab p cfg) p checkIdx funcTypes) :
    let Lyt := driverLayout tab p cfg
    ∀ f ∈ compileProgFns tab Lyt fnTree p,
      validateFunc Lyt.typeSection.toArray funcTypes Lyt.memSection.toArray Lyt.globalSection.toArray f = true := by
  intro Lyt f hf
  simp only [compileProgFns, List.mem_map] at hf
  obtain ⟨⟨name, fd⟩, hmem, rfl⟩ := hf
  have hwf := hp.allFns name fd hmem
  simp only [fnWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  have hnpLe : fd.nparams ≤ Lyt.maxParams := progMaxParams_ge_mem hmem
  have hty := typeSection_get_void Lyt (k := fd.nparams) hnpLe
  have hlocEq : (List.replicate fd.nparams ValType.i64 ++ (compileFn tab Lyt fnTree fd).flatLocals) =
      List.replicate (fd.nlocals + 6) ValType.i64 := by
    simp only [compileFn, Func.flatLocals, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [replicate_add_eq]
    congr 1; omega
  have hloc : ∀ x < fd.nlocals + 6,
      (List.replicate fd.nparams ValType.i64 ++ (compileFn tab Lyt fnTree fd).flatLocals).toArray[x]? = some .i64 := by
    intro x hx; rw [hlocEq]; exact locals_replicate_i64 hx
  simp only [validateFunc, compileFn, List.getElem?_toArray, hty]
  rw [validateInstrs_append]
  obtain ⟨p', hstmt⟩ := validate_compileStmt hp.treeEq rfl rfl rfl rfl fd.body
    { funcTypes := funcTypes, mems := Lyt.memSection.toArray, globals := Lyt.globalSection.toArray,
      locals := (List.replicate fd.nparams ValType.i64 ++ (compileFn tab Lyt fnTree fd).flatLocals).toArray,
      results := [], labels := [[]] }
    none hft rfl rfl (fun l hl => by simp at hl; exact hl) (fun _ h => nomatch h) hloc hwf.2 false
  dsimp only [compileFn] at hstmt
  rw [hstmt]; dsimp only []
  rw [validate_zeroResFrom rfl 0]
  rfl

/-! ## Part 3: Validation of the 7 driver functions (`Driver.driverFuncs`) -/

private theorem validate_emitDeclineRet {ctx : ValidCtx} {Lyt : WasmLayout}
    (hgl : ctx.globals = Lyt.globalSection.toArray) (hres : ctx.results = [.i64]) (s : StackState) :
    validateInstrs ctx (Driver.emitDeclineRet Lyt) s = some { vals := [], poly := true } := by
  simp [Driver.emitDeclineRet, validateInstrs, validateInstr, hgl, hres, globalSection_get_0,
    StackState.push, StackState.pop, StackState.popAll, StackState.popRev]

private theorem validate_emitCheckStatusRet {ctx : ValidCtx} {Lyt : WasmLayout}
    (hgl : ctx.globals = Lyt.globalSection.toArray) (hres : ctx.results = [.i64]) (s : StackState) :
    validateInstrs ctx (Driver.emitCheckStatusRet Lyt) s = some s := by
  have hgErr := globalSection_get_i64 Lyt (idx := Lyt.gErrcode) (by simp [WasmLayout.gErrcode])
    (by simp [WasmLayout.gErrcode, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen])
  simp [Driver.emitCheckStatusRet, validateInstrs, validateInstr, hgl, hres, globalSection_get_0, hgErr,
    BlockType.results, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll,
    StackState.popRev, StackState.checkEnd]

private theorem validate_emitCheckHostByteBuf {ctx : ValidCtx} {Lyt : WasmLayout}
    (hmems : ctx.mems = Lyt.memSection.toArray) (hgl : ctx.globals = Lyt.globalSection.toArray)
    (hres : ctx.results = [.i64]) {memIdx lenLoc : Nat}
    (hm : memIdx < Lyt.totalMems) (hl : ctx.locals[lenLoc]? = some .i64) (s : StackState) :
    validateInstrs ctx (Driver.emitCheckHostByteBuf Lyt memIdx lenLoc) s = some s := by
  obtain ⟨lim, hmem, his64⟩ := memSection_is64 Lyt hm
  have hdec := validate_emitDeclineRet (ctx := { ctx with labels := [] :: ctx.labels }) hgl hres { vals := [], poly := false }
  rw [hmems] at hdec
  simp [Driver.emitCheckHostByteBuf, validateInstrs, validateInstr, hmems, hmem, his64, memAddrType, hl,
    hdec, BlockType.results, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll,
    StackState.popRev, StackState.checkEnd]

private theorem validate_emitInitLoadMem {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {Lyt : WasmLayout}
    {cfg : DriverConfig} {ctx : ValidCtx}
    (hmems : ctx.mems = Lyt.memSection.toArray) (hgl : ctx.globals = Lyt.globalSection.toArray)
    (hres : ctx.results = [.i64]) (hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw)
    (hcfg : DriverCfgWf tab fnTree p cfg) {inLoc pbLoc : Nat}
    (hin : ctx.locals[inLoc]? = some .i64) (hpb : ctx.locals[pbLoc]? = some .i64) (s : StackState) :
    validateInstrs ctx (Driver.emitInitLoadMem tab Lyt cfg inLoc pbLoc) s = some s := by
  have hInM : Lyt.memByte (tab.pos8 cfg.inArr) < Lyt.totalMems := by
    have := tab.pos8_lt hcfg.inDom; simp [WasmLayout.memByte, WasmLayout.totalMems]; omega
  have hPbM : Lyt.memByte (tab.pos8 cfg.pbArr) < Lyt.totalMems := by
    have := tab.pos8_lt hcfg.pbDom; simp [WasmLayout.memByte, WasmLayout.totalMems]; omega
  have hbytes : ∀ (n : Nat) (s : StackState), n ≤ Lyt.nb →
      validateInstrs ctx ((List.range n).flatMap fun q =>
        if q == tab.pos8 cfg.inArr then [.local_get inLoc, .global_set (Lyt.gLen q)]
        else if q == tab.pos8 cfg.pbArr then [.local_get pbLoc, .global_set (Lyt.gLen q)]
        else [.i64_const 0, .global_set (Lyt.gLen q)]) s = some s := by
    intro n; induction n with
    | zero => intro s _; rfl
    | succ n ih =>
      intro s hle
      rw [List.range_succ, List.flatMap_append, validateInstrs_append, ih s (by omega)]; dsimp only []
      have hg := globalSection_get_i64 Lyt (idx := Lyt.gLen n) (by simp [WasmLayout.gLen]; omega)
        (by simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      split
      · simp [validateInstrs, validateInstr, hgl, hg, hin, StackState.push, StackState.pop]
      · split
        · simp [validateInstrs, validateInstr, hgl, hg, hpb, StackState.push, StackState.pop]
        · simp [validateInstrs, validateInstr, hgl, hg, StackState.push, StackState.pop]
  have hwords : ∀ (n : Nat) (s : StackState), n ≤ Lyt.nw →
      validateInstrs ctx ((List.range n).flatMap fun j =>
        [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (Lyt.memWord j))]) s = some s := by
    intro n; induction n with
    | zero => intro s _; rfl
    | succ n ih =>
      intro s hle
      rw [List.range_succ, List.flatMap_append, validateInstrs_append, ih s (by omega)]; dsimp only []
      have hg := globalSection_get_i64 Lyt (idx := Lyt.gLen (Lyt.memWord n)) (by simp [WasmLayout.gLen]; omega)
        (by simp [WasmLayout.gLen, WasmLayout.memWord, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
      simp [validateInstrs, validateInstr, hgl, hg, StackState.push, StackState.pop]
  simp only [Driver.emitInitLoadMem]
  repeat rw [validateInstrs_append]
  rw [validate_emitCheckHostByteBuf hmems hgl hres hInM hin]; dsimp only []
  rw [validate_emitCheckHostByteBuf hmems hgl hres hPbM hpb]; dsimp only []
  rw [hbytes tab.nb s (by omega)]; dsimp only []
  rw [hwords tab.nw s (by omega)]; dsimp only []
  simp [validateInstrs, validateInstr, hgl, globalSection_get_1, StackState.push, StackState.pop]

private theorem validate_emitRunCheck {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {Lyt : WasmLayout}
    {cfg : DriverConfig} {checkIdx : Nat} {ctx : ValidCtx}
    (hft : ModCtxWf tab Lyt p checkIdx ctx.funcTypes)
    (hgl : ctx.globals = Lyt.globalSection.toArray) (hng : Lyt.ng = tab.ng)
    (hcfg : DriverCfgWf tab fnTree p cfg) (modeVal : UInt64) (s : StackState) :
    validateInstrs ctx (Driver.emitRunCheck Lyt cfg checkIdx modeVal) s = some s := by
  have hgMode := globalSection_get_i64 Lyt (idx := Lyt.gVar cfg.modeGlob.id) (by simp [WasmLayout.gVar]; omega)
    (by have := hcfg.modeLt; simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
  have hgErr := globalSection_get_i64 Lyt (idx := Lyt.gErrcode) (by simp [WasmLayout.gErrcode])
    (by simp [WasmLayout.gErrcode, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen])
  have hgFuel := globalSection_get_i64 Lyt (idx := Lyt.gFuel) (by simp [WasmLayout.gFuel])
    (by simp [WasmLayout.gFuel, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
  simp [Driver.emitRunCheck, validateInstrs, validateInstr, hgl, hgMode, globalSection_get_0, hgErr, hgFuel,
    hft.fnCheck, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev]

private theorem validate_emitSeqMem0 {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {Lyt : WasmLayout}
    {cfg : DriverConfig} {checkIdx : Nat} {ctx : ValidCtx}
    (hft : ModCtxWf tab Lyt p checkIdx ctx.funcTypes)
    (hgl : ctx.globals = Lyt.globalSection.toArray) (hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw)
    (hcfg : DriverCfgWf tab fnTree p cfg) (s : StackState) :
    validateInstrs ctx (Driver.emitSeqMem0 tab Lyt cfg) s = some s := by
  have hbytes : ∀ (n : Nat) (s : StackState), n ≤ Lyt.nb →
      validateInstrs ctx ((List.range n).flatMap fun q => [.i64_const 0, .global_set (Lyt.gLen q)]) s = some s := by
    intro n; induction n with
    | zero => intro s _; rfl
    | succ n ih =>
      intro s hle
      rw [List.range_succ, List.flatMap_append, validateInstrs_append, ih s (by omega)]; dsimp only []
      have hg := globalSection_get_i64 Lyt (idx := Lyt.gLen n) (by simp [WasmLayout.gLen]; omega)
        (by simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
      simp [validateInstrs, validateInstr, hgl, hg, StackState.push, StackState.pop]
  have hOut := globalSection_get_i64 Lyt (idx := Lyt.gLen (tab.pos64 ↑cfg.outArr)) (by simp [WasmLayout.gLen]; omega)
    (by have := (tab.pos64_lt hcfg.outDom).2; simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
  have hCtlf := globalSection_get_i64 Lyt (idx := Lyt.gLen (tab.pos64 ↑cfg.ctlfArr)) (by simp [WasmLayout.gLen]; omega)
    (by have := (tab.pos64_lt hcfg.ctlfDom).2; simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
  simp only [Driver.emitSeqMem0]
  rw [validateInstrs_append, validateInstrs_append]
  have hc : validateInstrs ctx [.call Lyt.fnCopyHdrfFromOut] s = some s := by
    simp [validateInstrs, validateInstr, hft.fnCopyHdrfFromOut, StackState.pushAll, StackState.popAll, StackState.popRev]
  rw [hc]; dsimp only []
  rw [hbytes tab.nb s (by omega)]; dsimp only []
  simp [validateInstrs, validateInstr, hgl, hOut, hCtlf, StackState.push, StackState.pop]

private theorem validate_emitLoadOneFrozen {tab : L.Tab} {Lyt : WasmLayout} {p : L.Prog} {checkIdx : Nat}
    {ctx : ValidCtx} (hft : ModCtxWf tab Lyt p checkIdx ctx.funcTypes)
    (hmems : ctx.mems = Lyt.memSection.toArray) (hgl : ctx.globals = Lyt.globalSection.toArray)
    (hres : ctx.results = [.i64]) (hnb : Lyt.nb = tab.nb) (hnw : Lyt.nw = tab.nw)
    {i : Nat} {a : L.TieredArray} (ha : tab.dom64 a = true)
    (hloc : ∀ k < 9, ctx.locals[k]? = some .i64) (s : StackState) :
    validateInstrs ctx (Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) s = some s := by
  have hBufM : Lyt.memBuf < Lyt.totalMems := by simp [WasmLayout.memBuf, WasmLayout.totalMems]
  have hm := fun (c : ValidCtx) (h : c.mems = Lyt.memSection.toArray) =>
    validateMemArg_mem64 h (maxAlign := 3) (al := 3) hBufM (by decide)
  have hdec := validate_emitDeclineRet (ctx := { ctx with labels := [] :: ctx.labels }) hgl hres { vals := [], poly := false }
  rw [hmems, hgl] at hdec
  have hgPos := globalSection_get_i64 Lyt (idx := Lyt.gLen (tab.pos64 a)) (by simp [WasmLayout.gLen]; omega)
    (by have := (tab.pos64_lt ha).2; simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
  have hwIdx := wordIdx_lt_nw hnb hnw ha
  simp [Driver.emitLoadOneFrozen, validateInstrs, validateInstr, hmems, hgl, hgPos, hm, hdec,
    hft.fnSt64 _ hwIdx, hloc 3 (by decide), hloc 5 (by decide), hloc 6 (by decide), hloc 7 (by decide), hloc 8 (by decide),
    BlockType.results, StackState.push, StackState.pushAll, StackState.pop, StackState.popAll,
    StackState.popRev, StackState.checkEnd]

private theorem validate_driverFuncs {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    {checkIdx : Nat} {funcTypes : Array FuncType}
    (hcfg : DriverCfgWf tab fnTree p cfg) (_hnres : 1 ≤ tab.nres)
    (hft : ModCtxWf tab (driverLayout tab p cfg) p checkIdx funcTypes) :
    let Lyt := driverLayout tab p cfg
    ∀ f ∈ Driver.driverFuncs tab Lyt cfg checkIdx,
      validateFunc Lyt.typeSection.toArray funcTypes Lyt.memSection.toArray Lyt.globalSection.toArray f = true := by
  intro Lyt f hf
  change ModCtxWf tab Lyt p checkIdx funcTypes at hft
  have hmp : 4 ≤ Lyt.maxParams := progMaxParams_ge p
  have hnb : Lyt.nb = tab.nb := rfl
  have hnw : Lyt.nw = tab.nw := rfl
  have hng : Lyt.ng = tab.ng := rfl
  have hgRes0 := globalSection_get_i64 Lyt (idx := Lyt.gRes 0) (by simp [WasmLayout.gRes])
    (by simp [WasmLayout.gRes, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
  have hgPlo := globalSection_get_i64 Lyt (idx := Lyt.gVar cfg.ploGlob.id) (by simp [WasmLayout.gVar]; omega)
    (by have := hcfg.ploLt; simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
  have hgPhi := globalSection_get_i64 Lyt (idx := Lyt.gVar cfg.phiGlob.id) (by simp [WasmLayout.gVar]; omega)
    (by have := hcfg.phiLt; simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
  have hgBufPhase := globalSection_get_i64 Lyt (idx := Lyt.gBufPhase) (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen])
    (by simp [WasmLayout.gBufPhase, WasmLayout.totalGlobals])
  simp only [Driver.driverFuncs, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 0: mkFnCopyInFromSol
    have hInM : Lyt.memByte (tab.pos8 cfg.inArr) < Lyt.totalMems := by
      have := tab.pos8_lt hcfg.inDom; simp [WasmLayout.memByte, WasmLayout.totalMems]; omega
    have hSolM : Lyt.memSol < Lyt.totalMems := by simp [WasmLayout.memSol, WasmLayout.totalMems]
    obtain ⟨limIn, hmemIn, his64In⟩ := memSection_is64 Lyt hInM
    have hgIn := globalSection_get_i64 Lyt (idx := Lyt.gLen (tab.pos8 cfg.inArr)) (by simp [WasmLayout.gLen]; omega)
      (by have := tab.pos8_lt hcfg.inDom; simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
    have hmSol := fun (c : ValidCtx) (h : c.mems = Lyt.memSection.toArray) =>
      validateMemArg_mem64 h (maxAlign := 0) (al := 0) hSolM (by decide)
    have hmIn := fun (c : ValidCtx) (h : c.mems = Lyt.memSection.toArray) =>
      validateMemArg_mem64 h (maxAlign := 0) (al := 0) hInM (by decide)
    simp [validateFunc, Driver.mkFnCopyInFromSol, typeSection_get_void Lyt (k := 1) (by omega), Func.flatLocals,
      hmemIn, his64In, memAddrType, hgIn, hmSol, hmIn, validateInstrs, validateInstr, BlockType.results,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
  · -- 1: mkFnCopyHdrfFromOut
    have hgHdrf := globalSection_get_i64 Lyt (idx := Lyt.gLen (tab.pos64 ↑cfg.hdrfArr)) (by simp [WasmLayout.gLen]; omega)
      (by have := (tab.pos64_lt hcfg.hdrfDom).2; simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
    have hOutW := wordIdx_lt_nw hnb hnw hcfg.outDom
    have hHdrfW := wordIdx_lt_nw hnb hnw hcfg.hdrfDom
    simp [validateFunc, Driver.mkFnCopyHdrfFromOut, typeSection_get_void Lyt (k := 0) (by omega), Func.flatLocals,
      globalSection_get_1, hgHdrf, hft.fnLd64 _ hOutW, hft.fnSt64 _ hHdrfW,
      validateInstrs, validateInstr, BlockType.results,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
  · -- 2: mkFnCaStart
    simp only [validateFunc, Driver.mkFnCaStart, List.getElem?_toArray, typeSection_get_2, Func.flatLocals,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.replicate, List.cons_append, List.nil_append]
    repeat rw [validateInstrs_append]
    let ctxS : ValidCtx := {
      funcTypes := funcTypes, mems := Lyt.memSection.toArray, globals := Lyt.globalSection.toArray,
      locals := #[.i64, .i64, .i64], results := [.i64], labels := [[.i64]] }
    have hdec := validate_emitDeclineRet (ctx := { ctxS with labels := [] :: ctxS.labels }) rfl rfl { vals := [], poly := false }
    dsimp only [ctxS] at hdec
    have hmid1 : validateInstrs ctxS
        [.global_get (Lyt.gRes 0), .local_tee 2, .i64_const highBit, .i64_lt_u, .if_ .empty (Driver.emitDeclineRet Lyt) []]
        { vals := [], poly := false } = some { vals := [], poly := false } := by
      simp [validateInstrs, validateInstr, ctxS, hgRes0, hdec, BlockType.results,
        StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
    have hmid2 : validateInstrs ctxS
        [.i64_const 0, .global_set (Lyt.gVar cfg.ploGlob.id),
         .local_get 2, .i64_const highBit, .i64_sub, .global_set (Lyt.gVar cfg.phiGlob.id)]
        { vals := [], poly := false } = some { vals := [], poly := false } := by
      simp [validateInstrs, validateInstr, ctxS, hgPlo, hgPhi, StackState.push, StackState.pop]
    dsimp only [ctxS] at hmid1 hmid2
    rw [validate_emitInitLoadMem rfl rfl rfl hnb hnw hcfg (inLoc := 0) (pbLoc := 1) rfl rfl]; dsimp only []
    rw [validate_emitRunCheck hft rfl hng hcfg 3]; dsimp only []
    rw [validate_emitCheckStatusRet rfl rfl]; dsimp only []
    rw [hmid1]; dsimp only []
    rw [validate_emitSeqMem0 hft rfl hnb hnw hcfg]; dsimp only []
    rw [hmid2]; dsimp only []
    rw [validate_emitRunCheck hft rfl hng hcfg 2]; dsimp only []
    rw [validate_emitCheckStatusRet rfl rfl]; dsimp only []
    simp [validateInstrs, validateInstr, hgRes0, StackState.push, StackState.pop, StackState.popAll,
      StackState.popRev, StackState.checkEnd]
  · -- 3: mkFnCaStartC
    have hSolM : Lyt.memSol < Lyt.totalMems := by simp [WasmLayout.memSol, WasmLayout.totalMems]
    simp only [validateFunc, Driver.mkFnCaStartC, List.getElem?_toArray, typeSection_get_3, Func.flatLocals,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.replicate, List.cons_append, List.nil_append]
    repeat rw [validateInstrs_append]
    let ctxC : ValidCtx := {
      funcTypes := funcTypes, mems := Lyt.memSection.toArray, globals := Lyt.globalSection.toArray,
      locals := #[.i64, .i64, .i64, .i64, .i64], results := [.i64], labels := [[.i64]] }
    have hdec := validate_emitDeclineRet (ctx := { ctxC with labels := [] :: ctxC.labels }) rfl rfl { vals := [], poly := false }
    dsimp only [ctxC] at hdec
    have h4 : validateInstrs ctxC
        [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
         .local_get 1, .call Lyt.fnCopyInFromSol] { vals := [], poly := false } = some { vals := [], poly := false } := by
      simp [validateInstrs, validateInstr, ctxC, hgRes0, hdec, hft.fnCopyInFromSol, BlockType.results,
        StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
    have h5 : validateInstrs ctxC
        [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
         .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 3]
        { vals := [], poly := false } = some { vals := [], poly := false } := by
      simp [validateInstrs, validateInstr, ctxC, hgRes0, hdec, BlockType.results,
        StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
    have h6 : validateInstrs ctxC
        [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
         .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 4]
        { vals := [], poly := false } = some { vals := [], poly := false } := by
      simp [validateInstrs, validateInstr, ctxC, hgRes0, hdec, BlockType.results,
        StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
    have h8a : validateInstrs ctxC
        [.i64_const 0, .global_set (Lyt.gVar cfg.ploGlob.id), .local_get 3, .global_set (Lyt.gVar cfg.phiGlob.id)]
        { vals := [], poly := false } = some { vals := [], poly := false } := by
      simp [validateInstrs, validateInstr, ctxC, hgPlo, hgPhi, StackState.push, StackState.pop]
    have h8b : validateInstrs ctxC
        [.global_get (Lyt.gRes 0), .i64_const acceptWord, .i64_ne, .if_ .empty (Driver.emitDeclineRet Lyt) [],
         .i64_const 0, .global_set (Lyt.gVar cfg.ploGlob.id), .local_get 4, .global_set (Lyt.gVar cfg.phiGlob.id)]
        { vals := [], poly := false } = some { vals := [], poly := false } := by
      simp [validateInstrs, validateInstr, ctxC, hgRes0, hdec, hgPlo, hgPhi, BlockType.results,
        StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
    dsimp only [ctxC] at h4 h5 h6 h8a h8b
    rw [validate_emitCheckHostByteBuf rfl rfl rfl hSolM (lenLoc := 1) rfl]; dsimp only []
    rw [validate_emitInitLoadMem rfl rfl rfl hnb hnw hcfg (inLoc := 0) (pbLoc := 2) rfl rfl]; dsimp only []
    rw [validate_emitRunCheck hft rfl hng hcfg 4]; dsimp only []
    rw [validate_emitCheckStatusRet rfl rfl]; dsimp only []
    rw [h4]; dsimp only []
    rw [validate_emitRunCheck hft rfl hng hcfg 5]; dsimp only []
    rw [validate_emitCheckStatusRet rfl rfl]; dsimp only []
    rw [h5]; dsimp only []
    rw [validate_emitRunCheck hft rfl hng hcfg 6]; dsimp only []
    rw [validate_emitCheckStatusRet rfl rfl]; dsimp only []
    rw [h6]; dsimp only []
    rw [validate_emitSeqMem0 hft rfl hnb hnw hcfg]; dsimp only []
    rw [h8a]; dsimp only []
    rw [validate_emitRunCheck hft rfl hng hcfg 8]; dsimp only []
    rw [validate_emitCheckStatusRet rfl rfl]; dsimp only []
    rw [h8b]; dsimp only []
    rw [validate_emitRunCheck hft rfl hng hcfg 9]; dsimp only []
    rw [validate_emitCheckStatusRet rfl rfl]; dsimp only []
    simp [validateInstrs, validateInstr, hgRes0, StackState.push, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd]
  · -- 4: mkFnCaStartA
    simp only [validateFunc, Driver.mkFnCaStartA, List.getElem?_toArray, typeSection_get_2, Func.flatLocals,
      List.flatMap_nil, List.append_nil]
    repeat rw [validateInstrs_append]
    rw [validate_emitInitLoadMem rfl rfl rfl hnb hnw hcfg (inLoc := 0) (pbLoc := 1) rfl rfl]; dsimp only []
    rw [validate_emitRunCheck hft rfl hng hcfg 1]; dsimp only []
    rw [validate_emitCheckStatusRet rfl rfl]; dsimp only []
    simp [validateInstrs, validateInstr, hgRes0, StackState.push, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd]
  · -- 5: mkFnCaStartAC
    have hSolM : Lyt.memSol < Lyt.totalMems := by simp [WasmLayout.memSol, WasmLayout.totalMems]
    simp only [validateFunc, Driver.mkFnCaStartAC, List.getElem?_toArray, typeSection_get_3, Func.flatLocals,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.replicate, List.cons_append, List.nil_append]
    repeat rw [validateInstrs_append]
    let ctxC : ValidCtx := {
      funcTypes := funcTypes, mems := Lyt.memSection.toArray, globals := Lyt.globalSection.toArray,
      locals := #[.i64, .i64, .i64, .i64, .i64], results := [.i64], labels := [[.i64]] }
    have hdec := validate_emitDeclineRet (ctx := { ctxC with labels := [] :: ctxC.labels }) rfl rfl { vals := [], poly := false }
    dsimp only [ctxC] at hdec
    have h4 : validateInstrs ctxC
        [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
         .local_get 1, .call Lyt.fnCopyInFromSol] { vals := [], poly := false } = some { vals := [], poly := false } := by
      simp [validateInstrs, validateInstr, ctxC, hgRes0, hdec, hft.fnCopyInFromSol, BlockType.results,
        StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
    have h5 : validateInstrs ctxC
        [.global_get (Lyt.gRes 0), .i64_const highBit, .i64_lt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
         .global_get (Lyt.gRes 0), .i64_const highBit, .i64_sub, .local_set 3]
        { vals := [], poly := false } = some { vals := [], poly := false } := by
      simp [validateInstrs, validateInstr, ctxC, hgRes0, hdec, BlockType.results,
        StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
    dsimp only [ctxC] at h4 h5
    rw [validate_emitCheckHostByteBuf rfl rfl rfl hSolM (lenLoc := 1) rfl]; dsimp only []
    rw [validate_emitInitLoadMem rfl rfl rfl hnb hnw hcfg (inLoc := 0) (pbLoc := 2) rfl rfl]; dsimp only []
    rw [validate_emitRunCheck hft rfl hng hcfg 4]; dsimp only []
    rw [validate_emitCheckStatusRet rfl rfl]; dsimp only []
    rw [h4]; dsimp only []
    rw [validate_emitRunCheck hft rfl hng hcfg 5]; dsimp only []
    rw [validate_emitCheckStatusRet rfl rfl]; dsimp only []
    rw [h5]; dsimp only []
    rw [validate_emitRunCheck hft rfl hng hcfg 7]; dsimp only []
    rw [validate_emitCheckStatusRet rfl rfl]; dsimp only []
    simp [validateInstrs, validateInstr, hgRes0, hdec, BlockType.results,
      StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
  · -- 6: mkFnCaCheckB
    have hBufM : Lyt.memBuf < Lyt.totalMems := by simp [WasmLayout.memBuf, WasmLayout.totalMems]
    obtain ⟨limBuf, hmemBuf, his64Buf⟩ := memSection_is64 Lyt hBufM
    have hloc9 : ([ValType.i64, ValType.i64] ++ List.replicate 7 ValType.i64) =
        [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64] := rfl
    simp only [validateFunc, Driver.mkFnCaCheckB, List.getElem?_toArray, typeSection_get_2, Func.flatLocals,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, hloc9]
    repeat rw [validateInstrs_append]
    let ctxB : ValidCtx := {
      funcTypes := funcTypes, mems := Lyt.memSection.toArray, globals := Lyt.globalSection.toArray,
      locals := #[.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
      results := [.i64], labels := [[.i64]] }
    have hlocB : ∀ k < 9, ctxB.locals[k]? = some .i64 := fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    let ctxB1 : ValidCtx := { ctxB with labels := [] :: ctxB.labels }
    have hdec := validate_emitDeclineRet (ctx := ctxB1) rfl rfl { vals := [], poly := false }
    have hmB := fun (c : ValidCtx) (h : c.mems = Lyt.memSection.toArray) =>
      validateMemArg_mem64 h (maxAlign := 3) (al := 3) hBufM (by decide)
    have hZeroAll : ∀ (n : Nat) (s : StackState), n ≤ Lyt.nb + Lyt.nw →
        validateInstrs ctxB1 ((List.range n).flatMap fun q => [.i64_const 0, .global_set (Lyt.gLen q)]) s = some s := by
      intro n; induction n with
      | zero => intro s _; rfl
      | succ n ih =>
        intro s hle
        rw [List.range_succ, List.flatMap_append, validateInstrs_append, ih s (by omega)]; dsimp only []
        have hg := globalSection_get_i64 Lyt (idx := Lyt.gLen n) (by simp [WasmLayout.gLen]; omega)
          (by simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
        simp [validateInstrs, validateInstr, ctxB1, ctxB, hg, StackState.push, StackState.pop]
    have hOwnedAll : ∀ (xs : List L.TieredArray) (s : StackState), (∀ a ∈ xs, tab.dom64 a = true) →
        validateInstrs ctxB1 (xs.flatMap fun a => [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))]) s = some s := by
      intro xs; induction xs with
      | nil => intro s _; rfl
      | cons a xs ih =>
        intro s hdom
        rw [List.flatMap_cons, validateInstrs_append]
        have hg := globalSection_get_i64 Lyt (idx := Lyt.gLen (tab.pos64 a)) (by simp [WasmLayout.gLen]; omega)
          (by have := (tab.pos64_lt (hdom a List.mem_cons_self)).2; simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)
        have h1 : validateInstrs ctxB1 [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))] s = some s := by
          simp [validateInstrs, validateInstr, ctxB1, ctxB, hg, StackState.push, StackState.pop]
        rw [h1]; exact ih s (fun x hx => hdom x (List.mem_cons_of_mem _ hx))
    have hFrzAll : ∀ (xs : List L.TieredArray) (i0 : Nat) (s : StackState), (∀ a ∈ xs, tab.dom64 a = true) →
        validateInstrs ctxB1 ((xs.zipIdx i0).flatMap fun (a, i) => Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) s = some s := by
      intro xs; induction xs with
      | nil => intro _ s _; rfl
      | cons a xs ih =>
        intro i0 s hdom
        rw [List.zipIdx_cons, List.flatMap_cons, validateInstrs_append]
        rw [validate_emitLoadOneFrozen (ctx := ctxB1) hft rfl rfl rfl hnb hnw (hdom a List.mem_cons_self) hlocB s]
        exact ih (i0 + 1) s (fun x hx => hdom x (List.mem_cons_of_mem _ hx))
    have hInitBody : validateInstrs ctxB1
        (((List.range (tab.nb + tab.nw)).flatMap fun q => [.i64_const 0, .global_set (Lyt.gLen q)]) ++
         (cfg.ownedIds.flatMap fun a => [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))]))
        { vals := [], poly := false } = some { vals := [], poly := false } := by
      rw [validateInstrs_append, hZeroAll (tab.nb + tab.nw) _ (by omega)]; dsimp only []
      exact hOwnedAll cfg.ownedIds _ hcfg.ownedDom
    have hReloadTail : validateInstrs ctxB1
        ((cfg.frozenIds.zipIdx.flatMap fun (a, i) => Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) ++
         [.local_get 4, .global_set Lyt.gBufPhase])
        { vals := [], poly := false } = some { vals := [], poly := false } := by
      rw [validateInstrs_append, hFrzAll cfg.frozenIds 0 _ hcfg.frozenDom]; dsimp only []
      simp [validateInstrs, validateInstr, ctxB1, ctxB, hgBufPhase, StackState.push, StackState.pop]
    dsimp only [ctxB1, ctxB] at hdec hInitBody hReloadTail
    have hMain : validateInstrs ctxB
        [ .local_get 0, .i64_const (UInt64.ofNat capWords), .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 0, .memory_size Lyt.memBuf, .i64_const 13, .i64_shl, .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 0, .i64_const (UInt64.ofNat (8 + 2 * cfg.frozenIds.length)), .i64_lt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 1, .i64_const highBit, .i64_ge_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 1, .local_set 2, .i64_const 0, .local_set 3, .i64_const 1, .local_set 4,
          .local_get 2, .i64_const 16, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_ge_u,
          .if_ .empty [
            .i64_const 40, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_const 0, .i64_ne,
            .if_ .empty [
              .local_get 2, .i64_const 16, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .i64_sub, .local_set 2,
              .i64_const 40, .i64_load { align := 3, memIdx := Lyt.memBuf, offset := 0 }, .local_set 3,
              .i64_const 2, .local_set 4
            ] []
          ] [],
          .local_get 3, .local_get 0, .i64_gt_u, .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .local_get 0, .local_get 3, .i64_sub, .local_tee 5, .i64_const (UInt64.ofNat (8 + 2 * cfg.frozenIds.length)), .i64_lt_u,
          .if_ .empty (Driver.emitDeclineRet Lyt) [],
          .global_get Lyt.gBufPhase, .i64_eqz,
          .if_ .empty (
            ((List.range (tab.nb + tab.nw)).flatMap fun q => [.i64_const 0, .global_set (Lyt.gLen q)]) ++
            (cfg.ownedIds.flatMap fun a => [.i64_const (UInt64.ofNat capWords), .global_set (Lyt.gLen (tab.pos64 a))])
          ) [],
          .global_get Lyt.gBufPhase, .local_get 4, .i64_ne,
          .if_ .empty (
            [.i32_const 0, .global_set Lyt.gFrozenRO] ++
            (cfg.frozenIds.zipIdx.flatMap fun (a, i) => Driver.emitLoadOneFrozen tab Lyt i a 3 5 6 7 8) ++
            [.local_get 4, .global_set Lyt.gBufPhase]
          ) [],
          .i32_const 1, .global_set Lyt.gFrozenRO,
          .local_get 2, .global_set (Lyt.gVar cfg.ploGlob.id),
          .local_get 2, .i64_const 1, .i64_add, .global_set (Lyt.gVar cfg.phiGlob.id) ]
        { vals := [], poly := false } = some { vals := [], poly := false } := by
      simp [validateInstrs, validateInstr, ctxB, hmemBuf, his64Buf, memAddrType, hmB,
        hdec, hInitBody, hReloadTail, hgBufPhase, globalSection_get_1, hgPlo, hgPhi, BlockType.results,
        StackState.push, StackState.pushAll, StackState.pop, StackState.popAll, StackState.popRev, StackState.checkEnd]
    dsimp only [ctxB] at hMain
    rw [hMain]; dsimp only []
    rw [validate_emitRunCheck hft rfl hng hcfg 2]; dsimp only []
    rw [validate_emitCheckStatusRet rfl rfl]; dsimp only []
    simp [validateInstrs, validateInstr, hgRes0, StackState.push, StackState.pop,
      StackState.popAll, StackState.popRev, StackState.checkEnd]

/-! ## Top-level parametric Wasm 3.0 static validation theorem -/

/-- **Parametric Wasm 3.0 static validation:** any well-formed L program and driver config
    compiled by `compileCheckerModule` passes the complete WebAssembly 3.0 (`memory64` +
    `multi-memory`) static type, limits, mutability, export, data-segment, and alignment validator. -/
theorem validateModule_compileCheckerModule {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {cfg : DriverConfig}
    (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg) (hnres : 1 ≤ tab.nres) :
    validateModule (compileCheckerModule tab fnTree p cfg) = true := by
  let Lyt := driverLayout tab p cfg
  let checkIdx := (fnTree.find (L.nameCode cfg.checkFn)).getD 0
  let funcs := Lyt.helperFuncs ++ compileProgFns tab Lyt fnTree p ++ Driver.driverFuncs tab Lyt cfg checkIdx
  have hres := resolveFuncTypes_map Lyt.typeSection.toArray funcs (all_typeIdx_lt checkIdx)
  have hft : ModCtxWf tab Lyt p checkIdx (funcs.map fun f => Lyt.typeSection.toArray[f.typeIdx]!).toArray :=
    modCtxWf_of hcfg
  unfold validateModule compileCheckerModule
  dsimp only []
  rw [show resolveFuncTypes (driverLayout tab p cfg).typeSection.toArray
      ((driverLayout tab p cfg).helperFuncs ++ compileProgFns tab (driverLayout tab p cfg) fnTree p ++
        Driver.driverFuncs tab (driverLayout tab p cfg) cfg ((fnTree.find (L.nameCode cfg.checkFn)).getD 0)) =
      some (funcs.map fun f => Lyt.typeSection.toArray[f.typeIdx]!).toArray from hres]
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- mems.all validateLimits
    intro lim hlim
    simp only [WasmLayout.memSection, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hlim
    rcases hlim with ⟨_, rfl⟩ | rfl | rfl | rfl
    · decide
    · have hrom : (driverLayout tab p cfg).romPages ≤ maxPages64 := by
        have hlt := hp.romLt
        have hmb : maxByteLen = 2 ^ 34 := rfl
        have hmp : maxPages64 = 2 ^ 48 := rfl
        have hrl : (driverLayout tab p cfg).romLen = tab.rom.length := tab.romLen_eq
        simp only [WasmLayout.romPages, hrl]; omega
      simp [validateLimits, maxPagesOf, hrom]
    · decide
    · decide
  · -- globals.all validateGlobal
    intro g hg
    simp only [WasmLayout.globalSection, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hg
    rcases hg with (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩ <;> decide
  · -- exports.all validateExport
    intro e he
    have hfl : ((driverLayout tab p cfg).helperFuncs ++ compileProgFns tab (driverLayout tab p cfg) fnTree p ++
        Driver.driverFuncs tab (driverLayout tab p cfg) cfg ((fnTree.find (L.nameCode cfg.checkFn)).getD 0)).length =
        (driverLayout tab p cfg).drvBase + 7 := by
      simp only [List.length_append, WasmLayout.helperFuncs_length, compileProgFns, List.length_map,
        Driver.driverFuncs_length, WasmLayout.drvBase]; rfl
    have hml : (driverLayout tab p cfg).memSection.length = (driverLayout tab p cfg).totalMems :=
      memSection_length (driverLayout tab p cfg)
    have hgl : (driverLayout tab p cfg).globalSection.length = (driverLayout tab p cfg).totalGlobals :=
      globalSection_length (driverLayout tab p cfg)
    have hnb : (driverLayout tab p cfg).nb = tab.nb := rfl
    have hnw : (driverLayout tab p cfg).nw = tab.nw := rfl
    rw [hfl, hml, hgl]
    simp only [Driver.checkerExports, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [validateExport, WasmLayout.fnCaStart]
    · simp [validateExport, WasmLayout.fnCaStartC]
    · simp [validateExport, WasmLayout.fnCaStartA]
    · simp [validateExport, WasmLayout.fnCaStartAC]
    · simp [validateExport, WasmLayout.fnCaCheckB]
    · have := tab.pos8_lt hcfg.inDom; simp [validateExport, WasmLayout.memByte, WasmLayout.totalMems, hnb, hnw]; omega
    · have := tab.pos8_lt hcfg.pbDom; simp [validateExport, WasmLayout.memByte, WasmLayout.totalMems, hnb, hnw]; omega
    · simp [validateExport, WasmLayout.memSol, WasmLayout.totalMems]
    · have := (tab.pos64_lt hcfg.outDom).2; simp [validateExport, WasmLayout.totalMems, hnb, hnw]; omega
    · simp [validateExport, WasmLayout.memBuf, WasmLayout.totalMems]
    · simp [validateExport, WasmLayout.gStatus, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]
    · simp [validateExport, WasmLayout.gErrcode, WasmLayout.totalGlobals, WasmLayout.gBufPhase, WasmLayout.gSolLen]
  · -- exportNamesUnique
    simp only [Driver.checkerExports, List.map_cons, List.map_nil]
    decide
  · -- data.all validateDataSeg
    intro d hd
    unfold Driver.romDataSegs at hd
    split at hd
    · cases hd
    · simp only [List.mem_singleton] at hd; subst hd
      obtain ⟨lim, hget, his64⟩ := memSection_is64 (driverLayout tab p cfg)
        (idx := (driverLayout tab p cfg).memRom) (by simp [WasmLayout.memRom, WasmLayout.totalMems])
      simp [validateDataSeg, hget, his64]
  · -- funcs.all validateFunc
    intro f hf
    simp only [List.mem_append] at hf
    rcases hf with (hh | hp') | hd
    · exact validate_helperFuncs hft (progMaxParams_ge p) f hh
    · exact validate_compileProgFns hp hft f hp'
    · exact validate_driverFuncs hcfg hnres hft f hd

end ConAguaWasm.Compiler
