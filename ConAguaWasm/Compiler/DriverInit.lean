import ConAguaWasm.Compiler.IterProof
import ConAguaWasm.Compiler.BinWfProof

/-!
# Driver Instantiation, Memory Loading & Shared Proof Primitives (`ConAguaWasm.Compiler.DriverInit`)

Provides the foundation for proving soundness of all WebAssembly driver entries:
- `compileCheckerModule_progModWf` and driver/export lookup lemmas.
- `instantiate_compileCheckerModule` and `loadHostBytes_spec` (including `MemBufRel` and `readMemBytes`).
- `Arr64Rel.resizeTo` (resize any zero-tailed word memory to any length `n ≤ capWords`).
- Soundness lemmas for `emitDeclineRet`, `emitCheckStatusRet`, `emitCheckHostByteBuf`,
  `emitInitLoadMem`, and `emitRunCheck`.
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-! ## Parameterized L-memory constructors matching `ConAgua.Final` by `rfl` -/

/-- Loaded L memory for arbitrary `cfg` (definitionally equal to `ConAgua.Final.loadMem` when
    `cfg.inArr = L.IN` and `cfg.pbArr = L.Rom.PB`). -/
def loadMemCfg (cfg : DriverConfig) (b pb : ByteArray) (sz : L.TieredArray → Nat) : L.Mem :=
  { bytes := fun a => if a = cfg.inArr then b.data else if a = cfg.pbArr then pb.data else #[]
    words := fun s => Array.replicate (sz s) 0 }

/-- Input-replaced L memory for `--compare` (definitionally equal to `ConAgua.Final.cmpIn` when
    `cfg.inArr = L.IN`). -/
def cmpInCfg (cfg : DriverConfig) (m : L.Mem) (bs : ByteArray) : L.Mem :=
  { m with bytes := fun a => if a = cfg.inArr then bs.data else m.bytes a }

/-- Sequential entry-2 memory before globals (definitionally equal to `ConAgua.Final.seqMem0`). -/
def seqMem0Cfg (cfg : DriverConfig) (m : L.Mem) : L.Mem where
  bytes _ := #[]
  words s :=
    if s = ↑cfg.outArr ∨ s = ↑cfg.ctlfArr then #[]
    else if s = ↑cfg.hdrfArr then (m.arr64 cfg.outArr).extract 0 cfg.hdrHw
    else m.words s
  glob := m.glob

/-- Set `(plo, phi, mode)` globals (definitionally equal to `ConAgua.Final.seqNext`). -/
def seqNextCfg (cfg : DriverConfig) (m : L.Mem) (w lo hi : L.Word) : L.Mem :=
  ((m.setG cfg.ploGlob lo).setG cfg.phiGlob hi).setG cfg.modeGlob w

/-- Buffer header entry `(off, len)` at index `i` (matches `L.Arena.bufEntry` by `rfl`). -/
def bufEntryCfg (B : Array L.Word) (i : Nat) : Nat × Nat :=
  ((B.getD (8 + 2 * i) 0).toNat, (B.getD (9 + 2 * i) 0).toNat)

/-- Frozen image slice `i` of buffer `B` (matches `L.Arena.bufImg` by `rfl`). -/
def bufImgCfg (B : Array L.Word) (i : Nat) : Array L.Word :=
  B.extract (bufEntryCfg B i).1 ((bufEntryCfg B i).1 + (bufEntryCfg B i).2)

/-- Worker memory for one `ca_check_b` call (matches `L.Arena.bufMem` by `rfl` for `checkerDriverConfig`). -/
def bufMemCfg (cfg : DriverConfig) (B : Array L.Word) (r : L.Mem) (j : L.Word) : L.Mem :=
  { bytes := fun _ => #[]
    words := fun s => match cfg.frozenIds.idxOf? s with
      | some i => bufImgCfg B i
      | none => if cfg.ownedIds.contains s then r.arr64 s else #[]
    glob := fun g =>
      if g = cfg.ploGlob then j
      else if g = cfg.phiGlob then j + 1
      else if g = cfg.modeGlob then 2
      else r.glob g }

/-! ## `ProgModWf` & driver/export lookup lemmas for `compileCheckerModule` -/

def compileCheckerModule_progModWf {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog}
    {cfg : DriverConfig} (hp : ProgWasmWf tab fnTree p) (hcfg : DriverCfgWf tab fnTree p cfg) :
    ProgModWf tab (driverLayout tab p cfg) fnTree p (compileCheckerModule tab fnTree p cfg) where
  nbEq := rfl
  nwEq := rfl
  nresEq := rfl
  ngEq := rfl
  romLenEq := tab.romLen_eq
  maxParamsGe := progMaxParams_ge p
  typesEq := rfl
  globalsEq := rfl
  helpersEq := fun i hi => by
    simp only [compileCheckerModule]
    rw [List.getElem?_append_left (by simp [WasmLayout.helperFuncs_length]; omega)]
    rw [List.getElem?_append_left (by rw [WasmLayout.helperFuncs_length]; exact hi)]
  directRank := cfg.directRank
  nFnsEq := rfl
  nFnsLt := by have := hp.fnsLt; simp only [driverLayout, layoutOf]; omega
  treeEq := hp.treeEq
  fnsEq := fun i hi => by
    let Lyt := driverLayout tab p cfg
    simp only [compileCheckerModule, WasmLayout.fnOfL]
    rw [List.getElem?_append_left (by
      simp only [List.length_append, WasmLayout.helperFuncs_length, compileProgFnsIter_length]
      omega)]
    rw [List.getElem?_append_right (by rw [WasmLayout.helperFuncs_length]; omega)]
    rw [WasmLayout.helperFuncs_length, Nat.add_sub_cancel_left]
    exact compileProgFnsIter_getElem? tab Lyt fnTree (progNLocals p) cfg.directRank p i
  rankWf := hcfg.rankWf
  allFns := hp.allFns
  maxParamsGeFn := fun _ _ h => progMaxParams_ge_mem h
  maxLocalsGeFn := fun _ _ h => progMaxLocals_ge_mem h
  maxLocalsLe := by
    change 3 + progMaxLocals p ≤ capWords
    have hle : progMaxLocals p ≤ capWords - 3 := progMaxLocals_le fun f fd hf => by
      have hwf := hp.allFns f fd hf
      simp only [fnWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      omega
    have hcap : capWords = 2 ^ 31 := rfl
    omega
  frozenWLt := fun j hj => by
    simp only [driverLayout, layoutOf, List.mem_map] at hj
    obtain ⟨a, ha, rfl⟩ := hj
    have hlt := tab.pos64_lt (hcfg.frozenDom a ha)
    simp only [driverLayout, layoutOf, wordIdx]
    omega

private theorem mod_driverFn (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig)
    {checkIdx : Nat} (hfind : fnTree.find (L.nameCode cfg.checkFn) = some checkIdx)
    (k : Nat) (_hk : k < 7) :
    let Lyt := driverLayout tab p cfg
    (compileCheckerModule tab fnTree p cfg).funcs[Lyt.drvBase + k]? =
      (Driver.driverFuncs tab Lyt cfg checkIdx)[k]? := by
  intro Lyt
  have hck : (fnTree.find (L.nameCode cfg.checkFn)).getD 0 = checkIdx := by rw [hfind]; rfl
  simp only [compileCheckerModule, hck]
  have hpre : ((driverLayout tab p cfg).helperFuncs ++
      compileProgFnsIter tab (driverLayout tab p cfg) fnTree (progNLocals p) cfg.directRank p).length =
      (driverLayout tab p cfg).drvBase := by
    simp [WasmLayout.drvBase, WasmLayout.helperFuncs_length, compileProgFnsIter_length, driverLayout, layoutOf]
  rw [List.getElem?_append_right (by rw [hpre]; exact Nat.le_add_right _ _), hpre, Nat.add_sub_cancel_left]

theorem mod_fnCopyInFromSol (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig)
    {checkIdx : Nat} (hfind : fnTree.find (L.nameCode cfg.checkFn) = some checkIdx) :
    let Lyt := driverLayout tab p cfg
    (compileCheckerModule tab fnTree p cfg).funcs[Lyt.fnCopyInFromSol]? =
      some (Driver.mkFnCopyInFromSol tab Lyt cfg) :=
  mod_driverFn tab fnTree p cfg hfind 0 (by decide)

theorem mod_fnCopyHdrfFromOut (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig)
    {checkIdx : Nat} (hfind : fnTree.find (L.nameCode cfg.checkFn) = some checkIdx) :
    let Lyt := driverLayout tab p cfg
    (compileCheckerModule tab fnTree p cfg).funcs[Lyt.fnCopyHdrfFromOut]? =
      some (Driver.mkFnCopyHdrfFromOut tab Lyt cfg) :=
  mod_driverFn tab fnTree p cfg hfind 1 (by decide)

theorem mod_fnCaStart (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig)
    {checkIdx : Nat} (hfind : fnTree.find (L.nameCode cfg.checkFn) = some checkIdx) :
    let Lyt := driverLayout tab p cfg
    (compileCheckerModule tab fnTree p cfg).funcs[Lyt.fnCaStart]? =
      some (Driver.mkFnCaStart tab Lyt cfg checkIdx) :=
  mod_driverFn tab fnTree p cfg hfind 2 (by decide)

theorem mod_fnCaStartC (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig)
    {checkIdx : Nat} (hfind : fnTree.find (L.nameCode cfg.checkFn) = some checkIdx) :
    let Lyt := driverLayout tab p cfg
    (compileCheckerModule tab fnTree p cfg).funcs[Lyt.fnCaStartC]? =
      some (Driver.mkFnCaStartC tab Lyt cfg checkIdx) :=
  mod_driverFn tab fnTree p cfg hfind 3 (by decide)

theorem mod_fnCaStartA (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig)
    {checkIdx : Nat} (hfind : fnTree.find (L.nameCode cfg.checkFn) = some checkIdx) :
    let Lyt := driverLayout tab p cfg
    (compileCheckerModule tab fnTree p cfg).funcs[Lyt.fnCaStartA]? =
      some (Driver.mkFnCaStartA tab Lyt cfg checkIdx) :=
  mod_driverFn tab fnTree p cfg hfind 4 (by decide)

theorem mod_fnCaStartAC (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig)
    {checkIdx : Nat} (hfind : fnTree.find (L.nameCode cfg.checkFn) = some checkIdx) :
    let Lyt := driverLayout tab p cfg
    (compileCheckerModule tab fnTree p cfg).funcs[Lyt.fnCaStartAC]? =
      some (Driver.mkFnCaStartAC tab Lyt cfg checkIdx) :=
  mod_driverFn tab fnTree p cfg hfind 5 (by decide)

theorem mod_fnCaCheckB (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig)
    {checkIdx : Nat} (hfind : fnTree.find (L.nameCode cfg.checkFn) = some checkIdx) :
    let Lyt := driverLayout tab p cfg
    (compileCheckerModule tab fnTree p cfg).funcs[Lyt.fnCaCheckB]? =
      some (Driver.mkFnCaCheckB tab Lyt cfg checkIdx) :=
  mod_driverFn tab fnTree p cfg hfind 6 (by decide)

theorem findExportFunc_caStart (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig) :
    findExportFunc (compileCheckerModule tab fnTree p cfg) "ca_start" =
      some (driverLayout tab p cfg).fnCaStart := rfl

theorem findExportFunc_caStartC (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig) :
    findExportFunc (compileCheckerModule tab fnTree p cfg) "ca_start_c" =
      some (driverLayout tab p cfg).fnCaStartC := rfl

theorem findExportFunc_caStartA (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig) :
    findExportFunc (compileCheckerModule tab fnTree p cfg) "ca_start_a" =
      some (driverLayout tab p cfg).fnCaStartA := rfl

theorem findExportFunc_caStartAC (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig) :
    findExportFunc (compileCheckerModule tab fnTree p cfg) "ca_start_ac" =
      some (driverLayout tab p cfg).fnCaStartAC := rfl

theorem findExportFunc_caCheckB (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (cfg : DriverConfig) :
    findExportFunc (compileCheckerModule tab fnTree p cfg) "ca_check_b" =
      some (driverLayout tab p cfg).fnCaCheckB := rfl

/-! ## `copyBytesInto`, `instantiate`, and `loadHostBytes` -/

private theorem foldl_copyBytes_size (offset : Nat) (bs : ByteArray) :
    ∀ (k : Nat) (data : Array UInt8),
      ((List.range k).foldl (fun acc i => acc.set! (offset + i) bs.data[i]!) data).size = data.size
  | 0, _ => rfl
  | k + 1, data => by
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    exact foldl_copyBytes_size offset bs k data

private theorem foldl_copyBytes_spec (offset : Nat) (bs : ByteArray) :
    ∀ (k : Nat) (hk : k ≤ bs.size) (data : Array UInt8) (hfit : offset + bs.size ≤ data.size),
      let out := (List.range k).foldl (fun acc i => acc.set! (offset + i) bs.data[i]!) data
      (∀ i (hi : i < k),
        out[offset + i]'(by rw [foldl_copyBytes_size]; omega) =
          bs.data[i]'(Nat.lt_of_lt_of_le hi hk)) ∧
      (∀ j (hj : j < data.size), (j < offset ∨ offset + k ≤ j) →
        out[j]'(by rw [foldl_copyBytes_size]; exact hj) = data[j])
  | 0, _, data, _ => ⟨(fun _ hi => nomatch hi), fun _ _ _ => rfl⟩
  | k + 1, hk, data, hfit => by
    have hk' : k ≤ bs.size := by omega
    obtain ⟨hin, hout⟩ := foldl_copyBytes_spec offset bs k hk' data hfit
    let acc := (List.range k).foldl (fun a i => a.set! (offset + i) bs.data[i]!) data
    have hsz : acc.size = data.size := foldl_copyBytes_size offset bs k data
    have hlt_acc : offset + k < acc.size := by omega
    have hk_bs : k < bs.data.size := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
    have hbang : bs.data[k]! = bs.data[k]'hk_bs := getElem!_pos bs.data k hk_bs
    have hstep : (List.range (k + 1)).foldl (fun a i => a.set! (offset + i) bs.data[i]!) data =
        acc.set (offset + k) (bs.data[k]'hk_bs) hlt_acc := by
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change acc.set! (offset + k) bs.data[k]! = _
      simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hbang, hlt_acc, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [hstep]
      by_cases hik : i = k
      · subst hik; simp only [Array.getElem_set_self]
      · have hilt : i < k := by omega
        rw [Array.getElem_set_ne (h := by omega)]
        exact hin i hilt
    · intro j hj hdisj
      simp only [hstep]
      rw [Array.getElem_set_ne (h := by omega)]
      exact hout j hj (by omega)

theorem copyBytesInto_spec {data : Array UInt8} {offset : Nat} {bs : ByteArray}
    (hfit : offset + bs.size ≤ data.size) :
    ∃ data', copyBytesInto data offset bs = some data' ∧
      data'.size = data.size ∧
      (∀ i (hi : i < bs.size) (h : offset + i < data'.size), data'[offset + i]'h = bs.data[i]'hi) ∧
      (∀ j (hj : j < data.size) (h : j < data'.size), (j < offset ∨ offset + bs.size ≤ j) → data'[j]'h = data[j]) := by
  have hsz := foldl_copyBytes_size offset bs bs.size data
  obtain ⟨hin, hout⟩ := foldl_copyBytes_spec offset bs bs.size (Nat.le_refl _) data hfit
  exact ⟨_, by simp [copyBytesInto, hfit], hsz, fun i hi _ => hin i hi, fun j hj _ hd => hout j hj hd⟩

private theorem forIn_push_eq {α β : Type} (g : α → β)
    (f : α → Array β → Option (ForInStep (Array β))) :
    ∀ (xs : List α) (acc : Array β),
      (∀ x ∈ xs, ∀ a, f x a = some (.yield (a.push (g x)))) →
      forIn xs acc f = some (acc ++ (xs.map g).toArray)
  | [], acc, _ => by simp
  | x :: xs, acc, hf => by
    simp only [List.forIn_cons, bind, Option.bind, hf x List.mem_cons_self acc]
    rw [forIn_push_eq g f xs (acc.push (g x)) (fun y hy => hf y (List.mem_cons_of_mem _ hy))]
    congr 1; apply Array.toList_inj.mp; simp

private theorem foldl_copyFuncs_spec (f : Nat → Nat) (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n) (tbl : Array (Option Nat)),
      tbl.size = n →
      let out := (((List.range k).map f).zipIdx).foldl
        (fun acc x => acc.set! x.snd (some x.fst)) tbl
      ∃ hsz : out.size = n,
        ∀ i (hi : i < k), out[i]'(by omega) = some (f i)
  | 0, _, tbl, hsz => ⟨hsz, fun _ hi => nomatch hi⟩
  | k + 1, hk, tbl, hsz => by
    obtain ⟨hsz1, hin1⟩ := foldl_copyFuncs_spec f n k (by omega) tbl hsz
    let acc := (((List.range k).map f).zipIdx).foldl
      (fun a x => a.set! x.snd (some x.fst)) tbl
    have hzip : ((List.range (k + 1)).map f).zipIdx = ((List.range k).map f).zipIdx ++ [(f k, k)] := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.zipIdx_append]
      simp [List.zipIdx]
    have hlt : k < acc.size := by rw [hsz1]; omega
    have hstep : (((List.range (k + 1)).map f).zipIdx).foldl
        (fun a x => a.set! x.snd (some x.fst)) tbl =
        acc.set k (some (f k)) hlt := by
      rw [hzip, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change acc.set! k (some (f k)) = _
      simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hlt, ↓reduceDIte]
    refine ⟨by rw [hstep, Array.size_set]; exact hsz1, fun i hi => ?_⟩
    simp only [hstep]
    by_cases hik : i = k
    · subst hik; exact Array.getElem_set_self hlt
    · rw [Array.getElem_set_ne (h := by omega)]
      exact hin1 i (by omega)

/-- Instantiation invariant of a freshly instantiated `compileCheckerModule`. -/
structure InitStoreSpec (tab : L.Tab) (Lyt : WasmLayout) (st : Store) : Prop where
  memsSize : st.mems.size = Lyt.totalMems
  globsSize : st.globals.size = Lyt.totalGlobals
  arrMems : ∀ p < Lyt.nb + Lyt.nw,
    st.mems[p]? = some { pages := 0, max := some capPages, is64 := true, data := #[] }
  romRel : ∃ mem, st.mems[Lyt.memRom]? = some mem ∧ RomRel tab.rom mem
  solMem : st.mems[Lyt.memSol]? = some { pages := 0, max := some capPages, is64 := true, data := #[] }
  bufMem : st.mems[Lyt.memBuf]? = some { pages := 0, max := some capPages, is64 := true, data := #[] }
  stackMem : st.mems[Lyt.memStack]? = some { pages := 0, max := some capPages, is64 := true, data := #[] }
  tablesEq : st.tables = #[((List.range Lyt.nFns).map (fun i => some (Lyt.fnOfL i))).toArray]
  g0 : st.globals[0]? = some (.i32 0)
  g1 : st.globals[1]? = some (.i32 0)
  gI64 : ∀ i, 2 ≤ i → i < Lyt.totalGlobals → st.globals[i]? = some (.i64 0)

theorem InitStoreSpec.trampWf {tab : L.Tab} {Lyt : WasmLayout} {st : Store}
    (h : InitStoreSpec tab Lyt st) : TrampStoreWf Lyt st where
  stackMem := ⟨{ pages := 0, max := some capPages, is64 := true, data := #[] }, h.stackMem,
    ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩, rfl, rfl, Nat.zero_le _⟩
  trampGlobs := fun g hg1 hg2 =>
    ⟨0, h.gI64 g (by simp only [WasmLayout.gFP, WasmLayout.gSolLen] at hg1; omega) hg2⟩
  tablesEq := h.tablesEq

theorem instantiate_compileCheckerModule {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog}
    {cfg : DriverConfig} (hp : ProgWasmWf tab fnTree p) :
    ∃ st0, instantiate (compileCheckerModule tab fnTree p cfg) = some st0 ∧
      InitStoreSpec tab (driverLayout tab p cfg) st0 := by
  let Lyt := driverLayout tab p cfg
  have hLytDef : Lyt = driverLayout tab p cfg := rfl
  change ∃ st0, instantiate (compileCheckerModule tab fnTree p cfg) = some st0 ∧
    InitStoreSpec tab Lyt st0
  have hromEq : Lyt.romLen = tab.rom.length := tab.romLen_eq
  have hromLt := hp.romLt
  have hmb : maxByteLen = 2 ^ 34 := rfl
  have hromPagesLe : Lyt.romPages ≤ maxPages64 := by
    simp only [WasmLayout.romPages, maxPages64]; omega
  have hnFnsLt : Lyt.nFns < 2 ^ 32 := by
    have := hp.fnsLt; simp only [Lyt, driverLayout, layoutOf]; omega
  have hmemsOk : ∀ lim ∈ Lyt.memSection,
      lim.is64 = true ∧
      lim.min ≤ maxPagesOf lim.is64 ∧ ∀ mx, lim.max = some mx → lim.min ≤ mx ∧ mx ≤ maxPagesOf lim.is64 := by
    intro lim hlim
    simp only [WasmLayout.memSection, List.mem_append, List.mem_replicate,
      List.mem_cons, List.not_mem_nil, or_false] at hlim
    rcases hlim with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨rfl, by decide, fun mx hmx => by cases hmx; exact ⟨by decide, by decide⟩⟩
    · exact ⟨rfl, hromPagesLe, fun mx hmx => by cases hmx; exact ⟨Nat.le_refl _, hromPagesLe⟩⟩
    · exact ⟨rfl, by decide, fun mx hmx => by cases hmx; exact ⟨by decide, by decide⟩⟩
    · exact ⟨rfl, by decide, fun mx hmx => by cases hmx; exact ⟨by decide, by decide⟩⟩
    · exact ⟨rfl, by decide, fun mx hmx => by cases hmx; exact ⟨by decide, by decide⟩⟩
  have hglobsOk : ∀ g ∈ Lyt.globalSection, g.init.ty = g.ty := by
    intro g hg
    simp only [WasmLayout.globalSection, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_replicate] at hg
    rcases hg with (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩ <;> rfl
  let mkMem : Limits → MemInst := fun lim => {
    pages := lim.min, max := lim.max, is64 := lim.is64, data := Array.replicate (lim.min * pageSize) 0 }
  let mems0 : Array MemInst := (Lyt.memSection.map mkMem).toArray
  let globs0 : Array Val := (Lyt.globalSection.map (·.init)).toArray
  let tblArr : Array (Option Nat) := ((List.range Lyt.nFns).map fun i => some (Lyt.fnOfL i)).toArray
  have hmems0Sz : mems0.size = Lyt.totalMems := by
    simp [mems0, WasmLayout.memSection, WasmLayout.totalMems]
  have hglobs0Sz : globs0.size = Lyt.totalGlobals := by
    simp [globs0, WasmLayout.globalSection, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
  have hmems0_arr : ∀ k < Lyt.nb + Lyt.nw,
      mems0[k]? = some { pages := 0, max := some capPages, is64 := true, data := #[] } := by
    intro k hk
    simp only [mems0, List.getElem?_toArray, List.getElem?_map, WasmLayout.memSection]
    rw [List.getElem?_append_left (by simp; omega)]
    simp [hk, mkMem]
  have hmems0_rom : mems0[Lyt.memRom]? = some {
      pages := Lyt.romPages, max := some Lyt.romPages, is64 := true,
      data := Array.replicate (Lyt.romPages * pageSize) 0 } := by
    simp only [mems0, List.getElem?_toArray, List.getElem?_map, WasmLayout.memSection, WasmLayout.memRom]
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
    rfl
  have hmems0_sol : mems0[Lyt.memSol]? = some { pages := 0, max := some capPages, is64 := true, data := #[] } := by
    simp only [mems0, List.getElem?_toArray, List.getElem?_map, WasmLayout.memSection, WasmLayout.memSol]
    rw [List.getElem?_append_right (by simp), List.length_replicate,
      show Lyt.nb + Lyt.nw + 1 - (Lyt.nb + Lyt.nw) = 1 by omega]
    rfl
  have hmems0_buf : mems0[Lyt.memBuf]? = some { pages := 0, max := some capPages, is64 := true, data := #[] } := by
    simp only [mems0, List.getElem?_toArray, List.getElem?_map, WasmLayout.memSection, WasmLayout.memBuf]
    rw [List.getElem?_append_right (by simp), List.length_replicate,
      show Lyt.nb + Lyt.nw + 2 - (Lyt.nb + Lyt.nw) = 2 by omega]
    rfl
  have hmems0_stack : mems0[Lyt.memStack]? = some { pages := 0, max := some capPages, is64 := true, data := #[] } := by
    simp only [mems0, List.getElem?_toArray, List.getElem?_map, WasmLayout.memSection, WasmLayout.memStack]
    rw [List.getElem?_append_right (by simp), List.length_replicate,
      show Lyt.nb + Lyt.nw + 3 - (Lyt.nb + Lyt.nw) = 3 by omega]
    rfl
  have hglobs0_0 : globs0[0]? = some (.i32 0) := rfl
  have hglobs0_1 : globs0[1]? = some (.i32 0) := rfl
  have hglobs0_i64 : ∀ i, 2 ≤ i → i < Lyt.totalGlobals → globs0[i]? = some (.i64 0) := by
    intro i hi1 hi2
    simp only [globs0, List.getElem?_toArray, List.getElem?_map, WasmLayout.globalSection]
    by_cases h4 : i < 4
    · rw [List.getElem?_append_left (by simp; omega)]
      match i with
      | 2 => rfl
      | 3 => rfl
      | 0 | 1 | _ + 4 => omega
    · rw [List.getElem?_append_right (by simp; omega)]
      have hlen : i - 4 < Lyt.nres + Lyt.ng + Lyt.nb + Lyt.nw + 8 := by
        simp only [WasmLayout.totalGlobals, WasmLayout.gSolLen] at hi2; omega
      simp [hlen]
  have hnFuncs : (compileCheckerModule tab fnTree p cfg).funcs.length = Lyt.helperCount + Lyt.nFns + 7 := by
    simp only [compileCheckerModule, ← hLytDef, List.length_append, WasmLayout.helperFuncs_length,
      compileProgFnsIter_length, Driver.driverFuncs_length]
    have hnf : Lyt.nFns = p.length := rfl
    omega
  have happlyElem : applyElemSeg (compileCheckerModule tab fnTree p cfg).funcs.length
      { mems := mems0, globals := globs0, tables := #[Array.replicate Lyt.nFns none], growCount := 0 }
      { tableIdx := 0, offset := 0, funcs := (List.range Lyt.nFns).map Lyt.fnOfL } =
      some { mems := mems0, globals := globs0, tables := #[tblArr], growCount := 0 } := by
    have hall : ((List.range Lyt.nFns).map Lyt.fnOfL).all
        (fun f => decide (f < (compileCheckerModule tab fnTree p cfg).funcs.length)) = true := by
      rw [List.all_eq_true]
      intro f hf
      simp only [List.mem_map, List.mem_range] at hf
      obtain ⟨i, hi, rfl⟩ := hf
      rw [decide_eq_true_eq, hnFuncs]; simp only [WasmLayout.fnOfL]; omega
    have hcopy : copyFuncsInto (Array.replicate Lyt.nFns none) 0 ((List.range Lyt.nFns).map Lyt.fnOfL)
        (compileCheckerModule tab fnTree p cfg).funcs.length = some tblArr := by
      simp only [copyFuncsInto, List.length_map, List.length_range, Array.size_replicate, Nat.zero_add,
        Nat.le_refl, decide_true, hall, Bool.and_self, ↓reduceIte, Option.some.injEq]
      obtain ⟨hsz, hin⟩ := foldl_copyFuncs_spec Lyt.fnOfL Lyt.nFns Lyt.nFns (Nat.le_refl _)
        (Array.replicate Lyt.nFns none) (Array.size_replicate)
      apply Array.ext (by rw [hsz]; simp [tblArr])
      intro i hi1 hi2
      rw [hin i (by omega)]
      simp [tblArr]
    simp only [applyElemSeg, show (0 : Nat) < (#[Array.replicate Lyt.nFns (none : Option Nat)]).size by simp,
      ↓reduceDIte, UInt32.toNat_zero]
    have hidx0 : (#[Array.replicate Lyt.nFns (none : Option Nat)])[0] = Array.replicate Lyt.nFns none := rfl
    rw [hidx0, hcopy]
    rfl
  have hinst : instantiate (compileCheckerModule tab fnTree p cfg) =
      forIn (Driver.romDataSegs tab Lyt) { mems := mems0, globals := globs0, tables := #[tblArr], growCount := 0 }
        (fun seg st => do let st' ← applyDataSeg st seg; pure (ForInStep.yield st')) := by
    simp only [instantiate, compileCheckerModule, ← hLytDef, bind, Option.bind]
    rw [forIn_push_eq mkMem _ Lyt.memSection #[] (fun lim hlim a => by
      obtain ⟨_, h1, h2⟩ := hmemsOk lim hlim
      have hgt1 : ¬ (lim.min > maxPagesOf lim.is64) := by omega
      simp only [hgt1, ↓reduceIte, pure]
      cases hmx : lim.max with
      | none => simp [mkMem, hmx]
      | some mx =>
        have ⟨h2a, h2b⟩ := h2 mx hmx
        have hf : (decide (lim.min > mx) || decide (mx > maxPagesOf lim.is64)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        simp [hf, mkMem, hmx])]
    dsimp only []
    have hnotGe : ¬ (Lyt.nFns ≥ 2 ^ 32) := by omega
    simp only [WasmLayout.tableSection, List.forIn_cons, List.forIn_nil,
      hnotGe, Nat.lt_irrefl, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      Array.push_empty, pure, bind, Option.bind]
    rw [forIn_push_eq (·.init) _ Lyt.globalSection #[] (fun g hg a => by
      have h1 := hglobsOk g hg
      have hne : (g.init.ty != g.ty) = false := by rw [h1]; exact bne_self_eq_false _
      simp [hne])]
    simp only [Array.empty_append, WasmLayout.elemSection, List.forIn_cons, List.forIn_nil,
      pure, bind, Option.bind]
    have helemEq : applyElemSeg
        (Lyt.helperFuncs ++ compileProgFnsIter tab Lyt fnTree (progNLocals p) cfg.directRank p ++
          Driver.driverFuncs tab Lyt cfg ((fnTree.find (L.nameCode cfg.checkFn)).getD 0)).length
        { mems := (List.map mkMem Lyt.memSection).toArray,
          globals := (List.map (fun x => x.init) Lyt.globalSection).toArray,
          tables := #[Array.replicate Lyt.nFns none], growCount := 0 }
        { tableIdx := 0, offset := 0, funcs := (List.range Lyt.nFns).map Lyt.fnOfL } =
        some { mems := mems0, globals := globs0, tables := #[tblArr], growCount := 0 } := happlyElem
    rw [helemEq]
    dsimp only []
    change Option.bind
      (forIn (Driver.romDataSegs tab Lyt) { mems := mems0, globals := globs0, tables := #[tblArr], growCount := 0 }
        (fun seg st => do let st' ← applyDataSeg st seg; pure (ForInStep.yield st')))
      some = _
    exact Option.bind_fun_some _
  rw [hinst]
  unfold Driver.romDataSegs
  split
  · rename_i hempty
    have hnil : tab.rom = [] := List.isEmpty_iff.mp hempty
    refine ⟨{ mems := mems0, globals := globs0, tables := #[tblArr], growCount := 0 }, rfl,
      hmems0Sz, hglobs0Sz, hmems0_arr, ?_, hmems0_sol, hmems0_buf, hmems0_stack, rfl,
      hglobs0_0, hglobs0_1, hglobs0_i64⟩
    refine ⟨_, hmems0_rom, ⟨⟨by simp, hromPagesLe, fun mx hmx => by cases hmx; exact Nat.le_refl _⟩,
      rfl, hromLt, by simp [hnil], fun i hi => by simp [hnil] at hi⟩⟩
  · have hromFit : tab.rom.length ≤ Lyt.romPages * pageSize := by
      simp only [WasmLayout.romPages, pageSize]; omega
    have hfitRom : 0 + (ByteArray.mk tab.rom.toArray).size ≤
        (Array.replicate (Lyt.romPages * pageSize) (0 : UInt8)).size := by
      show 0 + tab.rom.toArray.size ≤ (Array.replicate (Lyt.romPages * pageSize) (0 : UInt8)).size
      simp only [List.size_toArray, Array.size_replicate]; omega
    obtain ⟨data', hcopy, hsz', hin', _⟩ :=
      copyBytesInto_spec (data := Array.replicate (Lyt.romPages * pageSize) (0 : UInt8)) (offset := 0)
        (bs := ByteArray.mk tab.rom.toArray) hfitRom
    have hromLtSz : Lyt.memRom < mems0.size := by rw [hmems0Sz]; simp [WasmLayout.memRom, WasmLayout.totalMems]
    have hgetRom : mems0[Lyt.memRom]'hromLtSz = {
        pages := Lyt.romPages, max := some Lyt.romPages, is64 := true,
        data := Array.replicate (Lyt.romPages * pageSize) 0 } := by
      have := hmems0_rom; rw [Array.getElem?_eq_getElem hromLtSz] at this; exact Option.some.inj this
    have happly : applyDataSeg { mems := mems0, globals := globs0, tables := #[tblArr], growCount := 0 }
        { memIdx := Lyt.memRom, offset := 0, is64 := true, bytes := ByteArray.mk tab.rom.toArray } =
        some { mems := mems0.set Lyt.memRom { pages := Lyt.romPages, max := some Lyt.romPages, is64 := true, data := data' } hromLtSz,
               globals := globs0, tables := #[tblArr], growCount := 0 } := by
      simp only [applyDataSeg, hromLtSz, ↓reduceDIte, hgetRom, beq_self_eq_true, ↓reduceIte, UInt64.toNat_zero]
      rw [hcopy]
    simp only [List.forIn_cons, List.forIn_nil, bind, Option.bind, pure]
    rw [happly]
    dsimp only []
    refine ⟨_, rfl, by simp [hmems0Sz], hglobs0Sz, ?_, ?_, ?_, ?_, ?_, rfl, hglobs0_0, hglobs0_1, hglobs0_i64⟩
    · intro k hk
      rw [Array.getElem?_set_ne hromLtSz (by simp [WasmLayout.memRom]; omega)]
      exact hmems0_arr k hk
    · refine ⟨{ pages := Lyt.romPages, max := some Lyt.romPages, is64 := true, data := data' },
        Array.getElem?_set_self hromLtSz, ?_⟩
      have hdsz : data'.size = Lyt.romPages * pageSize := by rw [hsz', Array.size_replicate]
      refine ⟨⟨hdsz, hromPagesLe, fun mx hmx => by cases hmx; exact Nat.le_refl _⟩,
        rfl, hromLt, by show tab.rom.length ≤ data'.size; rw [hdsz]; exact hromFit, ?_⟩
      intro i hi
      have h1 := hin' i (by show i < tab.rom.toArray.size; simpa using hi)
        (by rw [hdsz]; omega)
      simpa using h1
    · rw [Array.getElem?_set_ne hromLtSz (by simp [WasmLayout.memRom, WasmLayout.memSol])]
      exact hmems0_sol
    · rw [Array.getElem?_set_ne hromLtSz (by simp [WasmLayout.memRom, WasmLayout.memBuf])]
      exact hmems0_buf
    · rw [Array.getElem?_set_ne hromLtSz (by simp [WasmLayout.memRom, WasmLayout.memStack])]
      exact hmems0_stack

theorem loadHostBytes_tables {st st' : Store} {memIdx : Nat} {bs : ByteArray}
    (h : loadHostBytes st memIdx bs = some st') : st'.tables = st.tables := by
  unfold loadHostBytes at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  · cases h

theorem loadHostBytes_trampWf {Lyt : WasmLayout} {st st' : Store} {memIdx : Nat} {bs : ByteArray}
    (h : loadHostBytes st memIdx bs = some st') (hne : memIdx ≠ Lyt.memStack)
    (hw : TrampStoreWf Lyt st) : TrampStoreWf Lyt st' := by
  unfold loadHostBytes at h
  split at h
  · rename_i hlt; dsimp only at h
    split at h
    · split at h
      · cases h; exact hw.of_setMem_ne hlt _ hne
      · cases h
    · cases h
  · cases h

theorem loadHostBytes_spec {st : Store} {memIdx : Nat} {mem : MemInst} {bs : ByteArray}
    (hget : st.mems[memIdx]? = some mem) (hwf : mem.Wf) (his64 : mem.is64 = true)
    (hmax : mem.max = some capPages)
    (hpg : mem.pages ≤ capPages) (hbs : bs.size ≤ maxByteLen) :
    ∃ st' mem', loadHostBytes st memIdx bs = some st' ∧
      st'.mems.size = st.mems.size ∧
      st'.globals = st.globals ∧
      st'.mems[memIdx]? = some mem' ∧
      (∀ j, j ≠ memIdx → st'.mems[j]? = st.mems[j]?) ∧
      mem'.is64 = true ∧
      mem'.max = some capPages ∧
      mem'.pages ≤ capPages ∧
      bs.size ≤ mem'.pages * pageSize ∧
      Arr8Rel bs.data (UInt64.ofNat bs.size) mem' := by
  have hlt : memIdx < st.mems.size := (Array.getElem?_eq_some_iff.mp hget).1
  have hmemEq : st.mems[memIdx]'hlt = mem := by
    rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
  let needPages := (bs.size + pageSize - 1) / pageSize
  let pages := max mem.pages needPages
  have hmb : maxByteLen = 2 ^ 34 := rfl
  have hps : pageSize = 65536 := rfl
  have hcp : capPages = 262144 := rfl
  have hmp64 : maxPages64 = 2 ^ 48 := rfl
  have hmpOf : maxPagesOf mem.is64 = maxPages64 := by rw [his64]; rfl
  have hneedLe : needPages ≤ capPages := by
    show (bs.size + pageSize - 1) / pageSize ≤ capPages; rw [hps, hcp]; omega
  have hpgLe : pages ≤ capPages := Nat.max_le.mpr ⟨hpg, hneedLe⟩
  have hpg64 : pages ≤ maxPages64 := by omega
  have hgrownSz : (mem.data ++ Array.replicate ((pages - mem.pages) * pageSize) 0).size = pages * pageSize := by
    simp only [Array.size_append, Array.size_replicate, hwf.1]
    have hle : mem.pages ≤ pages := Nat.le_max_left _ _
    rw [← Nat.add_mul, Nat.add_sub_of_le hle]
  have hbsFit : bs.size ≤ pages * pageSize := by
    have hle : needPages ≤ pages := Nat.le_max_right _ _
    have h1 : bs.size ≤ needPages * pageSize := by
      show bs.size ≤ (bs.size + pageSize - 1) / pageSize * pageSize; rw [hps]; omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_right pageSize hle)
  have hfit0 : 0 + bs.size ≤ (mem.data ++ Array.replicate ((pages - mem.pages) * pageSize) 0).size := by
    rw [Nat.zero_add, hgrownSz]; exact hbsFit
  obtain ⟨data', hcopy, hsz', hin', _⟩ := copyBytesInto_spec (offset := 0) (bs := bs) hfit0
  have hdsz : data'.size = pages * pageSize := hsz'.trans hgrownSz
  let mem' : MemInst := { mem with pages := pages, data := data' }
  have hcond : (decide (max mem.pages ((bs.size + pageSize - 1) / pageSize) ≤ maxPagesOf mem.is64) &&
      decide (max mem.pages ((bs.size + pageSize - 1) / pageSize) ≤ capPages)) = true := by
    rw [hmpOf]
    simp [show max mem.pages ((bs.size + pageSize - 1) / pageSize) = pages from rfl, hpg64, hpgLe]
  have hload : loadHostBytes st memIdx bs = some { st with mems := st.mems.set memIdx mem' hlt } := by
    simp only [loadHostBytes, hlt, ↓reduceDIte, hmemEq, hmax, Option.getD_some, hcond, ↓reduceIte]
    rw [hcopy]
    simp [mem', hmax, pages, needPages]
  refine ⟨{ st with mems := st.mems.set memIdx mem' hlt }, mem', hload,
    by simp, rfl, Array.getElem?_set_self hlt,
    fun j hj => Array.getElem?_set_ne hlt (Ne.symm hj),
    his64, hmax, hpgLe, hbsFit, ?_⟩
  refine ⟨⟨hdsz, by rw [show mem'.is64 = true from his64]; exact hpg64,
      fun mx hmx => by dsimp only [mem'] at hmx; rw [hmax] at hmx; cases hmx; exact hpgLe⟩,
    his64, hbs, rfl, by show bs.size ≤ data'.size; rw [hdsz]; exact hbsFit, ?_⟩
  intro i hi
  have hi' : i < bs.size := hi
  simpa [mem'] using hin' i hi' (by show 0 + i < data'.size; rw [hdsz]; omega)

/-! ## Frozen buffer byte representation (`readMemBytes`, `MemBufRel`) -/

/-- Read `n` bytes starting at offset `0` from `mem` (zero-padded beyond `mem.data.size`,
    matching zero-tailed demand-grown linear memory). -/
def readMemBytes (mem : MemInst) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := n) fun i => mem.data.getD i.val 0)

/-- Relation saying linear memory `mem` holds the 64-bit word array `B` in little-endian at offset 0. -/
structure MemBufRel (B : Array L.Word) (mem : MemInst) : Prop where
  memWf : mem.Wf
  is64 : mem.is64 = true
  maxEq : mem.max = some capPages
  pagesLe : mem.pages ≤ capPages
  lenLe : B.size ≤ capWords
  fit : B.size ≤ mem.pages * 8192
  words : ∀ i (hi : i < B.size), readU64LE mem.data (8 * i) = some B[i]

theorem readMemBytes_arr64 {arr : Array L.Word} {len : UInt64} {mem : MemInst}
    (hrel : Arr64Rel arr len mem) {k : Nat} (hk : k ≤ arr.size) :
    let bs := readMemBytes mem (8 * k)
    bs.size = 8 * k ∧ bs.size ≤ maxByteLen ∧
    ∀ i (hi : i < k), readU64LE bs.data (8 * i) = some (arr[i]'(Nat.lt_of_lt_of_le hi hk)) := by
  intro bs
  have hcap : capWords = 2 ^ 31 := rfl
  have hmb : maxByteLen = 2 ^ 34 := rfl
  have hsz : bs.size = 8 * k := by show (Array.ofFn (n := 8 * k) _).size = 8 * k; simp
  have hle : bs.size ≤ maxByteLen := by have := hrel.lenLt; omega
  refine ⟨hsz, hle, fun i hi => ?_⟩
  have h8 : 8 * i + 8 ≤ bs.data.size := by show 8 * i + 8 ≤ bs.size; omega
  by_cases him : i < mem.pages * 8192
  · have h8m : 8 * i + 8 ≤ mem.data.size := by
      rw [hrel.memWf.1]; simp only [pageSize]; omega
    rw [← hrel.inMem i (Nat.lt_of_lt_of_le hi hk) him]
    apply readU64LE_congr h8 h8m
    intro b hb
    simp [bs, readMemBytes, Array.getD, show 8 * i + b < mem.data.size by omega]
  · have hzero := hrel.zeroTail i (Nat.lt_of_lt_of_le hi hk) (by omega)
    rw [hzero]
    apply readU64LE_zero h8
    intro b hb
    have hge : mem.data.size ≤ 8 * i + b := by rw [hrel.memWf.1]; simp only [pageSize]; omega
    simp [bs, readMemBytes, Array.getD, show ¬ (8 * i + b < mem.data.size) by omega]

theorem loadHostBytes_memBufRel {st : Store} {memIdx : Nat} {mem : MemInst}
    {B : Array L.Word} {bs : ByteArray}
    (hget : st.mems[memIdx]? = some mem) (hwf : mem.Wf) (his64 : mem.is64 = true)
    (hmax : mem.max = some capPages)
    (hpg : mem.pages ≤ capPages) (hBlen : B.size ≤ capWords)
    (hbsSz : bs.size = 8 * B.size)
    (hbsW : ∀ i (hi : i < B.size), readU64LE bs.data (8 * i) = some B[i]) :
    ∃ st' mem', loadHostBytes st memIdx bs = some st' ∧
      st'.mems.size = st.mems.size ∧
      st'.globals = st.globals ∧
      st'.mems[memIdx]? = some mem' ∧
      (∀ j, j ≠ memIdx → st'.mems[j]? = st.mems[j]?) ∧
      MemBufRel B mem' := by
  have hcap : capWords = 2 ^ 31 := rfl
  have hmb : maxByteLen = 2 ^ 34 := rfl
  have hbsLe : bs.size ≤ maxByteLen := by rw [hbsSz, hmb]; rw [hcap] at hBlen; omega
  obtain ⟨st', mem', hload, hmsz, hgl, hm', hoth, his64', hmax', hpg', hfit', ha8⟩ :=
    loadHostBytes_spec hget hwf his64 hmax hpg hbsLe
  have hps : pageSize = 65536 := rfl
  have hBfit : B.size ≤ mem'.pages * 8192 := by rw [hbsSz, hps] at hfit'; omega
  refine ⟨st', mem', hload, hmsz, hgl, hm', hoth, ⟨ha8.memWf, his64', hmax', hpg', hBlen, hBfit, ?_⟩⟩
  intro i hi
  have h8m : 8 * i + 8 ≤ mem'.data.size := by rw [ha8.memWf.1, hps]; omega
  have h8b : 8 * i + 8 ≤ bs.data.size := by show 8 * i + 8 ≤ bs.size; omega
  rw [← hbsW i hi]
  apply readU64LE_congr h8m h8b
  intro b hb
  exact ha8.bytes (8 * i + b) (by show 8 * i + b < bs.size; omega)

/-! ## `Arr64Rel.resizeTo` -/

/-- Any well-formed zero-tailed word memory represents an `Array L.Word` of any size `n ≤ capWords`
    (reading live bytes below `mem.pages * 8192` and `0` in the zero tail). -/
theorem Arr64Rel.resizeTo {mem : MemInst} (hwf : mem.Wf) (his64 : mem.is64 = true)
    (hmax : mem.max = some capPages)
    (hpg : mem.pages ≤ capPages) {n : Nat} (hn : n ≤ capWords) :
    ∃ arr0 : Array L.Word, arr0.size = n ∧ Arr64Rel arr0 (UInt64.ofNat n) mem := by
  let arr0 : Array L.Word := Array.ofFn (n := n) fun i =>
    if i.val < mem.pages * 8192 then (readU64LE mem.data (8 * i.val)).getD 0 else 0
  refine ⟨arr0, by simp [arr0], hwf, his64, hmax, hpg, by simp [arr0, hn], by simp [arr0], ?_, ?_⟩
  · intro i hi him
    have hi' : i < n := by simpa [arr0] using hi
    have h8 : 8 * i + 8 ≤ mem.data.size := by rw [hwf.1]; simp only [pageSize]; omega
    simp only [arr0, Array.getElem_ofFn, him, ↓reduceIte]
    simp only [readU64LE, h8, ↓reduceDIte, Option.getD_some]
  · intro i hi hge
    have hi' : i < n := by simpa [arr0] using hi
    have hnot : ¬ (i < mem.pages * 8192) := by omega
    simp only [arr0, Array.getElem_ofFn, hnot, ↓reduceIte]

/-- Trivial empty `Arr8Rel` for any well-formed `memory64` memory. -/
theorem Arr8Rel.empty {mem : MemInst} (hwf : mem.Wf) (his64 : mem.is64 = true) : Arr8Rel #[] 0 mem :=
  ⟨hwf, his64, Nat.zero_le _, rfl, Nat.zero_le _, (fun _ hi => nomatch hi)⟩

/-- Trivial empty `Arr64Rel` for any well-formed `capPages` `memory64` memory. -/
theorem Arr64Rel.empty {mem : MemInst} (hwf : mem.Wf) (his64 : mem.is64 = true)
    (hmax : mem.max = some capPages)
    (hpg : mem.pages ≤ capPages) : Arr64Rel #[] 0 mem :=
  ⟨hwf, his64, hmax, hpg, Nat.zero_le _, rfl, (fun _ hi _ => nomatch hi), (fun _ hi _ => nomatch hi)⟩

/-! ## Driver building-block lemmas -/

theorem evalInstrs_emitDeclineRet {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel : Nat) (lbls : List Nat)
    (locs : Array Val) (st : Store) (hgsz : st.globals.size = Lyt.totalGlobals)
    {s0 : UInt32} (hs0 : st.globals[Lyt.gStatus]? = some (.i32 s0)) :
    let hlt : Lyt.gStatus < st.globals.size := by rw [hgsz]; simp [WasmLayout.gStatus, WasmLayout.totalGlobals, WasmLayout.gSolLen]
    evalInstrs mod oracle fuel 1 lbls (Driver.emitDeclineRet Lyt) [] locs st =
      .ret [.i64 0] { st with globals := st.globals.set Lyt.gStatus (.i32 1) hlt } := by
  intro hlt
  simp only [Driver.emitDeclineRet]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
  rw [evalInstrs_cons, evalInstr_global_set_i32 hm oracle fuel 1 lbls [] locs st
    (by simp [WasmLayout.gStatus, WasmLayout.totalGlobals, WasmLayout.gSolLen]) hs0]
  dsimp only []
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
  rw [evalInstrs_singleton]; simp [evalInstr, stepInstr, popN]

theorem evalInstrs_emitCheckStatusRet_ok {Lyt : WasmLayout} (mod : Module) (oracle : GrowOracle) (fuel : Nat)
    (lbls : List Nat) (locs : Array Val) (st : Store)
    (hstat : st.globals[Lyt.gStatus]? = some (.i32 0)) :
    evalInstrs mod oracle fuel 1 lbls (Driver.emitCheckStatusRet Lyt) [] locs st =
      .normal [] locs st := by
  simp only [Driver.emitCheckStatusRet]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hstat]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, show ((0 : UInt32) == 2) = false by decide, boolToI32_false]
  rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hstat]
  rw [evalInstrs_singleton, evalInstr_if_empty_false, evalInstrs_nil]

theorem evalInstrs_emitCheckStatusRet_exhausted {Lyt : WasmLayout} (mod : Module) (oracle : GrowOracle) (fuel : Nat)
    (lbls : List Nat) (locs : Array Val) (st : Store)
    (hstat : st.globals[Lyt.gStatus]? = some (.i32 1)) :
    evalInstrs mod oracle fuel 1 lbls (Driver.emitCheckStatusRet Lyt) [] locs st =
      .ret [.i64 0] st := by
  simp only [Driver.emitCheckStatusRet]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hstat]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, show ((1 : UInt32) == 2) = false by decide, boolToI32_false]
  rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hstat]
  rw [evalInstrs_singleton, evalInstr_if_empty_true]
  simp [evalInstrs, stepInstrs, stepInstr, popN]

theorem evalInstrs_emitCheckStatusRet_abort {Lyt : WasmLayout} (mod : Module) (oracle : GrowOracle) (fuel : Nat)
    (lbls : List Nat) (locs : Array Val) (st : Store) {k : L.Word}
    (hstat : st.globals[Lyt.gStatus]? = some (.i32 2))
    (herr : st.globals[Lyt.gErrcode]? = some (.i64 k)) :
    evalInstrs mod oracle fuel 1 lbls (Driver.emitCheckStatusRet Lyt) [] locs st =
      .ret [.i64 k] st := by
  simp only [Driver.emitCheckStatusRet]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hstat]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, beq_self_eq_true, boolToI32_true]
  rw [evalInstrs_cons, evalInstr_if_empty_true]
  simp [evalInstrs, stepInstrs, stepInstr, herr, popN]

theorem evalInstrs_emitCheckHostByteBuf_ok (Lyt : WasmLayout) (mod : Module) (oracle : GrowOracle)
    (fuel : Nat) (lbls : List Nat) (memIdx lenLoc : Nat) (n : Nat) (mem : MemInst)
    (locs : Array Val) (st : Store)
    (hloc : locs[lenLoc]? = some (.i64 (UInt64.ofNat n)))
    (hmem : st.mems[memIdx]? = some mem)
    (his64 : mem.is64 = true)
    (hnLe : n ≤ maxByteLen) (hpgLe : mem.pages ≤ capPages) (hfit : n ≤ mem.pages * pageSize) :
    evalInstrs mod oracle fuel 1 lbls (Driver.emitCheckHostByteBuf Lyt memIdx lenLoc) [] locs st =
      .normal [] locs st := by
  have hmb : maxByteLen = 2 ^ 34 := rfl
  have hcp : capPages = 262144 := rfl
  have hps : pageSize = 65536 := rfl
  have hn64 : (UInt64.ofNat n).toNat = n := u64_ofNat_toNat_of_lt (by omega)
  have hmb64 : (UInt64.ofNat maxByteLen).toNat = maxByteLen := u64_ofNat_toNat_of_lt (by omega)
  have hnot1 : ¬ (UInt64.ofNat maxByteLen < UInt64.ofNat n) := by
    rw [UInt64.lt_iff_toNat_lt, hn64, hmb64]; omega
  have hshl : (UInt64.ofNat mem.pages <<< 16).toNat = mem.pages * pageSize := by
    rw [hcp] at hpgLe
    rw [UInt64.toNat_shiftLeft, show (16 : UInt64).toNat = 16 by decide,
      u64_ofNat_toNat_of_lt (by omega),
      show 16 % 64 = 16 by decide, Nat.shiftLeft_eq, show (2 : Nat) ^ 16 = 65536 by decide]
    rw [Nat.mod_eq_of_lt (by omega), hps]
  have hnot2 : ¬ (UInt64.ofNat mem.pages <<< 16 < UInt64.ofNat n) := by
    rw [UInt64.lt_iff_toNat_lt, hshl, hn64]; omega
  simp only [Driver.emitCheckHostByteBuf]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hnot1, decide_false, boolToI32_false]
  rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hloc]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hmem, his64, ↓reduceIte]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hnot2, decide_false, boolToI32_false]
  rw [evalInstrs_singleton, evalInstr_if_empty_false, evalInstrs_nil]

/-! ## Global loop helpers (`setAllByteLens`, `setAllWordLens`, `emitInitLoadMem`, `emitRunCheck`) -/

private theorem evalInstrs_setByteLens {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat)
    (inPos pbPos inLenLoc pbLenLoc : Nat) (inLen pbLen : UInt64) (locs : Array Val)
    (hInLoc : locs[inLenLoc]? = some (.i64 inLen))
    (hPbLoc : locs[pbLenLoc]? = some (.i64 pbLen)) :
    ∀ (k : Nat), k ≤ tab.nb → ∀ (st : Store),
      st.globals.size = Lyt.totalGlobals →
      (∀ p < k, ∃ v, st.globals[Lyt.gLen p]? = some (.i64 v)) →
      ∃ st',
        evalInstrs mod oracle fuel fnRet lbls
          ((List.range k).flatMap fun p =>
            if p == inPos then [.local_get inLenLoc, .global_set (Lyt.gLen p)]
            else if p == pbPos then [.local_get pbLenLoc, .global_set (Lyt.gLen p)]
            else [.i64_const 0, .global_set (Lyt.gLen p)]) [] locs st = .normal [] locs st' ∧
        st'.mems = st.mems ∧ st'.tables = st.tables ∧ st'.globals.size = st.globals.size ∧
        (∀ p < k, st'.globals[Lyt.gLen p]? = some (.i64 (if p = inPos then inLen else if p = pbPos then pbLen else 0))) ∧
        (∀ g, (∀ p < k, g ≠ Lyt.gLen p) → st'.globals[g]? = st.globals[g]?)
  | 0, _, st, _, _ => ⟨st, rfl, rfl, rfl, rfl, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | k + 1, hk, st, hgsz, hty => by
    obtain ⟨st1, hev1, hm1, htb1, hgsz1, hset1, hoth1⟩ :=
      evalInstrs_setByteLens hm oracle fuel fnRet lbls inPos pbPos inLenLoc pbLenLoc inLen pbLen locs
        hInLoc hPbLoc k (by omega) st hgsz (fun p hp => hty p (by omega))
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [evalInstrs_append, hev1]; dsimp only []
    have hnb := hm.nbEq
    have hgkLt : Lyt.gLen k < Lyt.totalGlobals := by
      simp only [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
    have hgkTy : ∃ v, st1.globals[Lyt.gLen k]? = some (.i64 v) := by
      rw [hoth1 (Lyt.gLen k) (fun p hp => by simp only [WasmLayout.gLen]; omega)]
      exact hty k (Nat.lt_succ_self k)
    obtain ⟨vk, hvk⟩ := hgkTy
    have hltK : Lyt.gLen k < st1.globals.size := (Array.getElem?_eq_some_iff.mp hvk).1
    let val : UInt64 := if k = inPos then inLen else if k = pbPos then pbLen else 0
    have hstep : evalInstrs mod oracle fuel fnRet lbls
        (if k == inPos then [.local_get inLenLoc, .global_set (Lyt.gLen k)]
         else if k == pbPos then [.local_get pbLenLoc, .global_set (Lyt.gLen k)]
         else [.i64_const 0, .global_set (Lyt.gLen k)]) [] locs st1 =
        .normal [] locs { st1 with globals := st1.globals.set (Lyt.gLen k) (.i64 val) hltK } := by
      by_cases h1 : k = inPos
      · have hbeq1 : (k == inPos) = true := beq_iff_eq.mpr h1
        rw [hbeq1]; simp only [↓reduceIte, val, h1]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hInLoc]
        rw [evalInstrs_singleton, evalInstr_global_set_i64 hm oracle fuel fnRet lbls [] locs st1 (h1 ▸ hgkLt) (h1 ▸ hvk)]
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, val, h1]
        by_cases h2 : k = pbPos
        · have hbeq2 : (k == pbPos) = true := beq_iff_eq.mpr h2
          rw [hbeq2]; simp only [↓reduceIte, h2]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hPbLoc]
          rw [evalInstrs_singleton, evalInstr_global_set_i64 hm oracle fuel fnRet lbls [] locs st1 (h2 ▸ hgkLt) (h2 ▸ hvk)]
        · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte, h2]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_singleton, evalInstr_global_set_i64 hm oracle fuel fnRet lbls [] locs st1 hgkLt hvk]
    rw [hstep]
    refine ⟨_, rfl, hm1, htb1, by simp [hgsz1], ?_, ?_⟩
    · intro p hp
      by_cases hpk : p = k
      · subst hpk; exact Array.getElem?_set_self hltK
      · rw [Array.getElem?_set_ne hltK (by simp only [WasmLayout.gLen]; omega)]
        exact hset1 p (by omega)
    · intro g hg
      rw [Array.getElem?_set_ne hltK (Ne.symm (hg k (Nat.lt_succ_self k)))]
      exact hoth1 g (fun p hp => hg p (by omega))

private theorem evalInstrs_setWordLens {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat)
    (v : UInt64) (locs : Array Val) :
    ∀ (k : Nat), k ≤ tab.nw → ∀ (st : Store),
      st.globals.size = Lyt.totalGlobals →
      (∀ j < k, ∃ w, st.globals[Lyt.gLen (Lyt.memWord j)]? = some (.i64 w)) →
      ∃ st',
        evalInstrs mod oracle fuel fnRet lbls
          ((List.range k).flatMap fun j => [.i64_const v, .global_set (Lyt.gLen (Lyt.memWord j))]) [] locs st =
          .normal [] locs st' ∧
        st'.mems = st.mems ∧ st'.tables = st.tables ∧ st'.globals.size = st.globals.size ∧
        (∀ j < k, st'.globals[Lyt.gLen (Lyt.memWord j)]? = some (.i64 v)) ∧
        (∀ g, (∀ j < k, g ≠ Lyt.gLen (Lyt.memWord j)) → st'.globals[g]? = st.globals[g]?)
  | 0, _, st, _, _ => ⟨st, rfl, rfl, rfl, rfl, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | k + 1, hk, st, hgsz, hty => by
    obtain ⟨st1, hev1, hm1, htb1, hgsz1, hset1, hoth1⟩ :=
      evalInstrs_setWordLens hm oracle fuel fnRet lbls v locs k (by omega) st hgsz (fun j hj => hty j (by omega))
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [evalInstrs_append, hev1]; dsimp only []
    have hnw := hm.nwEq
    have hgkLt : Lyt.gLen (Lyt.memWord k) < Lyt.totalGlobals := by
      simp only [WasmLayout.gLen, WasmLayout.memWord, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
    obtain ⟨vk, hvk⟩ : ∃ w, st1.globals[Lyt.gLen (Lyt.memWord k)]? = some (.i64 w) := by
      rw [hoth1 _ (fun j hj => by simp only [WasmLayout.gLen, WasmLayout.memWord]; omega)]
      exact hty k (Nat.lt_succ_self k)
    have hltK : Lyt.gLen (Lyt.memWord k) < st1.globals.size := (Array.getElem?_eq_some_iff.mp hvk).1
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_singleton, evalInstr_global_set_i64 hm oracle fuel fnRet lbls [] locs st1 hgkLt hvk]
    refine ⟨_, rfl, hm1, htb1, by simp [hgsz1], ?_, ?_⟩
    · intro j hj
      by_cases hjk : j = k
      · subst hjk; exact Array.getElem?_set_self hltK
      · rw [Array.getElem?_set_ne hltK (by simp only [WasmLayout.gLen, WasmLayout.memWord]; omega)]
        exact hset1 j (by omega)
    · intro g hg
      rw [Array.getElem?_set_ne hltK (Ne.symm (hg k (Nat.lt_succ_self k)))]
      exact hoth1 g (fun j hj => hg j (by omega))

theorem evalInstrs_zeroByteLens {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat)
    (locs : Array Val) :
    ∀ (k : Nat), k ≤ tab.nb + tab.nw → ∀ (st : Store),
      st.globals.size = Lyt.totalGlobals →
      (∀ p < k, ∃ w, st.globals[Lyt.gLen p]? = some (.i64 w)) →
      ∃ st',
        evalInstrs mod oracle fuel fnRet lbls
          ((List.range k).flatMap fun p => [.i64_const 0, .global_set (Lyt.gLen p)]) [] locs st =
          .normal [] locs st' ∧
        st'.mems = st.mems ∧ st'.tables = st.tables ∧ st'.globals.size = st.globals.size ∧
        (∀ p < k, st'.globals[Lyt.gLen p]? = some (.i64 0)) ∧
        (∀ g, (∀ p < k, g ≠ Lyt.gLen p) → st'.globals[g]? = st.globals[g]?)
  | 0, _, st, _, _ => ⟨st, rfl, rfl, rfl, rfl, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | k + 1, hk, st, hgsz, hty => by
    obtain ⟨st1, hev1, hm1, htb1, hgsz1, hset1, hoth1⟩ :=
      evalInstrs_zeroByteLens hm oracle fuel fnRet lbls locs k (by omega) st hgsz (fun p hp => hty p (by omega))
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [evalInstrs_append, hev1]; dsimp only []
    have hnb := hm.nbEq; have hnw := hm.nwEq
    have hgkLt : Lyt.gLen k < Lyt.totalGlobals := by
      simp only [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
    obtain ⟨vk, hvk⟩ : ∃ w, st1.globals[Lyt.gLen k]? = some (.i64 w) := by
      rw [hoth1 _ (fun p hp => by simp only [WasmLayout.gLen]; omega)]
      exact hty k (Nat.lt_succ_self k)
    have hltK : Lyt.gLen k < st1.globals.size := (Array.getElem?_eq_some_iff.mp hvk).1
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_singleton, evalInstr_global_set_i64 hm oracle fuel fnRet lbls [] locs st1 hgkLt hvk]
    refine ⟨_, rfl, hm1, htb1, by simp [hgsz1], ?_, ?_⟩
    · intro p hp
      by_cases hpk : p = k
      · subst hpk; exact Array.getElem?_set_self hltK
      · rw [Array.getElem?_set_ne hltK (by simp only [WasmLayout.gLen]; omega)]
        exact hset1 p (by omega)
    · intro g hg
      rw [Array.getElem?_set_ne hltK (Ne.symm (hg k (Nat.lt_succ_self k)))]
      exact hoth1 g (fun p hp => hg p (by omega))

/-- Executing `emitInitLoadMem` on a freshly instantiated store loaded with `(b, pb)`
    yields `MemRel tab Lyt false (loadMemCfg cfg b pb (fun _ => capWords)) st'`. -/
theorem evalInstrs_emitInitLoadMem {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {cfg : DriverConfig} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (hcfg : DriverCfgWf tab fnTree p cfg)
    (oracle : GrowOracle) (fuel : Nat) (lbls : List Nat)
    (inLenLoc pbLenLoc : Nat) (b pb : ByteArray) (locs : Array Val) (st : Store)
    (hInLoc : locs[inLenLoc]? = some (.i64 (UInt64.ofNat b.size)))
    (hPbLoc : locs[pbLenLoc]? = some (.i64 (UInt64.ofNat pb.size)))
    (hmsz : st.mems.size = Lyt.totalMems) (hgsz : st.globals.size = Lyt.totalGlobals)
    (hInMem : ∃ mem, st.mems[Lyt.memByte (tab.pos8 cfg.inArr)]? = some mem ∧
      mem.pages ≤ capPages ∧ b.size ≤ mem.pages * pageSize ∧ Arr8Rel b.data (UInt64.ofNat b.size) mem)
    (hPbMem : ∃ mem, st.mems[Lyt.memByte (tab.pos8 cfg.pbArr)]? = some mem ∧
      mem.pages ≤ capPages ∧ pb.size ≤ mem.pages * pageSize ∧ Arr8Rel pb.data (UInt64.ofNat pb.size) mem)
    (hOthArr : ∀ q < Lyt.nb + Lyt.nw,
      q ≠ tab.pos8 cfg.inArr → q ≠ tab.pos8 cfg.pbArr →
      st.mems[q]? = some { pages := 0, max := some capPages, is64 := true, data := #[] })
    (hRom : ∃ mem, st.mems[Lyt.memRom]? = some mem ∧ RomRel tab.rom mem)
    (hg0 : st.globals[0]? = some (.i32 0)) (hg1 : st.globals[1]? = some (.i32 0))
    (hgI64 : ∀ i, 2 ≤ i → i < Lyt.totalGlobals → st.globals[i]? = some (.i64 0))
    (hTramp : TrampStoreWf Lyt st) :
    ∃ st',
      evalInstrs mod oracle fuel 1 lbls (Driver.emitInitLoadMem tab Lyt cfg inLenLoc pbLenLoc) [] locs st =
        .normal [] locs st' ∧
      st'.mems = st.mems ∧
      MemRel tab Lyt false (loadMemCfg cfg b pb (fun _ => capWords)) st' := by
  obtain ⟨inMem, hInGet, hInPg, hInFit, hInA8⟩ := hInMem
  obtain ⟨pbMem, hPbGet, hPbPg, hPbFit, hPbA8⟩ := hPbMem
  have hnb := hm.nbEq; have hnw := hm.nwEq
  have hInLt := tab.pos8_lt hcfg.inDom
  have hPbLt := tab.pos8_lt hcfg.pbDom
  have hInNePb := tab.pos8_ne hcfg.inDom hcfg.pbDom hcfg.inNePb
  simp only [Driver.emitInitLoadMem]
  repeat' rw [evalInstrs_append]
  rw [evalInstrs_emitCheckHostByteBuf_ok Lyt mod oracle fuel lbls _ _ b.size inMem locs st
    hInLoc hInGet hInA8.is64 hInA8.lenLt hInPg hInFit]
  dsimp only []
  rw [evalInstrs_emitCheckHostByteBuf_ok Lyt mod oracle fuel lbls _ _ pb.size pbMem locs st
    hPbLoc hPbGet hPbA8.is64 hPbA8.lenLt hPbPg hPbFit]
  dsimp only []
  obtain ⟨st1, hev1, hm1, htb1, hgsz1, hset1, hoth1⟩ :=
    evalInstrs_setByteLens hm oracle fuel 1 lbls (tab.pos8 cfg.inArr) (tab.pos8 cfg.pbArr)
      inLenLoc pbLenLoc (UInt64.ofNat b.size) (UInt64.ofNat pb.size) locs hInLoc hPbLoc
      tab.nb (Nat.le_refl _) st hgsz (fun q hq => ⟨0, hgI64 _ (by simp [WasmLayout.gLen]; omega)
        (by simp [WasmLayout.gLen, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega)⟩)
  rw [hev1]; dsimp only []
  obtain ⟨st2, hev2, hm2, htb2, hgsz2, hset2, hoth2⟩ :=
    evalInstrs_setWordLens hm oracle fuel 1 lbls (UInt64.ofNat capWords) locs tab.nw (Nat.le_refl _)
      st1 (by omega) (fun j hj => ⟨0, by
        rw [hoth1 _ (fun q hq => by simp [WasmLayout.gLen, WasmLayout.memWord]; omega)]
        exact hgI64 _ (by simp [WasmLayout.gLen, WasmLayout.memWord]; omega)
          (by simp [WasmLayout.gLen, WasmLayout.memWord, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega)⟩)
  rw [hev2]; dsimp only []
  have hfro2 : st2.globals[Lyt.gFrozenRO]? = some (.i32 0) := by
    rw [hoth2 _ (fun j _ => by simp [WasmLayout.gFrozenRO, WasmLayout.gLen]; omega),
        hoth1 _ (fun q _ => by simp [WasmLayout.gFrozenRO, WasmLayout.gLen]; omega)]
    exact hg1
  have hfroLt : Lyt.gFrozenRO < Lyt.totalGlobals := by
    simp [WasmLayout.gFrozenRO, WasmLayout.totalGlobals, WasmLayout.gSolLen]
  rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
  rw [evalInstrs_singleton, evalInstr_global_set_i32 hm oracle fuel 1 lbls [] locs st2 hfroLt hfro2]
  have hltF : Lyt.gFrozenRO < st2.globals.size := (Array.getElem?_eq_some_iff.mp hfro2).1
  have hothAll : ∀ g, g ≠ Lyt.gFrozenRO → (∀ q < tab.nb + tab.nw, g ≠ Lyt.gLen q) →
      ({ st2 with globals := st2.globals.set Lyt.gFrozenRO (.i32 0) hltF }).globals[g]? = st.globals[g]? := by
    intro g hnf hng
    rw [Array.getElem?_set_ne hltF (Ne.symm hnf),
        hoth2 g (fun j hj => hng (Lyt.memWord j) (by simp [WasmLayout.memWord]; omega)),
        hoth1 g (fun q hq => hng q (by omega))]
  refine ⟨_, rfl, by dsimp; rw [hm2, hm1], ?_⟩
  refine {
    memsSize := by dsimp; rw [hm2, hm1, hmsz]
    globsSize := by simp [hgsz2, hgsz1, hgsz]
    statusVal := by
      rw [hothAll Lyt.gStatus (by simp [WasmLayout.gStatus, WasmLayout.gFrozenRO])
        (fun q _ => by simp [WasmLayout.gStatus, WasmLayout.gLen]; omega)]
      exact hg0
    frozenROVal := by simp [Array.getElem?_set_self hltF]
    errcodeTy := ⟨0, by
      rw [hothAll Lyt.gErrcode (by simp [WasmLayout.gErrcode, WasmLayout.gFrozenRO])
        (fun q _ => by simp [WasmLayout.gErrcode, WasmLayout.gLen]; omega)]
      exact hgI64 _ (by simp [WasmLayout.gErrcode])
        (by simp [WasmLayout.gErrcode, WasmLayout.totalGlobals, WasmLayout.gSolLen])⟩
    fuelTy := ⟨0, by
      rw [hothAll Lyt.gFuel (by simp [WasmLayout.gFuel, WasmLayout.gFrozenRO])
        (fun q _ => by simp [WasmLayout.gFuel, WasmLayout.gLen]; omega)]
      exact hgI64 _ (by simp [WasmLayout.gFuel])
        (by simp [WasmLayout.gFuel, WasmLayout.totalGlobals, WasmLayout.gSolLen])⟩
    resTy := fun i hi => ⟨0, by
      rw [hothAll (Lyt.gRes i) (by simp [WasmLayout.gRes, WasmLayout.gFrozenRO]; omega)
        (fun q _ => by simp [WasmLayout.gRes, WasmLayout.gLen]; omega)]
      exact hgI64 _ (by simp [WasmLayout.gRes]; omega)
        (by simp [WasmLayout.gRes, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega)⟩
    globsRel := fun g hg => by
      have hng := hm.ngEq
      rw [hothAll (Lyt.gVar g.id) (by simp [WasmLayout.gVar, WasmLayout.gFrozenRO]; omega)
        (fun q _ => by simp [WasmLayout.gVar, WasmLayout.gLen]; omega)]
      exact hgI64 _ (by simp [WasmLayout.gVar]; omega)
        (by simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega)
    arr8Rel := fun a ha => by
      have haLt := tab.pos8_lt ha
      have hglA : ({ st2 with globals := st2.globals.set Lyt.gFrozenRO (.i32 0) hltF }).globals[Lyt.gLen (tab.pos8 a)]? =
          some (.i64 (if tab.pos8 a = tab.pos8 cfg.inArr then UInt64.ofNat b.size
                      else if tab.pos8 a = tab.pos8 cfg.pbArr then UInt64.ofNat pb.size else 0)) := by
        rw [Array.getElem?_set_ne hltF (by simp [WasmLayout.gFrozenRO, WasmLayout.gLen]; omega),
            hoth2 _ (fun j _ => by simp [WasmLayout.gLen, WasmLayout.memWord]; omega)]
        exact hset1 (tab.pos8 a) haLt
      by_cases h1 : a = cfg.inArr
      · subst h1
        refine ⟨UInt64.ofNat b.size, inMem, by simpa using hglA, by dsimp; rw [hm2, hm1]; exact hInGet,
          by simpa [loadMemCfg, L.Mem.arr8] using hInA8⟩
      · have hp1 : tab.pos8 a ≠ tab.pos8 cfg.inArr := tab.pos8_ne ha hcfg.inDom h1
        by_cases h2 : a = cfg.pbArr
        · subst h2
          refine ⟨UInt64.ofNat pb.size, pbMem, by simpa [hp1] using hglA, by dsimp; rw [hm2, hm1]; exact hPbGet,
            by simpa [loadMemCfg, L.Mem.arr8, h1] using hPbA8⟩
        · have hp2 : tab.pos8 a ≠ tab.pos8 cfg.pbArr := tab.pos8_ne ha hcfg.pbDom h2
          refine ⟨0, { pages := 0, max := some capPages, is64 := true, data := #[] },
            by simpa [hp1, hp2] using hglA,
            by dsimp; rw [hm2, hm1]; exact hOthArr (tab.pos8 a) (by omega) hp1 hp2, ?_⟩
          simp only [loadMemCfg, L.Mem.arr8, h1, h2, ↓reduceIte]
          exact Arr8Rel.empty ⟨rfl, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩ rfl
    arr64Rel := fun s hs => by
      have ⟨hsGe, hsLt⟩ := tab.pos64_lt hs
      let j := wordIdx tab s
      have hjLt : j < tab.nw := by simp only [j, wordIdx]; omega
      have hmw : Lyt.memWord j = tab.pos64 s := by simp [WasmLayout.memWord, j, wordIdx, hnb]; omega
      have hglS : ({ st2 with globals := st2.globals.set Lyt.gFrozenRO (.i32 0) hltF }).globals[Lyt.gLen (tab.pos64 s)]? =
          some (.i64 (UInt64.ofNat capWords)) := by
        rw [Array.getElem?_set_ne hltF (by simp [WasmLayout.gFrozenRO, WasmLayout.gLen]; omega), ← hmw]
        exact hset2 j hjLt
      refine ⟨UInt64.ofNat capWords, { pages := 0, max := some capPages, is64 := true, data := #[] }, hglS,
        by dsimp; rw [hm2, hm1]; exact hOthArr (tab.pos64 s) (by omega) (by omega) (by omega), ?_⟩
      simpa [loadMemCfg, L.Mem.arr64] using Arr64Rel.initZero capWords (Nat.le_refl _)
    romRel := by dsimp; rw [hm2, hm1]; exact hRom
    extraGlobsTy := ⟨
      ⟨0, by rw [hothAll Lyt.gSolLen (by simp [WasmLayout.gSolLen, WasmLayout.gFrozenRO]; omega)
               (fun q hq => by simp [WasmLayout.gSolLen, WasmLayout.gLen]; omega)]
             exact hgI64 _ (by simp [WasmLayout.gSolLen]; omega)
               (by simp [WasmLayout.gSolLen, WasmLayout.totalGlobals])⟩,
      ⟨0, by rw [hothAll Lyt.gBufLen (by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gFrozenRO])
               (fun q hq => by simp [WasmLayout.gBufLen, WasmLayout.gSolLen, WasmLayout.gLen]; omega)]
             exact hgI64 _ (by simp [WasmLayout.gBufLen, WasmLayout.gSolLen]; omega)
               (by simp [WasmLayout.gBufLen, WasmLayout.totalGlobals])⟩,
      ⟨0, by rw [hothAll Lyt.gBufPhase (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gFrozenRO])
               (fun q hq => by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen, WasmLayout.gLen]; omega)]
             exact hgI64 _ (by simp [WasmLayout.gBufPhase, WasmLayout.gSolLen])
               (by simp [WasmLayout.gBufPhase, WasmLayout.totalGlobals])⟩⟩
    trampWf := {
      stackMem := by dsimp; rw [hm2, hm1]; exact hTramp.stackMem
      trampGlobs := fun g hg1 hg2 => by
        rw [hothAll g (by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gFrozenRO] at hg1 ⊢; omega)
          (fun q hq => by simp only [WasmLayout.gFP, WasmLayout.gSolLen, WasmLayout.gLen] at hg1 ⊢; omega)]
        exact hTramp.trampGlobs g hg1 hg2
      tablesEq := by dsimp; rw [htb2, htb1]; exact hTramp.tablesEq
    }
  }

/-- Executing `emitRunCheck` updates `MODE := modeVal`, resets status/errcode/fuel, and invokes `fnTrampoline(checkIdx)`. -/
theorem evalInstrs_emitRunCheck {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {cfg : DriverConfig} {mod : Module} {frozenRO : Bool}
    (hp : ProgModWf tab Lyt fnTree p mod) (hcfg : DriverCfgWf tab fnTree p cfg)
    (oracle : GrowOracle) (fuel fnRet : Nat) (lbls : List Nat)
    {checkIdx : Nat} {checkFd : L.FunDecl}
    (hget : p[checkIdx]? = some (cfg.checkFn, checkFd))
    (hlook : p.lookup cfg.checkFn = some checkFd)
    (hnp : checkFd.nparams = 0)
    (modeVal : UInt64) (m : L.Mem) (locs : Array Val) (st : Store)
    (hrel : MemRel tab Lyt frozenRO m st) :
    evalInstrs mod oracle fuel fnRet lbls (Driver.emitRunCheck Lyt cfg checkIdx modeVal) [] locs st = .exhausted ∨
    evalInstrs mod oracle fuel fnRet lbls (Driver.emitRunCheck Lyt cfg checkIdx modeVal) [] locs st = .trap ∨
    ∃ st',
      evalInstrs mod oracle fuel fnRet lbls (Driver.emitRunCheck Lyt cfg checkIdx modeVal) [] locs st =
        .normal [] locs st' ∧
      (st'.globals[Lyt.gStatus]? = some (.i32 1) ∨
       (st'.globals[Lyt.gStatus]? = some (.i32 2) ∧
        ∃ (e : L.Err) (k : L.Word),
          st'.globals[Lyt.gErrcode]? = some (.i64 k) ∧
          L.run p (L.abiFuel - 1) cfg.checkFn [] (m.setG cfg.modeGlob modeVal) = .error e ∧
          e ≠ .outOfFuel ∧ e.code = k) ∨
       (st'.globals[Lyt.gStatus]? = some (.i32 0) ∧
        ∃ (rs : List L.Word) (m' : L.Mem),
          L.run p (L.abiFuel - 1) cfg.checkFn [] (m.setG cfg.modeGlob modeVal) = .ok (rs, m') ∧
          MemRel tab Lyt frozenRO m' st' ∧
          LFrame tab Lyt frozenRO (m.setG cfg.modeGlob modeVal) m' st st' ∧
          (∀ i < Lyt.nres, st'.globals[Lyt.gRes i]? = some (.i64 (rs.getD i 0))))) := by
  have hm := hp.toModuleWfFor
  have hng := hm.ngEq
  have hmodeLt := hcfg.modeLt
  have hmodeGLt : Lyt.gVar cfg.modeGlob.id < Lyt.totalGlobals := by
    simp [WasmLayout.gVar, WasmLayout.totalGlobals, WasmLayout.gSolLen]; omega
  have hmodeGet := hrel.globsRel cfg.modeGlob hmodeLt
  have hstatLt : Lyt.gStatus < Lyt.totalGlobals := by
    simp [WasmLayout.gStatus, WasmLayout.totalGlobals, WasmLayout.gSolLen]
  have herrLt : Lyt.gErrcode < Lyt.totalGlobals := by
    simp [WasmLayout.gErrcode, WasmLayout.totalGlobals, WasmLayout.gSolLen]
  have hfuelLt : Lyt.gFuel < Lyt.totalGlobals := by
    simp [WasmLayout.gFuel, WasmLayout.totalGlobals, WasmLayout.gSolLen]
  -- Step 1: set MODE
  let hltM := (Array.getElem?_eq_some_iff.mp hmodeGet).1
  let st1 := { st with globals := st.globals.set (Lyt.gVar cfg.modeGlob.id) (.i64 modeVal) hltM }
  have hrel1 : MemRel tab Lyt frozenRO (m.setG cfg.modeGlob modeVal) st1 :=
    (MemRel.setGVar hm hrel hmodeLt hltM modeVal).1
  -- Step 2: set gStatus := 0 (already 0)
  have hstat1 := hrel1.statusVal
  let hltS := (Array.getElem?_eq_some_iff.mp hstat1).1
  have hst2Eq : { st1 with globals := st1.globals.set Lyt.gStatus (.i32 0) hltS } = st1 := by
    have hgs : st1.globals.set Lyt.gStatus (.i32 0) hltS = st1.globals := by
      apply Array.ext (by simp)
      intro i hi1 hi2
      by_cases his : i = Lyt.gStatus
      · subst his
        simp only [Array.getElem_set_self]
        rw [Array.getElem?_eq_getElem hltS] at hstat1
        exact (Option.some.inj hstat1).symm
      · rw [Array.getElem_set_ne (h := Ne.symm his)]
    rw [hgs]
  -- Step 3: set gErrcode := 0
  obtain ⟨e0, he0⟩ := hrel1.errcodeTy
  let hltE := (Array.getElem?_eq_some_iff.mp he0).1
  let st3 := { st1 with globals := st1.globals.set Lyt.gErrcode (.i64 0) hltE }
  have hrel3 : MemRel tab Lyt frozenRO (m.setG cfg.modeGlob modeVal) st3 :=
    (MemRel.setErrcode hrel1 hltE 0).1
  -- Step 4: set gFuel := initFuel
  obtain ⟨f0, hf0⟩ := hrel3.fuelTy
  let hltF := (Array.getElem?_eq_some_iff.mp hf0).1
  let st4 := { st3 with globals := st3.globals.set Lyt.gFuel (.i64 initFuel) hltF }
  have hrel4 : MemRel tab Lyt frozenRO (m.setG cfg.modeGlob modeVal) st4 :=
    (MemRel.setFuel hrel3 hltF initFuel).1
  have hfuel4 : st4.globals[Lyt.gFuel]? = some (.i64 initFuel) := Array.getElem?_set_self hltF
  have hfrPre : LFrame tab Lyt frozenRO (m.setG cfg.modeGlob modeVal) (m.setG cfg.modeGlob modeVal) st st4 := by
    refine ⟨fun q hq => ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨rfl, rfl, rfl⟩, fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩⟩
    · simp only [st4, st3, st1]
      rw [Array.getElem?_set_ne hltF (by simp [WasmLayout.gFuel, WasmLayout.gLen]; omega),
          Array.getElem?_set_ne hltE (by simp [WasmLayout.gErrcode, WasmLayout.gLen]; omega),
          Array.getElem?_set_ne hltM (by simp [WasmLayout.gVar, WasmLayout.gLen]; omega)]
    · simp only [st4, st3, st1]
      rw [Array.getElem?_set_ne hltF (by simp [WasmLayout.gFuel, WasmLayout.gFrozenRO]),
          Array.getElem?_set_ne hltE (by simp [WasmLayout.gErrcode, WasmLayout.gFrozenRO]),
          Array.getElem?_set_ne hltM (by simp [WasmLayout.gVar, WasmLayout.gFrozenRO]; omega)]
    · simp only [st4, st3, st1]
      rw [Array.getElem?_set_ne hltF (by simp [WasmLayout.gFuel, WasmLayout.gSolLen]; omega),
          Array.getElem?_set_ne hltE (by simp [WasmLayout.gErrcode, WasmLayout.gSolLen]; omega),
          Array.getElem?_set_ne hltM (by simp [WasmLayout.gVar, WasmLayout.gSolLen]; omega)]
    · simp only [st4, st3, st1]
      rw [Array.getElem?_set_ne hltF (by simp [WasmLayout.gFuel, WasmLayout.gBufLen, WasmLayout.gSolLen]; omega),
          Array.getElem?_set_ne hltE (by simp [WasmLayout.gErrcode, WasmLayout.gBufLen, WasmLayout.gSolLen]; omega),
          Array.getElem?_set_ne hltM (by simp [WasmLayout.gVar, WasmLayout.gBufLen, WasmLayout.gSolLen]; omega)]
    · simp only [st4, st3, st1]
      rw [Array.getElem?_set_ne hltF (by simp [WasmLayout.gFuel, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega),
          Array.getElem?_set_ne hltE (by simp [WasmLayout.gErrcode, WasmLayout.gBufPhase, WasmLayout.gSolLen]),
          Array.getElem?_set_ne hltM (by simp [WasmLayout.gVar, WasmLayout.gBufPhase, WasmLayout.gSolLen]; omega)]
  have hpre : evalInstrs mod oracle fuel fnRet lbls (Driver.emitRunCheck Lyt cfg checkIdx modeVal) [] locs st =
      evalInstr mod oracle fuel fnRet lbls (.call Lyt.fnTrampoline) [.i64 (UInt64.ofNat checkIdx)] locs st4 := by
    simp only [Driver.emitRunCheck]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle fuel fnRet lbls [] locs st hmodeGLt hmodeGet]
    dsimp only []
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons, evalInstr_global_set_i32 hm oracle fuel fnRet lbls [] locs st1 hstatLt hstat1]
    dsimp only []; rw [hst2Eq]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle fuel fnRet lbls [] locs st1 herrLt he0]
    dsimp only []
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle fuel fnRet lbls [] locs st3 hfuelLt hf0]
    dsimp only []
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_singleton]; rfl
  rw [hpre]
  have hmax1 : 1 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
  have hcallStep : evalInstr mod oracle fuel fnRet lbls (.call Lyt.fnTrampoline) [.i64 (UInt64.ofNat checkIdx)] locs st4 =
      match evalCall mod oracle fuel Lyt.fnTrampoline [.i64 (UInt64.ofNat checkIdx)] st4 with
      | .ok res st' => .normal res.reverse locs st'
      | .trap => .trap
      | .exhausted => .exhausted := by
    simp only [evalInstr, stepInstr, mod_fnTrampoline hm, hm.typesEq, WasmLayout.mkFnTrampoline,
      typeSection_tyVoid Lyt hmax1]
    simp [popN, valsMatchTypes, Val.ty]; rfl
  rw [hcallStep]
  have hfuelEq : initFuel.toNat + 1 = L.abiFuel - 1 := by
    simp only [initFuel, L.abiFuel]
    rw [u64_ofNat_toNat_of_lt (by decide)]
  rcases evalCall_fnTrampoline hp oracle fuel hget hlook hnp hrel4 hfuel4 with
    he | ht | ⟨st', hok, hpost⟩
  · left; rw [he]
  · right; left; rw [ht]
  · right; right
    refine ⟨st', by rw [hok]; rfl, ?_⟩
    rcases hpost with hs1 | ⟨hs2, e, k, herr, hrun, hne, hcode⟩ |
      ⟨hs0, rs, m', F', _, hrun, hrel', hfr', _, hres'⟩
    · exact Or.inl hs1
    · rw [hfuelEq] at hrun
      exact Or.inr (Or.inl ⟨hs2, e, k, herr, hrun, hne, hcode⟩)
    · rw [hfuelEq] at hrun
      exact Or.inr (Or.inr ⟨hs0, rs, m', hrun, hrel', hfrPre.trans hfr', hres'⟩)

end ConAguaWasm.Compiler
