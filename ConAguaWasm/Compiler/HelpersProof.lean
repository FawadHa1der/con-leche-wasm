import ConAguaWasm.Compiler.Rel

/-!
# Simulation Proofs for Wasm Runtime Helpers (`ConAguaWasm.Compiler.HelpersProof`)

Proves soundness specifications for all helper functions emitted by `Helpers.lean`,
quantified over ALL interpreter fuels `fuel : Nat` and ALL non-deterministic `GrowOracle`s:
- `fnMulhi`
- `fnLdRom`, `fnLdRom8x8`, `fnLdRomSlice`, `fnLdRom8x8Slice`
- `fnLd8`, `fnSt8`, `fnLd8x8`
- `emitGrowToWord`
- `fnLd64`, `fnSt64`, `fnLd32`, `fnSt32`, `fnLd32h`
- `fnLd64t`, `fnSt64t`, `fnLd32t`, `fnSt32t`, `fnLd32ht`, `fnLen64t`

Every theorem has the uniform soundness shape: if `evalCall` returns `.ok res st'`, then the
corresponding L operation succeeds with the exact same return value, updated `MemRel`, and `LFrame`.
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-! ## Module-has-helpers interface -/

/-- Structural facts about a compiled `Wasm.Module` needed to execute helpers and compiled L functions. -/
structure ModuleWfFor (tab : L.Tab) (Lyt : WasmLayout) (mod : Module) : Prop where
  nbEq : Lyt.nb = tab.nb
  nwEq : Lyt.nw = tab.nw
  nresEq : Lyt.nres = tab.nres
  ngEq : Lyt.ng = tab.ng
  romLenEq : Lyt.romLen = tab.rom.length
  maxParamsGe : 4 ≤ Lyt.maxParams
  typesEq : mod.types = Lyt.typeSection
  globalsEq : mod.globals = Lyt.globalSection
  helpersEq : ∀ i < Lyt.helperCount, mod.funcs[i]? = Lyt.helperFuncs[i]?

/-! ## Type & global section indexing helpers -/

theorem typeSection_tyVoid (Lyt : WasmLayout) {k : Nat} (hk : k ≤ Lyt.maxParams) :
    Lyt.typeSection[Lyt.tyVoid k]? = some { params := List.replicate k .i64, results := [] } := by
  simp only [WasmLayout.typeSection, WasmLayout.tyVoid]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
      List.getElem?_range (by omega)]
  rfl

theorem typeSection_tyI64ToI64 (Lyt : WasmLayout) :
    Lyt.typeSection[Lyt.tyI64ToI64]? = some { params := [.i64], results := [.i64] } := by
  simp only [WasmLayout.typeSection, WasmLayout.tyI64ToI64]
  rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.sub_self]
  rfl

theorem typeSection_tyI64I64ToI64 (Lyt : WasmLayout) :
    Lyt.typeSection[Lyt.tyI64I64ToI64]? = some { params := [.i64, .i64], results := [.i64] } := by
  simp only [WasmLayout.typeSection, WasmLayout.tyI64I64ToI64]
  rw [List.getElem?_append_right (by simp), List.length_map, List.length_range]
  rw [show Lyt.maxParams + 2 - (Lyt.maxParams + 1) = 1 by omega]
  rfl

theorem typeSection_tyI64I32ToI64 (Lyt : WasmLayout) :
    Lyt.typeSection[Lyt.tyI64I32ToI64]? = some { params := [.i64, .i32], results := [.i64] } := by
  simp only [WasmLayout.typeSection, WasmLayout.tyI64I32ToI64]
  rw [List.getElem?_append_right (by simp), List.length_map, List.length_range]
  rw [show Lyt.maxParams + 3 - (Lyt.maxParams + 1) = 2 by omega]
  rfl

theorem typeSection_tyI64I64I32ToI64 (Lyt : WasmLayout) :
    Lyt.typeSection[Lyt.tyI64I64I32ToI64]? = some { params := [.i64, .i64, .i32], results := [.i64] } := by
  simp only [WasmLayout.typeSection, WasmLayout.tyI64I64I32ToI64]
  rw [List.getElem?_append_right (by simp), List.length_map, List.length_range]
  rw [show Lyt.maxParams + 4 - (Lyt.maxParams + 1) = 3 by omega]
  rfl

theorem typeSection_tyI64I64I64ToI64 (Lyt : WasmLayout) :
    Lyt.typeSection[Lyt.tyI64I64I64ToI64]? = some { params := [.i64, .i64, .i64], results := [.i64] } := by
  simp only [WasmLayout.typeSection, WasmLayout.tyI64I64I64ToI64]
  rw [List.getElem?_append_right (by simp), List.length_map, List.length_range]
  rw [show Lyt.maxParams + 5 - (Lyt.maxParams + 1) = 4 by omega]
  rfl

theorem globalSection_length (Lyt : WasmLayout) :
    Lyt.globalSection.length = Lyt.totalGlobals := by
  simp only [WasmLayout.globalSection, WasmLayout.totalGlobals,
    WasmLayout.gSolLen, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

theorem globalSection_mutable (Lyt : WasmLayout) {idx : Nat} (h : idx < Lyt.totalGlobals) :
    ∃ g, Lyt.globalSection[idx]? = some g ∧ g.mutable = true := by
  have hlen : idx < Lyt.globalSection.length := by rw [globalSection_length]; exact h
  refine ⟨Lyt.globalSection[idx], List.getElem?_eq_getElem hlen, ?_⟩
  simp only [WasmLayout.globalSection]
  by_cases h4 : idx < 4
  · rw [List.getElem_append_left (by simp; omega)]
    match idx with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | _ + 4 => omega
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]

/-! ## Helper function lookup lemmas -/

theorem mod_fnMulhi {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod) :
    mod.funcs[Lyt.fnMulhi]? = some Lyt.mkFnMulhi := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnMulhi, WasmLayout.helperCount, WasmLayout.wordFnBase])]
  rfl

theorem mod_fnLdRom {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod) :
    mod.funcs[Lyt.fnLdRom]? = some Lyt.mkFnLdRom := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnLdRom, WasmLayout.helperCount, WasmLayout.wordFnBase])]
  rfl

theorem mod_fnLdRom8x8 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod) :
    mod.funcs[Lyt.fnLdRom8x8]? = some Lyt.mkFnLdRom8x8 := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnLdRom8x8, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  rfl

theorem mod_fnLdRomSlice {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod) :
    mod.funcs[Lyt.fnLdRomSlice]? = some Lyt.mkFnLdRomSlice := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnLdRomSlice, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  rfl

theorem mod_fnLdRom8x8Slice {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod) :
    mod.funcs[Lyt.fnLdRom8x8Slice]? = some Lyt.mkFnLdRom8x8Slice := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnLdRom8x8Slice, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  rfl

private theorem helperFuncs_split_left {α : Type} (a b : List α) (i : Nat) (h : i < a.length) :
    (a ++ b)[i]? = a[i]? := List.getElem?_append_left h

private theorem helperFuncs_split_right {α : Type} (a b : List α) (i : Nat) (h : a.length ≤ i) :
    (a ++ b)[i]? = b[i - a.length]? := List.getElem?_append_right h

macro "solve_mod_helper" : tactic => `(tactic| (
  simp only [WasmLayout.helperFuncs, WasmLayout.wordFnBase]
  repeat' (first
    | rw [helperFuncs_split_left _ _ _ (by simp; omega)]
    | rw [helperFuncs_split_right _ _ _ (by simp; omega)])
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range]
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  first | done | (simp only [Option.map_some, Option.some.injEq]; congr 1; omega)))

theorem mod_fnLd8 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod)
    {p : Nat} (hp : p < Lyt.nb) :
    mod.funcs[Lyt.fnLd8 p]? = some (Lyt.mkFnLd8 p) := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnLd8, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  simp only [WasmLayout.fnLd8, WasmLayout.helperFuncs, List.append_assoc]
  rw [helperFuncs_split_right _ _ _ (by simp)]
  rw [helperFuncs_split_left _ _ _ (by simp; omega)]
  rw [List.getElem?_map, List.getElem?_range (by simp; omega)]
  simp

theorem mod_fnSt8 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod)
    {p : Nat} (hp : p < Lyt.nb) :
    mod.funcs[Lyt.fnSt8 p]? = some (Lyt.mkFnSt8 p) := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnSt8, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  simp only [WasmLayout.fnSt8]; solve_mod_helper

theorem mod_fnLd8x8 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod)
    {p : Nat} (hp : p < Lyt.nb) :
    mod.funcs[Lyt.fnLd8x8 p]? = some (Lyt.mkFnLd8x8 p) := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnLd8x8, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  simp only [WasmLayout.fnLd8x8]; solve_mod_helper

theorem mod_fnLd64 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod)
    {j : Nat} (hj : j < Lyt.nw) :
    mod.funcs[Lyt.fnLd64 j]? = some (Lyt.mkFnLd64 j) := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnLd64, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  simp only [WasmLayout.fnLd64]; solve_mod_helper

theorem mod_fnSt64 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod)
    {j : Nat} (hj : j < Lyt.nw) :
    mod.funcs[Lyt.fnSt64 j]? = some (Lyt.mkFnSt64 j) := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnSt64, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  simp only [WasmLayout.fnSt64]; solve_mod_helper

theorem mod_fnLd32 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod)
    {j : Nat} (hj : j < Lyt.nw) :
    mod.funcs[Lyt.fnLd32 j]? = some (Lyt.mkFnLd32 j) := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnLd32, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  simp only [WasmLayout.fnLd32]; solve_mod_helper

theorem mod_fnSt32 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod)
    {j : Nat} (hj : j < Lyt.nw) :
    mod.funcs[Lyt.fnSt32 j]? = some (Lyt.mkFnSt32 j) := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnSt32, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  simp only [WasmLayout.fnSt32]; solve_mod_helper

theorem mod_fnLd32h {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod)
    {j : Nat} (hj : j < Lyt.nw) :
    mod.funcs[Lyt.fnLd32h j]? = some (Lyt.mkFnLd32h j) := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnLd32h, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  simp only [WasmLayout.fnLd32h]; solve_mod_helper

theorem mod_fnLd64t {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod)
    {j : Nat} (hj : j < Lyt.nw) :
    mod.funcs[Lyt.fnLd64t j]? = some (Lyt.mkFnLd64t j) := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnLd64t, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  simp only [WasmLayout.fnLd64t]; solve_mod_helper

theorem mod_fnSt64t {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod)
    {j : Nat} (hj : j < Lyt.nw) :
    mod.funcs[Lyt.fnSt64t j]? = some (Lyt.mkFnSt64t j) := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnSt64t, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  simp only [WasmLayout.fnSt64t]; solve_mod_helper

theorem mod_fnLd32t {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod)
    {j : Nat} (hj : j < Lyt.nw) :
    mod.funcs[Lyt.fnLd32t j]? = some (Lyt.mkFnLd32t j) := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnLd32t, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  simp only [WasmLayout.fnLd32t]; solve_mod_helper

theorem mod_fnSt32t {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod)
    {j : Nat} (hj : j < Lyt.nw) :
    mod.funcs[Lyt.fnSt32t j]? = some (Lyt.mkFnSt32t j) := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnSt32t, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  simp only [WasmLayout.fnSt32t]; solve_mod_helper

theorem mod_fnLd32ht {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod)
    {j : Nat} (hj : j < Lyt.nw) :
    mod.funcs[Lyt.fnLd32ht j]? = some (Lyt.mkFnLd32ht j) := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnLd32ht, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  simp only [WasmLayout.fnLd32ht]; solve_mod_helper

theorem mod_fnLen64t {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod)
    {j : Nat} (hj : j < Lyt.nw) :
    mod.funcs[Lyt.fnLen64t j]? = some (Lyt.mkFnLen64t j) := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnLen64t, WasmLayout.helperCount, WasmLayout.wordFnBase]; omega)]
  simp only [WasmLayout.fnLen64t]; solve_mod_helper

theorem mod_fnStackGrow {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod) :
    mod.funcs[Lyt.fnStackGrow]? = some Lyt.mkFnStackGrow := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnStackGrow, WasmLayout.helperCount, WasmLayout.wordFnBase])]
  simp only [WasmLayout.fnStackGrow, WasmLayout.helperFuncs, WasmLayout.wordFnBase]
  rw [helperFuncs_split_right _ _ _ (by simp; omega)]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range]
  have hz : 5 + 3 * Lyt.nb + 11 * Lyt.nw -
      (5 + Lyt.nb + Lyt.nb + Lyt.nb + Lyt.nw + Lyt.nw + Lyt.nw + Lyt.nw + Lyt.nw +
        Lyt.nw + Lyt.nw + Lyt.nw + Lyt.nw + Lyt.nw + Lyt.nw) = 0 := by omega
  rw [hz]; rfl

theorem mod_fnTrampoline {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} (hm : ModuleWfFor tab Lyt mod) :
    mod.funcs[Lyt.fnTrampoline]? = some Lyt.mkFnTrampoline := by
  rw [hm.helpersEq _ (by simp [WasmLayout.fnTrampoline, WasmLayout.helperCount, WasmLayout.wordFnBase])]
  simp only [WasmLayout.fnTrampoline, WasmLayout.helperFuncs, WasmLayout.wordFnBase]
  rw [helperFuncs_split_right _ _ _ (by simp; omega)]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range]
  have h1 : 5 + 3 * Lyt.nb + 11 * Lyt.nw + 1 -
      (5 + Lyt.nb + Lyt.nb + Lyt.nb + Lyt.nw + Lyt.nw + Lyt.nw + Lyt.nw + Lyt.nw +
        Lyt.nw + Lyt.nw + Lyt.nw + Lyt.nw + Lyt.nw + Lyt.nw) = 1 := by omega
  rw [h1]; rfl

/-! ## Helper 0: `fnMulhi` -/

private theorem u64_and_mask32 (x : UInt64) : (x &&& (0xFFFFFFFF : UInt64)).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 by decide]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

private theorem u64_shr32 (x : UInt64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat = 32 by decide]
  simp [Nat.shiftRight_eq_div_pow]

private theorem mul_lt_pow64 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    x * y < 2 ^ 64 := by
  have h := Nat.mul_le_mul (show x ≤ 2 ^ 32 - 1 by omega) (show y ≤ 2 ^ 32 - 1 by omega)
  omega

theorem mulhi_math (a b : UInt64) :
    let a_lo := a &&& (0xFFFFFFFF : UInt64)
    let a_hi := a >>> 32
    let b_lo := b &&& (0xFFFFFFFF : UInt64)
    let b_hi := b >>> 32
    let p0 := a_lo * b_lo
    let p1 := a_lo * b_hi
    let p2 := a_hi * b_lo
    let mid := (p0 >>> 32) + (p1 &&& (0xFFFFFFFF : UInt64)) + (p2 &&& (0xFFFFFFFF : UInt64))
    (a_hi * b_hi) + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32) =
      UInt64.ofNat (a.toNat * b.toNat / 2 ^ 64) := by
  dsimp only
  apply UInt64.toNat_inj.mp
  have ha := a.toNat_lt; have hb := b.toNat_lt
  let al := a.toNat % 2 ^ 32
  let ah := a.toNat / 2 ^ 32
  let bl := b.toNat % 2 ^ 32
  let bh := b.toNat / 2 ^ 32
  have hal : al < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hah : ah < 2 ^ 32 := by omega
  have hbl : bl < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hbh : bh < 2 ^ 32 := by omega
  have ha_eq : a.toNat = al + 2 ^ 32 * ah := by omega
  have hb_eq : b.toNat = bl + 2 ^ 32 * bh := by omega
  have hp0_lt : al * bl < 2 ^ 64 := mul_lt_pow64 hal hbl
  have hp1_lt : al * bh < 2 ^ 64 := mul_lt_pow64 hal hbh
  have hp2_lt : ah * bl < 2 ^ 64 := mul_lt_pow64 hah hbl
  have hp3_lt : ah * bh < 2 ^ 64 := mul_lt_pow64 hah hbh
  have hp0 : ((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))).toNat = al * bl := by
    rw [UInt64.toNat_mul, u64_and_mask32, u64_and_mask32]
    exact Nat.mod_eq_of_lt hp0_lt
  have hp1 : ((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)).toNat = al * bh := by
    rw [UInt64.toNat_mul, u64_and_mask32, u64_shr32]
    exact Nat.mod_eq_of_lt hp1_lt
  have hp2 : ((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))).toNat = ah * bl := by
    rw [UInt64.toNat_mul, u64_shr32, u64_and_mask32]
    exact Nat.mod_eq_of_lt hp2_lt
  have hp3 : ((a >>> 32) * (b >>> 32)).toNat = ah * bh := by
    rw [UInt64.toNat_mul, u64_shr32, u64_shr32]
    exact Nat.mod_eq_of_lt hp3_lt
  have hmid : ((((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
      (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) &&& (0xFFFFFFFF : UInt64)) +
      (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) &&& (0xFFFFFFFF : UInt64))).toNat =
      al * bl / 2 ^ 32 + al * bh % 2 ^ 32 + ah * bl % 2 ^ 32 := by
    have h0' : al * bl / 2 ^ 32 < 2 ^ 32 := by omega
    have h1' : al * bh % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h2' : ah * bl % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    rw [UInt64.toNat_add, UInt64.toNat_add, u64_shr32, u64_and_mask32, u64_and_mask32,
        hp0, hp1, hp2]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmul_expand : a.toNat * b.toNat =
      al * bl + 2 ^ 32 * (al * bh) + 2 ^ 32 * (ah * bl) + 2 ^ 64 * (ah * bh) := by
    rw [ha_eq, hb_eq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have e1 : al * (2 ^ 32 * bh) = 2 ^ 32 * (al * bh) := by
      rw [← Nat.mul_assoc, Nat.mul_comm al (2 ^ 32), Nat.mul_assoc]
    have e2 : 2 ^ 32 * ah * bl = 2 ^ 32 * (ah * bl) := Nat.mul_assoc _ _ _
    have e3 : 2 ^ 32 * ah * (2 ^ 32 * bh) = 2 ^ 64 * (ah * bh) := by
      calc 2 ^ 32 * ah * (2 ^ 32 * bh)
          = 2 ^ 32 * (ah * (2 ^ 32 * bh)) := Nat.mul_assoc _ _ _
        _ = 2 ^ 32 * (2 ^ 32 * (ah * bh)) := by
            rw [← Nat.mul_assoc ah (2 ^ 32) bh, Nat.mul_comm ah (2 ^ 32), Nat.mul_assoc]
        _ = 2 ^ 32 * 2 ^ 32 * (ah * bh) := (Nat.mul_assoc _ _ _).symm
        _ = 2 ^ 64 * (ah * bh) := rfl
    rw [e1, e2, e3]; omega
  have hprod : a.toNat * b.toNat =
      al * bl % 2 ^ 32 +
      2 ^ 32 * ((al * bl / 2 ^ 32 + al * bh % 2 ^ 32 + ah * bl % 2 ^ 32) % 2 ^ 32) +
      2 ^ 64 * (ah * bh + al * bh / 2 ^ 32 + ah * bl / 2 ^ 32 +
        (al * bl / 2 ^ 32 + al * bh % 2 ^ 32 + ah * bl % 2 ^ 32) / 2 ^ 32) := by
    rw [hmul_expand]; omega
  have hlow_lt : al * bl % 2 ^ 32 +
      2 ^ 32 * ((al * bl / 2 ^ 32 + al * bh % 2 ^ 32 + ah * bl % 2 ^ 32) % 2 ^ 32) < 2 ^ 64 := by
    have : al * bl % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have : (al * bl / 2 ^ 32 + al * bh % 2 ^ 32 + ah * bl % 2 ^ 32) % 2 ^ 32 < 2 ^ 32 :=
      Nat.mod_lt _ (by decide)
    omega
  have hhi_eq : a.toNat * b.toNat / 2 ^ 64 =
      ah * bh + al * bh / 2 ^ 32 + ah * bl / 2 ^ 32 +
      (al * bl / 2 ^ 32 + al * bh % 2 ^ 32 + ah * bl % 2 ^ 32) / 2 ^ 32 := by
    rw [hprod]; omega
  have hhi_lt : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    have h := Nat.mul_le_mul (show a.toNat ≤ 2 ^ 64 - 1 by omega) (show b.toNat ≤ 2 ^ 64 - 1 by omega)
    omega
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hhi_lt, hhi_eq]
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add,
      hp3, u64_shr32, u64_shr32, u64_shr32, hp1, hp2, hmid]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ## Small array & arithmetic helpers for stepping Wasm helper bodies -/

theorem toArray_getElem?_zero {α : Type} (x : α) (xs : List α) :
    (x :: xs).toArray[0]? = some x := by simp

theorem toArray_getElem?_succ {α : Type} (x : α) (xs : List α) (n : Nat) :
    (x :: xs).toArray[n + 1]? = xs.toArray[n]? := by simp

theorem toArray_getElem_zero {α : Type} (x : α) (xs : List α) (h : 0 < (x :: xs).toArray.size) :
    (x :: xs).toArray[0]'h = x := by simp

theorem toArray_getElem_succ {α : Type} (x : α) (xs : List α) (n : Nat)
    (h : n + 1 < (x :: xs).toArray.size) :
    (x :: xs).toArray[n + 1]'h = xs.toArray[n]'(by simp at h ⊢; omega) := by simp

theorem toArray_set_eq {α : Type} (xs : List α) (i : Nat) (v : α) (h : i < xs.toArray.size) :
    xs.toArray.set i v h = (xs.set i v).toArray := rfl

theorem u64_toUInt32_toNat_of_lt {x : UInt64} (h : x.toNat < 2 ^ 32) :
    x.toUInt32.toNat = x.toNat := by
  simp only [UInt64.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem u32_toUInt64_toNat (x : UInt32) : x.toUInt64.toNat = x.toNat := by
  simp [UInt32.toNat_toUInt64]

theorem u8_toUInt64_toNat (x : UInt8) : x.toUInt64.toNat = x.toNat := by
  simp [UInt8.toNat_toUInt64]

theorem u64_ofNat_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem u32_ofNat_toNat_of_lt {n : Nat} (h : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem u64_sub_toNat_of_le {x y : UInt64} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [UInt64.toNat_sub_of_le x y (UInt64.le_iff_toNat_le.mpr h)]

theorem readU64LE_congr2 {d1 d2 : Array UInt8} {off1 off2 : Nat}
    (h1 : off1 + 8 ≤ d1.size) (h2 : off2 + 8 ≤ d2.size)
    (heq : ∀ k (hk : k < 8), d1[off1 + k]'(by omega) = d2[off2 + k]'(by omega)) :
    readU64LE d1 off1 = readU64LE d2 off2 := by
  simp only [readU64LE, h1, h2, ↓reduceDIte]
  have e0 := heq 0 (by omega); simp only [Nat.add_zero] at e0
  rw [e0, heq 1 (by omega), heq 2 (by omega), heq 3 (by omega),
      heq 4 (by omega), heq 5 (by omega), heq 6 (by omega), heq 7 (by omega)]

theorem boolToI32_true : boolToI32 true = .i32 1 := rfl
theorem boolToI32_false : boolToI32 false = .i32 0 := rfl

theorem evalCall_fnMulhi {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel : Nat)
    (a b : UInt64) (st : Store) :
    evalCall mod oracle fuel Lyt.fnMulhi [.i64 a, .i64 b] st = .exhausted ∨
    evalCall mod oracle fuel Lyt.fnMulhi [.i64 a, .i64 b] st = .ok [.i64 (L.BinOp.mulhi.eval a b)] st := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    right
    simp only [evalCall, mod_fnMulhi hm, hm.typesEq, WasmLayout.mkFnMulhi,
      typeSection_tyI64I64ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.replicate_succ,
      List.replicate_zero, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      ValType.defaultVal]
    simp only [stepInstrs, stepInstr, toArray_getElem?_zero, toArray_getElem?_succ,
      toArray_getElem_zero, toArray_getElem_succ, toArray_set_eq,
      List.set_cons_zero, List.set_cons_succ, List.size_toArray, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, Val.ty, beq_self_eq_true, ↓reduceIte,
      List.reverse_cons, List.reverse_nil, List.nil_append, valsMatchTypes, Bool.and_self]
    simpa only [L.BinOp.eval] using congrArg (fun x => CallResult.ok [.i64 x] st) (mulhi_math a b)

/-! ## Helpers 1–4: ROM loads (`fnLdRom`, `fnLdRom8x8`, `fnLdRomSlice`, `fnLdRom8x8Slice`) -/

theorem evalCall_fnLdRom {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel : Nat)
    (idx : UInt64) (st : Store)
    (hrom : ∃ mem, st.mems[Lyt.memRom]? = some mem ∧ RomRel tab.rom mem) :
    evalCall mod oracle fuel Lyt.fnLdRom [.i64 idx] st = .exhausted ∨
    evalCall mod oracle fuel Lyt.fnLdRom [.i64 idx] st = .trap ∨
    ∃ (h : idx.toNat < tab.rom.length),
      evalCall mod oracle fuel Lyt.fnLdRom [.i64 idx] st = .ok [.i64 tab.rom[idx.toNat].toUInt64] st := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    obtain ⟨mem, hmem, hr⟩ := hrom
    have hromLt : tab.rom.length < 2 ^ 64 := by have := hr.lenLt; simp only [maxByteLen] at this; omega
    have hlen64 : (UInt64.ofNat Lyt.romLen).toNat = tab.rom.length := by
      rw [hm.romLenEq, u64_ofNat_toNat_of_lt hromLt]
    simp only [evalCall, mod_fnLdRom hm, hm.typesEq, WasmLayout.mkFnLdRom,
      typeSection_tyI64ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero]
    by_cases hlt : idx.toNat < tab.rom.length
    · have hge : ¬ (UInt64.ofNat Lyt.romLen ≤ idx) := by
        intro hle; have := UInt64.le_iff_toNat_le.mp hle; omega
      have hfit : idx.toNat < mem.data.size := Nat.lt_of_lt_of_le hlt hr.fit
      have hread : readU8 mem.data (idx.toNat + 0) = some tab.rom[idx.toNat] := by
        simp only [readU8, Nat.add_zero, hfit, ↓reduceDIte, hr.bytes idx.toNat hlt]
      right; right; refine ⟨hlt, ?_⟩
      simp only [hge, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
        Bool.and_self, List.nil_append, toArray_getElem?_zero, hmem, hr.is64, memAddrNat, hread,
        List.length_singleton, List.reverse_cons, Val.ty, beq_self_eq_true]
    · have hge : UInt64.ofNat Lyt.romLen ≤ idx := by
        rw [UInt64.le_iff_toNat_le, hlen64]; omega
      right; left
      simp only [hge, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
        ↓reduceIte]

theorem evalCall_fnLdRom8x8 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel : Nat)
    (idx : UInt64) (st : Store)
    (hrom : ∃ mem, st.mems[Lyt.memRom]? = some mem ∧ RomRel tab.rom mem) :
    evalCall mod oracle fuel Lyt.fnLdRom8x8 [.i64 idx] st = .exhausted ∨
    evalCall mod oracle fuel Lyt.fnLdRom8x8 [.i64 idx] st = .trap ∨
    (idx.toNat + 8 ≤ tab.rom.length ∧
      evalCall mod oracle fuel Lyt.fnLdRom8x8 [.i64 idx] st =
        .ok [.i64 (L.le64 tab.rom.toArray idx.toNat)] st) := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    obtain ⟨mem, hmem, hr⟩ := hrom
    simp only [evalCall, mod_fnLdRom8x8 hm, hm.typesEq, WasmLayout.mkFnLdRom8x8,
      typeSection_tyI64ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil]
    by_cases h8 : Lyt.romLen < 8
    · right; left; simp [h8, stepInstrs, stepInstr]
    · simp only [h8, ↓reduceIte, stepInstrs, stepInstr, toArray_getElem?_zero]
      have hromLen : 8 ≤ tab.rom.length := by rw [← hm.romLenEq]; omega
      have hsub64 : (UInt64.ofNat (Lyt.romLen - 8)).toNat = tab.rom.length - 8 := by
        rw [hm.romLenEq, u64_ofNat_toNat_of_lt (by have := hr.lenLt; simp only [maxByteLen] at this; omega)]
      by_cases hok : idx.toNat + 8 ≤ tab.rom.length
      · have hngt : ¬ (UInt64.ofNat (Lyt.romLen - 8) < idx) := by
          intro hlt'; have := UInt64.lt_iff_toNat_lt.mp hlt'; omega
        have hfit8 : idx.toNat + 8 ≤ mem.data.size := by have := hr.fit; omega
        have hread : readU64LE mem.data (idx.toNat + 0) =
            some (L.le64 tab.rom.toArray idx.toNat) := by
          rw [Nat.add_zero, ← readU64LE_eq_le64 (by simp [hok])]
          apply readU64LE_congr hfit8 (by simp [hok])
          intro k hk
          exact hr.bytes (idx.toNat + k) (by omega)
        right; right; refine ⟨hok, ?_⟩
        simp only [hngt, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
          Bool.and_self, List.nil_append, toArray_getElem?_zero, hmem, hr.is64, memAddrNat, hread,
          List.length_singleton, List.reverse_cons, Val.ty, beq_self_eq_true]
      · have hgt : UInt64.ofNat (Lyt.romLen - 8) < idx := by
          rw [UInt64.lt_iff_toNat_lt, hsub64]; omega
        right; left
        simp only [hgt, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
          ↓reduceIte]

theorem evalCall_fnLdRomSlice {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel : Nat)
    (d : List UInt8) (hd : romHas d tab.rom = true) (idx : UInt64) (st : Store)
    (hrom : ∃ mem, st.mems[Lyt.memRom]? = some mem ∧ RomRel tab.rom mem) :
    evalCall mod oracle fuel Lyt.fnLdRomSlice
      [.i64 (UInt64.ofNat (L.romIdx d tab.rom)), .i64 (UInt64.ofNat d.length), .i64 idx] st = .exhausted ∨
    evalCall mod oracle fuel Lyt.fnLdRomSlice
      [.i64 (UInt64.ofNat (L.romIdx d tab.rom)), .i64 (UInt64.ofNat d.length), .i64 idx] st = .trap ∨
    ∃ (h : idx.toNat < d.length),
      evalCall mod oracle fuel Lyt.fnLdRomSlice
        [.i64 (UInt64.ofNat (L.romIdx d tab.rom)), .i64 (UInt64.ofNat d.length), .i64 idx] st =
          .ok [.i64 d[idx.toNat].toUInt64] st := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    obtain ⟨mem, hmem, hr⟩ := hrom
    obtain ⟨hbound, hget⟩ := romHas_spec hd
    have hromLt : tab.rom.length < 2 ^ 64 := by have := hr.lenLt; simp only [maxByteLen] at this; omega
    have hoff64 : (UInt64.ofNat (L.romIdx d tab.rom)).toNat = L.romIdx d tab.rom :=
      u64_ofNat_toNat_of_lt (by omega)
    have hdl64 : (UInt64.ofNat d.length).toNat = d.length :=
      u64_ofNat_toNat_of_lt (by omega)
    simp only [evalCall, mod_fnLdRomSlice hm, hm.typesEq, WasmLayout.mkFnLdRomSlice,
      typeSection_tyI64I64I64ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero, toArray_getElem?_succ]
    by_cases hlt : idx.toNat < d.length
    · have hge : ¬ (UInt64.ofNat d.length ≤ idx) := by
        intro hle; have := UInt64.le_iff_toNat_le.mp hle; omega
      have hsum : (UInt64.ofNat (L.romIdx d tab.rom) + idx).toNat = L.romIdx d tab.rom + idx.toNat := by
        rw [UInt64.toNat_add, hoff64, Nat.mod_eq_of_lt (by omega)]
      simp only [hge, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
        Bool.and_self, List.nil_append, toArray_getElem?_zero, toArray_getElem?_succ,
        mod_fnLdRom hm, WasmLayout.mkFnLdRom, typeSection_tyI64ToI64, popN,
        List.length_cons, Nat.le_refl, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.reverse_cons, Val.ty, beq_self_eq_true]
      rcases evalCall_fnLdRom hm oracle fuel (UInt64.ofNat (L.romIdx d tab.rom) + idx) st
          ⟨mem, hmem, hr⟩ with he | ht | ⟨hromidx, hok⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨hlt, ?_⟩
        rw [hok]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil,
          List.length_cons, List.length_nil, valsMatchTypes, Val.ty, beq_self_eq_true,
          Bool.and_self, ↓reduceIte]
        have heq := hget idx.toNat hlt
        rw [← hsum, List.getElem?_eq_getElem hromidx] at heq
        rw [Option.some.inj heq]
    · have hge : UInt64.ofNat d.length ≤ idx := by
        rw [UInt64.le_iff_toNat_le, hdl64]; omega
      right; left
      simp only [hge, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
        ↓reduceIte]

theorem evalCall_fnLdRom8x8Slice {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) (oracle : GrowOracle) (fuel : Nat)
    (d : List UInt8) (hd : romHas d tab.rom = true) (idx : UInt64) (st : Store)
    (hrom : ∃ mem, st.mems[Lyt.memRom]? = some mem ∧ RomRel tab.rom mem) :
    evalCall mod oracle fuel Lyt.fnLdRom8x8Slice
      [.i64 (UInt64.ofNat (L.romIdx d tab.rom)), .i64 (UInt64.ofNat d.length), .i64 idx] st = .exhausted ∨
    evalCall mod oracle fuel Lyt.fnLdRom8x8Slice
      [.i64 (UInt64.ofNat (L.romIdx d tab.rom)), .i64 (UInt64.ofNat d.length), .i64 idx] st = .trap ∨
    (idx.toNat + 8 ≤ d.length ∧
      evalCall mod oracle fuel Lyt.fnLdRom8x8Slice
        [.i64 (UInt64.ofNat (L.romIdx d tab.rom)), .i64 (UInt64.ofNat d.length), .i64 idx] st =
          .ok [.i64 (L.le64 d.toArray idx.toNat)] st) := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    obtain ⟨mem, hmem, hr⟩ := hrom
    obtain ⟨hbound, hget⟩ := romHas_spec hd
    have hromLt : tab.rom.length < 2 ^ 64 := by have := hr.lenLt; simp only [maxByteLen] at this; omega
    have hoff64 : (UInt64.ofNat (L.romIdx d tab.rom)).toNat = L.romIdx d tab.rom :=
      u64_ofNat_toNat_of_lt (by omega)
    have hdl64 : (UInt64.ofNat d.length).toNat = d.length :=
      u64_ofNat_toNat_of_lt (by omega)
    have h8nat : (8 : UInt64).toNat = 8 := by decide
    simp only [evalCall, mod_fnLdRom8x8Slice hm, hm.typesEq, WasmLayout.mkFnLdRom8x8Slice,
      typeSection_tyI64I64I64ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero, toArray_getElem?_succ]
    by_cases h8 : d.length < 8
    · have hlt8 : UInt64.ofNat d.length < 8 := by
        rw [UInt64.lt_iff_toNat_lt, hdl64, h8nat]; exact h8
      right; left
      simp only [hlt8, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
        ↓reduceIte]
    · have hnlt8 : ¬ (UInt64.ofNat d.length < 8) := by
        intro h; have := UInt64.lt_iff_toNat_lt.mp h; omega
      have hsub : (UInt64.ofNat d.length - 8).toNat = d.length - 8 := by
        rw [u64_sub_toNat_of_le (by omega), hdl64, h8nat]
      simp only [hnlt8, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
        beq_self_eq_true, Bool.and_true, List.nil_append, toArray_getElem?_succ,
        toArray_getElem?_zero]
      by_cases hok : idx.toNat + 8 ≤ d.length
      · have hngt : ¬ (UInt64.ofNat d.length - 8 < idx) := by
          intro h; have := UInt64.lt_iff_toNat_lt.mp h; omega
        have hsum : (UInt64.ofNat (L.romIdx d tab.rom) + idx).toNat = L.romIdx d tab.rom + idx.toNat := by
          rw [UInt64.toNat_add, hoff64, Nat.mod_eq_of_lt (by omega)]
        simp only [hngt, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, List.length_nil, List.reverse_nil, valsMatchTypes, beq_self_eq_true,
          Bool.and_self, List.nil_append, toArray_getElem?_zero, toArray_getElem?_succ,
          mod_fnLdRom8x8 hm, WasmLayout.mkFnLdRom8x8, typeSection_tyI64ToI64, popN,
          List.length_cons, Nat.le_refl, List.take_succ_cons, List.take_zero,
          List.drop_succ_cons, List.drop_zero, List.reverse_cons, Val.ty]
        rcases evalCall_fnLdRom8x8 hm oracle fuel (UInt64.ofNat (L.romIdx d tab.rom) + idx) st
            ⟨mem, hmem, hr⟩ with he | ht | ⟨_, hres⟩
        · left; rw [he]
        · right; left; rw [ht]
        · right; right; refine ⟨hok, ?_⟩
          rw [hres]
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil,
            List.length_cons, List.length_nil, valsMatchTypes, Val.ty, beq_self_eq_true,
            Bool.and_self, ↓reduceIte]
          have hle : L.le64 tab.rom.toArray (UInt64.ofNat (L.romIdx d tab.rom) + idx).toNat =
              L.le64 d.toArray idx.toNat := by
            have h1 := readU64LE_eq_le64 (data := tab.rom.toArray)
              (off := L.romIdx d tab.rom + idx.toNat) (by rw [List.size_toArray]; omega)
            have h2 := readU64LE_eq_le64 (data := d.toArray) (off := idx.toNat)
              (by rw [List.size_toArray]; omega)
            have h3 : readU64LE tab.rom.toArray (L.romIdx d tab.rom + idx.toNat) =
                readU64LE d.toArray idx.toNat := by
              apply readU64LE_congr2 (by rw [List.size_toArray]; omega)
                (by rw [List.size_toArray]; omega)
              intro k hk
              have hg := hget (idx.toNat + k) (by omega)
              rw [← Nat.add_assoc, List.getElem?_eq_getElem (by omega)] at hg
              exact Option.some.inj hg
            rw [hsum]; rw [h1, h2] at h3; exact Option.some.inj h3
          rw [hle]
      · have hgt : UInt64.ofNat d.length - 8 < idx := by
          rw [UInt64.lt_iff_toNat_lt, hsub]; omega
        right; left
        simp only [hgt, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
          ↓reduceIte]

/-! ## Byte array helpers (`fnLd8`, `fnSt8`, `fnLd8x8`) -/

theorem evalCall_fnLd8 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {a : L.ArrId} (ha : tab.dom8 a = true) (idx : UInt64) :
    evalCall mod oracle fuel (Lyt.fnLd8 (tab.pos8 a)) [.i64 idx] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnLd8 (tab.pos8 a)) [.i64 idx] st = .trap ∨
    ∃ (h : idx.toNat < (m.arr8 a).size),
      evalCall mod oracle fuel (Lyt.fnLd8 (tab.pos8 a)) [.i64 idx] st =
        .ok [.i64 (m.arr8 a)[idx.toNat].toUInt64] st := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have hp : tab.pos8 a < Lyt.nb := by rw [hm.nbEq]; exact tab.pos8_lt ha
    obtain ⟨len, mem, hglen, hmem, ha8⟩ := hrel.arr8Rel a ha
    have hlenLt : (m.arr8 a).size < 2 ^ 64 := by
      have := ha8.lenLt; simp only [maxByteLen] at this; omega
    have hlen64 : len.toNat = (m.arr8 a).size := by
      rw [ha8.lenEq, u64_ofNat_toNat_of_lt hlenLt]
    simp only [evalCall, mod_fnLd8 hm hp, hm.typesEq, WasmLayout.mkFnLd8,
      typeSection_tyI64ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero, hglen]
    by_cases hlt : idx.toNat < (m.arr8 a).size
    · have hge : ¬ (len ≤ idx) := by intro h; have := UInt64.le_iff_toNat_le.mp h; omega
      have hfit : idx.toNat < mem.data.size := Nat.lt_of_lt_of_le hlt ha8.fit
      have hread : readU8 mem.data (idx.toNat + 0) = some (m.arr8 a)[idx.toNat] := by
        simp only [readU8, Nat.add_zero, hfit, ↓reduceDIte, ha8.bytes idx.toNat hlt]
      right; right; refine ⟨hlt, ?_⟩
      simp only [hge, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
        Bool.and_self, List.nil_append, toArray_getElem?_zero, hmem, ha8.is64, memAddrNat, hread,
        List.length_singleton, List.reverse_cons, Val.ty, beq_self_eq_true]
    · have hge : len ≤ idx := by rw [UInt64.le_iff_toNat_le, hlen64]; omega
      right; left
      simp only [hge, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
        ↓reduceIte]

theorem evalCall_fnSt8 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {a : L.ArrId} (ha : tab.dom8 a = true) (idx val : UInt64) :
    evalCall mod oracle fuel (Lyt.fnSt8 (tab.pos8 a)) [.i64 idx, .i64 val] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnSt8 (tab.pos8 a)) [.i64 idx, .i64 val] st = .trap ∨
    ∃ st', evalCall mod oracle fuel (Lyt.fnSt8 (tab.pos8 a)) [.i64 idx, .i64 val] st = .ok [] st' ∧
      idx.toNat < (m.arr8 a).size ∧
      MemRel tab Lyt frozenRO (m.set8 a idx val) st' ∧
      LFrame tab Lyt frozenRO m (m.set8 a idx val) st st' ∧
      st'.globals = st.globals := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have hp : tab.pos8 a < Lyt.nb := by rw [hm.nbEq]; exact tab.pos8_lt ha
    obtain ⟨len, mem, hglen, hmem, ha8⟩ := hrel.arr8Rel a ha
    have hlenLt : (m.arr8 a).size < 2 ^ 64 := by
      have := ha8.lenLt; simp only [maxByteLen] at this; omega
    have hlen64 : len.toNat = (m.arr8 a).size := by
      rw [ha8.lenEq, u64_ofNat_toNat_of_lt hlenLt]
    have hmaxp : 2 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    simp only [evalCall, mod_fnSt8 hm hp, hm.typesEq, WasmLayout.mkFnSt8,
      typeSection_tyVoid Lyt hmaxp, List.replicate_succ, List.replicate_zero,
      valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero, hglen]
    by_cases hlt : idx.toNat < (m.arr8 a).size
    · have hge : ¬ (len ≤ idx) := by intro h; have := UInt64.le_iff_toNat_le.mp h; omega
      have hfit : idx.toNat < mem.data.size := Nat.lt_of_lt_of_le hlt ha8.fit
      have hmIdxLt : Lyt.memByte (tab.pos8 a) < st.mems.size := by
        rw [hrel.memsSize]; simp only [WasmLayout.memByte, WasmLayout.totalMems]; omega
      have hmemGet : st.mems[Lyt.memByte (tab.pos8 a)]'hmIdxLt = mem := by
        rw [Array.getElem?_eq_getElem hmIdxLt] at hmem; exact Option.some.inj hmem
      have hwrite : writeU8 mem.data (idx.toNat + 0) val.toUInt8 =
          some (mem.data.set idx.toNat val.toUInt8 hfit) := by
        simp only [writeU8, Nat.add_zero, hfit, ↓reduceDIte]
      let mem' : MemInst := { mem with data := mem.data.set idx.toNat val.toUInt8 hfit }
      let st' : Store := { st with mems := st.mems.set (Lyt.memByte (tab.pos8 a)) mem' hmIdxLt }
      right; right; refine ⟨st', ?_, hlt, ?_, ?_, rfl⟩
      · simp only [hge, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
          beq_self_eq_true, Bool.and_true, List.nil_append, toArray_getElem?_zero,
          toArray_getElem?_succ, hmIdxLt, ↓reduceDIte, hmemGet, ha8.is64, memAddrNat, hwrite, st', mem']
      · refine ⟨by simp [st', hrel.memsSize], hrel.globsSize, hrel.statusVal, hrel.frozenROVal,
          hrel.errcodeTy, hrel.fuelTy, hrel.resTy, hrel.globsRel, ?_, ?_, ?_, hrel.extraGlobsTy,
          hrel.trampWf.of_setMem_ne hmIdxLt mem' (by simp [WasmLayout.memByte, WasmLayout.memStack]; omega)⟩
        · intro a' ha'
          by_cases heq : a' = a
          · subst heq
            have hltB : idx.toNat < (m.bytes a').size := hlt
            have hset8 : (m.set8 a' idx val).arr8 a' = (m.arr8 a').set idx.toNat val.toUInt8 hlt := by
              simp [L.Mem.set8, L.Mem.arr8, Array.set!_eq_setIfInBounds, Array.setIfInBounds, hltB]
            refine ⟨len, mem', hglen, ?_, ?_⟩
            · dsimp only [st']
              rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hmIdxLt),
                  Array.getElem_set_self]
            · refine ⟨⟨by dsimp only [mem']; rw [Array.size_set]; exact ha8.memWf.1,
                  ha8.memWf.2.1, ha8.memWf.2.2⟩,
                ha8.is64,
                by rw [hset8, Array.size_set]; exact ha8.lenLt,
                by rw [hset8, Array.size_set]; exact ha8.lenEq,
                by rw [hset8, Array.size_set]; dsimp only [mem']; rw [Array.size_set]; exact ha8.fit, ?_⟩
              intro i hi
              have hi' : i < (m.arr8 a').size := by rwa [hset8, Array.size_set] at hi
              have hiFit : i < mem.data.size := Nat.lt_of_lt_of_le hi' ha8.fit
              have hrhs : ((m.set8 a' idx val).arr8 a')[i]'hi =
                  ((m.arr8 a').set idx.toNat val.toUInt8 hlt)[i]'(by rw [Array.size_set]; exact hi') := by
                congr 1
              rw [hrhs]
              dsimp only [mem']
              by_cases hii : i = idx.toNat
              · subst hii; simp [Array.getElem_set_self]
              · rw [Array.getElem_set_ne hfit hiFit (Ne.symm hii),
                    Array.getElem_set_ne hlt hi' (Ne.symm hii)]
                exact ha8.bytes i hi'
          · obtain ⟨len', mem0, hgl0, hmem0, ha80⟩ := hrel.arr8Rel a' ha'
            have hne : Lyt.memByte (tab.pos8 a) ≠ Lyt.memByte (tab.pos8 a') :=
              tab.pos8_ne ha ha' (Ne.symm heq)
            refine ⟨len', mem0, hgl0, ?_, ?_⟩
            · simp only [st']; rw [Array.getElem?_set_ne hmIdxLt hne]; exact hmem0
            · simpa [L.Mem.set8, L.Mem.arr8, heq] using ha80
        · intro s hs
          obtain ⟨len', mem0, hgl0, hmem0, ha640⟩ := hrel.arr64Rel s hs
          have hne : Lyt.memByte (tab.pos8 a) ≠ tab.pos64 s := tab.pos8_ne_pos64 ha hs
          refine ⟨len', mem0, hgl0, ?_, ha640⟩
          simp only [st']; rw [Array.getElem?_set_ne hmIdxLt hne]; exact hmem0
        · obtain ⟨rmem, hrmem, hrr⟩ := hrel.romRel
          refine ⟨rmem, ?_, hrr⟩
          have hne : Lyt.memByte (tab.pos8 a) ≠ Lyt.memRom := by
            simp only [WasmLayout.memByte, WasmLayout.memRom]; omega
          simp only [st']; rw [Array.getElem?_set_ne hmIdxLt hne]; exact hrmem
      · refine ⟨fun _ _ => rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, fun _ _ _ => rfl⟩⟩
        · simp only [st']; rw [Array.getElem?_set_ne hmIdxLt (by simp [WasmLayout.memByte, WasmLayout.memRom]; omega)]
        · simp only [st']; rw [Array.getElem?_set_ne hmIdxLt (by simp [WasmLayout.memByte, WasmLayout.memSol]; omega)]
        · simp only [st']; rw [Array.getElem?_set_ne hmIdxLt (by simp [WasmLayout.memByte, WasmLayout.memBuf]; omega)]
        · intro j _
          simp only [st']; rw [Array.getElem?_set_ne hmIdxLt (by simp [WasmLayout.memByte, WasmLayout.memWord]; omega)]
    · have hge : len ≤ idx := by rw [UInt64.le_iff_toNat_le, hlen64]; omega
      right; left
      simp only [hge, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
        ↓reduceIte]

theorem evalCall_fnLd8x8 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {a : L.ArrId} (ha : tab.dom8 a = true) (idx : UInt64) :
    evalCall mod oracle fuel (Lyt.fnLd8x8 (tab.pos8 a)) [.i64 idx] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnLd8x8 (tab.pos8 a)) [.i64 idx] st = .trap ∨
    (idx.toNat + 8 ≤ (m.arr8 a).size ∧
      evalCall mod oracle fuel (Lyt.fnLd8x8 (tab.pos8 a)) [.i64 idx] st =
        .ok [.i64 (L.le64 (m.arr8 a) idx.toNat)] st) := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have hp : tab.pos8 a < Lyt.nb := by rw [hm.nbEq]; exact tab.pos8_lt ha
    obtain ⟨len, mem, hglen, hmem, ha8⟩ := hrel.arr8Rel a ha
    have hlenLt : (m.arr8 a).size < 2 ^ 64 := by
      have := ha8.lenLt; simp only [maxByteLen] at this; omega
    have hlen64 : len.toNat = (m.arr8 a).size := by
      rw [ha8.lenEq, u64_ofNat_toNat_of_lt hlenLt]
    have h8nat : (8 : UInt64).toNat = 8 := by decide
    simp only [evalCall, mod_fnLd8x8 hm hp, hm.typesEq, WasmLayout.mkFnLd8x8,
      typeSection_tyI64ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, hglen]
    by_cases h8 : (m.arr8 a).size < 8
    · have hlt8 : len < 8 := by rw [UInt64.lt_iff_toNat_lt, hlen64, h8nat]; exact h8
      right; left
      simp only [hlt8, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
        ↓reduceIte]
    · have hnlt8 : ¬ (len < 8) := by intro h; have := UInt64.lt_iff_toNat_lt.mp h; omega
      have hsub : (len - 8).toNat = (m.arr8 a).size - 8 := by
        rw [u64_sub_toNat_of_le (by omega), hlen64, h8nat]
      simp only [hnlt8, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
        beq_self_eq_true, Bool.and_true, List.nil_append, toArray_getElem?_zero, hglen]
      by_cases hok : idx.toNat + 8 ≤ (m.arr8 a).size
      · have hngt : ¬ (len - 8 < idx) := by intro h; have := UInt64.lt_iff_toNat_lt.mp h; omega
        have hfit8 : idx.toNat + 8 ≤ mem.data.size := by have := ha8.fit; omega
        have hread : readU64LE mem.data (idx.toNat + 0) =
            some (L.le64 (m.arr8 a) idx.toNat) := by
          rw [Nat.add_zero, ← readU64LE_eq_le64 hok]
          apply readU64LE_congr hfit8 hok
          intro k hk
          exact ha8.bytes (idx.toNat + k) (by omega)
        right; right; refine ⟨hok, ?_⟩
        simp only [hngt, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, List.length_nil, List.reverse_nil, valsMatchTypes, beq_self_eq_true,
          Bool.and_self, List.nil_append, toArray_getElem?_zero, hmem, ha8.is64, memAddrNat, hread,
          List.length_singleton, List.reverse_cons, Val.ty]
      · have hgt : len - 8 < idx := by rw [UInt64.lt_iff_toNat_lt, hsub]; omega
        right; left
        simp only [hgt, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
          ↓reduceIte]

/-! ## Word-array indexing, `frozenGuard`, and store update helpers -/

theorem wordIdx_lt {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) {s : L.TieredArray} (hs : tab.dom64 s = true) :
    wordIdx tab s < Lyt.nw := by
  have ⟨hlo, hhi⟩ := tab.pos64_lt hs
  have := hm.nwEq; unfold wordIdx; omega

theorem memWord_wordIdx {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) {s : L.TieredArray} (hs : tab.dom64 s = true) :
    Lyt.memWord (wordIdx tab s) = tab.pos64 s := by
  have ⟨hlo, _⟩ := tab.pos64_lt hs
  simp only [WasmLayout.memWord, wordIdx, hm.nbEq]; omega

theorem tier1Idx_wordIdx {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    (hm : ModuleWfFor tab Lyt mod) {a : L.ArrId} (ha : tab.dom64 (L.tier1 a) = true) :
    Lyt.tier1Idx (wordIdx tab ↑a) = wordIdx tab (L.tier1 a) := by
  have ⟨h0, hadj⟩ := tab.adj64 a ha
  have ⟨hlo0, _⟩ := tab.pos64_lt h0
  have ⟨_, hhi1⟩ := tab.pos64_lt ha
  have hnw := hm.nwEq
  simp only [WasmLayout.tier1Idx, wordIdx]
  have hlt : tab.pos64 ↑a - tab.nb + 1 < Lyt.nw := by omega
  simp only [hlt, ↓reduceIte]
  omega

theorem u64_shl13_pages {pages : Nat} (hp : pages ≤ capPages) :
    (UInt64.ofNat pages <<< 13).toNat = pages * 8192 := by
  have hcap : capPages = 262144 := rfl
  rw [UInt64.toNat_shiftLeft, u64_ofNat_toNat_of_lt (by omega),
      show (13 : UInt64).toNat % 64 = 13 by decide, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

theorem u64_shr13 {x : UInt64} : (x >>> 13).toNat = x.toNat / 8192 := by
  rw [UInt64.toNat_shiftRight, show (13 : UInt64).toNat % 64 = 13 by decide,
      Nat.shiftRight_eq_div_pow]

theorem u64_shr1 {x : UInt64} : (x >>> 1).toNat = x.toNat / 2 := by
  rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 by decide,
      Nat.shiftRight_eq_div_pow]

theorem u64_div2_toNat (x : UInt64) : (x / 2).toNat = x.toNat / 2 := by
  rw [UInt64.toNat_div]; rfl

theorem u64_shl3 {x : UInt64} (hx : x.toNat < capWords) :
    (x <<< 3).toNat = 8 * x.toNat := by
  have hcap : capWords = 2 ^ 31 := rfl
  rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 by decide, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem u64_shl2 {x : UInt64} (hx : x.toNat / 2 < capWords) :
    (x <<< 2).toNat = 4 * x.toNat := by
  have hcap : capWords = 2 ^ 31 := rfl
  rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 by decide, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem stepInstrs_frozenGuard {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store} (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) kLoop kCall fnRet lbls (j : Nat) (locs : Array Val) :
    (frozenRO = true ∧ j ∈ Lyt.frozenW →
      stepInstrs mod oracle kLoop kCall fnRet lbls (Lyt.frozenGuard j) [] locs st = .trap) ∧
    (¬ (frozenRO = true ∧ j ∈ Lyt.frozenW) →
      stepInstrs mod oracle kLoop kCall fnRet lbls (Lyt.frozenGuard j) [] locs st = .normal [] locs st) := by
  unfold WasmLayout.frozenGuard
  by_cases hmem : Lyt.frozenW.contains j = true
  · have hjm : j ∈ Lyt.frozenW := List.contains_iff_mem.mp hmem
    simp only [hmem, ↓reduceIte, stepInstrs, stepInstr, hrel.frozenROVal]
    cases frozenRO with
    | false =>
      refine ⟨fun h => absurd h.1 (by decide), fun _ => ?_⟩
      simp [BlockType.results, valsMatchTypes]
    | true =>
      refine ⟨fun _ => ?_, fun h => absurd ⟨rfl, hjm⟩ h⟩
      simp [show ((1 : UInt32) != 0) = true by decide]
  · have hjm : j ∉ Lyt.frozenW := fun hm' => hmem (List.contains_iff_mem.mpr hm')
    simp only [hmem, Bool.false_eq_true, ↓reduceIte, stepInstrs]
    exact ⟨fun h => absurd h.2 hjm, fun _ => trivial⟩

/-- Updating a single word linear memory `tab.pos64 s` preserves `MemRel` and `LFrame`. -/
theorem updateWordMem_rel {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m m' : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    {s : L.TieredArray} (hs : tab.dom64 s = true)
    {len : UInt64} {mem' : MemInst}
    (hglen : st.globals[Lyt.gLen (tab.pos64 s)]? = some (.i64 len))
    (hmIdxLt : tab.pos64 s < st.mems.size)
    (harr' : Arr64Rel (m'.arr64 s) len mem')
    (hother64 : ∀ s', s' ≠ s → m'.arr64 s' = m.arr64 s')
    (hother8 : ∀ a, m'.arr8 a = m.arr8 a)
    (hotherG : ∀ g, m'.glob g = m.glob g)
    (gc : Nat)
    (hf : frozenRO = true → wordIdx tab s ∉ Lyt.frozenW) :
    let st' : Store := { st with mems := st.mems.set (tab.pos64 s) mem' hmIdxLt, growCount := gc }
    MemRel tab Lyt frozenRO m' st' ∧ LFrame tab Lyt frozenRO m m' st st' := by
  intro st'
  have ⟨hlo, hhi⟩ := tab.pos64_lt hs
  have hnb := hm.nbEq; have hnw := hm.nwEq
  constructor
  · refine ⟨by simp [st', hrel.memsSize], hrel.globsSize, hrel.statusVal, hrel.frozenROVal,
      hrel.errcodeTy, hrel.fuelTy, hrel.resTy,
      fun g hg => by rw [hotherG g]; exact hrel.globsRel g hg, ?_, ?_, ?_, hrel.extraGlobsTy,
      ⟨by obtain ⟨sm, hsm, hsw⟩ := hrel.trampWf.stackMem
          exact ⟨sm, by simp only [st']; rw [Array.getElem?_set_ne hmIdxLt (by simp [WasmLayout.memStack]; omega)]; exact hsm, hsw⟩,
       hrel.trampWf.trampGlobs, hrel.trampWf.tablesEq⟩⟩
    · intro a ha
      obtain ⟨l0, m0, hgl0, hm0, ha80⟩ := hrel.arr8Rel a ha
      have hne : tab.pos64 s ≠ Lyt.memByte (tab.pos8 a) :=
        Ne.symm (tab.pos8_ne_pos64 ha hs)
      refine ⟨l0, m0, hgl0, ?_, by rw [hother8 a]; exact ha80⟩
      simp only [st']; rw [Array.getElem?_set_ne hmIdxLt hne]; exact hm0
    · intro s' hs'
      by_cases heq : s' = s
      · subst heq
        refine ⟨len, mem', hglen, ?_, harr'⟩
        dsimp only [st']
        rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hmIdxLt), Array.getElem_set_self]
      · obtain ⟨l0, m0, hgl0, hm0, ha640⟩ := hrel.arr64Rel s' hs'
        have hne : tab.pos64 s ≠ tab.pos64 s' := tab.pos64_ne hs hs' (Ne.symm heq)
        refine ⟨l0, m0, hgl0, ?_, by rw [hother64 s' heq]; exact ha640⟩
        simp only [st']; rw [Array.getElem?_set_ne hmIdxLt hne]; exact hm0
    · obtain ⟨rmem, hrmem, hrr⟩ := hrel.romRel
      refine ⟨rmem, ?_, hrr⟩
      simp only [st']
      rw [Array.getElem?_set_ne hmIdxLt (by simp [WasmLayout.memRom]; omega)]
      exact hrmem
  · refine ⟨fun _ _ => rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨?_, ?_, ?_⟩, fun hfro => ⟨?_, ?_⟩⟩
    · simp only [st']; rw [Array.getElem?_set_ne hmIdxLt (by simp [WasmLayout.memRom]; omega)]
    · simp only [st']; rw [Array.getElem?_set_ne hmIdxLt (by simp [WasmLayout.memSol]; omega)]
    · simp only [st']; rw [Array.getElem?_set_ne hmIdxLt (by simp [WasmLayout.memBuf]; omega)]
    · intro j hj
      have hne : tab.pos64 s ≠ Lyt.memWord j := by
        intro heq
        have hjeq : j = wordIdx tab s := by
          simp only [WasmLayout.memWord, wordIdx] at heq ⊢; omega
        subst hjeq; exact hf hfro hj
      simp only [st']; rw [Array.getElem?_set_ne hmIdxLt hne]
    · intro s' hs' hfw
      by_cases heq : s' = s
      · subst heq; exact absurd hfw (hf hfro)
      · exact hother64 s' heq

/-! ## Demand-grown multi-memory (`emitGrowToWord`) -/

private theorem stepInstr_if_empty_false (mod : Module) (oracle : GrowOracle) kLoop kCall
    (fnRet : Nat) (lbls : List Nat) (thn : List Instr) (stk : List Val)
    (locs : Array Val) (st : Store) :
    stepInstr mod oracle kLoop kCall fnRet lbls (.if_ .empty thn []) (.i32 0 :: stk) locs st =
      .normal stk locs st := rfl

private theorem stepInstr_if_empty_true (mod : Module) (oracle : GrowOracle) kLoop kCall
    (fnRet : Nat) (lbls : List Nat) (thn els : List Instr) (stk : List Val)
    (locs : Array Val) (st : Store) :
    stepInstr mod oracle kLoop kCall fnRet lbls (.if_ .empty thn els) (.i32 1 :: stk) locs st =
      match stepInstrs mod oracle kLoop kCall fnRet (0 :: lbls) thn [] locs st with
      | .normal [] locs' st' => .normal stk locs' st'
      | .normal (_ :: _) _ _ => .trap
      | .br 0 [] locs' st' => .normal stk locs' st'
      | .br 0 (_ :: _) _ _ => .trap
      | .br (d + 1) vals locs' st' => .br d vals locs' st'
      | .ret vals st' => .ret vals st'
      | .trap => .trap
      | .exhausted => .exhausted := by
  simp only [stepInstr, show ((1 : UInt32) != 0) = true by decide, ↓reduceIte, BlockType.results,
    List.length_nil]
  cases stepInstrs mod oracle kLoop kCall fnRet (0 :: lbls) thn [] locs st with
  | normal inner locs' st' => cases inner <;> rfl
  | br d vals locs' st' =>
    cases d with
    | zero => cases vals <;> rfl
    | succ d => rfl
  | ret vals st' => rfl
  | trap => rfl
  | exhausted => rfl

private theorem u64_sub_ofNat_toNat_of_le {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    (UInt64.ofNat a - UInt64.ofNat b).toNat = a - b := by
  have hle : UInt64.ofNat b ≤ UInt64.ofNat a := by
    rw [UInt64.le_iff_toNat_le, u64_ofNat_toNat_of_lt (by omega), u64_ofNat_toNat_of_lt ha]
    exact hba
  rw [UInt64.toNat_sub_of_le _ _ hle, u64_ofNat_toNat_of_lt ha, u64_ofNat_toNat_of_lt (by omega)]

/-- Soundness of `emitGrowToWord` (`memory64`) for ALL non-deterministic `GrowOracle`s. -/
theorem stepInstrs_emitGrowToWord (mod : Module) (oracle : GrowOracle) kLoop kCall fnRet lbls
    (memIdx wordIdxLoc curLoc needLoc wantLoc : Nat)
    (arr : Array L.Word) (len idx : UInt64) (mem : MemInst) (locs : Array Val) (st : Store)
    (hmem : st.mems[memIdx]? = some mem) (harr : Arr64Rel arr len mem)
    (hword : locs[wordIdxLoc]? = some (.i64 idx))
    (hcur : locs[curLoc]? = some (.i64 (UInt64.ofNat mem.pages)))
    (hneed : ∃ v, locs[needLoc]? = some (.i64 v))
    (hwant : ∃ v, locs[wantLoc]? = some (.i64 v))
    (_hNW : needLoc ≠ wordIdxLoc) (hNC : needLoc ≠ curLoc)
    (_hWW : wantLoc ≠ wordIdxLoc) (hWC : wantLoc ≠ curLoc) (hWN : wantLoc ≠ needLoc)
    (hidxLt : idx.toNat < capWords) (hge : mem.pages * 8192 ≤ idx.toNat) :
    stepInstrs mod oracle kLoop kCall fnRet lbls
      (WasmLayout.emitGrowToWord memIdx wordIdxLoc curLoc needLoc wantLoc) [] locs st = .trap ∨
    ∃ locs' mem' gc',
      let hmLt : memIdx < st.mems.size := (Array.getElem?_eq_some_iff.mp hmem).1
      let st' : Store := { st with mems := st.mems.set memIdx mem' hmLt, growCount := gc' }
      stepInstrs mod oracle kLoop kCall fnRet lbls
        (WasmLayout.emitGrowToWord memIdx wordIdxLoc curLoc needLoc wantLoc) [] locs st =
          .normal [] locs' st' ∧
      Arr64Rel arr len mem' ∧
      idx.toNat < mem'.pages * 8192 ∧
      (∀ k, k ≠ needLoc → k ≠ wantLoc → locs'[k]? = locs[k]?) := by
  have ⟨hmLt, hmemGet⟩ := Array.getElem?_eq_some_iff.mp hmem
  have hcapP : capPages = 262144 := rfl
  have hcapW : capWords = 2 ^ 31 := rfl
  let need : Nat := idx.toNat / 8192 + 1
  have hneed_lt : need ≤ capPages := by omega
  have hcur_lt_need : mem.pages < need := by omega
  have hidx_lt_need : idx.toNat < need * 8192 := by omega
  -- Split emitGrowToWord into 5 sub-lists
  let p1 : List Instr := [.local_get wordIdxLoc, .i64_const 13, .i64_shr_u,
    .i64_const 1, .i64_add, .local_set needLoc]
  let p2 : List Instr := [.local_get curLoc, .local_get curLoc, .i64_const 256, .i64_lt_u,
    .if_ (.val .i64) [.local_get curLoc] [.i64_const 256], .i64_add, .local_set wantLoc]
  let p3 : List Instr := [.local_get wantLoc, .i64_const (UInt64.ofNat capPages), .i64_gt_u,
    .if_ .empty [.i64_const (UInt64.ofNat capPages), .local_set wantLoc] []]
  let p4 : List Instr := [.local_get wantLoc, .local_get needLoc, .i64_lt_u,
    .if_ .empty [.local_get needLoc, .local_set wantLoc] []]
  let p5 : List Instr := [
    .local_get wantLoc, .local_get curLoc, .i64_sub, .memory_grow memIdx,
    .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
    .if_ .empty [
      .local_get needLoc, .local_get curLoc, .i64_sub, .memory_grow memIdx,
      .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq, .if_ .empty [.unreachable] []
    ] []]
  have hsplit : WasmLayout.emitGrowToWord memIdx wordIdxLoc curLoc needLoc wantLoc =
      p1 ++ (p2 ++ (p3 ++ (p4 ++ p5))) := rfl
  rw [hsplit]
  -- Step 1: set needLoc := need
  obtain ⟨vn0, hneed0⟩ := hneed
  have ⟨hnLt, hneedGet⟩ := Array.getElem?_eq_some_iff.mp hneed0
  have hneedVal : (idx >>> 13) + 1 = UInt64.ofNat need := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, u64_shr13, show (1 : UInt64).toNat = 1 by decide,
        Nat.mod_eq_of_lt (by omega), u64_ofNat_toNat_of_lt (by omega)]
  let locs1 := locs.set needLoc (.i64 (UInt64.ofNat need)) hnLt
  have hp1 : stepInstrs mod oracle kLoop kCall fnRet lbls p1 [] locs st = .normal [] locs1 st := by
    simp only [p1, stepInstrs, stepInstr, hword, hneedVal, hnLt, ↓reduceDIte, hneedGet,
      Val.ty, beq_self_eq_true, ↓reduceIte, locs1]
  rw [stepInstrs_append, hp1]; dsimp only []
  have hcur1 : locs1[curLoc]? = some (.i64 (UInt64.ofNat mem.pages)) := by
    rw [Array.getElem?_set_ne hnLt hNC]; exact hcur
  have hneed1 : locs1[needLoc]? = some (.i64 (UInt64.ofNat need)) := by
    rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hnLt), Array.getElem_set_self]
  obtain ⟨vw0, hwant0⟩ := hwant
  have hwant1 : locs1[wantLoc]? = some (.i64 vw0) := by
    rw [Array.getElem?_set_ne hnLt (Ne.symm hWN)]; exact hwant0
  have ⟨hwLt1, hwantGet1⟩ := Array.getElem?_eq_some_iff.mp hwant1
  -- Step 2: set wantLoc := cur + min cur 256
  have hpagesLe : mem.pages ≤ capPages := harr.pagesLe
  have hpagesLt : mem.pages < 2 ^ 64 := by omega
  let want1 : Nat := mem.pages + (if mem.pages < 256 then mem.pages else 256)
  have hwant1_lt : want1 < 2 ^ 64 := by
    dsimp only [want1]; split <;> omega
  have hcur256 : decide (UInt64.ofNat mem.pages < 256) = decide (mem.pages < 256) := by
    simp only [UInt64.lt_iff_toNat_lt, u64_ofNat_toNat_of_lt hpagesLt,
      show (256 : UInt64).toNat = 256 by decide]
  have hadd1_lo : mem.pages < 256 →
      UInt64.ofNat mem.pages + UInt64.ofNat mem.pages = UInt64.ofNat want1 := by
    intro h256
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, u64_ofNat_toNat_of_lt hpagesLt, u64_ofNat_toNat_of_lt hwant1_lt]
    simp only [want1, h256, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)
  have hadd1_hi : ¬ mem.pages < 256 →
      UInt64.ofNat mem.pages + 256 = UInt64.ofNat want1 := by
    intro h256
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, u64_ofNat_toNat_of_lt hpagesLt, u64_ofNat_toNat_of_lt hwant1_lt,
        show (256 : UInt64).toNat = 256 by decide]
    simp only [want1, h256, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)
  let locs2 := locs1.set wantLoc (.i64 (UInt64.ofNat want1)) hwLt1
  have hp2 : stepInstrs mod oracle kLoop kCall fnRet lbls p2 [] locs1 st = .normal [] locs2 st := by
    simp only [p2, stepInstrs, stepInstr, hcur1, hcur256]
    by_cases h256 : mem.pages < 256
    · simp only [h256, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
        ↓reduceIte, BlockType.results, List.length_singleton, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, valsMatchTypes, Val.ty,
        beq_self_eq_true, Bool.and_self, hadd1_lo h256, hwLt1, ↓reduceDIte, hwantGet1, locs2]
    · simp only [h256, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, BlockType.results, List.length_singleton, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, valsMatchTypes, Val.ty,
        beq_self_eq_true, Bool.and_self, hadd1_hi h256, hwLt1, ↓reduceDIte, hwantGet1, locs2]
  rw [stepInstrs_append, hp2]; dsimp only []
  have hcur2 : locs2[curLoc]? = some (.i64 (UInt64.ofNat mem.pages)) := by
    rw [Array.getElem?_set_ne hwLt1 hWC]; exact hcur1
  have hneed2 : locs2[needLoc]? = some (.i64 (UInt64.ofNat need)) := by
    rw [Array.getElem?_set_ne hwLt1 hWN]; exact hneed1
  have hwant2 : locs2[wantLoc]? = some (.i64 (UInt64.ofNat want1)) := by
    rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hwLt1), Array.getElem_set_self]
  -- Step 3: clamp want2 = min want1 capPages
  let want2 : Nat := if capPages < want1 then capPages else want1
  have hwant2_le : want2 ≤ capPages := by dsimp only [want2]; split <;> omega
  have hcapP_lt : capPages < 2 ^ 64 := by omega
  have hgtCap : decide (UInt64.ofNat capPages < UInt64.ofNat want1) = decide (capPages < want1) := by
    simp only [UInt64.lt_iff_toNat_lt, u64_ofNat_toNat_of_lt hcapP_lt,
      u64_ofNat_toNat_of_lt hwant1_lt]
  have hp3 : ∃ locs3,
      stepInstrs mod oracle kLoop kCall fnRet lbls p3 [] locs2 st = .normal [] locs3 st ∧
      locs3[curLoc]? = some (.i64 (UInt64.ofNat mem.pages)) ∧
      locs3[needLoc]? = some (.i64 (UInt64.ofNat need)) ∧
      locs3[wantLoc]? = some (.i64 (UInt64.ofNat want2)) ∧
      (∀ k, k ≠ needLoc → k ≠ wantLoc → locs3[k]? = locs[k]?) := by
    simp only [p3, stepInstrs, stepInstr, hwant2, hgtCap]
    by_cases hgt : capPages < want1
    · have ⟨hwLt2, hwantGet2⟩ := Array.getElem?_eq_some_iff.mp hwant2
      refine ⟨locs2.set wantLoc (.i64 (UInt64.ofNat capPages)) hwLt2, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hgt, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
          ↓reduceIte, hwLt2, ↓reduceDIte, hwantGet2, Val.ty, beq_self_eq_true,
          BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
          Bool.and_true, List.nil_append]
      · rw [Array.getElem?_set_ne hwLt2 hWC]; exact hcur2
      · rw [Array.getElem?_set_ne hwLt2 hWN]; exact hneed2
      · simp only [want2, hgt, ↓reduceIte]
        rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hwLt2), Array.getElem_set_self]
      · intro k hkN hkW
        rw [Array.getElem?_set_ne hwLt2 (Ne.symm hkW), Array.getElem?_set_ne hwLt1 (Ne.symm hkW),
            Array.getElem?_set_ne hnLt (Ne.symm hkN)]
    · refine ⟨locs2, ?_, hcur2, hneed2, ?_, ?_⟩
      · simp only [hgt, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
          beq_self_eq_true, Bool.and_true, List.nil_append]
      · simpa only [want2, hgt, ↓reduceIte] using hwant2
      · intro k hkN hkW
        rw [Array.getElem?_set_ne hwLt1 (Ne.symm hkW), Array.getElem?_set_ne hnLt (Ne.symm hkN)]
  obtain ⟨locs3, hp3_eq, hcur3, hneed3, hwant3, hkeep3⟩ := hp3
  rw [stepInstrs_append, hp3_eq]; dsimp only []
  -- Step 4: raise want3 = max want2 need
  let want3 : Nat := if want2 < need then need else want2
  have hwant3_ge : need ≤ want3 := by dsimp only [want3]; split <;> omega
  have hwant3_le : want3 ≤ capPages := by dsimp only [want3]; split <;> omega
  have hwant2_lt64 : want2 < 2 ^ 64 := by omega
  have hneed_lt64 : need < 2 ^ 64 := by omega
  have hltNeed : decide (UInt64.ofNat want2 < UInt64.ofNat need) = decide (want2 < need) := by
    simp only [UInt64.lt_iff_toNat_lt, u64_ofNat_toNat_of_lt hwant2_lt64,
      u64_ofNat_toNat_of_lt hneed_lt64]
  have hp4 : ∃ locs4,
      stepInstrs mod oracle kLoop kCall fnRet lbls p4 [] locs3 st = .normal [] locs4 st ∧
      locs4[curLoc]? = some (.i64 (UInt64.ofNat mem.pages)) ∧
      locs4[needLoc]? = some (.i64 (UInt64.ofNat need)) ∧
      locs4[wantLoc]? = some (.i64 (UInt64.ofNat want3)) ∧
      (∀ k, k ≠ needLoc → k ≠ wantLoc → locs4[k]? = locs[k]?) := by
    simp only [p4, stepInstrs, stepInstr, hwant3, hneed3, hltNeed]
    by_cases hlt : want2 < need
    · have ⟨hwLt3, hwantGet3⟩ := Array.getElem?_eq_some_iff.mp hwant3
      refine ⟨locs3.set wantLoc (.i64 (UInt64.ofNat need)) hwLt3, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hlt, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
          ↓reduceIte, hwLt3, ↓reduceDIte, hwantGet3, Val.ty, beq_self_eq_true,
          BlockType.results, List.length_nil, List.reverse_nil,
          valsMatchTypes, Bool.and_true, List.nil_append]
      · rw [Array.getElem?_set_ne hwLt3 hWC]; exact hcur3
      · rw [Array.getElem?_set_ne hwLt3 hWN]; exact hneed3
      · simp only [want3, hlt, ↓reduceIte]
        rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hwLt3), Array.getElem_set_self]
      · intro k hkN hkW
        rw [Array.getElem?_set_ne hwLt3 (Ne.symm hkW)]; exact hkeep3 k hkN hkW
    · refine ⟨locs3, ?_, hcur3, hneed3, ?_, hkeep3⟩
      · simp only [hlt, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
          beq_self_eq_true, Bool.and_true, List.nil_append]
      · simpa only [want3, hlt, ↓reduceIte] using hwant3
  obtain ⟨locs4, hp4_eq, hcur4, hneed4, hwant4, hkeep4⟩ := hp4
  rw [stepInstrs_append, hp4_eq]; dsimp only []
  -- Step 5: amortized memory.grow, fallback minimal memory.grow, else trap
  have hpages_ne_ff : (UInt64.ofNat mem.pages == 0xFFFFFFFFFFFFFFFF) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg UInt64.toNat heq
    rw [u64_ofNat_toNat_of_lt (by omega),
      show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 18446744073709551615 by decide] at this
    omega
  have hd1 : (UInt64.ofNat want3 - UInt64.ofNat mem.pages).toNat = want3 - mem.pages :=
    u64_sub_ofNat_toNat_of_le (by omega) (by omega)
  have hd2 : (UInt64.ofNat need - UInt64.ofNat mem.pages).toNat = need - mem.pages :=
    u64_sub_ofNat_toNat_of_le (by omega) (by omega)
  have hlim : mem.max.getD maxPages64 = capPages := by rw [harr.maxEq]; rfl
  have hmaxP64 : maxPages64 = 2 ^ 48 := rfl
  simp only [p5, stepInstrs, stepInstr, hwant4, hcur4, hmLt, ↓reduceDIte, hmemGet, harr.is64,
    memAddrNat, maxPagesOf, ↓reduceIte, hd1, hlim]
  have hok1_b : decide (mem.pages + (want3 - mem.pages) ≤ maxPages64) = true ∧
      decide (mem.pages + (want3 - mem.pages) ≤ capPages) = true := by
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  simp only [hok1_b.1, hok1_b.2, Bool.and_true]
  cases ho1 : oracle st.growCount memIdx (want3 - mem.pages) with
  | true =>
    let mem1 : MemInst := { mem with
      pages := mem.pages + (want3 - mem.pages)
      data := mem.data ++ Array.replicate ((want3 - mem.pages) * pageSize) 0 }
    right
    refine ⟨locs4, mem1, st.growCount + 1, ?_, ?_, ?_, hkeep4⟩
    · simp only [↓reduceIte, hpages_ne_ff, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
        BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes, beq_self_eq_true,
        Bool.and_true, List.nil_append, mem1, harr.is64]
    · exact Arr64Rel.grow harr (want3 - mem.pages) (by omega)
    · dsimp only [mem1]
      have h1 : mem.pages + (want3 - mem.pages) = want3 :=
        Nat.add_sub_of_le (Nat.le_trans (Nat.le_of_lt hcur_lt_need) hwant3_ge)
      rw [h1]
      exact Nat.lt_of_lt_of_le hidx_lt_need (Nat.mul_le_mul_right 8192 hwant3_ge)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, boolToI32_true,
      show ((1 : UInt32) != 0) = true by decide, hneed4, hcur4, hmLt, ↓reduceDIte, hmemGet,
      harr.is64, hd2, hlim]
    have hok2_b : decide (mem.pages + (need - mem.pages) ≤ maxPages64) = true ∧
        decide (mem.pages + (need - mem.pages) ≤ capPages) = true := by
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
    simp only [hok2_b.1, hok2_b.2, Bool.and_true]
    cases ho2 : oracle (st.growCount + 1) memIdx (need - mem.pages) with
    | true =>
      let mem2 : MemInst := { mem with
        pages := mem.pages + (need - mem.pages)
        data := mem.data ++ Array.replicate ((need - mem.pages) * pageSize) 0 }
      right
      refine ⟨locs4, mem2, st.growCount + 1 + 1, ?_, ?_, ?_, hkeep4⟩
      · simp only [↓reduceIte, hpages_ne_ff, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
          BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes, beq_self_eq_true,
          Bool.and_true, List.nil_append, mem2, harr.is64]
      · exact Arr64Rel.grow harr (need - mem.pages) (by omega)
      · dsimp only [mem2]
        rw [Nat.add_sub_of_le (Nat.le_of_lt hcur_lt_need)]
        exact hidx_lt_need
    | false =>
      left
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, boolToI32_true,
        show ((1 : UInt32) != 0) = true by decide]

/-! ## Word array helpers (`fnLd64`, `fnSt64`, `fnLd32`, `fnSt32`, `fnLd32h`) -/

theorem evalCall_fnLd64 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {s : L.TieredArray} (hs : tab.dom64 s = true) (idx : UInt64) :
    evalCall mod oracle fuel (Lyt.fnLd64 (wordIdx tab s)) [.i64 idx] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnLd64 (wordIdx tab s)) [.i64 idx] st = .trap ∨
    ∃ (h : idx.toNat < (m.arr64 s).size),
      evalCall mod oracle fuel (Lyt.fnLd64 (wordIdx tab s)) [.i64 idx] st =
        .ok [.i64 (m.arr64 s)[idx.toNat]] st := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have hj : wordIdx tab s < Lyt.nw := wordIdx_lt hm hs
    have hmw : Lyt.memWord (wordIdx tab s) = tab.pos64 s := memWord_wordIdx hm hs
    obtain ⟨len, mem, hglen, hmem, ha64⟩ := hrel.arr64Rel s hs
    have hlen64 : len.toNat = (m.arr64 s).size := by
      have := ha64.lenLt; have hcap : capWords = 2 ^ 31 := rfl
      rw [ha64.lenEq, u64_ofNat_toNat_of_lt (by omega)]
    simp only [evalCall, mod_fnLd64 hm hj, hm.typesEq, WasmLayout.mkFnLd64, hmw,
      typeSection_tyI64ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero, hglen]
    by_cases hlt : idx.toNat < (m.arr64 s).size
    · have hge : ¬ (len ≤ idx) := by intro h; have := UInt64.le_iff_toNat_le.mp h; omega
      have hshl13 := u64_shl13_pages ha64.pagesLe
      simp only [hge, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
        beq_self_eq_true, Bool.and_true, List.nil_append, toArray_getElem?_zero, hmem, ha64.is64]
      by_cases htail : mem.pages * 8192 ≤ idx.toNat
      · have hgeP : UInt64.ofNat mem.pages <<< 13 ≤ idx := by
          rw [UInt64.le_iff_toNat_le, hshl13]; exact htail
        have hz : (m.arr64 s)[idx.toNat] = 0 := ha64.zeroTail idx.toNat hlt htail
        right; right; refine ⟨hlt, ?_⟩
        rw [hz]
        simp only [hgeP, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
          ↓reduceIte, popN, List.length_singleton, Nat.le_refl, List.take_succ_cons, List.take_zero,
          List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil,
          List.nil_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]
      · have hngeP : ¬ (UInt64.ofNat mem.pages <<< 13 ≤ idx) := by
          intro h; have := UInt64.le_iff_toNat_le.mp h; omega
        have hidxCap : idx.toNat < capWords := Nat.lt_of_lt_of_le hlt ha64.lenLt
        have hread : readU64LE mem.data ((idx <<< 3).toNat + 0) =
            some (m.arr64 s)[idx.toNat] := by
          rw [Nat.add_zero, u64_shl3 hidxCap]
          exact ha64.inMem idx.toNat hlt (Nat.lt_of_not_ge htail)
        right; right; refine ⟨hlt, ?_⟩
        simp only [hngeP, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, List.length_nil, List.reverse_nil, valsMatchTypes, beq_self_eq_true,
          Bool.and_self, List.nil_append, toArray_getElem?_zero, hmem, ha64.is64, memAddrNat, hread,
          List.length_singleton, List.reverse_cons, Val.ty]
    · have hge : len ≤ idx := by rw [UInt64.le_iff_toNat_le, hlen64]; omega
      right; left
      simp only [hge, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
        ↓reduceIte]

private theorem arr64Rel_set64_write {arr : Array L.Word} {len idx val : UInt64} {mem : MemInst}
    (ha64 : Arr64Rel arr len mem) (hlt : idx.toNat < arr.size) (hinMem : idx.toNat < mem.pages * 8192) :
    ∃ data', writeU64LE mem.data ((idx <<< 3).toNat + 0) val = some data' ∧
      Arr64Rel (arr.set! idx.toNat val) len { mem with data := data' } := by
  have hidxCap : idx.toNat < capWords := Nat.lt_of_lt_of_le hlt ha64.lenLt
  have haddr : (idx <<< 3).toNat + 0 = 8 * idx.toNat := by
    rw [Nat.add_zero, u64_shl3 hidxCap]
  have hfit8 : 8 * idx.toNat + 8 ≤ mem.data.size := by
    rw [ha64.memWf.1]; simp only [pageSize]; omega
  obtain ⟨data', hw, hsz, hsame, hout⟩ := readU64LE_writeU64LE_same (v := val) hfit8
  rw [← haddr] at hw
  refine ⟨data', hw, ?_⟩
  have hset : arr.set! idx.toNat val = arr.set idx.toNat val hlt := by
    simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hlt]
  rw [hset]
  refine ⟨⟨by dsimp; rw [hsz]; exact ha64.memWf.1, ha64.memWf.2.1, ha64.memWf.2.2⟩,
    ha64.is64, ha64.maxEq, ha64.pagesLe, by rw [Array.size_set]; exact ha64.lenLt,
    by rw [Array.size_set]; exact ha64.lenEq, ?_, ?_⟩
  · intro i hi hip
    dsimp only at hip
    have hi' : i < arr.size := by rwa [Array.size_set] at hi
    by_cases hii : i = idx.toNat
    · subst hii; simp only [Array.getElem_set_self]; exact hsame
    · rw [Array.getElem_set_ne hlt hi' (Ne.symm hii)]
      have h8i : 8 * i + 8 ≤ mem.data.size := by
        rw [ha64.memWf.1]; simp only [pageSize]; omega
      rw [← ha64.inMem i hi' hip]
      apply readU64LE_congr (by rw [hsz]; exact h8i) h8i
      intro k hk
      exact hout (8 * i + k) (by omega) (by omega)
  · intro i hi hip
    dsimp only at hip
    have hi' : i < arr.size := by rwa [Array.size_set] at hi
    have hne : idx.toNat ≠ i := by omega
    rw [Array.getElem_set_ne hlt hi' hne]
    exact ha64.zeroTail i hi' hip

theorem evalCall_fnSt64 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {s : L.TieredArray} (hs : tab.dom64 s = true) (idx val : UInt64) :
    evalCall mod oracle fuel (Lyt.fnSt64 (wordIdx tab s)) [.i64 idx, .i64 val] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnSt64 (wordIdx tab s)) [.i64 idx, .i64 val] st = .trap ∨
    ∃ st', evalCall mod oracle fuel (Lyt.fnSt64 (wordIdx tab s)) [.i64 idx, .i64 val] st = .ok [] st' ∧
      idx.toNat < (m.arr64 s).size ∧
      (frozenRO = true → wordIdx tab s ∉ Lyt.frozenW) ∧
      MemRel tab Lyt frozenRO (m.set64 s idx val) st' ∧
      LFrame tab Lyt frozenRO m (m.set64 s idx val) st st' ∧
      st'.globals = st.globals := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have hj : wordIdx tab s < Lyt.nw := wordIdx_lt hm hs
    have hmw : Lyt.memWord (wordIdx tab s) = tab.pos64 s := memWord_wordIdx hm hs
    have hmaxp : 2 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    obtain ⟨len, mem, hglen, hmem, ha64⟩ := hrel.arr64Rel s hs
    have hlen64 : len.toNat = (m.arr64 s).size := by
      have := ha64.lenLt; have hcap : capWords = 2 ^ 31 := rfl
      rw [ha64.lenEq, u64_ofNat_toNat_of_lt (by omega)]
    simp only [evalCall, mod_fnSt64 hm hj, hm.typesEq, WasmLayout.mkFnSt64, hmw,
      typeSection_tyVoid Lyt hmaxp, List.replicate_succ, List.replicate_zero,
      valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, ValType.defaultVal]
    rw [stepInstrs_append]
    by_cases hfro : frozenRO = true ∧ wordIdx tab s ∈ Lyt.frozenW
    · rw [(stepInstrs_frozenGuard hrel oracle _ _ _ _ (wordIdx tab s) _).1 hfro]
      exact Or.inr (Or.inl rfl)
    · have hf : frozenRO = true → wordIdx tab s ∉ Lyt.frozenW := fun h1 h2 => hfro ⟨h1, h2⟩
      rw [(stepInstrs_frozenGuard hrel oracle _ _ _ _ (wordIdx tab s) _).2 hfro]
      dsimp only []; simp only [List.length_nil]
      let kL := evalLoop mod oracle fuel
      let kC := evalCall mod oracle fuel
      let locs0 : Array Val := #[.i64 idx, .i64 val, .i64 0, .i64 0, .i64 0]
      let pChk : List Instr :=
        [.local_get 0, .global_get (Lyt.gLen (tab.pos64 s)), .i64_ge_u, .if_ .empty [.unreachable] []]
      let pGrow : List Instr :=
        [.memory_size (tab.pos64 s), .local_tee 2, .i64_const 13, .i64_shl,
         .local_get 0, .i64_le_u,
         .if_ .empty (.local_get 1 :: .i64_eqz :: .if_ .empty [.ret] [] ::
           WasmLayout.emitGrowToWord (tab.pos64 s) 0 2 3 4) []]
      let pStore : List Instr :=
        [.local_get 0, .i64_const 3, .i64_shl, .local_get 1,
         .i64_store { align := 3, memIdx := tab.pos64 s, offset := 0 }]
      have hbody : ([.local_get 0, .global_get (Lyt.gLen (tab.pos64 s)), .i64_ge_u,
          .if_ .empty [.unreachable] [],
          .memory_size (tab.pos64 s), .local_tee 2, .i64_const 13, .i64_shl,
          .local_get 0, .i64_le_u,
          .if_ .empty (.local_get 1 :: .i64_eqz :: .if_ .empty [.ret] [] ::
            WasmLayout.emitGrowToWord (tab.pos64 s) 0 2 3 4) [],
          .local_get 0, .i64_const 3, .i64_shl, .local_get 1,
          .i64_store { align := 3, memIdx := tab.pos64 s, offset := 0 }] : List Instr) =
          pChk ++ (pGrow ++ pStore) := rfl
      rw [hbody, stepInstrs_append]
      by_cases hlt : idx.toNat < (m.arr64 s).size
      · have hge : ¬ (len ≤ idx) := by intro h; have := UInt64.le_iff_toNat_le.mp h; omega
        have hpChk : stepInstrs mod oracle kL kC 0 [0] pChk [] locs0 st = .normal [] locs0 st := by
          dsimp only [pChk]
          rw [stepInstrs_cons]; simp only [stepInstr, locs0, toArray_getElem?_zero]
          rw [stepInstrs_cons]; simp only [stepInstr, hglen]
          rw [stepInstrs_cons]; simp only [stepInstr, hge, decide_false, boolToI32_false]
          rw [stepInstrs_cons, stepInstr_if_empty_false]; rfl
        rw [hpChk]; dsimp only []; rw [stepInstrs_append]
        have hshl13 := u64_shl13_pages ha64.pagesLe
        have ⟨hmIdxLt, hmemGet⟩ := Array.getElem?_eq_some_iff.mp hmem
        let locs1 : Array Val := #[.i64 idx, .i64 val, .i64 (UInt64.ofNat mem.pages), .i64 0, .i64 0]
        by_cases htail : mem.pages * 8192 ≤ idx.toNat
        · have hleP : UInt64.ofNat mem.pages <<< 13 ≤ idx := by
            rw [UInt64.le_iff_toNat_le, hshl13]; exact htail
          have hpGrow_pre : stepInstrs mod oracle kL kC 0 [0] pGrow [] locs0 st =
              match stepInstrs mod oracle kL kC 0 [0, 0]
                  ([.local_get 1, .i64_eqz, .if_ .empty [.ret] []] ++
                    WasmLayout.emitGrowToWord (tab.pos64 s) 0 2 3 4) [] locs1 st with
              | .normal [] locs' st' => .normal [] locs' st'
              | .normal (_ :: _) _ _ => .trap
              | .br 0 [] locs' st' => .normal [] locs' st'
              | .br 0 (_ :: _) _ _ => .trap
              | .br (d + 1) vals locs' st' => .br d vals locs' st'
              | .ret vals st' => .ret vals st'
              | .trap => .trap
              | .exhausted => .exhausted := by
            dsimp only [pGrow]
            rw [stepInstrs_cons]; simp only [stepInstr, hmem, ha64.is64, ↓reduceIte]
            rw [stepInstrs_cons]; simp only [stepInstr, locs0, toArray_getElem_zero,
              toArray_getElem_succ, toArray_set_eq, List.set_cons_zero, List.set_cons_succ,
              List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
              ↓reduceDIte, Val.ty, beq_self_eq_true, ↓reduceIte]
            rw [stepInstrs_cons]; simp only [stepInstr]
            rw [stepInstrs_cons]; simp only [stepInstr]
            rw [stepInstrs_cons]; simp only [stepInstr, toArray_getElem?_zero]
            rw [stepInstrs_cons]; simp only [stepInstr, hleP, decide_true, boolToI32_true]
            rw [stepInstrs_cons, stepInstr_if_empty_true]
            simp only [List.cons_append, List.nil_append]
            cases stepInstrs mod oracle kL kC 0 [0, 0]
              (.local_get 1 :: .i64_eqz :: .if_ .empty [.ret] [] ::
                WasmLayout.emitGrowToWord (tab.pos64 s) 0 2 3 4) [] locs1 st with
            | normal inner _ _ => cases inner <;> rfl
            | br d vals _ _ => cases d with | zero => cases vals <;> rfl | succ d => rfl
            | ret _ _ => rfl | trap => rfl | exhausted => rfl
          rw [hpGrow_pre, stepInstrs_append]
          by_cases hval0 : val = 0
          · subst hval0
            have hltW : idx.toNat < (m.words s).size := hlt
            have hzt : (m.words s)[idx.toNat]'hltW = 0 := ha64.zeroTail idx.toNat hlt htail
            have hsameArr : (m.set64 s idx 0).arr64 s = m.arr64 s := by
              simp only [L.Mem.set64, L.Mem.arr64, ↓reduceIte, Array.set!_eq_setIfInBounds,
                Array.setIfInBounds, hltW, ↓reduceDIte]
              apply Array.ext (by simp)
              intro i hi1 hi2
              by_cases hii : i = idx.toNat
              · subst hii; simp [hzt]
              · rw [Array.getElem_set_ne hltW hi2 (Ne.symm hii)]
            have hrel' : MemRel tab Lyt frozenRO (m.set64 s idx 0) st := by
              refine ⟨hrel.memsSize, hrel.globsSize, hrel.statusVal, hrel.frozenROVal,
                hrel.errcodeTy, hrel.fuelTy, hrel.resTy, hrel.globsRel, hrel.arr8Rel, ?_,
                hrel.romRel, hrel.extraGlobsTy, hrel.trampWf⟩
              intro s' hs'
              by_cases heq : s' = s
              · subst heq; rw [hsameArr]; exact hrel.arr64Rel s' hs'
              · simpa [L.Mem.set64, L.Mem.arr64, heq] using hrel.arr64Rel s' hs'
            have hfr' : LFrame tab Lyt frozenRO m (m.set64 s idx 0) st st := by
              refine ⟨fun _ _ => rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ => ⟨fun _ _ => rfl, ?_⟩⟩
              intro s' _ _
              by_cases heq : s' = s
              · subst heq; exact hsameArr
              · simp [L.Mem.set64, L.Mem.arr64, heq]
            have hret0 : stepInstrs mod oracle kL kC 0 [0, 0]
                [.local_get 1, .i64_eqz, .if_ .empty [.ret] []] [] locs1 st = .ret [] st := by
              rw [stepInstrs_cons]; simp only [stepInstr, locs1, toArray_getElem?_zero, toArray_getElem?_succ]
              rw [stepInstrs_cons]; simp only [stepInstr, beq_self_eq_true, boolToI32_true]
              rw [stepInstrs_cons, stepInstr_if_empty_true]; rfl
            right; right; refine ⟨st, ?_, hlt, hf, hrel', hfr', rfl⟩
            rw [hret0]; rfl
          · have hvalNe : (val == 0) = false := beq_false_of_ne hval0
            have hnz : stepInstrs mod oracle kL kC 0 [0, 0]
                [.local_get 1, .i64_eqz, .if_ .empty [.ret] []] [] locs1 st = .normal [] locs1 st := by
              rw [stepInstrs_cons]; simp only [stepInstr, locs1, toArray_getElem?_zero, toArray_getElem?_succ]
              rw [stepInstrs_cons]; simp only [stepInstr, hvalNe, boolToI32_false]
              rw [stepInstrs_cons, stepInstr_if_empty_false]; rfl
            rw [hnz]; dsimp only []
            have hidxCap : idx.toNat < capWords := Nat.lt_of_lt_of_le hlt ha64.lenLt
            rcases stepInstrs_emitGrowToWord mod oracle kL kC 0 [0, 0] (tab.pos64 s) 0 2 3 4
                (m.arr64 s) len idx mem locs1 st
                hmem ha64 rfl rfl ⟨0, rfl⟩ ⟨0, rfl⟩ (by decide) (by decide) (by decide) (by decide)
                (by decide) hidxCap htail with htrap | ⟨locs2, mem1, gc1, hgrowEq, ha64_1, hinMem1, hkeep1⟩
            · rw [htrap]; exact Or.inr (Or.inl rfl)
            · rw [hgrowEq]; dsimp only []
              let st1 : Store := { st with mems := st.mems.set (tab.pos64 s) mem1 hmIdxLt, growCount := gc1 }
              obtain ⟨data', hwrite', ha64_2⟩ := arr64Rel_set64_write ha64_1 hlt hinMem1
              have hmIdxLt1 : tab.pos64 s < st1.mems.size := by
                dsimp only [st1]; rw [Array.size_set]; exact hmIdxLt
              have hmemGet1 : st1.mems[tab.pos64 s]'hmIdxLt1 = mem1 := by
                dsimp only [st1]; simp
              have hsetMems : st1.mems.set (tab.pos64 s) { mem1 with data := data' } hmIdxLt1 =
                  st.mems.set (tab.pos64 s) { mem1 with data := data' } hmIdxLt := by
                dsimp only [st1]; exact Array.set_set ..
              have hloc0 : locs2[0]? = some (.i64 idx) := hkeep1 0 (by decide) (by decide)
              have hloc1 : locs2[1]? = some (.i64 val) := hkeep1 1 (by decide) (by decide)
              let mem2 : MemInst := { mem1 with data := data' }
              let st2 : Store := { st with mems := st.mems.set (tab.pos64 s) mem2 hmIdxLt, growCount := gc1 }
              have hrel_fr := updateWordMem_rel hm hrel hs hglen hmIdxLt
                (m' := m.set64 s idx val) (mem' := mem2)
                (by simpa [L.Mem.set64, L.Mem.arr64] using ha64_2)
                (fun s' hne => by simp [L.Mem.set64, L.Mem.arr64, hne])
                (fun _ => rfl) (fun _ => rfl) gc1 hf
              have hpStore : stepInstrs mod oracle kL kC 0 [0] pStore [] locs2 st1 = .normal [] locs2 st2 := by
                have haddr : memAddrNat mem1.is64 (.i64 (idx <<< 3)) = some (idx <<< 3).toNat := by
                  simp [memAddrNat, ha64_1.is64]
                simp only [pStore, stepInstrs, stepInstr, hloc0, hloc1, hmIdxLt1, ↓reduceDIte,
                  hmemGet1, haddr, hwrite', hsetMems, st2, mem2]
                rfl
              right; right; refine ⟨st2, ?_, hlt, hf, hrel_fr.1, hrel_fr.2, rfl⟩
              rw [hpStore]; rfl
        · have hnleP : ¬ (UInt64.ofNat mem.pages <<< 13 ≤ idx) := by
            intro h; have := UInt64.le_iff_toNat_le.mp h; omega
          have hinMem : idx.toNat < mem.pages * 8192 := Nat.lt_of_not_ge htail
          obtain ⟨data', hwrite', ha64_2⟩ := arr64Rel_set64_write ha64 hlt hinMem
          let mem2 : MemInst := { mem with data := data' }
          let st2 : Store := { st with mems := st.mems.set (tab.pos64 s) mem2 hmIdxLt, growCount := st.growCount }
          have hrel_fr := updateWordMem_rel hm hrel hs hglen hmIdxLt
            (m' := m.set64 s idx val) (mem' := mem2)
            (by simpa [L.Mem.set64, L.Mem.arr64] using ha64_2)
            (fun s' hne => by simp [L.Mem.set64, L.Mem.arr64, hne])
            (fun _ => rfl) (fun _ => rfl) st.growCount hf
          have hpGrow : stepInstrs mod oracle kL kC 0 [0] pGrow [] locs0 st = .normal [] locs1 st := by
            dsimp only [pGrow]
            rw [stepInstrs_cons]; simp only [stepInstr, hmem, ha64.is64, ↓reduceIte]
            rw [stepInstrs_cons]; simp only [stepInstr, locs0, toArray_getElem_zero,
              toArray_getElem_succ, toArray_set_eq, List.set_cons_zero, List.set_cons_succ,
              List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
              ↓reduceDIte, Val.ty, beq_self_eq_true, ↓reduceIte]
            rw [stepInstrs_cons]; simp only [stepInstr]
            rw [stepInstrs_cons]; simp only [stepInstr]
            rw [stepInstrs_cons]; simp only [stepInstr, toArray_getElem?_zero]
            rw [stepInstrs_cons]; simp only [stepInstr, hnleP, decide_false, boolToI32_false]
            rw [stepInstrs_cons, stepInstr_if_empty_false]; rfl
          have hpStore : stepInstrs mod oracle kL kC 0 [0] pStore [] locs1 st = .normal [] locs1 st2 := by
            simp only [pStore, stepInstrs, stepInstr, locs1, toArray_getElem?_zero,
              toArray_getElem?_succ, hmIdxLt, ↓reduceDIte, hmemGet, ha64.is64, memAddrNat,
              ↓reduceIte, hwrite', st2, mem2]
          right; right; refine ⟨st2, ?_, hlt, hf, hrel_fr.1, hrel_fr.2, rfl⟩
          rw [hpGrow]; dsimp only []; rw [hpStore]; rfl
      · have hge : len ≤ idx := by rw [UInt64.le_iff_toNat_le, hlen64]; omega
        have hpChk : stepInstrs mod oracle kL kC 0 [0] pChk [] locs0 st = .trap := by
          dsimp only [pChk]
          rw [stepInstrs_cons]; simp only [stepInstr, locs0, toArray_getElem?_zero]
          rw [stepInstrs_cons]; simp only [stepInstr, hglen]
          rw [stepInstrs_cons]; simp only [stepInstr, hge, decide_true, boolToI32_true]
          rw [stepInstrs_cons, stepInstr_if_empty_true]; rfl
        rw [hpChk]; exact Or.inr (Or.inl rfl)

theorem evalCall_fnLd32 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {s : L.TieredArray} (hs : tab.dom64 s = true) (idx : UInt64) :
    evalCall mod oracle fuel (Lyt.fnLd32 (wordIdx tab s)) [.i64 idx] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnLd32 (wordIdx tab s)) [.i64 idx] st = .trap ∨
    ∃ (h : (idx / 2).toNat < (m.arr64 s).size),
      evalCall mod oracle fuel (Lyt.fnLd32 (wordIdx tab s)) [.i64 idx] st =
        .ok [.i64 (L.half32 (m.arr64 s)[(idx / 2).toNat] idx)] st := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have hj : wordIdx tab s < Lyt.nw := wordIdx_lt hm hs
    have hmw : Lyt.memWord (wordIdx tab s) = tab.pos64 s := memWord_wordIdx hm hs
    obtain ⟨len, mem, hglen, hmem, ha64⟩ := hrel.arr64Rel s hs
    have hlen64 : len.toNat = (m.arr64 s).size := by
      have := ha64.lenLt; have hcap : capWords = 2 ^ 31 := rfl
      rw [ha64.lenEq, u64_ofNat_toNat_of_lt (by omega)]
    have hshr1 : (idx >>> 1).toNat = (idx / 2).toNat := by rw [u64_shr1, u64_div2_toNat]
    simp only [evalCall, mod_fnLd32 hm hj, hm.typesEq, WasmLayout.mkFnLd32, hmw,
      typeSection_tyI64ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.replicate_succ, List.replicate_zero, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, ValType.defaultVal,
      stepInstrs, stepInstr, toArray_getElem?_zero, toArray_getElem_zero, toArray_getElem_succ,
      toArray_set_eq, List.set_cons_zero, List.set_cons_succ, List.size_toArray, List.length_cons,
      List.length_nil, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, hglen]
    by_cases hlt : (idx / 2).toNat < (m.arr64 s).size
    · have hge : ¬ (len ≤ idx >>> 1) := by
        intro h; have := UInt64.le_iff_toNat_le.mp h; omega
      have hshl13 := u64_shl13_pages ha64.pagesLe
      simp only [hge, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
        beq_self_eq_true, Bool.and_true, List.nil_append, toArray_getElem?_zero,
        toArray_getElem?_succ, hmem, ha64.is64]
      by_cases htail : mem.pages * 8192 ≤ (idx / 2).toNat
      · have hgeP : UInt64.ofNat mem.pages <<< 13 ≤ idx >>> 1 := by
          rw [UInt64.le_iff_toNat_le, hshl13, hshr1]; exact htail
        have hz : (m.arr64 s)[(idx / 2).toNat] = 0 := ha64.zeroTail _ hlt htail
        have hhalf0 : L.half32 (m.arr64 s)[(idx / 2).toNat] idx = 0 := by
          rw [hz]; apply UInt64.toNat_inj.mp; rw [L.half32_toNat]; split <;> rfl
        right; right; refine ⟨hlt, ?_⟩
        rw [hhalf0]
        simp only [hgeP, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
          ↓reduceIte, popN, List.length_singleton, Nat.le_refl, List.take_succ_cons, List.take_zero,
          List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil,
          List.nil_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]
      · have hngeP : ¬ (UInt64.ofNat mem.pages <<< 13 ≤ idx >>> 1) := by
          intro h; have := UInt64.le_iff_toNat_le.mp h; omega
        have hidxCap : idx.toNat / 2 < capWords := by
          rw [← u64_div2_toNat]; exact Nat.lt_of_lt_of_le hlt ha64.lenLt
        have hin64 : readU64LE mem.data (8 * (idx / 2).toNat) = some (m.arr64 s)[(idx / 2).toNat] :=
          ha64.inMem _ hlt (Nat.lt_of_not_ge htail)
        have hread32 : ∃ w32 : UInt32,
            readU32LE mem.data ((idx <<< 2).toNat + 0) = some w32 ∧
            w32.toUInt64 = L.half32 (m.arr64 s)[(idx / 2).toNat] idx := by
          rw [Nat.add_zero, u64_shl2 hidxCap]
          have hdiv := u64_div2_toNat idx
          rcases Nat.mod_two_eq_zero_or_one idx.toNat with hpar | hpar
          · have haddr : 4 * idx.toNat = 8 * (idx / 2).toNat := by omega
            rw [haddr]
            obtain ⟨u, hru, hu⟩ := readU32LE_lo_of_readU64LE hin64
            refine ⟨u, hru, ?_⟩
            rw [hu]; apply UInt64.toNat_inj.mp
            simp only [L.half32b, Bool.false_eq_true, ↓reduceIte, L.half32_toNat, hpar, u64_and_mask32]
          · have haddr : 4 * idx.toNat = 8 * (idx / 2).toNat + 4 := by omega
            rw [haddr]
            obtain ⟨u, hru, hu⟩ := readU32LE_hi_of_readU64LE hin64
            refine ⟨u, hru, ?_⟩
            rw [hu]; apply UInt64.toNat_inj.mp
            simp only [L.half32b, ↓reduceIte, L.half32_toNat, hpar, show ¬(1 = 0) by decide, u64_shr32]
        obtain ⟨w32, hread, hw32eq⟩ := hread32
        right; right; refine ⟨hlt, ?_⟩
        simp only [hngeP, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, List.length_nil, List.reverse_nil, valsMatchTypes, beq_self_eq_true,
          Bool.and_self, List.nil_append, toArray_getElem?_zero, hmem, ha64.is64, memAddrNat,
          hread, hw32eq, List.length_singleton, List.reverse_cons, Val.ty]
    · have hge : len ≤ idx >>> 1 := by rw [UInt64.le_iff_toNat_le, hlen64, hshr1]; omega
      right; left
      simp only [hge, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
        ↓reduceIte]

private theorem arr64Rel_set32_write {arr : Array L.Word} {len idx val : UInt64} {mem : MemInst}
    (ha64 : Arr64Rel arr len mem) (hlt : (idx / 2).toNat < arr.size)
    (hinMem : (idx / 2).toNat < mem.pages * 8192) :
    ∃ data', writeU32LE mem.data ((idx <<< 2).toNat + 0) val.toUInt32 = some data' ∧
      Arr64Rel (arr.set! (idx / 2).toNat (L.setHalf32 (arr[(idx / 2).toNat]) idx val)) len
        { mem with data := data' } := by
  have hdiv := u64_div2_toNat idx
  have hidxCap : idx.toNat / 2 < capWords := by
    rw [← hdiv]; exact Nat.lt_of_lt_of_le hlt ha64.lenLt
  have haddr : (idx <<< 2).toNat + 0 = 4 * idx.toNat := by
    rw [Nat.add_zero, u64_shl2 hidxCap]
  have hfit8 : 8 * (idx / 2).toNat + 8 ≤ mem.data.size := by
    rw [ha64.memWf.1]; simp only [pageSize]; omega
  have hin64 : readU64LE mem.data (8 * (idx.toNat / 2)) = some arr[(idx / 2).toNat] := by
    rw [← hdiv]; exact ha64.inMem _ hlt hinMem
  obtain ⟨data', hw, hsz, hsame, hout⟩ :=
    readU64LE_writeU32LE (data := mem.data) (idx := idx) (v := val) (w := arr[(idx / 2).toNat])
      hin64
  rw [← haddr] at hw
  refine ⟨data', hw, ?_⟩
  have hset : arr.set! (idx / 2).toNat (L.setHalf32 arr[(idx / 2).toNat] idx val) =
      arr.set (idx / 2).toNat (L.setHalf32 arr[(idx / 2).toNat] idx val) hlt := by
    simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hlt, ↓reduceDIte]
  rw [hset]
  refine ⟨⟨by dsimp; rw [hsz]; exact ha64.memWf.1, ha64.memWf.2.1, ha64.memWf.2.2⟩,
    ha64.is64, ha64.maxEq, ha64.pagesLe, by rw [Array.size_set]; exact ha64.lenLt,
    by rw [Array.size_set]; exact ha64.lenEq, ?_, ?_⟩
  · intro i hi hip
    dsimp only at hip
    have hi' : i < arr.size := by rwa [Array.size_set] at hi
    by_cases hii : i = (idx / 2).toNat
    · subst hii; simp only [Array.getElem_set_self, hdiv]; exact hsame
    · rw [Array.getElem_set_ne hlt hi' (Ne.symm hii)]
      have h8i : 8 * i + 8 ≤ mem.data.size := by
        rw [ha64.memWf.1]; simp only [pageSize]; omega
      rw [← ha64.inMem i hi' hip]
      apply readU64LE_congr (by rw [hsz]; exact h8i) h8i
      intro k hk
      exact hout (8 * i + k) (by omega) (by omega)
  · intro i hi hip
    dsimp only at hip
    have hi' : i < arr.size := by rwa [Array.size_set] at hi
    have hne : (idx / 2).toNat ≠ i := by omega
    rw [Array.getElem_set_ne hlt hi' hne]
    exact ha64.zeroTail i hi' hip

theorem evalCall_fnSt32 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {s : L.TieredArray} (hs : tab.dom64 s = true) (idx val : UInt64) :
    evalCall mod oracle fuel (Lyt.fnSt32 (wordIdx tab s)) [.i64 idx, .i64 val] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnSt32 (wordIdx tab s)) [.i64 idx, .i64 val] st = .trap ∨
    ∃ st', evalCall mod oracle fuel (Lyt.fnSt32 (wordIdx tab s)) [.i64 idx, .i64 val] st = .ok [] st' ∧
      (idx / 2).toNat < (m.arr64 s).size ∧
      (frozenRO = true → wordIdx tab s ∉ Lyt.frozenW) ∧
      MemRel tab Lyt frozenRO (m.set32 s idx val) st' ∧
      LFrame tab Lyt frozenRO m (m.set32 s idx val) st st' ∧
      st'.globals = st.globals := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have hj : wordIdx tab s < Lyt.nw := wordIdx_lt hm hs
    have hmw : Lyt.memWord (wordIdx tab s) = tab.pos64 s := memWord_wordIdx hm hs
    have hmaxp : 2 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    obtain ⟨len, mem, hglen, hmem, ha64⟩ := hrel.arr64Rel s hs
    have hlen64 : len.toNat = (m.arr64 s).size := by
      have := ha64.lenLt; have hcap : capWords = 2 ^ 31 := rfl
      rw [ha64.lenEq, u64_ofNat_toNat_of_lt (by omega)]
    have hshr1 : (idx >>> 1).toNat = (idx / 2).toNat := by rw [u64_shr1, u64_div2_toNat]
    simp only [evalCall, mod_fnSt32 hm hj, hm.typesEq, WasmLayout.mkFnSt32, hmw,
      typeSection_tyVoid Lyt hmaxp, List.replicate_succ, List.replicate_zero,
      valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, ValType.defaultVal]
    rw [stepInstrs_append]
    by_cases hfro : frozenRO = true ∧ wordIdx tab s ∈ Lyt.frozenW
    · rw [(stepInstrs_frozenGuard hrel oracle _ _ _ _ (wordIdx tab s) _).1 hfro]
      exact Or.inr (Or.inl rfl)
    · have hf : frozenRO = true → wordIdx tab s ∉ Lyt.frozenW := fun h1 h2 => hfro ⟨h1, h2⟩
      rw [(stepInstrs_frozenGuard hrel oracle _ _ _ _ (wordIdx tab s) _).2 hfro]
      dsimp only []; simp only [List.length_nil]
      let kL := evalLoop mod oracle fuel
      let kC := evalCall mod oracle fuel
      let locs0 : Array Val := #[.i64 idx, .i64 val, .i64 0, .i64 0, .i64 0, .i64 0]
      let locs1 : Array Val := #[.i64 idx, .i64 val, .i64 (idx >>> 1), .i64 0, .i64 0, .i64 0]
      let locs2 : Array Val :=
        #[.i64 idx, .i64 val, .i64 (idx >>> 1), .i64 (UInt64.ofNat mem.pages), .i64 0, .i64 0]
      let pChk : List Instr :=
        [.local_get 0, .i64_const 1, .i64_shr_u, .local_tee 2,
         .global_get (Lyt.gLen (tab.pos64 s)), .i64_ge_u, .if_ .empty [.unreachable] []]
      let pGrow : List Instr :=
        [.memory_size (tab.pos64 s), .local_tee 3, .i64_const 13, .i64_shl,
         .local_get 2, .i64_le_u,
         .if_ .empty (.local_get 1 :: .i64_const 0xFFFFFFFF :: .i64_and :: .i64_eqz ::
           .if_ .empty [.ret] [] :: WasmLayout.emitGrowToWord (tab.pos64 s) 2 3 4 5) []]
      let pStore : List Instr :=
        [.local_get 0, .i64_const 2, .i64_shl, .local_get 1,
         .i64_store32 { align := 2, memIdx := tab.pos64 s, offset := 0 }]
      have hbody : ([.local_get 0, .i64_const 1, .i64_shr_u, .local_tee 2,
          .global_get (Lyt.gLen (tab.pos64 s)), .i64_ge_u, .if_ .empty [.unreachable] [],
          .memory_size (tab.pos64 s), .local_tee 3, .i64_const 13, .i64_shl,
          .local_get 2, .i64_le_u,
          .if_ .empty (.local_get 1 :: .i64_const 0xFFFFFFFF :: .i64_and :: .i64_eqz ::
            .if_ .empty [.ret] [] :: WasmLayout.emitGrowToWord (tab.pos64 s) 2 3 4 5) [],
          .local_get 0, .i64_const 2, .i64_shl, .local_get 1,
          .i64_store32 { align := 2, memIdx := tab.pos64 s, offset := 0 }] : List Instr) =
          pChk ++ (pGrow ++ pStore) := rfl
      rw [hbody, stepInstrs_append]
      by_cases hlt : (idx / 2).toNat < (m.arr64 s).size
      · have hge : ¬ (len ≤ idx >>> 1) := by intro h; have := UInt64.le_iff_toNat_le.mp h; omega
        have hpChk : stepInstrs mod oracle kL kC 0 [0] pChk [] locs0 st = .normal [] locs1 st := by
          dsimp only [pChk]
          rw [stepInstrs_cons]; simp only [stepInstr, locs0, toArray_getElem?_zero]
          rw [stepInstrs_cons]; simp only [stepInstr]
          rw [stepInstrs_cons]; simp only [stepInstr]
          rw [stepInstrs_cons]; simp only [stepInstr, toArray_getElem_zero, toArray_getElem_succ,
            toArray_set_eq, List.set_cons_zero, List.set_cons_succ, List.size_toArray,
            List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, Val.ty,
            beq_self_eq_true, ↓reduceIte]
          rw [stepInstrs_cons]; simp only [stepInstr, hglen]
          rw [stepInstrs_cons]; simp only [stepInstr, hge, decide_false, boolToI32_false]
          rw [stepInstrs_cons, stepInstr_if_empty_false]; rfl
        rw [hpChk]; dsimp only []; rw [stepInstrs_append]
        have hshl13 := u64_shl13_pages ha64.pagesLe
        have ⟨hmIdxLt, hmemGet⟩ := Array.getElem?_eq_some_iff.mp hmem
        by_cases htail : mem.pages * 8192 ≤ (idx / 2).toNat
        · have hleP : UInt64.ofNat mem.pages <<< 13 ≤ idx >>> 1 := by
            rw [UInt64.le_iff_toNat_le, hshl13, hshr1]; exact htail
          have hpGrow_pre : stepInstrs mod oracle kL kC 0 [0] pGrow [] locs1 st =
              match stepInstrs mod oracle kL kC 0 [0, 0]
                  ([.local_get 1, .i64_const 0xFFFFFFFF, .i64_and, .i64_eqz, .if_ .empty [.ret] []] ++
                    WasmLayout.emitGrowToWord (tab.pos64 s) 2 3 4 5) [] locs2 st with
              | .normal [] locs' st' => .normal [] locs' st'
              | .normal (_ :: _) _ _ => .trap
              | .br 0 [] locs' st' => .normal [] locs' st'
              | .br 0 (_ :: _) _ _ => .trap
              | .br (d + 1) vals locs' st' => .br d vals locs' st'
              | .ret vals st' => .ret vals st'
              | .trap => .trap
              | .exhausted => .exhausted := by
            dsimp only [pGrow]
            rw [stepInstrs_cons]; simp only [stepInstr, hmem, ha64.is64, ↓reduceIte]
            rw [stepInstrs_cons]; simp only [stepInstr, locs1, toArray_getElem_zero,
              toArray_getElem_succ, toArray_set_eq, List.set_cons_zero, List.set_cons_succ,
              List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
              ↓reduceDIte, Val.ty, beq_self_eq_true, ↓reduceIte]
            rw [stepInstrs_cons]; simp only [stepInstr]
            rw [stepInstrs_cons]; simp only [stepInstr]
            rw [stepInstrs_cons]; simp only [stepInstr, toArray_getElem?_zero, toArray_getElem?_succ]
            rw [stepInstrs_cons]; simp only [stepInstr, hleP, decide_true, boolToI32_true]
            rw [stepInstrs_cons, stepInstr_if_empty_true]
            simp only [List.cons_append, List.nil_append]
            cases stepInstrs mod oracle kL kC 0 [0, 0]
              (.local_get 1 :: .i64_const 0xFFFFFFFF :: .i64_and :: .i64_eqz ::
                .if_ .empty [.ret] [] :: WasmLayout.emitGrowToWord (tab.pos64 s) 2 3 4 5) [] locs2 st with
            | normal inner _ _ => cases inner <;> rfl
            | br d vals _ _ => cases d with | zero => cases vals <;> rfl | succ d => rfl
            | ret _ _ => rfl | trap => rfl | exhausted => rfl
          rw [hpGrow_pre, stepInstrs_append]
          by_cases hval0 : val &&& (0xFFFFFFFF : UInt64) = 0
          · have hmod0 : val.toNat % 4294967296 = 0 := by
              have h1 := u64_and_mask32 val
              rw [hval0] at h1; simpa using h1.symm
            have hltW : (idx / 2).toNat < (m.words s).size := hlt
            have hzt : (m.words s)[(idx / 2).toNat]'hltW = 0 := ha64.zeroTail _ hlt htail
            have hset0 : L.setHalf32 (m.arr64 s)[(idx / 2).toNat] idx val = 0 := by
              change L.setHalf32 (m.words s)[(idx / 2).toNat] idx val = 0
              rw [hzt]; apply UInt64.toNat_inj.mp; rw [L.setHalf32_toNat, hmod0]
              split <;> rfl
            have hst32 : m.set32 s idx val = m.set64 s (idx / 2) 0 := by
              rw [L.Mem.set32_eq m s idx val hlt]; congr 1
            have hsameArr : (m.set32 s idx val).arr64 s = m.arr64 s := by
              rw [hst32]
              simp only [L.Mem.set64, L.Mem.arr64, ↓reduceIte, Array.set!_eq_setIfInBounds,
                Array.setIfInBounds, hltW, ↓reduceDIte]
              apply Array.ext (by simp)
              intro i hi1 hi2
              by_cases hii : i = (idx / 2).toNat
              · subst hii; rw [Array.getElem_set_self, hzt]
              · rw [Array.getElem_set_ne hltW hi2 (Ne.symm hii)]
            have hrel' : MemRel tab Lyt frozenRO (m.set32 s idx val) st := by
              refine ⟨hrel.memsSize, hrel.globsSize, hrel.statusVal, hrel.frozenROVal,
                hrel.errcodeTy, hrel.fuelTy, hrel.resTy, hrel.globsRel, hrel.arr8Rel, ?_,
                hrel.romRel, hrel.extraGlobsTy, hrel.trampWf⟩
              intro s' hs'
              by_cases heq : s' = s
              · subst heq; rw [hsameArr]; exact hrel.arr64Rel s' hs'
              · simpa [L.Mem.set32, L.Mem.set64, L.Mem.arr64, heq] using hrel.arr64Rel s' hs'
            have hfr' : LFrame tab Lyt frozenRO m (m.set32 s idx val) st st := by
              refine ⟨fun _ _ => rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ => ⟨fun _ _ => rfl, ?_⟩⟩
              intro s' _ _
              by_cases heq : s' = s
              · subst heq; exact hsameArr
              · simp [L.Mem.set32, L.Mem.set64, L.Mem.arr64, heq]
            have hret0 : stepInstrs mod oracle kL kC 0 [0, 0]
                [.local_get 1, .i64_const 0xFFFFFFFF, .i64_and, .i64_eqz, .if_ .empty [.ret] []]
                [] locs2 st = .ret [] st := by
              rw [stepInstrs_cons]; simp only [stepInstr, locs2, toArray_getElem?_zero, toArray_getElem?_succ]
              rw [stepInstrs_cons]; simp only [stepInstr]
              rw [stepInstrs_cons]; simp only [stepInstr]
              rw [stepInstrs_cons]; simp only [stepInstr, hval0, beq_self_eq_true, boolToI32_true]
              rw [stepInstrs_cons, stepInstr_if_empty_true]; rfl
            right; right; refine ⟨st, ?_, hlt, hf, hrel', hfr', rfl⟩
            rw [hret0]; rfl
          · have hvalNe : (val &&& (0xFFFFFFFF : UInt64) == 0) = false := beq_false_of_ne hval0
            have hnz : stepInstrs mod oracle kL kC 0 [0, 0]
                [.local_get 1, .i64_const 0xFFFFFFFF, .i64_and, .i64_eqz, .if_ .empty [.ret] []]
                [] locs2 st = .normal [] locs2 st := by
              rw [stepInstrs_cons]; simp only [stepInstr, locs2, toArray_getElem?_zero, toArray_getElem?_succ]
              rw [stepInstrs_cons]; simp only [stepInstr]
              rw [stepInstrs_cons]; simp only [stepInstr]
              rw [stepInstrs_cons]; simp only [stepInstr, hvalNe, boolToI32_false]
              rw [stepInstrs_cons, stepInstr_if_empty_false]; rfl
            rw [hnz]; dsimp only []
            have hidxCap : (idx >>> 1).toNat < capWords := by
              rw [hshr1]; exact Nat.lt_of_lt_of_le hlt ha64.lenLt
            rcases stepInstrs_emitGrowToWord mod oracle kL kC 0 [0, 0] (tab.pos64 s) 2 3 4 5
                (m.arr64 s) len (idx >>> 1) mem locs2 st
                hmem ha64 rfl rfl ⟨0, rfl⟩ ⟨0, rfl⟩ (by decide) (by decide) (by decide) (by decide)
                (by decide) hidxCap (by rw [hshr1]; exact htail)
                with htrap | ⟨locs3, mem1, gc1, hgrowEq, ha64_1, hinMem1, hkeep1⟩
            · rw [htrap]; exact Or.inr (Or.inl rfl)
            · rw [hgrowEq]; dsimp only []
              let st1 : Store := { st with mems := st.mems.set (tab.pos64 s) mem1 hmIdxLt, growCount := gc1 }
              obtain ⟨data', hwrite', ha64_2⟩ :=
                arr64Rel_set32_write ha64_1 hlt (by rw [← hshr1]; exact hinMem1)
              have hmIdxLt1 : tab.pos64 s < st1.mems.size := by
                dsimp only [st1]; rw [Array.size_set]; exact hmIdxLt
              have hmemGet1 : st1.mems[tab.pos64 s]'hmIdxLt1 = mem1 := by
                dsimp only [st1]; simp
              have hsetMems : st1.mems.set (tab.pos64 s) { mem1 with data := data' } hmIdxLt1 =
                  st.mems.set (tab.pos64 s) { mem1 with data := data' } hmIdxLt := by
                dsimp only [st1]; exact Array.set_set ..
              have hloc0 : locs3[0]? = some (.i64 idx) := hkeep1 0 (by decide) (by decide)
              have hloc1 : locs3[1]? = some (.i64 val) := hkeep1 1 (by decide) (by decide)
              let mem2 : MemInst := { mem1 with data := data' }
              let st2 : Store := { st with mems := st.mems.set (tab.pos64 s) mem2 hmIdxLt, growCount := gc1 }
              have hrel_fr := updateWordMem_rel hm hrel hs hglen hmIdxLt
                (m' := m.set32 s idx val) (mem' := mem2)
                (by rw [L.Mem.set32_eq m s idx val hlt]; simpa [L.Mem.set64, L.Mem.arr64] using ha64_2)
                (fun s' hne => by simp [L.Mem.set32, L.Mem.set64, L.Mem.arr64, hne])
                (fun _ => rfl) (fun _ => rfl) gc1 hf
              have hpStore : stepInstrs mod oracle kL kC 0 [0] pStore [] locs3 st1 = .normal [] locs3 st2 := by
                have haddr : memAddrNat mem1.is64 (.i64 (idx <<< 2)) = some (idx <<< 2).toNat := by
                  simp [memAddrNat, ha64_1.is64]
                simp only [pStore, stepInstrs, stepInstr, hloc0, hloc1, hmIdxLt1, ↓reduceDIte,
                  hmemGet1, haddr, hwrite', hsetMems, st2, mem2]
                rfl
              right; right; refine ⟨st2, ?_, hlt, hf, hrel_fr.1, hrel_fr.2, rfl⟩
              rw [hpStore]; rfl
        · have hnleP : ¬ (UInt64.ofNat mem.pages <<< 13 ≤ idx >>> 1) := by
            intro h; have := UInt64.le_iff_toNat_le.mp h; omega
          have hinMem : (idx / 2).toNat < mem.pages * 8192 := Nat.lt_of_not_ge htail
          obtain ⟨data', hwrite', ha64_2⟩ := arr64Rel_set32_write ha64 hlt hinMem
          let mem2 : MemInst := { mem with data := data' }
          let st2 : Store := { st with mems := st.mems.set (tab.pos64 s) mem2 hmIdxLt, growCount := st.growCount }
          have hrel_fr := updateWordMem_rel hm hrel hs hglen hmIdxLt
            (m' := m.set32 s idx val) (mem' := mem2)
            (by rw [L.Mem.set32_eq m s idx val hlt]; simpa [L.Mem.set64, L.Mem.arr64] using ha64_2)
            (fun s' hne => by simp [L.Mem.set32, L.Mem.set64, L.Mem.arr64, hne])
            (fun _ => rfl) (fun _ => rfl) st.growCount hf
          have hpGrow : stepInstrs mod oracle kL kC 0 [0] pGrow [] locs1 st = .normal [] locs2 st := by
            dsimp only [pGrow]
            rw [stepInstrs_cons]; simp only [stepInstr, hmem, ha64.is64, ↓reduceIte]
            rw [stepInstrs_cons]; simp only [stepInstr, locs1, toArray_getElem_zero,
              toArray_getElem_succ, toArray_set_eq, List.set_cons_zero, List.set_cons_succ,
              List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
              ↓reduceDIte, Val.ty, beq_self_eq_true, ↓reduceIte]
            rw [stepInstrs_cons]; simp only [stepInstr]
            rw [stepInstrs_cons]; simp only [stepInstr]
            rw [stepInstrs_cons]; simp only [stepInstr, toArray_getElem?_zero, toArray_getElem?_succ]
            rw [stepInstrs_cons]; simp only [stepInstr, hnleP, decide_false, boolToI32_false]
            rw [stepInstrs_cons, stepInstr_if_empty_false]; rfl
          have hpStore : stepInstrs mod oracle kL kC 0 [0] pStore [] locs2 st = .normal [] locs2 st2 := by
            simp only [pStore, stepInstrs, stepInstr, locs2, toArray_getElem?_zero,
              toArray_getElem?_succ, hmIdxLt, ↓reduceDIte, hmemGet, ha64.is64, memAddrNat,
              ↓reduceIte, hwrite', st2, mem2]
          right; right; refine ⟨st2, ?_, hlt, hf, hrel_fr.1, hrel_fr.2, rfl⟩
          rw [hpGrow]; dsimp only []; rw [hpStore]; rfl
      · have hge : len ≤ idx >>> 1 := by rw [UInt64.le_iff_toNat_le, hlen64, hshr1]; omega
        have hpChk : stepInstrs mod oracle kL kC 0 [0] pChk [] locs0 st = .trap := by
          dsimp only [pChk]
          rw [stepInstrs_cons]; simp only [stepInstr, locs0, toArray_getElem?_zero]
          rw [stepInstrs_cons]; simp only [stepInstr]
          rw [stepInstrs_cons]; simp only [stepInstr]
          rw [stepInstrs_cons]; simp only [stepInstr, toArray_getElem_zero, toArray_getElem_succ,
            toArray_set_eq, List.set_cons_zero, List.set_cons_succ, List.size_toArray,
            List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, Val.ty,
            beq_self_eq_true, ↓reduceIte]
          rw [stepInstrs_cons]; simp only [stepInstr, hglen]
          rw [stepInstrs_cons]; simp only [stepInstr, hge, decide_true, boolToI32_true]
          rw [stepInstrs_cons, stepInstr_if_empty_true]; rfl
        rw [hpChk]; exact Or.inr (Or.inl rfl)

theorem evalCall_fnLd32h {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {s : L.TieredArray} (hs : tab.dom64 s = true) (idx : UInt64) (hi : Bool) :
    evalCall mod oracle fuel (Lyt.fnLd32h (wordIdx tab s))
      [.i64 idx, .i32 (if hi then 1 else 0)] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnLd32h (wordIdx tab s))
      [.i64 idx, .i32 (if hi then 1 else 0)] st = .trap ∨
    ∃ (h : idx.toNat < (m.arr64 s).size),
      evalCall mod oracle fuel (Lyt.fnLd32h (wordIdx tab s))
        [.i64 idx, .i32 (if hi then 1 else 0)] st =
          .ok [.i64 (L.half32b hi (m.arr64 s)[idx.toNat])] st := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have hj : wordIdx tab s < Lyt.nw := wordIdx_lt hm hs
    have hmw : Lyt.memWord (wordIdx tab s) = tab.pos64 s := memWord_wordIdx hm hs
    obtain ⟨len, mem, hglen, hmem, ha64⟩ := hrel.arr64Rel s hs
    have hlen64 : len.toNat = (m.arr64 s).size := by
      have := ha64.lenLt; have hcap : capWords = 2 ^ 31 := rfl
      rw [ha64.lenEq, u64_ofNat_toNat_of_lt (by omega)]
    simp only [evalCall, mod_fnLd32h hm hj, hm.typesEq, WasmLayout.mkFnLd32h, hmw,
      typeSection_tyI64I32ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero, hglen]
    by_cases hlt : idx.toNat < (m.arr64 s).size
    · have hge : ¬ (len ≤ idx) := by intro h; have := UInt64.le_iff_toNat_le.mp h; omega
      have hshl13 := u64_shl13_pages ha64.pagesLe
      simp only [hge, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
        beq_self_eq_true, Bool.and_true, List.nil_append, toArray_getElem?_zero, hmem, ha64.is64]
      by_cases htail : mem.pages * 8192 ≤ idx.toNat
      · have hgeP : UInt64.ofNat mem.pages <<< 13 ≤ idx := by
          rw [UInt64.le_iff_toNat_le, hshl13]; exact htail
        have hz : (m.arr64 s)[idx.toNat] = 0 := ha64.zeroTail idx.toNat hlt htail
        have hhalf0 : L.half32b hi (m.arr64 s)[idx.toNat] = 0 := by
          rw [hz]; cases hi <;> rfl
        right; right; refine ⟨hlt, ?_⟩
        rw [hhalf0]
        simp only [hgeP, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
          ↓reduceIte, popN, List.length_singleton, Nat.le_refl, List.take_succ_cons, List.take_zero,
          List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil,
          List.nil_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]
      · have hngeP : ¬ (UInt64.ofNat mem.pages <<< 13 ≤ idx) := by
          intro h; have := UInt64.le_iff_toNat_le.mp h; omega
        have hidxCap : idx.toNat < capWords := Nat.lt_of_lt_of_le hlt ha64.lenLt
        have hcapW : capWords = 2 ^ 31 := rfl
        have hin64 : readU64LE mem.data (8 * idx.toNat) = some (m.arr64 s)[idx.toNat] :=
          ha64.inMem idx.toNat hlt (Nat.lt_of_not_ge htail)
        have hread32 : ∃ w32 : UInt32,
            readU32LE mem.data (((idx <<< 3) + ((if hi then (1 : UInt32) else 0).toUInt64 <<< 2)).toNat + 0) = some w32 ∧
            w32.toUInt64 = L.half32b hi (m.arr64 s)[idx.toNat] := by
          cases hi with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have haddr : ((idx <<< 3) + ((0 : UInt32).toUInt64 <<< 2)).toNat + 0 = 8 * idx.toNat := by
              rw [Nat.add_zero, show ((0 : UInt32).toUInt64 <<< 2) = 0 by decide, UInt64.add_zero,
                  u64_shl3 hidxCap]
            rw [haddr]
            exact readU32LE_lo_of_readU64LE hin64
          | true =>
            simp only [↓reduceIte]
            have haddr : ((idx <<< 3) + ((1 : UInt32).toUInt64 <<< 2)).toNat + 0 = 8 * idx.toNat + 4 := by
              rw [Nat.add_zero, show ((1 : UInt32).toUInt64 <<< 2) = 4 by decide, UInt64.toNat_add,
                  u64_shl3 hidxCap, show (4 : UInt64).toNat = 4 by decide,
                  Nat.mod_eq_of_lt (by omega)]
            rw [haddr]
            exact readU32LE_hi_of_readU64LE hin64
        obtain ⟨w32, hread, hw32eq⟩ := hread32
        right; right; refine ⟨hlt, ?_⟩
        simp only [hngeP, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, List.length_nil, List.reverse_nil, valsMatchTypes, beq_self_eq_true,
          Bool.and_self, List.nil_append, toArray_getElem?_zero, toArray_getElem?_succ,
          hmem, ha64.is64, memAddrNat, hread, hw32eq, List.length_singleton, List.reverse_cons, Val.ty]
    · have hge : len ≤ idx := by rw [UInt64.le_iff_toNat_le, hlen64]; omega
      right; left
      simp only [hge, decide_true, boolToI32_true, show ((1 : UInt32) != 0) = true by decide,
        ↓reduceIte]

/-! ## Tiered helpers (`fnLd64t`, `fnSt64t`, `fnLd32t`, `fnSt32t`, `fnLd32ht`, `fnLen64t`) -/

private theorem tier_cond_eq (t : UInt64) :
    ((t &&& 1).toUInt32 != 0) = (t &&& 1 != 0) := by
  have h1 : (t &&& 1).toNat ≤ 1 := by
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 by decide]; exact Nat.and_le_right
  have h2 : (t &&& 1).toUInt32.toNat = (t &&& 1).toNat :=
    u64_toUInt32_toNat_of_lt (by omega)
  cases hb : (t &&& 1 == 0) with
  | true =>
    have hz : t &&& 1 = 0 := beq_iff_eq.mp hb
    simp [hz]
  | false =>
    have hne : t &&& 1 ≠ 0 := fun h => by rw [h] at hb; cases hb
    have hpos : (t &&& 1).toNat = 1 := by
      have : (t &&& 1).toNat ≠ 0 := fun h0 => hne (UInt64.toNat_inj.mp h0)
      omega
    have h32 : (t &&& 1).toUInt32 = 1 := UInt32.toNat_inj.mp (by rw [h2, hpos]; rfl)
    simp [h32, hne]

private theorem tierA_eq_t0_of_false (a : L.ArrId) (t : UInt64) (h : (t &&& 1 != 0) = false) :
    L.tierA a t = ↑a := by
  simp [L.tierA, h, L.TieredArray.t0]

private theorem tierA_eq_tier1_of_true (a : L.ArrId) (t : UInt64) (h : (t &&& 1 != 0) = true) :
    L.tierA a t = L.tier1 a := by
  simp [L.tierA, h, L.tier1]

theorem evalCall_fnLd64t {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {a : L.ArrId} (ha : tab.dom64 (L.tier1 a) = true) (t idx : UInt64) :
    evalCall mod oracle fuel (Lyt.fnLd64t (wordIdx tab ↑a)) [.i64 t, .i64 idx] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnLd64t (wordIdx tab ↑a)) [.i64 t, .i64 idx] st = .trap ∨
    ∃ (h : idx.toNat < (m.arr64 (L.tierA a t)).size),
      evalCall mod oracle fuel (Lyt.fnLd64t (wordIdx tab ↑a)) [.i64 t, .i64 idx] st =
        .ok [.i64 (m.arr64 (L.tierA a t))[idx.toNat]] st := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have h0 : tab.dom64 ↑a = true := (tab.adj64 a ha).1
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm h0
    have hj1 : wordIdx tab (L.tier1 a) < Lyt.nw := wordIdx_lt hm ha
    have ht1 : Lyt.tier1Idx (wordIdx tab ↑a) = wordIdx tab (L.tier1 a) := tier1Idx_wordIdx hm ha
    simp only [evalCall, mod_fnLd64t hm hj0, hm.typesEq, WasmLayout.mkFnLd64t, ht1,
      typeSection_tyI64I64ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero, tier_cond_eq]
    cases hc : (t &&& 1 != 0) with
    | false =>
      rw [tierA_eq_t0_of_false a t hc]
      simp only [Bool.false_eq_true, ↓reduceIte, toArray_getElem?_succ, toArray_getElem?_zero,
        mod_fnLd64 hm hj0, WasmLayout.mkFnLd64, typeSection_tyI64ToI64, popN,
        List.length_singleton, Nat.le_refl, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
        valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]
      rcases evalCall_fnLd64 hm hrel oracle fuel h0 idx with he | ht | ⟨hlt, hok⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨hlt, ?_⟩
        rw [hok]
        simp [BlockType.results, valsMatchTypes, Val.ty]
    | true =>
      rw [tierA_eq_tier1_of_true a t hc]
      simp only [↓reduceIte, toArray_getElem?_succ, toArray_getElem?_zero,
        mod_fnLd64 hm hj1, WasmLayout.mkFnLd64, typeSection_tyI64ToI64, popN,
        List.length_singleton, Nat.le_refl, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
        valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]
      rcases evalCall_fnLd64 hm hrel oracle fuel ha idx with he | ht | ⟨hlt, hok⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨hlt, ?_⟩
        rw [hok]
        simp [BlockType.results, valsMatchTypes, Val.ty]

theorem evalCall_fnSt64t {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {a : L.ArrId} (ha : tab.dom64 (L.tier1 a) = true) (t idx val : UInt64) :
    evalCall mod oracle fuel (Lyt.fnSt64t (wordIdx tab ↑a)) [.i64 t, .i64 idx, .i64 val] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnSt64t (wordIdx tab ↑a)) [.i64 t, .i64 idx, .i64 val] st = .trap ∨
    ∃ st', evalCall mod oracle fuel (Lyt.fnSt64t (wordIdx tab ↑a)) [.i64 t, .i64 idx, .i64 val] st = .ok [] st' ∧
      idx.toNat < (m.arr64 (L.tierA a t)).size ∧
      (frozenRO = true → wordIdx tab (L.tierA a t) ∉ Lyt.frozenW) ∧
      MemRel tab Lyt frozenRO (m.set64 (L.tierA a t) idx val) st' ∧
      LFrame tab Lyt frozenRO m (m.set64 (L.tierA a t) idx val) st st' ∧
      st'.globals = st.globals := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have h0 : tab.dom64 ↑a = true := (tab.adj64 a ha).1
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm h0
    have hj1 : wordIdx tab (L.tier1 a) < Lyt.nw := wordIdx_lt hm ha
    have ht1 : Lyt.tier1Idx (wordIdx tab ↑a) = wordIdx tab (L.tier1 a) := tier1Idx_wordIdx hm ha
    have hmax3 : 3 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    have hmax2 : 2 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    simp only [evalCall, mod_fnSt64t hm hj0, hm.typesEq, WasmLayout.mkFnSt64t, ht1,
      typeSection_tyVoid Lyt hmax3, List.replicate_succ, List.replicate_zero,
      valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero, tier_cond_eq]
    cases hc : (t &&& 1 != 0) with
    | false =>
      rw [tierA_eq_t0_of_false a t hc]
      simp only [Bool.false_eq_true, ↓reduceIte, toArray_getElem?_succ, toArray_getElem?_zero,
        mod_fnSt64 hm hj0, WasmLayout.mkFnSt64, typeSection_tyVoid Lyt hmax2,
        List.replicate_succ, List.replicate_zero, popN, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.le_refl, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]
      rcases evalCall_fnSt64 hm hrel oracle fuel h0 idx val with he | ht | ⟨st', hok, hlt, hf, hr, hfr, hg⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨st', ?_, hlt, hf, hr, hfr, hg⟩
        rw [hok]; simp [BlockType.results, valsMatchTypes]
    | true =>
      rw [tierA_eq_tier1_of_true a t hc]
      simp only [↓reduceIte, toArray_getElem?_succ, toArray_getElem?_zero,
        mod_fnSt64 hm hj1, WasmLayout.mkFnSt64, typeSection_tyVoid Lyt hmax2,
        List.replicate_succ, List.replicate_zero, popN, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.le_refl, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]
      rcases evalCall_fnSt64 hm hrel oracle fuel ha idx val with he | ht | ⟨st', hok, hlt, hf, hr, hfr, hg⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨st', ?_, hlt, hf, hr, hfr, hg⟩
        rw [hok]; simp [BlockType.results, valsMatchTypes]

theorem evalCall_fnLd32t {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {a : L.ArrId} (ha : tab.dom64 (L.tier1 a) = true) (t idx : UInt64) :
    evalCall mod oracle fuel (Lyt.fnLd32t (wordIdx tab ↑a)) [.i64 t, .i64 idx] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnLd32t (wordIdx tab ↑a)) [.i64 t, .i64 idx] st = .trap ∨
    ∃ (h : (idx / 2).toNat < (m.arr64 (L.tierA a t)).size),
      evalCall mod oracle fuel (Lyt.fnLd32t (wordIdx tab ↑a)) [.i64 t, .i64 idx] st =
        .ok [.i64 (L.half32 (m.arr64 (L.tierA a t))[(idx / 2).toNat] idx)] st := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have h0 : tab.dom64 ↑a = true := (tab.adj64 a ha).1
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm h0
    have hj1 : wordIdx tab (L.tier1 a) < Lyt.nw := wordIdx_lt hm ha
    have ht1 : Lyt.tier1Idx (wordIdx tab ↑a) = wordIdx tab (L.tier1 a) := tier1Idx_wordIdx hm ha
    simp only [evalCall, mod_fnLd32t hm hj0, hm.typesEq, WasmLayout.mkFnLd32t, ht1,
      typeSection_tyI64I64ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero, tier_cond_eq]
    cases hc : (t &&& 1 != 0) with
    | false =>
      rw [tierA_eq_t0_of_false a t hc]
      simp only [Bool.false_eq_true, ↓reduceIte, toArray_getElem?_succ, toArray_getElem?_zero,
        mod_fnLd32 hm hj0, WasmLayout.mkFnLd32, typeSection_tyI64ToI64, popN,
        List.length_singleton, Nat.le_refl, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
        valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]
      rcases evalCall_fnLd32 hm hrel oracle fuel h0 idx with he | ht | ⟨hlt, hok⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨hlt, ?_⟩
        rw [hok]; simp [BlockType.results, valsMatchTypes, Val.ty]
    | true =>
      rw [tierA_eq_tier1_of_true a t hc]
      simp only [↓reduceIte, toArray_getElem?_succ, toArray_getElem?_zero,
        mod_fnLd32 hm hj1, WasmLayout.mkFnLd32, typeSection_tyI64ToI64, popN,
        List.length_singleton, Nat.le_refl, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
        valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]
      rcases evalCall_fnLd32 hm hrel oracle fuel ha idx with he | ht | ⟨hlt, hok⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨hlt, ?_⟩
        rw [hok]; simp [BlockType.results, valsMatchTypes, Val.ty]

theorem evalCall_fnSt32t {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {a : L.ArrId} (ha : tab.dom64 (L.tier1 a) = true) (t idx val : UInt64) :
    evalCall mod oracle fuel (Lyt.fnSt32t (wordIdx tab ↑a)) [.i64 t, .i64 idx, .i64 val] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnSt32t (wordIdx tab ↑a)) [.i64 t, .i64 idx, .i64 val] st = .trap ∨
    ∃ st', evalCall mod oracle fuel (Lyt.fnSt32t (wordIdx tab ↑a)) [.i64 t, .i64 idx, .i64 val] st = .ok [] st' ∧
      (idx / 2).toNat < (m.arr64 (L.tierA a t)).size ∧
      (frozenRO = true → wordIdx tab (L.tierA a t) ∉ Lyt.frozenW) ∧
      MemRel tab Lyt frozenRO (m.set32 (L.tierA a t) idx val) st' ∧
      LFrame tab Lyt frozenRO m (m.set32 (L.tierA a t) idx val) st st' ∧
      st'.globals = st.globals := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have h0 : tab.dom64 ↑a = true := (tab.adj64 a ha).1
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm h0
    have hj1 : wordIdx tab (L.tier1 a) < Lyt.nw := wordIdx_lt hm ha
    have ht1 : Lyt.tier1Idx (wordIdx tab ↑a) = wordIdx tab (L.tier1 a) := tier1Idx_wordIdx hm ha
    have hmax3 : 3 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    have hmax2 : 2 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    simp only [evalCall, mod_fnSt32t hm hj0, hm.typesEq, WasmLayout.mkFnSt32t, ht1,
      typeSection_tyVoid Lyt hmax3, List.replicate_succ, List.replicate_zero,
      valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero, tier_cond_eq]
    cases hc : (t &&& 1 != 0) with
    | false =>
      rw [tierA_eq_t0_of_false a t hc]
      simp only [Bool.false_eq_true, ↓reduceIte, toArray_getElem?_succ, toArray_getElem?_zero,
        mod_fnSt32 hm hj0, WasmLayout.mkFnSt32, typeSection_tyVoid Lyt hmax2,
        List.replicate_succ, List.replicate_zero, popN, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.le_refl, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]
      rcases evalCall_fnSt32 hm hrel oracle fuel h0 idx val with he | ht | ⟨st', hok, hlt, hf, hr, hfr, hg⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨st', ?_, hlt, hf, hr, hfr, hg⟩
        rw [hok]; simp [BlockType.results, valsMatchTypes]
    | true =>
      rw [tierA_eq_tier1_of_true a t hc]
      simp only [↓reduceIte, toArray_getElem?_succ, toArray_getElem?_zero,
        mod_fnSt32 hm hj1, WasmLayout.mkFnSt32, typeSection_tyVoid Lyt hmax2,
        List.replicate_succ, List.replicate_zero, popN, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.le_refl, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]
      rcases evalCall_fnSt32 hm hrel oracle fuel ha idx val with he | ht | ⟨st', hok, hlt, hf, hr, hfr, hg⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨st', ?_, hlt, hf, hr, hfr, hg⟩
        rw [hok]; simp [BlockType.results, valsMatchTypes]

theorem evalCall_fnLd32t_t0 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {a : L.ArrId} (h0 : tab.dom64 ↑a = true) (idx : UInt64) :
    evalCall mod oracle fuel (Lyt.fnLd32t (wordIdx tab ↑a)) [.i64 0, .i64 idx] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnLd32t (wordIdx tab ↑a)) [.i64 0, .i64 idx] st = .trap ∨
    ∃ (h : (idx / 2).toNat < (m.arr64 (L.tierA a 0)).size),
      evalCall mod oracle fuel (Lyt.fnLd32t (wordIdx tab ↑a)) [.i64 0, .i64 idx] st =
        .ok [.i64 (L.half32 (m.arr64 (L.tierA a 0))[(idx / 2).toNat] idx)] st := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm h0
    have hc : ((0 : UInt64) &&& 1 != 0) = false := by decide
    simp only [evalCall, mod_fnLd32t hm hj0, hm.typesEq, WasmLayout.mkFnLd32t,
      typeSection_tyI64I64ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero, tier_cond_eq, hc, Bool.false_eq_true]
    rw [tierA_eq_t0_of_false a 0 hc]
    simp only [toArray_getElem?_succ, toArray_getElem?_zero,
      mod_fnLd32 hm hj0, WasmLayout.mkFnLd32, typeSection_tyI64ToI64, popN,
      List.length_singleton, Nat.le_refl, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
      valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rcases evalCall_fnLd32 hm hrel oracle fuel h0 idx with he | ht | ⟨hlt, hok⟩
    · left; rw [he]
    · right; left; rw [ht]
    · right; right; refine ⟨hlt, ?_⟩
      rw [hok]; simp [BlockType.results, valsMatchTypes, Val.ty]

theorem evalCall_fnSt32t_t0 {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {a : L.ArrId} (h0 : tab.dom64 ↑a = true) (idx val : UInt64) :
    evalCall mod oracle fuel (Lyt.fnSt32t (wordIdx tab ↑a)) [.i64 0, .i64 idx, .i64 val] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnSt32t (wordIdx tab ↑a)) [.i64 0, .i64 idx, .i64 val] st = .trap ∨
    ∃ st', evalCall mod oracle fuel (Lyt.fnSt32t (wordIdx tab ↑a)) [.i64 0, .i64 idx, .i64 val] st = .ok [] st' ∧
      (idx / 2).toNat < (m.arr64 (L.tierA a 0)).size ∧
      (frozenRO = true → wordIdx tab (L.tierA a 0) ∉ Lyt.frozenW) ∧
      MemRel tab Lyt frozenRO (m.set32 (L.tierA a 0) idx val) st' ∧
      LFrame tab Lyt frozenRO m (m.set32 (L.tierA a 0) idx val) st st' ∧
      st'.globals = st.globals := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm h0
    have hmax3 : 3 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    have hmax2 : 2 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    have hc : ((0 : UInt64) &&& 1 != 0) = false := by decide
    simp only [evalCall, mod_fnSt32t hm hj0, hm.typesEq, WasmLayout.mkFnSt32t,
      typeSection_tyVoid Lyt hmax3, List.replicate_succ, List.replicate_zero,
      valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero, tier_cond_eq, hc, Bool.false_eq_true]
    rw [tierA_eq_t0_of_false a 0 hc]
    simp only [toArray_getElem?_succ, toArray_getElem?_zero,
      mod_fnSt32 hm hj0, WasmLayout.mkFnSt32, typeSection_tyVoid Lyt hmax2,
      List.replicate_succ, List.replicate_zero, popN, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.le_refl, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rcases evalCall_fnSt32 hm hrel oracle fuel h0 idx val with he | ht | ⟨st', hok, hlt, hf, hr, hfr, hg⟩
    · left; rw [he]
    · right; left; rw [ht]
    · right; right; refine ⟨st', ?_, hlt, hf, hr, hfr, hg⟩
      rw [hok]; simp [BlockType.results, valsMatchTypes]

theorem evalCall_fnLd32ht {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {a : L.ArrId} (ha : tab.dom64 (L.tier1 a) = true) (t idx : UInt64) (hi : Bool) :
    evalCall mod oracle fuel (Lyt.fnLd32ht (wordIdx tab ↑a))
      [.i64 t, .i64 idx, .i32 (if hi then 1 else 0)] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnLd32ht (wordIdx tab ↑a))
      [.i64 t, .i64 idx, .i32 (if hi then 1 else 0)] st = .trap ∨
    ∃ (h : idx.toNat < (m.arr64 (L.tierA a t)).size),
      evalCall mod oracle fuel (Lyt.fnLd32ht (wordIdx tab ↑a))
        [.i64 t, .i64 idx, .i32 (if hi then 1 else 0)] st =
          .ok [.i64 (L.half32b hi (m.arr64 (L.tierA a t))[idx.toNat])] st := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have h0 : tab.dom64 ↑a = true := (tab.adj64 a ha).1
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm h0
    have hj1 : wordIdx tab (L.tier1 a) < Lyt.nw := wordIdx_lt hm ha
    have ht1 : Lyt.tier1Idx (wordIdx tab ↑a) = wordIdx tab (L.tier1 a) := tier1Idx_wordIdx hm ha
    simp only [evalCall, mod_fnLd32ht hm hj0, hm.typesEq, WasmLayout.mkFnLd32ht, ht1,
      typeSection_tyI64I64I32ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero, tier_cond_eq]
    cases hc : (t &&& 1 != 0) with
    | false =>
      rw [tierA_eq_t0_of_false a t hc]
      simp only [Bool.false_eq_true, ↓reduceIte, toArray_getElem?_succ, toArray_getElem?_zero,
        mod_fnLd32h hm hj0, WasmLayout.mkFnLd32h, typeSection_tyI64I32ToI64, popN,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.le_refl, List.take_succ_cons,
        List.take_zero, List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]
      rcases evalCall_fnLd32h hm hrel oracle fuel h0 idx hi with he | ht | ⟨hlt, hok⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨hlt, ?_⟩
        rw [hok]; simp [BlockType.results, valsMatchTypes, Val.ty]
    | true =>
      rw [tierA_eq_tier1_of_true a t hc]
      simp only [↓reduceIte, toArray_getElem?_succ, toArray_getElem?_zero,
        mod_fnLd32h hm hj1, WasmLayout.mkFnLd32h, typeSection_tyI64I32ToI64, popN,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.le_refl, List.take_succ_cons,
        List.take_zero, List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]
      rcases evalCall_fnLd32h hm hrel oracle fuel ha idx hi with he | ht | ⟨hlt, hok⟩
      · left; rw [he]
      · right; left; rw [ht]
      · right; right; refine ⟨hlt, ?_⟩
        rw [hok]; simp [BlockType.results, valsMatchTypes, Val.ty]

theorem evalCall_fnLen64t {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (oracle : GrowOracle) (fuel : Nat)
    {a : L.ArrId} (ha : tab.dom64 (L.tier1 a) = true) (t : UInt64) :
    evalCall mod oracle fuel (Lyt.fnLen64t (wordIdx tab ↑a)) [.i64 t] st = .exhausted ∨
    evalCall mod oracle fuel (Lyt.fnLen64t (wordIdx tab ↑a)) [.i64 t] st =
      .ok [.i64 (m.len64 (L.tierA a t))] st := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have h0 : tab.dom64 ↑a = true := (tab.adj64 a ha).1
    have hj0 : wordIdx tab ↑a < Lyt.nw := wordIdx_lt hm h0
    have ht1 : Lyt.tier1Idx (wordIdx tab ↑a) = wordIdx tab (L.tier1 a) := tier1Idx_wordIdx hm ha
    have hmw0 : Lyt.memWord (wordIdx tab ↑a) = tab.pos64 ↑a := memWord_wordIdx hm h0
    have hmw1 : Lyt.memWord (wordIdx tab (L.tier1 a)) = tab.pos64 (L.tier1 a) := memWord_wordIdx hm ha
    obtain ⟨len0, _, hgl0, _, ha0⟩ := hrel.arr64Rel ↑a h0
    obtain ⟨len1, _, hgl1, _, ha1⟩ := hrel.arr64Rel (L.tier1 a) ha
    right
    simp only [evalCall, mod_fnLen64t hm hj0, hm.typesEq, WasmLayout.mkFnLen64t, ht1, hmw0, hmw1,
      typeSection_tyI64ToI64, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Func.flatLocals, List.flatMap_nil, List.map_nil, List.append_nil,
      stepInstrs, stepInstr, toArray_getElem?_zero, tier_cond_eq]
    cases hc : (t &&& 1 != 0) with
    | false =>
      rw [tierA_eq_t0_of_false a t hc]
      simp only [Bool.false_eq_true, ↓reduceIte, hgl0, ha0.lenEq, L.Mem.len64,
        BlockType.results, List.length_singleton, List.reverse_cons, List.reverse_nil,
        List.nil_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]
    | true =>
      rw [tierA_eq_tier1_of_true a t hc]
      simp only [↓reduceIte, hgl1, ha1.lenEq, L.Mem.len64,
        BlockType.results, List.length_singleton, List.reverse_cons, List.reverse_nil,
        List.nil_append, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self]

/-! ## Helper: `fnStackGrow` (demand-grow 16 GiB `memStack` with clean exhaustion) -/

theorem memRel_updateStackMem {tab : L.Tab} {Lyt : WasmLayout} {mod : Module}
    {frozenRO : Bool} {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (hfrozLt : ∀ j ∈ Lyt.frozenW, j < Lyt.nw)
    (hmLt : Lyt.memStack < st.mems.size) (sm' : MemInst) (gc : Nat)
    (hsm'Wf : sm'.Wf ∧ sm'.is64 = true ∧ sm'.max = some capPages ∧ sm'.pages ≤ capPages) :
    let st' : Store := { st with mems := st.mems.set Lyt.memStack sm' hmLt, growCount := gc }
    MemRel tab Lyt frozenRO m st' ∧ LFrame tab Lyt frozenRO m m st st' := by
  intro st'
  have hnb := hm.nbEq; have hnw := hm.nwEq
  constructor
  · refine ⟨by simp [st', hrel.memsSize], hrel.globsSize, hrel.statusVal, hrel.frozenROVal,
      hrel.errcodeTy, hrel.fuelTy, hrel.resTy, hrel.globsRel, ?_, ?_, ?_, hrel.extraGlobsTy, ?_⟩
    · intro a ha
      obtain ⟨l0, m0, hgl0, hm0, ha8⟩ := hrel.arr8Rel a ha
      have hlt := tab.pos8_lt ha
      refine ⟨l0, m0, hgl0, ?_, ha8⟩
      simp only [st']; rw [Array.getElem?_set_ne hmLt (by simp [WasmLayout.memStack, WasmLayout.memByte]; omega)]; exact hm0
    · intro s hs
      obtain ⟨l0, m0, hgl0, hm0, ha64⟩ := hrel.arr64Rel s hs
      have ⟨_, hhi⟩ := tab.pos64_lt hs
      refine ⟨l0, m0, hgl0, ?_, ha64⟩
      simp only [st']; rw [Array.getElem?_set_ne hmLt (by simp [WasmLayout.memStack]; omega)]; exact hm0
    · obtain ⟨rmem, hrmem, hrr⟩ := hrel.romRel
      refine ⟨rmem, ?_, hrr⟩
      simp only [st']; rw [Array.getElem?_set_ne hmLt (by simp [WasmLayout.memStack, WasmLayout.memRom])]; exact hrmem
    · refine ⟨⟨sm', ?_, hsm'Wf⟩, hrel.trampWf.trampGlobs, hrel.trampWf.tablesEq⟩
      dsimp only [st']
      rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hmLt), Array.getElem_set_self]
  · refine ⟨fun _ _ => rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, fun _ _ _ => rfl⟩⟩
    · simp only [st']; rw [Array.getElem?_set_ne hmLt (by simp [WasmLayout.memStack, WasmLayout.memRom])]
    · simp only [st']; rw [Array.getElem?_set_ne hmLt (by simp [WasmLayout.memStack, WasmLayout.memSol])]
    · simp only [st']; rw [Array.getElem?_set_ne hmLt (by simp [WasmLayout.memStack, WasmLayout.memBuf])]
    · intro j hj
      have hjLt := hfrozLt j hj
      simp only [st']; rw [Array.getElem?_set_ne hmLt (by simp [WasmLayout.memStack, WasmLayout.memWord]; omega)]

private theorem stackMem_grow_wf {sm : MemInst}
    (hsmWf : sm.Wf ∧ sm.is64 = true ∧ sm.max = some capPages ∧ sm.pages ≤ capPages)
    (delta : Nat) (hnew : sm.pages + delta ≤ capPages) :
    let sm' : MemInst := { sm with
      pages := sm.pages + delta
      data := sm.data ++ Array.replicate (delta * pageSize) 0 }
    (sm'.Wf ∧ sm'.is64 = true ∧ sm'.max = some capPages ∧ sm'.pages ≤ capPages) ∧
    sm.data.size ≤ sm'.data.size ∧
    ∀ k (hk : k < sm.data.size), sm'.data[k]'(by simp [sm']; omega) = sm.data[k] := by
  intro sm'
  have hcap : capPages ≤ maxPages64 := by decide
  have hsz : sm'.data.size = (sm.pages + delta) * pageSize := by
    simp only [sm', Array.size_append, Array.size_replicate, hsmWf.1.1, Nat.add_mul]
  refine ⟨⟨⟨hsz, by dsimp [sm']; rw [hsmWf.2.1]; simp only [maxPagesOf, ↓reduceIte]; omega,
      fun mx hmx => by dsimp [sm'] at hmx ⊢; rw [hsmWf.2.2.1] at hmx; cases hmx; exact hnew⟩,
    hsmWf.2.1, hsmWf.2.2.1, hnew⟩, by simp [sm'], fun k hk => by simp only [sm']; exact Array.getElem_append_left hk⟩

/-- Soundness of `fnStackGrow (needWords : i64) -> ()` for ALL fuels and ALL `GrowOracle`s.
    Never traps: either sets `gStatus := 1` (clean resource exhaustion) or grows `memStack`
    so `needWords ≤ sm'.pages * 8192` while preserving all L state and existing `memStack` bytes. -/
theorem evalCall_fnStackGrow {tab : L.Tab} {Lyt : WasmLayout} {mod : Module} {frozenRO : Bool}
    {m : L.Mem} {st : Store}
    (hm : ModuleWfFor tab Lyt mod) (hrel : MemRel tab Lyt frozenRO m st)
    (hfrozLt : ∀ j ∈ Lyt.frozenW, j < Lyt.nw)
    (oracle : GrowOracle) (fuel : Nat) (needWords : UInt64) :
    evalCall mod oracle fuel Lyt.fnStackGrow [.i64 needWords] st = .exhausted ∨
    ∃ st',
      evalCall mod oracle fuel Lyt.fnStackGrow [.i64 needWords] st = .ok [] st' ∧
      (st'.globals[Lyt.gStatus]? = some (.i32 1) ∨
       (st'.globals = st.globals ∧
        MemRel tab Lyt frozenRO m st' ∧
        LFrame tab Lyt frozenRO m m st st' ∧
        needWords.toNat ≤ capWords ∧
        ∃ sm sm',
          st.mems[Lyt.memStack]? = some sm ∧
          st'.mems[Lyt.memStack]? = some sm' ∧
          ∃ hsz : sm.data.size ≤ sm'.data.size,
            needWords.toNat ≤ sm'.pages * 8192 ∧
            ∀ k (hk : k < sm.data.size), sm'.data[k]'(Nat.lt_of_lt_of_le hk hsz) = sm.data[k])) := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel =>
    have hmax1 : 1 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    obtain ⟨sm, hsmGet, hsmWf⟩ := hrel.trampWf.stackMem
    have ⟨hmLt, hsmArr⟩ := Array.getElem?_eq_some_iff.mp hsmGet
    have hcapW : capWords = 2 ^ 31 := rfl
    have hcapP : capPages = 262144 := rfl
    have hstatLt : Lyt.gStatus < st.globals.size := by
      rw [hrel.globsSize]; simp [WasmLayout.gStatus, WasmLayout.totalGlobals, WasmLayout.gSolLen]
    have hstatGet : st.globals[Lyt.gStatus]'hstatLt = .i32 0 := by
      have h := hrel.statusVal; rw [Array.getElem?_eq_getElem hstatLt] at h; exact Option.some.inj h
    have hstatDecl : mod.globals[Lyt.gStatus]? = some { ty := .i32, mutable := true, init := .i32 0 } := by
      rw [hm.globalsEq]; rfl
    let locs0 : Array Val := #[.i64 needWords, .i64 0, .i64 0, .i64 0]
    let kL := evalLoop mod oracle fuel
    let kC := evalCall mod oracle fuel
    have hunf : evalCall mod oracle (fuel + 1) Lyt.fnStackGrow [.i64 needWords] st =
        match stepInstrs mod oracle kL kC 0 [0] Lyt.mkFnStackGrow.body [] locs0 st with
        | Outcome.normal [] _ st' => CallResult.ok [] st'
        | Outcome.normal (_ :: _) _ _ => CallResult.trap
        | Outcome.br 0 [] _ st' => CallResult.ok [] st'
        | Outcome.br 0 (_ :: _) _ _ => CallResult.trap
        | Outcome.br (_ + 1) _ _ _ => CallResult.trap
        | Outcome.ret [] st' => CallResult.ok [] st'
        | Outcome.ret (_ :: _) _ => CallResult.trap
        | Outcome.trap => CallResult.trap
        | Outcome.exhausted => CallResult.exhausted := by
      simp only [evalCall, mod_fnStackGrow hm, hm.typesEq, WasmLayout.mkFnStackGrow,
        typeSection_tyVoid Lyt hmax1, List.replicate_succ, List.replicate_zero,
        valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        Func.flatLocals, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        ValType.defaultVal, List.length_nil]
      change (match stepInstrs mod oracle kL kC 0 [0] Lyt.mkFnStackGrow.body [] locs0 st with
        | Outcome.normal stk _ st' =>
          if (stk.length == 0 && valsMatchTypes stk.reverse []) = true then CallResult.ok stk.reverse st' else CallResult.trap
        | Outcome.br 0 stk _ st' =>
          if (stk.length == 0 && valsMatchTypes stk.reverse []) = true then CallResult.ok stk.reverse st' else CallResult.trap
        | Outcome.br (_ + 1) _ _ _ => CallResult.trap
        | Outcome.ret vals st' =>
          if (vals.length == 0 && valsMatchTypes vals.reverse []) = true then CallResult.ok vals.reverse st' else CallResult.trap
        | Outcome.trap => CallResult.trap
        | Outcome.exhausted => CallResult.exhausted) =
        (match stepInstrs mod oracle kL kC 0 [0] Lyt.mkFnStackGrow.body [] locs0 st with
        | Outcome.normal [] _ st' => CallResult.ok [] st'
        | Outcome.normal (_ :: _) _ _ => CallResult.trap
        | Outcome.br 0 [] _ st' => CallResult.ok [] st'
        | Outcome.br 0 (_ :: _) _ _ => CallResult.trap
        | Outcome.br (_ + 1) _ _ _ => CallResult.trap
        | Outcome.ret [] st' => CallResult.ok [] st'
        | Outcome.ret (_ :: _) _ => CallResult.trap
        | Outcome.trap => CallResult.trap
        | Outcome.exhausted => CallResult.exhausted)
      cases stepInstrs mod oracle kL kC 0 [0] Lyt.mkFnStackGrow.body [] locs0 st with
      | normal stk' _ _ => cases stk' <;> rfl
      | br d vals _ _ => cases d with | zero => cases vals <;> rfl | succ _ => rfl
      | ret vals _ => cases vals <;> rfl
      | trap => rfl
      | exhausted => rfl
    rw [hunf]
    -- Split body into prefix check, fast-path check, and grow path
    let bCap : List Instr := [
      .local_get 0, .i64_const (UInt64.ofNat capWords), .i64_gt_u,
      .if_ .empty [.i32_const 1, .global_set Lyt.gStatus, .ret] []]
    let bFast : List Instr := [
      .memory_size Lyt.memStack, .local_tee 1,
      .i64_const 13, .i64_shl,
      .local_get 0, .i64_ge_u,
      .if_ .empty [.ret] []]
    let bGrow1 : List Instr := [
      .local_get 0, .i64_const 1, .i64_sub, .i64_const 13, .i64_shr_u,
      .i64_const 1, .i64_add, .local_set 2]
    let bGrow2 : List Instr := [
      .local_get 1,
      .local_get 1, .i64_const 256, .i64_lt_u,
      .if_ (.val .i64) [.local_get 1] [.i64_const 256],
      .i64_add, .local_set 3]
    let bGrow3 : List Instr := [
      .local_get 3, .i64_const (UInt64.ofNat capPages), .i64_gt_u,
      .if_ .empty [.i64_const (UInt64.ofNat capPages), .local_set 3] []]
    let bGrow4 : List Instr := [
      .local_get 3, .local_get 2, .i64_lt_u,
      .if_ .empty [.local_get 2, .local_set 3] []]
    let bGrow5 : List Instr := [
      .local_get 3, .local_get 1, .i64_sub,
      .memory_grow Lyt.memStack,
      .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
      .if_ .empty [
        .local_get 2, .local_get 1, .i64_sub,
        .memory_grow Lyt.memStack,
        .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
        .if_ .empty [.i32_const 1, .global_set Lyt.gStatus] []
      ] []]
    have hbodySplit : Lyt.mkFnStackGrow.body =
        bCap ++ (bFast ++ (bGrow1 ++ (bGrow2 ++ (bGrow3 ++ (bGrow4 ++ bGrow5))))) := rfl
    rw [hbodySplit, stepInstrs_append]
    -- Step 1: check needWords > capWords
    have hcapU64 : (UInt64.ofNat capWords).toNat = capWords := u64_ofNat_toNat_of_lt (by omega)
    have h1ne0 : ((1 : UInt32) != 0) = true := by decide
    by_cases hgtCap : capWords < needWords.toNat
    · have hltU : UInt64.ofNat capWords < needWords := by
        rw [UInt64.lt_iff_toNat_lt, hcapU64]; exact hgtCap
      let stExh : Store := { st with globals := st.globals.set Lyt.gStatus (.i32 1) hstatLt }
      have hbCap : stepInstrs mod oracle kL kC 0 [0] bCap [] locs0 st = .ret [] stExh := by
        simp only [bCap, stepInstrs, stepInstr, locs0, toArray_getElem?_zero, hltU,
          decide_true, boolToI32_true, h1ne0, hstatDecl, hstatLt,
          ↓reduceDIte, hstatGet, Val.ty, beq_self_eq_true, ↓reduceIte, popN,
          List.length_nil, Nat.le_refl, List.take_zero, List.drop_zero, stExh]
      rw [hbCap]; right
      refine ⟨stExh, rfl, Or.inl ?_⟩
      dsimp only [stExh]
      rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hstatLt), Array.getElem_set_self]
    · have hleCap : needWords.toNat ≤ capWords := by omega
      have hnotGt : ¬ (UInt64.ofNat capWords < needWords) := by
        rw [UInt64.lt_iff_toNat_lt, hcapU64]; omega
      have hbCap : stepInstrs mod oracle kL kC 0 [0] bCap [] locs0 st = .normal [] locs0 st := by
        simp only [bCap, stepInstrs, stepInstr, locs0, toArray_getElem?_zero, hnotGt,
          decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes, beq_self_eq_true,
          Bool.and_self, List.nil_append]
      rw [hbCap]; dsimp only []
      rw [stepInstrs_append]
      -- Step 2: check fast path (curPages * 8192 ≥ needWords)
      have hpagesLe : sm.pages ≤ capPages := hsmWf.2.2.2
      have hpagesLt : sm.pages < 2 ^ 64 := by omega
      let locs1 : Array Val := #[.i64 needWords, .i64 (UInt64.ofNat sm.pages), .i64 0, .i64 0]
      have hshl13 : (UInt64.ofNat sm.pages <<< 13).toNat = sm.pages * 8192 :=
        u64_shl13_pages hpagesLe
      by_cases hfast : needWords.toNat ≤ sm.pages * 8192
      · have hgeU : needWords ≤ UInt64.ofNat sm.pages <<< 13 := by
          rw [UInt64.le_iff_toNat_le, hshl13]; exact hfast
        have hlocs1Eq : locs0.set 1 (.i64 (UInt64.ofNat sm.pages)) (by simp [locs0]) = locs1 := rfl
        have hbFast : stepInstrs mod oracle kL kC 0 [0] bFast [] locs0 st = .ret [] st := by
          simp only [bFast, stepInstrs, stepInstr, hsmGet, hsmWf.2.1, ↓reduceIte,
            show 1 < locs0.size by simp [locs0], ↓reduceDIte,
            show locs0[1]'(by simp [locs0]) = .i64 0 from rfl,
            Val.ty, beq_self_eq_true, hlocs1Eq, locs1, toArray_getElem?_zero, hgeU, decide_true,
            boolToI32_true, h1ne0, popN, List.length_nil, Nat.le_refl, List.take_zero, List.drop_zero]
        rw [hbFast]; right
        exact ⟨st, rfl, Or.inr ⟨rfl, hrel, LFrame.refl _ _ _ _ _, hleCap, sm, sm, hsmGet, hsmGet,
          Nat.le_refl _, hfast, fun _ _ => rfl⟩⟩
      · have hltCur : sm.pages * 8192 < needWords.toNat := by omega
        have hnotGe : ¬ (needWords ≤ UInt64.ofNat sm.pages <<< 13) := by
          rw [UInt64.le_iff_toNat_le, hshl13]; omega
        have hlocs1Eq : locs0.set 1 (.i64 (UInt64.ofNat sm.pages)) (by simp [locs0]) = locs1 := rfl
        have hbFast : stepInstrs mod oracle kL kC 0 [0] bFast [] locs0 st = .normal [] locs1 st := by
          simp only [bFast, stepInstrs, stepInstr, hsmGet, hsmWf.2.1, ↓reduceIte,
            show 1 < locs0.size by simp [locs0], ↓reduceDIte,
            show locs0[1]'(by simp [locs0]) = .i64 0 from rfl,
            Val.ty, beq_self_eq_true, hlocs1Eq, locs1, toArray_getElem?_zero, hnotGe, decide_false,
            boolToI32_false, bne_self_eq_false, Bool.false_eq_true,
            BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
            Bool.and_self, List.nil_append]
        rw [hbFast]; dsimp only []
        -- Step 3: needPages = ((needWords - 1) >>> 13) + 1
        let need : Nat := (needWords.toNat - 1) / 8192 + 1
        have hneedPos : 1 ≤ needWords.toNat := by omega
        have hneedLe : need ≤ capPages := by omega
        have hcurLtNeed : sm.pages < need := by omega
        have hneedCovers : needWords.toNat ≤ need * 8192 := by omega
        have hsub1 : (needWords - 1).toNat = needWords.toNat - 1 := by
          have h1le : (1 : UInt64) ≤ needWords := by
            rw [UInt64.le_iff_toNat_le, show (1 : UInt64).toNat = 1 by decide]; exact hneedPos
          rw [UInt64.toNat_sub_of_le _ _ h1le, show (1 : UInt64).toNat = 1 by decide]
        have hneedVal : ((needWords - 1) >>> 13) + 1 = UInt64.ofNat need := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, u64_shr13, hsub1, show (1 : UInt64).toNat = 1 by decide,
            Nat.mod_eq_of_lt (by omega), u64_ofNat_toNat_of_lt (by omega)]
        let locs2 : Array Val := #[.i64 needWords, .i64 (UInt64.ofNat sm.pages), .i64 (UInt64.ofNat need), .i64 0]
        have hlocs2Eq : locs1.set 2 (.i64 (UInt64.ofNat need)) (by simp [locs1]) = locs2 := rfl
        have hbGrow1 : stepInstrs mod oracle kL kC 0 [0] bGrow1 [] locs1 st = .normal [] locs2 st := by
          simp only [bGrow1, stepInstrs, stepInstr, locs1, toArray_getElem?_zero, hneedVal,
            show 2 < locs1.size by simp [locs1], ↓reduceDIte,
            show locs1[2]'(by simp [locs1]) = .i64 0 from rfl,
            Val.ty, beq_self_eq_true, ↓reduceIte, hlocs2Eq]
        rw [stepInstrs_append, hbGrow1]; dsimp only []
        -- Step 4: want1 = cur + min(cur, 256)
        let want1 : Nat := sm.pages + (if sm.pages < 256 then sm.pages else 256)
        have hwant1Lt : want1 < 2 ^ 64 := by dsimp only [want1]; split <;> omega
        have hcur256 : decide (UInt64.ofNat sm.pages < 256) = decide (sm.pages < 256) := by
          simp only [UInt64.lt_iff_toNat_lt, u64_ofNat_toNat_of_lt hpagesLt,
            show (256 : UInt64).toNat = 256 by decide]
        let locs3 : Array Val := #[.i64 needWords, .i64 (UInt64.ofNat sm.pages),
          .i64 (UInt64.ofNat need), .i64 (UInt64.ofNat want1)]
        have hlocs3Eq : locs2.set 3 (.i64 (UInt64.ofNat want1)) (by simp [locs2]) = locs3 := rfl
        have hbGrow2 : stepInstrs mod oracle kL kC 0 [0] bGrow2 [] locs2 st = .normal [] locs3 st := by
          rw [stepInstrs_cons]; simp only [stepInstr, locs2, toArray_getElem?_succ, toArray_getElem?_zero]
          rw [stepInstrs_cons]; simp only [stepInstr, toArray_getElem?_succ, toArray_getElem?_zero]
          rw [stepInstrs_cons]; simp only [stepInstr]
          rw [stepInstrs_cons]; simp only [stepInstr, hcur256]
          by_cases h256 : sm.pages < 256
          · have hadd : UInt64.ofNat sm.pages + UInt64.ofNat sm.pages = UInt64.ofNat want1 := by
              apply UInt64.toNat_inj.mp
              rw [UInt64.toNat_add, u64_ofNat_toNat_of_lt hpagesLt, u64_ofNat_toNat_of_lt hwant1Lt,
                Nat.mod_eq_of_lt (by omega)]
              simp [want1, h256]
            rw [stepInstrs_cons]
            simp only [h256, decide_true, boolToI32_true, stepInstr, h1ne0,
              ↓reduceIte, BlockType.results, List.length_singleton, stepInstrs,
              toArray_getElem?_succ, toArray_getElem?_zero, List.reverse_singleton,
              valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self, List.singleton_append,
              hadd]
            change (match (if h : 3 < locs2.size then
                if (locs2[3].ty == ValType.i64) = true then Outcome.normal [] (locs2.set 3 (.i64 (UInt64.ofNat want1)) h) st else Outcome.trap
              else Outcome.trap) with | Outcome.normal stk' locs' st' => Outcome.normal stk' locs' st' | other => other) = _
            simp only [show 3 < locs2.size by simp [locs2], ↓reduceDIte,
              show locs2[3]'(by simp [locs2]) = .i64 0 from rfl,
              Val.ty, beq_self_eq_true, ↓reduceIte, hlocs3Eq]
          · have hadd : UInt64.ofNat sm.pages + 256 = UInt64.ofNat want1 := by
              apply UInt64.toNat_inj.mp
              rw [UInt64.toNat_add, u64_ofNat_toNat_of_lt hpagesLt, show (256 : UInt64).toNat = 256 by decide,
                u64_ofNat_toNat_of_lt hwant1Lt, Nat.mod_eq_of_lt (by omega)]
              simp [want1, h256]
            rw [stepInstrs_cons]
            simp only [h256, decide_false, boolToI32_false, stepInstr, bne_self_eq_false,
              Bool.false_eq_true, ↓reduceIte, BlockType.results, List.length_singleton, stepInstrs,
              List.reverse_singleton, valsMatchTypes, Val.ty, beq_self_eq_true, Bool.and_self,
              List.singleton_append, hadd]
            change (match (if h : 3 < locs2.size then
                if (locs2[3].ty == ValType.i64) = true then Outcome.normal [] (locs2.set 3 (.i64 (UInt64.ofNat want1)) h) st else Outcome.trap
              else Outcome.trap) with | Outcome.normal stk' locs' st' => Outcome.normal stk' locs' st' | other => other) = _
            simp only [show 3 < locs2.size by simp [locs2], ↓reduceDIte,
              show locs2[3]'(by simp [locs2]) = .i64 0 from rfl,
              Val.ty, beq_self_eq_true, ↓reduceIte, hlocs3Eq]
        rw [stepInstrs_append, hbGrow2]; dsimp only []
        -- Step 5: clamp want2 = min want1 capPages
        let want2 : Nat := min want1 capPages
        have hwant2Le : want2 ≤ capPages := Nat.min_le_right _ _
        let locs4 : Array Val := #[.i64 needWords, .i64 (UInt64.ofNat sm.pages),
          .i64 (UInt64.ofNat need), .i64 (UInt64.ofNat want2)]
        have hbGrow3 : stepInstrs mod oracle kL kC 0 [0] bGrow3 [] locs3 st = .normal [] locs4 st := by
          have hgt : decide (UInt64.ofNat capPages < UInt64.ofNat want1) = decide (capPages < want1) := by
            simp only [UInt64.lt_iff_toNat_lt, u64_ofNat_toNat_of_lt hwant1Lt,
              u64_ofNat_toNat_of_lt (by omega : capPages < 2 ^ 64)]
          by_cases hc : capPages < want1
          · have hw2 : want2 = capPages := Nat.min_eq_right (Nat.le_of_lt hc)
            have hlocs4Eq : locs3.set 3 (.i64 (UInt64.ofNat capPages)) (by simp [locs3]) = locs4 := by
              simp [locs3, locs4, hw2]
            simp only [bGrow3, stepInstrs, stepInstr, locs3, toArray_getElem?_succ, toArray_getElem?_zero,
              hgt, hc, decide_true, boolToI32_true, h1ne0,
              show 3 < locs3.size by simp [locs3], ↓reduceDIte,
              show locs3[3]'(by simp [locs3]) = .i64 (UInt64.ofNat want1) from rfl,
              Val.ty, beq_self_eq_true, ↓reduceIte, hlocs4Eq,
              BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
              Bool.and_self, List.nil_append]
          · have hw2 : want2 = want1 := Nat.min_eq_left (by omega)
            simp only [bGrow3, stepInstrs, stepInstr, locs3, toArray_getElem?_succ, toArray_getElem?_zero,
              hgt, hc, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes, beq_self_eq_true,
              Bool.and_self, List.nil_append, locs4, hw2]
        rw [stepInstrs_append, hbGrow3]; dsimp only []
        -- Step 6: clamp want = max want2 need
        let want : Nat := max want2 need
        have hwantGeNeed : need ≤ want := Nat.le_max_right _ _
        have hwantLeCap : want ≤ capPages := Nat.max_le.mpr ⟨hwant2Le, hneedLe⟩
        have hcurLtWant : sm.pages < want := Nat.lt_of_lt_of_le hcurLtNeed hwantGeNeed
        let locs5 : Array Val := #[.i64 needWords, .i64 (UInt64.ofNat sm.pages),
          .i64 (UInt64.ofNat need), .i64 (UInt64.ofNat want)]
        have hbGrow4 : stepInstrs mod oracle kL kC 0 [0] bGrow4 [] locs4 st = .normal [] locs5 st := by
          have hlt : decide (UInt64.ofNat want2 < UInt64.ofNat need) = decide (want2 < need) := by
            simp only [UInt64.lt_iff_toNat_lt, u64_ofNat_toNat_of_lt (by omega : want2 < 2 ^ 64),
              u64_ofNat_toNat_of_lt (by omega : need < 2 ^ 64)]
          by_cases hc : want2 < need
          · have hw : want = need := Nat.max_eq_right (Nat.le_of_lt hc)
            have hlocs5Eq : locs4.set 3 (.i64 (UInt64.ofNat need)) (by simp [locs4]) = locs5 := by
              simp [locs4, locs5, hw]
            simp only [bGrow4, stepInstrs, stepInstr, locs4, toArray_getElem?_succ, toArray_getElem?_zero,
              hlt, hc, decide_true, boolToI32_true, h1ne0,
              show 3 < locs4.size by simp [locs4], ↓reduceDIte,
              show locs4[3]'(by simp [locs4]) = .i64 (UInt64.ofNat want2) from rfl,
              Val.ty, beq_self_eq_true, ↓reduceIte, hlocs5Eq,
              BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
              Bool.and_self, List.nil_append]
          · have hw : want = want2 := Nat.max_eq_left (by omega)
            simp only [bGrow4, stepInstrs, stepInstr, locs4, toArray_getElem?_succ, toArray_getElem?_zero,
              hlt, hc, decide_false, boolToI32_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes, beq_self_eq_true,
              Bool.and_self, List.nil_append, locs5, hw]
        rw [stepInstrs_append, hbGrow4]; dsimp only []
        -- Step 7: try amortized grow (want - cur), fallback minimal grow (need - cur), else gStatus := 1
        have hcapMax64 : capPages ≤ maxPages64 := by decide
        have hdWant : (UInt64.ofNat want - UInt64.ofNat sm.pages).toNat = want - sm.pages :=
          u64_sub_ofNat_toNat_of_le (Nat.le_of_lt hcurLtWant) (by omega)
        have hdNeed : (UInt64.ofNat need - UInt64.ofNat sm.pages).toNat = need - sm.pages :=
          u64_sub_ofNat_toNat_of_le (Nat.le_of_lt hcurLtNeed) (by omega)
        have hwantLim : sm.pages + (want - sm.pages) = want := by omega
        have hneedLim : sm.pages + (need - sm.pages) = need := by omega
        have hneNeg1 : (UInt64.ofNat sm.pages == 0xFFFFFFFFFFFFFFFF) = false := by
          apply beq_false_of_ne; intro h
          have := congrArg UInt64.toNat h
          rw [u64_ofNat_toNat_of_lt hpagesLt] at this
          simp only [show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 by decide] at this; omega
        have hgrow1 :
            stepInstr mod oracle kL kC 0 [0] (.memory_grow Lyt.memStack)
              [.i64 (UInt64.ofNat want - UInt64.ofNat sm.pages)] locs5 st =
            if oracle st.growCount Lyt.memStack (want - sm.pages) then
              .normal [.i64 (UInt64.ofNat sm.pages)] locs5
                { st with
                  mems := st.mems.set Lyt.memStack
                    { sm with pages := want, data := sm.data ++ Array.replicate ((want - sm.pages) * pageSize) 0 } hmLt
                  growCount := st.growCount + 1 }
            else
              .normal [.i64 0xFFFFFFFFFFFFFFFF] locs5 { st with growCount := st.growCount + 1 } := by
          simp only [stepInstr, hmLt, ↓reduceDIte, hsmArr, hsmWf.2.1, memAddrNat, hdWant,
            maxPagesOf, ↓reduceIte, hsmWf.2.2.1, Option.getD_some, hwantLim,
            show want ≤ maxPages64 by omega, hwantLeCap, decide_true, Bool.and_true]
        rw [show bGrow5 = [.local_get 3, .local_get 1, .i64_sub] ++ ([.memory_grow Lyt.memStack] ++
            [.i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
             .if_ .empty [
               .local_get 2, .local_get 1, .i64_sub, .memory_grow Lyt.memStack,
               .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
               .if_ .empty [.i32_const 1, .global_set Lyt.gStatus] []] []]) from rfl]
        rw [stepInstrs_append]
        have hsub1_step : stepInstrs mod oracle kL kC 0 [0] [.local_get 3, .local_get 1, .i64_sub] [] locs5 st =
            .normal [.i64 (UInt64.ofNat want - UInt64.ofNat sm.pages)] locs5 st := by
          simp only [stepInstrs, stepInstr, locs5, toArray_getElem?_succ, toArray_getElem?_zero]
        rw [hsub1_step]; dsimp only []; rw [stepInstrs_append, stepInstrs_cons, hgrow1]
        cases hor1 : oracle st.growCount Lyt.memStack (want - sm.pages) with
        | true =>
          simp only [↓reduceIte, stepInstrs_nil]
          let sm1 : MemInst := { sm with pages := want, data := sm.data ++ Array.replicate ((want - sm.pages) * pageSize) 0 }
          let st1 : Store := { st with mems := st.mems.set Lyt.memStack sm1 hmLt, growCount := st.growCount + 1 }
          have hfin : stepInstrs mod oracle kL kC 0 [0]
              [.i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
               .if_ .empty [
                 .local_get 2, .local_get 1, .i64_sub, .memory_grow Lyt.memStack,
                 .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
                 .if_ .empty [.i32_const 1, .global_set Lyt.gStatus] []] []]
              [.i64 (UInt64.ofNat sm.pages)] locs5 st1 = .normal [] locs5 st1 := by
            simp only [stepInstrs, stepInstr, hneNeg1, boolToI32_false, bne_self_eq_false,
              Bool.false_eq_true, ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil,
              valsMatchTypes, beq_self_eq_true, Bool.and_self, List.nil_append]
          rw [hfin]; right
          obtain ⟨hsm1Wf, hsz1, _⟩ := stackMem_grow_wf hsmWf (want - sm.pages) (by omega)
          have hsm1Eq : sm1 = { sm with pages := sm.pages + (want - sm.pages), data := sm.data ++ Array.replicate ((want - sm.pages) * pageSize) 0 } := by
            simp only [sm1, hwantLim]
          rw [← hsm1Eq] at hsm1Wf hsz1
          obtain ⟨hrel1, hfr1⟩ := memRel_updateStackMem hm hrel hfrozLt hmLt sm1 (st.growCount + 1) hsm1Wf
          refine ⟨st1, rfl, Or.inr ⟨rfl, hrel1, hfr1, hleCap, sm, sm1, hsmGet, ?_, hsz1,
            Nat.le_trans hneedCovers (Nat.mul_le_mul_right 8192 hwantGeNeed),
            fun k hk => by dsimp only [sm1]; exact Array.getElem_append_left hk⟩⟩
          dsimp only [st1]
          rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hmLt), Array.getElem_set_self]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, stepInstrs_nil]
          let st1 : Store := { st with growCount := st.growCount + 1 }
          have hgrow2 :
              stepInstr mod oracle kL kC 0 [0, 0] (.memory_grow Lyt.memStack)
                [.i64 (UInt64.ofNat need - UInt64.ofNat sm.pages)] locs5 st1 =
              if oracle (st.growCount + 1) Lyt.memStack (need - sm.pages) then
                .normal [.i64 (UInt64.ofNat sm.pages)] locs5
                  { st with
                    mems := st.mems.set Lyt.memStack
                      { sm with pages := need, data := sm.data ++ Array.replicate ((need - sm.pages) * pageSize) 0 } hmLt
                    growCount := st.growCount + 2 }
              else
                .normal [.i64 0xFFFFFFFFFFFFFFFF] locs5 { st with growCount := st.growCount + 2 } := by
            simp only [stepInstr, st1, hmLt, ↓reduceDIte, hsmArr, hsmWf.2.1, memAddrNat, hdNeed,
              maxPagesOf, ↓reduceIte, hsmWf.2.2.1, Option.getD_some, hneedLim,
              show need ≤ maxPages64 by omega, hneedLe, decide_true, Bool.and_true]
          rw [stepInstrs_cons]; simp only [stepInstr]
          rw [stepInstrs_cons]; simp only [stepInstr, beq_self_eq_true, boolToI32_true]
          rw [stepInstrs_cons, stepInstr_if_empty_true]
          rw [show ([.local_get 2, .local_get 1, .i64_sub, .memory_grow Lyt.memStack,
              .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
              .if_ .empty [.i32_const 1, .global_set Lyt.gStatus] []] : List Instr) =
            [.local_get 2, .local_get 1, .i64_sub] ++ ([.memory_grow Lyt.memStack] ++
            [.i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
             .if_ .empty [.i32_const 1, .global_set Lyt.gStatus] []]) from rfl]
          rw [stepInstrs_append]
          have hsub2_step : stepInstrs mod oracle kL kC 0 [0, 0] [.local_get 2, .local_get 1, .i64_sub] [] locs5 st1 =
              .normal [.i64 (UInt64.ofNat need - UInt64.ofNat sm.pages)] locs5 st1 := by
            simp only [stepInstrs, stepInstr, locs5, toArray_getElem?_succ, toArray_getElem?_zero]
          rw [hsub2_step]; dsimp only []; rw [stepInstrs_append, stepInstrs_cons, hgrow2]
          cases hor2 : oracle (st.growCount + 1) Lyt.memStack (need - sm.pages) with
          | true =>
            simp only [↓reduceIte, stepInstrs_nil]
            let sm2 : MemInst := { sm with pages := need, data := sm.data ++ Array.replicate ((need - sm.pages) * pageSize) 0 }
            let st2 : Store := { st with mems := st.mems.set Lyt.memStack sm2 hmLt, growCount := st.growCount + 2 }
            have hfin2 : stepInstrs mod oracle kL kC 0 [0, 0]
                [.i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
                 .if_ .empty [.i32_const 1, .global_set Lyt.gStatus] []]
                [.i64 (UInt64.ofNat sm.pages)] locs5 st2 = .normal [] locs5 st2 := by
              simp only [stepInstrs, stepInstr, hneNeg1, boolToI32_false, bne_self_eq_false,
                Bool.false_eq_true, ↓reduceIte, BlockType.results, List.length_nil, List.reverse_nil,
                valsMatchTypes, beq_self_eq_true, Bool.and_self, List.nil_append]
            rw [hfin2]; dsimp only []; right
            obtain ⟨hsm2Wf, hsz2, _⟩ := stackMem_grow_wf hsmWf (need - sm.pages) (by omega)
            have hsm2Eq : sm2 = { sm with pages := sm.pages + (need - sm.pages), data := sm.data ++ Array.replicate ((need - sm.pages) * pageSize) 0 } := by
              simp only [sm2, hneedLim]
            rw [← hsm2Eq] at hsm2Wf hsz2
            obtain ⟨hrel2, hfr2⟩ := memRel_updateStackMem hm hrel hfrozLt hmLt sm2 (st.growCount + 2) hsm2Wf
            refine ⟨st2, rfl, Or.inr ⟨rfl, hrel2, hfr2, hleCap, sm, sm2, hsmGet, ?_, hsz2,
              hneedCovers, fun k hk => by dsimp only [sm2]; exact Array.getElem_append_left hk⟩⟩
            dsimp only [st2]
            rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hmLt), Array.getElem_set_self]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, stepInstrs_nil]
            let st2 : Store := { st with growCount := st.growCount + 2 }
            let stExh : Store := { st2 with globals := st2.globals.set Lyt.gStatus (.i32 1) hstatLt }
            have hfin2 : stepInstrs mod oracle kL kC 0 [0, 0]
                [.i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq,
                 .if_ .empty [.i32_const 1, .global_set Lyt.gStatus] []]
                [.i64 0xFFFFFFFFFFFFFFFF] locs5 st2 = .normal [] locs5 stExh := by
              simp only [stepInstrs, stepInstr, beq_self_eq_true, boolToI32_true, h1ne0,
                hstatDecl, st2, hstatLt, ↓reduceDIte, hstatGet, Val.ty, ↓reduceIte, stExh,
                BlockType.results, List.length_nil, List.reverse_nil, valsMatchTypes,
                Bool.and_self, List.nil_append]
            rw [hfin2]; dsimp only []; right
            refine ⟨stExh, rfl, Or.inl ?_⟩
            dsimp only [stExh, st2]
            rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hstatLt), Array.getElem_set_self]

end ConAguaWasm.Compiler

