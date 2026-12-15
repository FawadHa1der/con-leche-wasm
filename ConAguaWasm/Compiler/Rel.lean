import ConAgua.L.Semantics
import ConAguaWasm.Compiler.Wf
import ConAguaWasm.Wasm.Semantics

/-!
# Simulation Relations & Byte-Level Lemmas (`ConAguaWasm.Compiler.Rel`)

Defines the simulation invariant relating an `L.Mem` + `L.Locals` to a WebAssembly 3.0
multi-memory `Wasm.Store` + local frame:
- `Arr8Rel`: byte array in its own linear memory.
- `Arr64Rel`: demand-grown, zero-tailed 64-bit word array in its own linear memory.
- `RomRel`: read-only constant ROM linear memory.
- `MemRel`: full state correspondence + `gFrozenRO` read-only guard tracking.
- `LocRel`: L locals `[0, nlocals)` stored in Wasm `i64` locals `[0, nlocals + 6)`.
- Byte-level little-endian read/write lemmas matching `L.le64`, `L.half32`, `L.half32b`, `L.setHalf32`.
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-! ## Little-endian byte/word arithmetic lemmas -/

theorem readU8_eq_some {data : Array UInt8} {off : Nat} (h : off < data.size) :
    readU8 data off = some data[off] := by
  simp [readU8, h]

theorem writeU8_eq_some {data : Array UInt8} {off : Nat} (v : UInt8) (h : off < data.size) :
    writeU8 data off v = some (data.set off v) := by
  simp [writeU8, h]

/-- `readU64LE` agrees exactly with `L.le64`. -/
theorem readU64LE_eq_le64 {data : Array UInt8} {off : Nat} (h : off + 8 ≤ data.size) :
    readU64LE data off = some (L.le64 data off) := by
  simp only [readU64LE, h, ↓reduceDIte, Option.some.injEq, L.le64,
    List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.foldr_append, List.foldr_cons, List.foldr_nil, Nat.add_zero]
  have hget : ∀ k (hk : k < 8), data[off + k]! = data[off + k]'(by omega) := by
    intro k hk; simp [getElem!_pos, show off + k < data.size by omega]
  have hget0 : data[off]! = data[off]'(by omega) := by simp [getElem!_pos, show off < data.size by omega]
  rw [hget0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
      hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]
  congr 1; omega

theorem readU64LE_congr {d1 d2 : Array UInt8} {off : Nat}
    (h1 : off + 8 ≤ d1.size) (h2 : off + 8 ≤ d2.size)
    (heq : ∀ k (hk : k < 8), d1[off + k]'(by omega) = d2[off + k]'(by omega)) :
    readU64LE d1 off = readU64LE d2 off := by
  simp only [readU64LE, h1, h2, ↓reduceDIte, Option.some.injEq]
  have e0 := heq 0 (by omega); simp only [Nat.add_zero] at e0
  rw [e0, heq 1 (by omega), heq 2 (by omega), heq 3 (by omega),
      heq 4 (by omega), heq 5 (by omega), heq 6 (by omega), heq 7 (by omega)]

theorem readU64LE_zero {data : Array UInt8} {off : Nat} (h : off + 8 ≤ data.size)
    (hz : ∀ k (hk : k < 8), data[off + k]'(by omega) = 0) :
    readU64LE data off = some 0 := by
  simp only [readU64LE, h, ↓reduceDIte, Option.some.injEq]
  have e0 := hz 0 (by omega); simp only [Nat.add_zero] at e0
  rw [e0, hz 1 (by omega), hz 2 (by omega), hz 3 (by omega),
      hz 4 (by omega), hz 5 (by omega), hz 6 (by omega), hz 7 (by omega)]
  rfl

private theorem getElem_setIfInBounds_self' {α : Type} (a : Array α) (i : Nat) (v : α)
    (hi : i < a.size) :
    (a.setIfInBounds i v)[i]'(by simp [hi]) = v := by
  simp [Array.setIfInBounds, hi]

private theorem getElem_setIfInBounds_ne' {α : Type} (a : Array α) (i j : Nat) (v : α)
    (hj : j < a.size) (hne : i ≠ j) :
    (a.setIfInBounds i v)[j]'(by simp [hj]) = a[j] := by
  by_cases hi : i < a.size
  · simp only [Array.setIfInBounds, hi, ↓reduceDIte]
    exact Array.getElem_set_ne hi hj hne
  · simp [Array.setIfInBounds, hi]

theorem readU64LE_writeU64LE_same {data : Array UInt8} {off : Nat} {v : UInt64}
    (h : off + 8 ≤ data.size) :
    ∃ data', writeU64LE data off v = some data' ∧
      ∃ (hsz : data'.size = data.size),
        readU64LE data' off = some v ∧
        ∀ k (hk : k < data.size), (k < off ∨ off + 8 ≤ k) →
          data'[k]'(hsz.symm ▸ hk) = data[k] := by
  let n := v.toNat
  let d0 := data.setIfInBounds off (UInt8.ofNat (n % 256))
  let d1 := d0.setIfInBounds (off + 1) (UInt8.ofNat ((n / 256) % 256))
  let d2 := d1.setIfInBounds (off + 2) (UInt8.ofNat ((n / 65536) % 256))
  let d3 := d2.setIfInBounds (off + 3) (UInt8.ofNat ((n / 16777216) % 256))
  let d4 := d3.setIfInBounds (off + 4) (UInt8.ofNat ((n / 4294967296) % 256))
  let d5 := d4.setIfInBounds (off + 5) (UInt8.ofNat ((n / 1099511627776) % 256))
  let d6 := d5.setIfInBounds (off + 6) (UInt8.ofNat ((n / 281474976710656) % 256))
  let d7 := d6.setIfInBounds (off + 7) (UInt8.ofNat ((n / 72057594037927936) % 256))
  have hsz : d7.size = data.size := by simp [d7, d6, d5, d4, d3, d2, d1, d0]
  have hget_outside : ∀ k (hk : k < data.size), (k < off ∨ off + 8 ≤ k) →
      d7[k]'(hsz.symm ▸ hk) = data[k] := by
    intro k hk hdisj
    simp only [d7, d6, d5, d4, d3, d2, d1, d0]
    rw [getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ hk (by omega)]
  have hwr : writeU64LE data off v = some d7 := by
    simp only [writeU64LE, h, ↓reduceIte, Array.set!_eq_setIfInBounds]
    rfl
  refine ⟨d7, hwr, hsz, ?_, hget_outside⟩
  have h7 : off + 8 ≤ d7.size := by omega
  simp only [readU64LE, h7, ↓reduceDIte, Option.some.injEq]
  have g0 : d7[off]'(by omega) = UInt8.ofNat (n % 256) := by
    simp only [d7, d6, d5, d4, d3, d2, d1, d0]
    rw [getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_self' _ _ _ (by omega)]
  have g1 : d7[off + 1]'(by omega) = UInt8.ofNat ((n / 256) % 256) := by
    simp only [d7, d6, d5, d4, d3, d2, d1, d0]
    rw [getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_self' _ _ _ (by simp; omega)]
  have g2 : d7[off + 2]'(by omega) = UInt8.ofNat ((n / 65536) % 256) := by
    simp only [d7, d6, d5, d4, d3, d2, d1, d0]
    rw [getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_self' _ _ _ (by simp; omega)]
  have g3 : d7[off + 3]'(by omega) = UInt8.ofNat ((n / 16777216) % 256) := by
    simp only [d7, d6, d5, d4, d3, d2, d1, d0]
    rw [getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_self' _ _ _ (by simp; omega)]
  have g4 : d7[off + 4]'(by omega) = UInt8.ofNat ((n / 4294967296) % 256) := by
    simp only [d7, d6, d5, d4, d3, d2, d1, d0]
    rw [getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_self' _ _ _ (by simp; omega)]
  have g5 : d7[off + 5]'(by omega) = UInt8.ofNat ((n / 1099511627776) % 256) := by
    simp only [d7, d6, d5, d4, d3, d2, d1, d0]
    rw [getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_self' _ _ _ (by simp; omega)]
  have g6 : d7[off + 6]'(by omega) = UInt8.ofNat ((n / 281474976710656) % 256) := by
    simp only [d7, d6, d5, d4, d3, d2, d1, d0]
    rw [getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
        getElem_setIfInBounds_self' _ _ _ (by simp; omega)]
  have g7 : d7[off + 7]'(by omega) = UInt8.ofNat ((n / 72057594037927936) % 256) := by
    simp only [d7, d6, d5, d4, d3, d2, d1, d0]
    rw [getElem_setIfInBounds_self' _ _ _ (by simp; omega)]
  rw [g0, g1, g2, g3, g4, g5, g6, g7]
  apply UInt64.toNat_inj.mp
  have hv := v.toNat_lt
  simp only [UInt8.toNat_ofNat', UInt64.toNat_ofNat', n]
  omega

/-- Reading low 32 bits from an 8-byte word equals `L.half32b false w`. -/
theorem readU32LE_lo_of_readU64LE {data : Array UInt8} {off : Nat} {w : UInt64}
    (h : readU64LE data off = some w) :
    ∃ u : UInt32, readU32LE data off = some u ∧ u.toUInt64 = L.half32b false w := by
  simp only [readU64LE] at h
  split at h
  · rename_i hlt
    injection h with hw
    have h4 : off + 4 ≤ data.size := by omega
    refine ⟨UInt32.ofNat (data[off].toNat + data[off + 1].toNat * 256 +
      data[off + 2].toNat * 65536 + data[off + 3].toNat * 16777216),
      by simp [readU32LE, h4], ?_⟩
    apply UInt64.toNat_inj.mp
    rw [← hw]
    have h0 := (data[off]'(by omega)).toNat_lt
    have h1 := (data[off + 1]'(by omega)).toNat_lt
    have h2 := (data[off + 2]'(by omega)).toNat_lt
    have h3 := (data[off + 3]'(by omega)).toNat_lt
    have h4' := (data[off + 4]'(by omega)).toNat_lt
    have h5 := (data[off + 5]'(by omega)).toNat_lt
    have h6 := (data[off + 6]'(by omega)).toNat_lt
    have h7 := (data[off + 7]'(by omega)).toNat_lt
    rw [show ∀ u : UInt32, u.toUInt64.toNat = u.toNat from fun u => by simp]
    simp only [UInt32.toNat_ofNat', UInt64.toNat_ofNat', L.half32b,
      Bool.false_eq_true, ↓reduceIte, UInt64.toNat_and]
    have hand : ∀ n, n &&& 4294967295 = n % 2 ^ 32 := fun n => by
      simpa using Nat.and_two_pow_sub_one_eq_mod n 32
    rw [show (4294967295 : UInt64).toNat = 4294967295 by decide, hand]
    omega
  · simp at h

/-- Reading high 32 bits from an 8-byte word equals `L.half32b true w`. -/
theorem readU32LE_hi_of_readU64LE {data : Array UInt8} {off : Nat} {w : UInt64}
    (h : readU64LE data off = some w) :
    ∃ u : UInt32, readU32LE data (off + 4) = some u ∧ u.toUInt64 = L.half32b true w := by
  simp only [readU64LE] at h
  split at h
  · rename_i hlt
    injection h with hw
    have h4 : off + 4 + 4 ≤ data.size := by omega
    refine ⟨UInt32.ofNat (data[off + 4].toNat + data[off + 4 + 1].toNat * 256 +
      data[off + 4 + 2].toNat * 65536 + data[off + 4 + 3].toNat * 16777216),
      by simp [readU32LE, h4], ?_⟩
    apply UInt64.toNat_inj.mp
    rw [← hw]
    have h0 := (data[off]'(by omega)).toNat_lt
    have h1 := (data[off + 1]'(by omega)).toNat_lt
    have h2 := (data[off + 2]'(by omega)).toNat_lt
    have h3 := (data[off + 3]'(by omega)).toNat_lt
    have h4' := (data[off + 4]'(by omega)).toNat_lt
    have h5 := (data[off + 5]'(by omega)).toNat_lt
    have h6 := (data[off + 6]'(by omega)).toNat_lt
    have h7 := (data[off + 7]'(by omega)).toNat_lt
    rw [show ∀ u : UInt32, u.toUInt64.toNat = u.toNat from fun u => by simp]
    simp only [UInt32.toNat_ofNat', UInt64.toNat_ofNat', L.half32b,
      ↓reduceIte, UInt64.toNat_shiftRight, show (32 : UInt64).toNat = 32 by decide,
      Nat.shiftRight_eq_div_pow]
    have e5 : off + 4 + 1 = off + 5 := by omega
    have e6 : off + 4 + 2 = off + 6 := by omega
    have e7 : off + 4 + 3 = off + 7 := by omega
    simp only [e5, e6, e7, show 32 % 64 = 32 by decide]
    omega
  · simp at h

/-- Writing a 32-bit element at `4 * i` updates the containing 64-bit word via `L.setHalf32`. -/
theorem readU64LE_writeU32LE {data : Array UInt8} {idx : L.Word} {w v : L.Word}
    (h : readU64LE data (8 * (idx.toNat / 2)) = some w) :
    ∃ data', writeU32LE data (4 * idx.toNat) v.toUInt32 = some data' ∧
      ∃ (hsz : data'.size = data.size),
        readU64LE data' (8 * (idx.toNat / 2)) = some (L.setHalf32 w idx v) ∧
        ∀ k (hk : k < data.size), (k < 8 * (idx.toNat / 2) ∨ 8 * (idx.toNat / 2) + 8 ≤ k) →
          data'[k]'(hsz.symm ▸ hk) = data[k] := by
  simp only [readU64LE] at h
  split at h
  · rename_i hlt
    injection h with hw
    let base := 8 * (idx.toNat / 2)
    let addr := 4 * idx.toNat
    let n := v.toUInt32.toNat
    have hoff_range : addr + 4 ≤ data.size := by omega
    let d0 := data.setIfInBounds addr (UInt8.ofNat (n % 256))
    let d1 := d0.setIfInBounds (addr + 1) (UInt8.ofNat ((n / 256) % 256))
    let d2 := d1.setIfInBounds (addr + 2) (UInt8.ofNat ((n / 65536) % 256))
    let d3 := d2.setIfInBounds (addr + 3) (UInt8.ofNat ((n / 16777216) % 256))
    have hsz : d3.size = data.size := by simp [d3, d2, d1, d0]
    have hwr : writeU32LE data addr v.toUInt32 = some d3 := by
      simp only [writeU32LE, hoff_range, ↓reduceIte, Array.set!_eq_setIfInBounds]; rfl
    have hget_ne : ∀ k (hk : k < data.size), (k < addr ∨ addr + 4 ≤ k) →
        d3[k]'(hsz.symm ▸ hk) = data[k] := by
      intro k hk hdisj
      simp only [d3, d2, d1, d0]
      rw [getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
          getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
          getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
          getElem_setIfInBounds_ne' _ _ _ _ hk (by omega)]
    have hget_in0 : d3[addr]'(by omega) = UInt8.ofNat (n % 256) := by
      simp only [d3, d2, d1, d0]
      rw [getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
          getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
          getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
          getElem_setIfInBounds_self' _ _ _ (by omega)]
    have hget_in1 : d3[addr + 1]'(by omega) = UInt8.ofNat ((n / 256) % 256) := by
      simp only [d3, d2, d1, d0]
      rw [getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
          getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
          getElem_setIfInBounds_self' _ _ _ (by simp; omega)]
    have hget_in2 : d3[addr + 2]'(by omega) = UInt8.ofNat ((n / 65536) % 256) := by
      simp only [d3, d2, d1, d0]
      rw [getElem_setIfInBounds_ne' _ _ _ _ (by simp; omega) (by omega),
          getElem_setIfInBounds_self' _ _ _ (by simp; omega)]
    have hget_in3 : d3[addr + 3]'(by omega) = UInt8.ofNat ((n / 16777216) % 256) := by
      simp only [d3, d2, d1, d0]
      rw [getElem_setIfInBounds_self' _ _ _ (by simp; omega)]
    refine ⟨d3, hwr, hsz, ?_, fun k hk hd => hget_ne k hk (by omega)⟩
    have h8 : 8 * (idx.toNat / 2) + 8 ≤ d3.size := by omega
    simp only [readU64LE, h8, ↓reduceDIte, Option.some.injEq]
    apply UInt64.toNat_inj.mp
    rw [L.setHalf32_toNat, ← hw]
    have hv := v.toNat_lt
    have hn_eq : n = v.toNat % 4294967296 := by
      simp only [n, UInt64.toUInt32, UInt32.toNat_ofNat']
    have h0 := (data[8 * (idx.toNat / 2)]'(by omega)).toNat_lt
    have h1 := (data[8 * (idx.toNat / 2) + 1]'(by omega)).toNat_lt
    have h2 := (data[8 * (idx.toNat / 2) + 2]'(by omega)).toNat_lt
    have h3 := (data[8 * (idx.toNat / 2) + 3]'(by omega)).toNat_lt
    have h4 := (data[8 * (idx.toNat / 2) + 4]'(by omega)).toNat_lt
    have h5 := (data[8 * (idx.toNat / 2) + 5]'(by omega)).toNat_lt
    have h6 := (data[8 * (idx.toNat / 2) + 6]'(by omega)).toNat_lt
    have h7 := (data[8 * (idx.toNat / 2) + 7]'(by omega)).toNat_lt
    rcases Nat.mod_two_eq_zero_or_one idx.toNat with hpar | hpar
    · have hab : addr = base := by omega
      have g0 : d3[base]'(by omega) = UInt8.ofNat (n % 256) := by simpa [hab] using hget_in0
      have g1 : d3[base + 1]'(by omega) = UInt8.ofNat ((n / 256) % 256) := by simpa [hab] using hget_in1
      have g2 : d3[base + 2]'(by omega) = UInt8.ofNat ((n / 65536) % 256) := by simpa [hab] using hget_in2
      have g3 : d3[base + 3]'(by omega) = UInt8.ofNat ((n / 16777216) % 256) := by simpa [hab] using hget_in3
      have g4 : d3[base + 4]'(by omega) = data[base + 4]'(by omega) := hget_ne (base + 4) (by omega) (by omega)
      have g5 : d3[base + 5]'(by omega) = data[base + 5]'(by omega) := hget_ne (base + 5) (by omega) (by omega)
      have g6 : d3[base + 6]'(by omega) = data[base + 6]'(by omega) := hget_ne (base + 6) (by omega) (by omega)
      have g7 : d3[base + 7]'(by omega) = data[base + 7]'(by omega) := hget_ne (base + 7) (by omega) (by omega)
      rw [g0, g1, g2, g3, g4, g5, g6, g7]
      simp only [hpar, ↓reduceIte, UInt8.toNat_ofNat', UInt64.toNat_ofNat', hn_eq, base]
      omega
    · have hab : addr = base + 4 := by omega
      have g0 : d3[base]'(by omega) = data[base]'(by omega) := hget_ne base (by omega) (by omega)
      have g1 : d3[base + 1]'(by omega) = data[base + 1]'(by omega) := hget_ne (base + 1) (by omega) (by omega)
      have g2 : d3[base + 2]'(by omega) = data[base + 2]'(by omega) := hget_ne (base + 2) (by omega) (by omega)
      have g3 : d3[base + 3]'(by omega) = data[base + 3]'(by omega) := hget_ne (base + 3) (by omega) (by omega)
      have g4 : d3[base + 4]'(by omega) = UInt8.ofNat (n % 256) := by simpa [hab] using hget_in0
      have g5 : d3[base + 5]'(by omega) = UInt8.ofNat ((n / 256) % 256) := by
        simpa [show addr + 1 = base + 5 by omega] using hget_in1
      have g6 : d3[base + 6]'(by omega) = UInt8.ofNat ((n / 65536) % 256) := by
        simpa [show addr + 2 = base + 6 by omega] using hget_in2
      have g7 : d3[base + 7]'(by omega) = UInt8.ofNat ((n / 16777216) % 256) := by
        simpa [show addr + 3 = base + 7 by omega] using hget_in3
      rw [g0, g1, g2, g3, g4, g5, g6, g7]
      simp only [hpar, show ¬ (1 = 0) by decide, ↓reduceIte, UInt8.toNat_ofNat', UInt64.toNat_ofNat', hn_eq, base]
      omega
  · simp at h

/-! ## Array & store simulation relations -/

/-- Byte array relation: `arr` occupies the prefix `[0, arr.size)` of `memory64` `mem`. -/
structure Arr8Rel (arr : Array UInt8) (len : UInt64) (mem : MemInst) : Prop where
  memWf : mem.Wf
  is64 : mem.is64 = true
  lenLt : arr.size ≤ maxByteLen
  lenEq : len = UInt64.ofNat arr.size
  fit : arr.size ≤ mem.data.size
  bytes : ∀ i (hi : i < arr.size), mem.data[i]'(Nat.lt_of_lt_of_le hi fit) = arr[i]

/-- Demand-grown zero-tailed `memory64` word array relation. -/
structure Arr64Rel (arr : Array L.Word) (len : UInt64) (mem : MemInst) : Prop where
  memWf : mem.Wf
  is64 : mem.is64 = true
  maxEq : mem.max = some capPages
  pagesLe : mem.pages ≤ capPages
  lenLt : arr.size ≤ capWords
  lenEq : len = UInt64.ofNat arr.size
  inMem : ∀ i (hi : i < arr.size), i < mem.pages * 8192 →
    readU64LE mem.data (8 * i) = some arr[i]
  zeroTail : ∀ i (hi : i < arr.size), mem.pages * 8192 ≤ i →
    arr[i] = 0

/-- Constant ROM `memory64` linear memory relation. -/
structure RomRel (rom : List UInt8) (mem : MemInst) : Prop where
  memWf : mem.Wf
  is64 : mem.is64 = true
  lenLt : rom.length < maxByteLen
  fit : rom.length ≤ mem.data.size
  bytes : ∀ i (hi : i < rom.length), mem.data[i]'(Nat.lt_of_lt_of_le hi fit) = rom[i]

/-- Growing a zero-tailed `memory64` word memory preserves `Arr64Rel` for any `delta`! -/
theorem Arr64Rel.grow {arr : Array L.Word} {len : UInt64} {mem : MemInst}
    (h : Arr64Rel arr len mem) (delta : Nat) (hnew : mem.pages + delta ≤ capPages) :
    Arr64Rel arr len { mem with
      pages := mem.pages + delta
      data := mem.data ++ Array.replicate (delta * pageSize) 0 } := by
  have hcap : capPages ≤ maxPages64 := by decide
  have hsz_new : (mem.data ++ Array.replicate (delta * pageSize) 0).size =
      (mem.pages + delta) * pageSize := by
    simp only [Array.size_append, Array.size_replicate, h.memWf.1, Nat.add_mul]
  have hwf' : MemInst.Wf { mem with
      pages := mem.pages + delta
      data := mem.data ++ Array.replicate (delta * pageSize) 0 } :=
    ⟨hsz_new, by dsimp; rw [h.is64]; simp only [maxPagesOf, ↓reduceIte]; omega, fun mx hmx => by
      dsimp at hmx ⊢; rw [h.maxEq] at hmx; cases hmx; exact hnew⟩
  refine ⟨hwf', h.is64, h.maxEq, hnew, h.lenLt, h.lenEq, ?_, ?_⟩
  · intro i hi hlt
    dsimp only at hlt ⊢
    by_cases hold : i < mem.pages * 8192
    · have h8old : 8 * i + 8 ≤ mem.data.size := by
        rw [h.memWf.1]; simp only [pageSize]; omega
      have h8new : 8 * i + 8 ≤ (mem.data ++ Array.replicate (delta * pageSize) 0).size := by
        rw [hsz_new]; simp only [pageSize]; omega
      rw [← h.inMem i hi hold]
      apply readU64LE_congr h8new h8old
      intro k hk
      rw [Array.getElem_append_left (by omega)]
    · have hzero : arr[i] = 0 := h.zeroTail i hi (by omega)
      rw [hzero]
      have h8new : 8 * i + 8 ≤ (mem.data ++ Array.replicate (delta * pageSize) 0).size := by
        rw [hsz_new]; simp only [pageSize]; omega
      apply readU64LE_zero h8new
      intro k hk
      have hge : mem.data.size ≤ 8 * i + k := by
        rw [h.memWf.1]; simp only [pageSize]; omega
      rw [Array.getElem_append_right hge, Array.getElem_replicate]
  · intro i hi hge
    dsimp only at hge
    exact h.zeroTail i hi (Nat.le_trans (Nat.mul_le_mul_right 8192 (Nat.le_add_right _ _)) hge)

/-- Initial zero-page `memory64` memory satisfies `Arr64Rel` for `Array.replicate n 0` (`n ≤ capWords`). -/
theorem Arr64Rel.initZero (n : Nat) (hn : n ≤ capWords) :
    Arr64Rel (Array.replicate n 0) (UInt64.ofNat n)
      { pages := 0, max := some capPages, data := #[], is64 := true } := by
  refine ⟨⟨(Nat.zero_mul pageSize).symm, Nat.zero_le _, fun mx hmx => by cases hmx; exact Nat.zero_le _⟩,
    rfl, rfl, Nat.zero_le _, by simp [hn], by simp, ?_, ?_⟩
  · intro i _ hlt; simp at hlt
  · intro i hi _; simp

/-- Trampoline store invariants: `memStack` is a valid `memory64` (max `capPages`),
    globals `gFP .. gAction` hold `i64` values, and `table 0` maps `0 .. nFns - 1` to `fnOfL`. -/
structure TrampStoreWf (Lyt : WasmLayout) (st : Store) : Prop where
  stackMem : ∃ mem, st.mems[Lyt.memStack]? = some mem ∧
    mem.Wf ∧ mem.is64 = true ∧ mem.max = some capPages ∧ mem.pages ≤ capPages
  trampGlobs : ∀ g, Lyt.gFP ≤ g → g < Lyt.totalGlobals → ∃ v, st.globals[g]? = some (.i64 v)
  tablesEq : st.tables = #[((List.range Lyt.nFns).map (fun i => some (Lyt.fnOfL i))).toArray]

/-- Frame preservation for the trampoline subsystem (satisfied by all helpers, expressions,
    and direct statements, which never touch `memStack`, `gFP .. gAction`, or `tables`). -/
structure TrampFrame (Lyt : WasmLayout) (st st' : Store) : Prop where
  stackMemEq : st'.mems[Lyt.memStack]? = st.mems[Lyt.memStack]?
  trampGlobsEq : ∀ g, Lyt.gFP ≤ g → g < Lyt.totalGlobals → st'.globals[g]? = st.globals[g]?
  tablesEq : st'.tables = st.tables

theorem TrampFrame.refl (Lyt : WasmLayout) (st : Store) : TrampFrame Lyt st st :=
  ⟨rfl, fun _ _ _ => rfl, rfl⟩

theorem TrampFrame.trans {Lyt : WasmLayout} {st1 st2 st3 : Store}
    (h1 : TrampFrame Lyt st1 st2) (h2 : TrampFrame Lyt st2 st3) :
    TrampFrame Lyt st1 st3 :=
  ⟨h2.stackMemEq.trans h1.stackMemEq,
   fun g hg1 hg2 => (h2.trampGlobsEq g hg1 hg2).trans (h1.trampGlobsEq g hg1 hg2),
   h2.tablesEq.trans h1.tablesEq⟩

theorem TrampStoreWf.of_frame {Lyt : WasmLayout} {st st' : Store}
    (hw : TrampStoreWf Lyt st) (hf : TrampFrame Lyt st st') : TrampStoreWf Lyt st' where
  stackMem := by rw [hf.stackMemEq]; exact hw.stackMem
  trampGlobs := fun g h1 h2 => by rw [hf.trampGlobsEq g h1 h2]; exact hw.trampGlobs g h1 h2
  tablesEq := hf.tablesEq.trans hw.tablesEq

theorem TrampStoreWf.of_setGlob_lt {Lyt : WasmLayout} {st : Store}
    (hw : TrampStoreWf Lyt st) {idx : Nat} (hlt : idx < st.globals.size) (v : Val)
    (hidx : idx < Lyt.gFP) :
    TrampStoreWf Lyt { st with globals := st.globals.set idx v hlt } where
  stackMem := hw.stackMem
  trampGlobs := fun g h1 h2 => by
    simp only [Array.getElem?_set_ne hlt (show idx ≠ g by omega)]
    exact hw.trampGlobs g h1 h2
  tablesEq := hw.tablesEq

theorem TrampStoreWf.of_setMem_ne {Lyt : WasmLayout} {st : Store}
    (hw : TrampStoreWf Lyt st) {idx : Nat} (hlt : idx < st.mems.size) (m : MemInst)
    (hidx : idx ≠ Lyt.memStack) :
    TrampStoreWf Lyt { st with mems := st.mems.set idx m hlt } where
  stackMem := by
    simp only [Array.getElem?_set_ne hlt hidx]
    exact hw.stackMem
  trampGlobs := hw.trampGlobs
  tablesEq := hw.tablesEq

/-- Full store relation between `L.Mem` and `Wasm.Store` (when `gStatus = 0`). -/
structure MemRel (tab : L.Tab) (Lyt : WasmLayout) (frozenRO : Bool) (m : L.Mem) (st : Store) : Prop where
  memsSize : st.mems.size = Lyt.totalMems
  globsSize : st.globals.size = Lyt.totalGlobals
  statusVal : st.globals[Lyt.gStatus]? = some (.i32 0)
  frozenROVal : st.globals[Lyt.gFrozenRO]? = some (.i32 (if frozenRO then 1 else 0))
  errcodeTy : ∃ e, st.globals[Lyt.gErrcode]? = some (.i64 e)
  fuelTy : ∃ f, st.globals[Lyt.gFuel]? = some (.i64 f)
  resTy : ∀ i < Lyt.nres, ∃ v, st.globals[Lyt.gRes i]? = some (.i64 v)
  globsRel : ∀ g : L.GVar, g.id < tab.ng → st.globals[Lyt.gVar g.id]? = some (.i64 (m.glob g))
  arr8Rel : ∀ a : L.ArrId, tab.dom8 a = true →
    ∃ len mem, st.globals[Lyt.gLen (tab.pos8 a)]? = some (.i64 len) ∧
      st.mems[Lyt.memByte (tab.pos8 a)]? = some mem ∧
      Arr8Rel (m.arr8 a) len mem
  arr64Rel : ∀ s : L.TieredArray, tab.dom64 s = true →
    ∃ len mem, st.globals[Lyt.gLen (tab.pos64 s)]? = some (.i64 len) ∧
      st.mems[tab.pos64 s]? = some mem ∧
      Arr64Rel (m.arr64 s) len mem
  romRel : ∃ mem, st.mems[Lyt.memRom]? = some mem ∧ RomRel tab.rom mem
  extraGlobsTy : (∃ v, st.globals[Lyt.gSolLen]? = some (.i64 v)) ∧
                 (∃ v, st.globals[Lyt.gBufLen]? = some (.i64 v)) ∧
                 (∃ v, st.globals[Lyt.gBufPhase]? = some (.i64 v))
  trampWf : TrampStoreWf Lyt st

/-- Extra frame properties preserved by EVERY compiled L instruction and trampoline run. -/
structure LFrame (tab : L.Tab) (Lyt : WasmLayout) (frozenRO : Bool)
    (m m' : L.Mem) (st st' : Store) : Prop where
  lensEq : ∀ p < Lyt.nb + Lyt.nw, st'.globals[Lyt.gLen p]? = st.globals[Lyt.gLen p]?
  frozenROEq : st'.globals[Lyt.gFrozenRO]? = st.globals[Lyt.gFrozenRO]?
  extraGlobsEq : st'.globals[Lyt.gSolLen]? = st.globals[Lyt.gSolLen]? ∧
                 st'.globals[Lyt.gBufLen]? = st.globals[Lyt.gBufLen]? ∧
                 st'.globals[Lyt.gBufPhase]? = st.globals[Lyt.gBufPhase]?
  extraMemsEq : st'.mems[Lyt.memRom]? = st.mems[Lyt.memRom]? ∧
                st'.mems[Lyt.memSol]? = st.mems[Lyt.memSol]? ∧
                st'.mems[Lyt.memBuf]? = st.mems[Lyt.memBuf]?
  frozenKept : frozenRO = true →
    (∀ j ∈ Lyt.frozenW, st'.mems[Lyt.memWord j]? = st.mems[Lyt.memWord j]?) ∧
    (∀ s, tab.dom64 s = true → wordIdx tab s ∈ Lyt.frozenW → m'.arr64 s = m.arr64 s)

theorem LFrame.refl (tab : L.Tab) (Lyt : WasmLayout) (frozenRO : Bool) (m : L.Mem) (st : Store) :
    LFrame tab Lyt frozenRO m m st st :=
  ⟨fun _ _ => rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩⟩

theorem LFrame.trans {tab : L.Tab} {Lyt : WasmLayout} {frozenRO : Bool}
    {m1 m2 m3 : L.Mem} {st1 st2 st3 : Store}
    (h1 : LFrame tab Lyt frozenRO m1 m2 st1 st2)
    (h2 : LFrame tab Lyt frozenRO m2 m3 st2 st3) :
    LFrame tab Lyt frozenRO m1 m3 st1 st3 :=
  ⟨fun p hp => (h2.lensEq p hp).trans (h1.lensEq p hp),
   h2.frozenROEq.trans h1.frozenROEq,
   ⟨h2.extraGlobsEq.1.trans h1.extraGlobsEq.1,
    h2.extraGlobsEq.2.1.trans h1.extraGlobsEq.2.1,
    h2.extraGlobsEq.2.2.trans h1.extraGlobsEq.2.2⟩,
   ⟨h2.extraMemsEq.1.trans h1.extraMemsEq.1,
    h2.extraMemsEq.2.1.trans h1.extraMemsEq.2.1,
    h2.extraMemsEq.2.2.trans h1.extraMemsEq.2.2⟩,
   fun hf =>
     ⟨fun j hj => ((h2.frozenKept hf).1 j hj).trans ((h1.frozenKept hf).1 j hj),
      fun s hs hfw => ((h2.frozenKept hf).2 s hs hfw).trans ((h1.frozenKept hf).2 s hs hfw)⟩⟩

/-- Local variable relation: L locals `[0, nloc)` match Wasm locals `[0, nloc)`,
    at least `nloc + 6` locals exist (`nloc + 6` in direct `compileFn`, `nloc + 7` in `compileCfgFn`),
    and all locals in the Wasm frame have type `i64`. -/
structure LocRel (nloc : Nat) (loc : L.Locals) (locs : Array Val) : Prop where
  sizeGe : nloc + 6 ≤ locs.size
  allI64 : ∀ i (hi : i < locs.size), ∃ w, locs[i] = .i64 w
  agree : ∀ x < nloc, locs[x]? = some (.i64 (loc x))

/-- Agreement of all Wasm locals at index `≥ nloc + 6` (preserves `pcLoc = nloc + 6` in `compileCfgFn`). -/
def LocsAboveEq (nloc : Nat) (locs locs' : Array Val) : Prop :=
  locs'.size = locs.size ∧ ∀ k, nloc + 6 ≤ k → locs'[k]? = locs[k]?

theorem LocsAboveEq.refl (nloc : Nat) (locs : Array Val) : LocsAboveEq nloc locs locs :=
  ⟨rfl, fun _ _ => rfl⟩

theorem LocsAboveEq.trans {nloc : Nat} {a b c : Array Val}
    (h1 : LocsAboveEq nloc a b) (h2 : LocsAboveEq nloc b c) : LocsAboveEq nloc a c :=
  ⟨h2.1.trans h1.1, fun k hk => (h2.2 k hk).trans (h1.2 k hk)⟩

theorem LocsAboveEq.set_lt {nloc : Nat} {locs : Array Val} {x : Nat} (hx : x < nloc + 6)
    (hlt : x < locs.size) (v : Val) :
    LocsAboveEq nloc locs (locs.set x v hlt) :=
  ⟨by simp, fun k hk => Array.getElem?_set_ne hlt (by omega)⟩

theorem LocRel.setLoc {nloc : Nat} {loc : L.Locals} {locs : Array Val}
    (h : LocRel nloc loc locs) {x : L.Var} (hx : x < nloc) (v : L.Word) :
    LocRel nloc (fun y => if y = x then v else loc y)
      (locs.set x (.i64 v) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)) h.sizeGe)) := by
  have hsz := h.sizeGe
  have hxn : x < nloc := hx
  refine ⟨by simp [hsz], ?_, ?_⟩
  · intro i hi
    by_cases hix : i = x
    · subst hix; exact ⟨v, by simp⟩
    · rw [Array.getElem_set_ne (h := Ne.symm hix)]
      exact h.allI64 i (by simpa using hi)
  · intro y hy
    have hys : y < locs.size := by omega
    rw [Array.getElem?_eq_getElem (by simp [hys])]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [hyx, ↓reduceIte]
      rw [Array.getElem_set_ne (h := Ne.symm hyx)]
      have hg := h.agree y hy
      rw [Array.getElem?_eq_getElem hys] at hg
      exact hg

theorem LocRel.setScratch {nloc : Nat} {loc : L.Locals} {locs : Array Val}
    (h : LocRel nloc loc locs) {s : Nat} (hlo : nloc ≤ s) (hhi : s < nloc + 6) (v : L.Word) :
    LocRel nloc loc (locs.set s (.i64 v) (by have := h.sizeGe; omega)) := by
  have hsz := h.sizeGe
  refine ⟨by simp [hsz], ?_, ?_⟩
  · intro i hi
    by_cases his : i = s
    · subst his; exact ⟨v, by simp⟩
    · rw [Array.getElem_set_ne (h := Ne.symm his)]
      exact h.allI64 i (by simpa using hi)
  · intro y hy
    have hys : y < locs.size := by omega
    rw [Array.getElem?_eq_getElem (by simp [hys]), Array.getElem_set_ne (h := by omega)]
    have hg := h.agree y hy
    rw [Array.getElem?_eq_getElem hys] at hg
    exact hg

/-- Fuel monotonicity of `L.exec`: any non-`outOfFuel` result persists at any larger fuel. -/
theorem L.step_mono {p : L.Prog} {k1 k2 : L.Stmt → L.M L.Sig}
    (hk : ∀ s st r, k1 s st = r → r ≠ .error .outOfFuel → k2 s st = r) :
    ∀ (s : L.Stmt) (st : L.St) (r : Except L.Err (L.Sig × L.St)),
      L.step p k1 s st = r → r ≠ .error .outOfFuel → L.step p k2 s st = r
  | .skip, _, _, h, _ => h
  | .set _ _, _, _, h, _ => h
  | .st8 _ _ _, _, _, h, _ => h
  | .st64 _ _ _, _, _, h, _ => h
  | .st64t _ _ _ _, _, _, h, _ => h
  | .st32t _ _ _ _, _, _, h, _ => h
  | .gset _ _, _, _, h, _ => h
  | .brk, _, _, h, _ => h
  | .ret _, _, _, h, _ => h
  | .abort _, _, _, h, _ => h
  | .copy64 _ _ _ _ _, _, _, h, _ => h
  | .copy8w _ _ _ _ _, _, _, h, _ => h
  | .scan8 _ _ _ _ _, _, _, h, _ => h
  | .seq s t, st, r, h, hne => by
    simp only [L.step, bind, StateT.bind, Except.bind] at h ⊢
    cases hs : L.step p k1 s st with
    | error e =>
      rw [hs] at h; dsimp only [] at h ⊢; subst h
      rw [L.step_mono hk s st (.error e) hs hne]
    | ok p1 =>
      obtain ⟨sig, st1⟩ := p1
      rw [hs] at h; dsimp only [] at h ⊢
      rw [L.step_mono hk s st (.ok (sig, st1)) hs (by simp)]
      cases sig with
      | normal => exact L.step_mono hk t st1 r h hne
      | brk => exact h
      | ret vs => exact h
  | .ite c s t, st, r, h, hne => by
    simp only [L.step, bind, StateT.bind, Except.bind] at h ⊢
    cases hc : L.evalC c st with
    | error e => rw [hc] at h; exact h
    | ok p1 =>
      obtain ⟨b, st1⟩ := p1
      rw [hc] at h; dsimp only [] at h ⊢
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact L.step_mono hk t st1 r h hne
      · simp only [↓reduceIte] at h ⊢
        exact L.step_mono hk s st1 r h hne
  | .while c s, st, r, h, hne => by
    simp only [L.step, bind, StateT.bind, Except.bind] at h ⊢
    cases hc : L.evalC c st with
    | error e => rw [hc] at h; exact h
    | ok p1 =>
      obtain ⟨b, st1⟩ := p1
      rw [hc] at h; dsimp only [] at h ⊢
      cases b
      · exact h
      · simp only [↓reduceIte, bind, StateT.bind, Except.bind] at h ⊢
        cases hs : L.step p k1 s st1 with
        | error e =>
          rw [hs] at h; dsimp only [] at h ⊢; subst h
          rw [L.step_mono hk s st1 (.error e) hs hne]
        | ok p2 =>
          obtain ⟨sig, st2⟩ := p2
          rw [hs] at h; dsimp only [] at h ⊢
          rw [L.step_mono hk s st1 (.ok (sig, st2)) hs (by simp)]
          cases sig with
          | normal => exact hk (.while c s) st2 r h hne
          | brk => exact h
          | ret vs => exact h
  | .call xs f args, st, r, h, hne => by
    simp only [L.step, L.invoke, L.callFn, L.lookupFn, bind, StateT.bind, StateT.pure,
      Except.bind, pure, Except.pure, get, getThe, MonadStateOf.get, set, MonadStateOf.set,
      StateT.get, StateT.set] at h ⊢
    cases ha : L.evalArgs args st with
    | error e => rw [ha] at h; exact h
    | ok p1 =>
      obtain ⟨vs, st1⟩ := p1
      rw [ha] at h; dsimp only [] at h ⊢
      cases hl : p.lookup f with
      | none => rw [hl] at h; exact h
      | some fd =>
        rw [hl] at h; dsimp only [StateT.pure, pure, Except.pure] at h ⊢
        cases hb : k1 fd.body { st1 with loc := L.Locals.init vs } with
        | error e =>
          rw [hb] at h; dsimp only [] at h ⊢; subst h
          rw [hk fd.body _ (.error e) hb hne]
        | ok p2 =>
          obtain ⟨sig, st2⟩ := p2
          rw [hb] at h; dsimp only [] at h ⊢
          rw [hk fd.body _ (.ok (sig, st2)) hb (by simp)]
          exact h

theorem L.exec_mono {p : L.Prog} :
    ∀ {n m : Nat}, n ≤ m →
      ∀ (s : L.Stmt) (st : L.St) (r : Except L.Err (L.Sig × L.St)),
        (L.exec p n s).run st = r → r ≠ .error .outOfFuel → (L.exec p m s).run st = r
  | 0, _, _, _, _, _, h, hne => by
    simp only [L.exec, StateT.run, throw, throwThe, MonadExceptOf.throw] at h
    exact absurd h.symm hne
  | n + 1, 0, hle, _, _, _, _, _ => by omega
  | n + 1, m + 1, hle, s, st, r, h, hne =>
    L.step_mono (fun s' st' r' h' hne' => L.exec_mono (by omega) s' st' r' h' hne') s st r h hne

end ConAguaWasm.Compiler
