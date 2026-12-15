import ConAguaWasm.Wasm.Encode
import ConAguaWasm.Wasm.Decode

/-!
# Verified Wasm 3.0 Binary Codec Roundtrip (`ConAguaWasm.Wasm.Roundtrip`)

Proves with zero `sorry` and zero `native_decide` that for every binary-well-formed
WebAssembly 3.0 module `m`:
```lean
decodeModule (encodeModule m) = some m
decodeModuleBytes (encodeModuleBytes m) = some m
```
This removes the binary encoder (`Encode.lean`) from the Trusted Computing Base.
-/

namespace ConAguaWasm.Wasm

/-! ## LEB128 roundtrip proofs -/

theorem decodeULEB_encodeULEBAux :
    ∀ (k m n : Nat), n < 128 ^ (m + 1) → m ≤ k →
      ∀ rest, decodeULEB (m + 1) (encodeULEBAux k n ++ rest) = some (n, rest)
  | 0, 0, n, hn, _, rest => by
    have hlt : n < 128 := by simpa using hn
    simp only [encodeULEBAux, Nat.mod_eq_of_lt hlt, List.cons_append, List.nil_append, decodeULEB]
    have h1 : (UInt8.ofNat n).toNat = n := by
      rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    simp [h1, hlt]
  | 0, _ + 1, _, _, hle, _ => by omega
  | k + 1, 0, n, hn, _, rest => by
    have hlt : n < 128 := by simpa using hn
    simp only [encodeULEBAux, hlt, ↓reduceIte, List.cons_append, List.nil_append, decodeULEB]
    have h1 : (UInt8.ofNat n).toNat = n := by
      rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    simp [h1, hlt]
  | k + 1, m + 1, n, hn, hle, rest => by
    simp only [encodeULEBAux]
    split
    · rename_i hlt
      simp only [List.cons_append, List.nil_append, decodeULEB]
      have h1 : (UInt8.ofNat n).toNat = n := by
        rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      simp [h1, hlt]
    · rename_i hge
      simp only [List.cons_append, decodeULEB]
      have hval : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := by
        rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have hnotlt : ¬ (n % 128 + 128 < 128) := by omega
      simp only [hval, hnotlt, ↓reduceIte]
      have hdiv : n / 128 < 128 ^ (m + 1) := by
        rw [Nat.pow_succ] at hn; omega
      rw [decodeULEB_encodeULEBAux k m (n / 128) hdiv (by omega) rest]
      simp only [bind, Option.bind, pure]
      congr 1; exact Prod.ext (by omega) rfl

theorem decodeU32_encodeULEB {n : Nat} (hn : n < 2 ^ 32) (rest : List UInt8) :
    decodeU32 (encodeULEB n ++ rest) = some (n, rest) := by
  have hlt : n < 128 ^ 5 := Nat.lt_trans hn (by decide)
  simp [decodeU32, encodeULEB, decodeULEB_encodeULEBAux 10 4 n hlt (by decide), hn]

theorem decodeU64_encodeULEB {n : Nat} (hn : n < 2 ^ 64) (rest : List UInt8) :
    decodeU64 (encodeULEB n ++ rest) = some (n, rest) := by
  have hlt : n < 128 ^ 10 := Nat.lt_trans hn (by decide)
  simp [decodeU64, encodeULEB, decodeULEB_encodeULEBAux 10 9 n hlt (by decide), hn]

private theorem sleb_leaf_val {s : Int} (hr : -64 ≤ s ∧ s < 64) :
    (if (s % 128).toNat < 64 then ((s % 128).toNat : Int) else ((s % 128).toNat : Int) - 128) = s := by
  by_cases hs0 : 0 ≤ s
  · have hlt : (s % 128).toNat < 64 := by omega
    simp only [hlt, ↓reduceIte]; omega
  · have hge : ¬ (s % 128).toNat < 64 := by omega
    simp only [hge, ↓reduceIte]; omega

theorem decodeSLEB_encodeSLEBAux :
    ∀ (k m : Nat) (s : Int), -(64 * (128 : Int) ^ m) ≤ s ∧ s < 64 * (128 : Int) ^ m → m ≤ k →
      ∀ rest, decodeSLEB (m + 1) (encodeSLEBAux k s ++ rest) = some (s, rest)
  | 0, 0, s, hrange, _, rest => by
    simp only [Int.pow_zero, Int.mul_one] at hrange
    simp only [encodeSLEBAux, List.cons_append, List.nil_append, decodeSLEB]
    have hmod0 : 0 ≤ s % 128 ∧ s % 128 < 128 := by omega
    have hval : (UInt8.ofNat (s % 128).toNat).toNat = (s % 128).toNat := by
      rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hlt128 : (s % 128).toNat < 128 := by omega
    simp only [hval, hlt128, ↓reduceIte, sleb_leaf_val hrange]
  | 0, _ + 1, _, _, hle, _ => by omega
  | k + 1, 0, s, hrange, _, rest => by
    simp only [Int.pow_zero, Int.mul_one] at hrange
    simp only [encodeSLEBAux, hrange, and_self, ↓reduceIte, List.cons_append, List.nil_append, decodeSLEB]
    have hmod0 : 0 ≤ s % 128 ∧ s % 128 < 128 := by omega
    have hval : (UInt8.ofNat (s % 128).toNat).toNat = (s % 128).toNat := by
      rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hlt128 : (s % 128).toNat < 128 := by omega
    simp only [hval, hlt128, ↓reduceIte, sleb_leaf_val hrange]
  | k + 1, m + 1, s, hrange, hle, rest => by
    simp only [encodeSLEBAux]
    split
    · rename_i hr0
      simp only [List.cons_append, List.nil_append, decodeSLEB]
      have hmod0 : 0 ≤ s % 128 ∧ s % 128 < 128 := by omega
      have hval : (UInt8.ofNat (s % 128).toNat).toNat = (s % 128).toNat := by
        rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have hlt128 : (s % 128).toNat < 128 := by omega
      simp only [hval, hlt128, ↓reduceIte, sleb_leaf_val hr0]
    · rename_i hout
      simp only [List.cons_append, decodeSLEB]
      have hmod0 : 0 ≤ s % 128 ∧ s % 128 < 128 := by omega
      have hval : (UInt8.ofNat ((s % 128).toNat + 128)).toNat = (s % 128).toNat + 128 := by
        rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have hnotlt : ¬ ((s % 128).toNat + 128 < 128) := by omega
      simp only [hval, hnotlt, ↓reduceIte]
      have hdiv : -(64 * (128 : Int) ^ m) ≤ s / 128 ∧ s / 128 < 64 * (128 : Int) ^ m := by
        rw [Int.pow_succ] at hrange; omega
      rw [decodeSLEB_encodeSLEBAux k m (s / 128) hdiv (by omega) rest]
      dsimp only [bind, Option.bind, pure]
      have hsum : (((s % 128).toNat + 128 : Nat) : Int) - 128 + 128 * (s / 128) = s := by omega
      rw [hsum]

theorem decodeSLEB32_encodeSLEB32 (v : UInt32) (rest : List UInt8) :
    decodeSLEB32 (encodeSLEB32 v ++ rest) = some (v, rest) := by
  unfold decodeSLEB32 encodeSLEB32 encodeSLEB
  have hv := v.toNat_lt
  have hrange : -((2 ^ 31 : Nat) : Int) ≤
      (if v.toNat < 2 ^ 31 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 32) ∧
      (if v.toNat < 2 ^ 31 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 32) <
      ((2 ^ 31 : Nat) : Int) := by
    split <;> omega
  have hbig : -(64 * (128 : Int) ^ 4) ≤
      (if v.toNat < 2 ^ 31 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 32) ∧
      (if v.toNat < 2 ^ 31 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 32) <
      64 * (128 : Int) ^ 4 := by omega
  rw [decodeSLEB_encodeSLEBAux 10 4 _ hbig (by decide) rest]
  simp only [bind, Option.bind, hrange, and_self, ↓reduceIte, pure, Option.some.injEq,
    Prod.mk.injEq, and_true]
  apply UInt32.toNat_inj.mp
  have hu : (if 0 ≤ (if v.toNat < 2 ^ 31 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 32)
      then (if v.toNat < 2 ^ 31 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 32).toNat
      else ((if v.toNat < 2 ^ 31 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 32) + (2 ^ 32 : Int)).toNat)
      = v.toNat := by
    split <;> split <;> omega
  rw [hu, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt hv

theorem decodeSLEB64_encodeSLEB64 (v : UInt64) (rest : List UInt8) :
    decodeSLEB64 (encodeSLEB64 v ++ rest) = some (v, rest) := by
  unfold decodeSLEB64 encodeSLEB64 encodeSLEB
  have hv := v.toNat_lt
  have hrange : -((2 ^ 63 : Nat) : Int) ≤
      (if v.toNat < 2 ^ 63 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 64) ∧
      (if v.toNat < 2 ^ 63 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 64) <
      ((2 ^ 63 : Nat) : Int) := by
    split <;> omega
  have hbig : -(64 * (128 : Int) ^ 9) ≤
      (if v.toNat < 2 ^ 63 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 64) ∧
      (if v.toNat < 2 ^ 63 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 64) <
      64 * (128 : Int) ^ 9 := by omega
  rw [decodeSLEB_encodeSLEBAux 10 9 _ hbig (by decide) rest]
  simp only [bind, Option.bind, hrange, and_self, ↓reduceIte, pure, Option.some.injEq,
    Prod.mk.injEq, and_true]
  apply UInt64.toNat_inj.mp
  have hu : (if 0 ≤ (if v.toNat < 2 ^ 63 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 64)
      then (if v.toNat < 2 ^ 63 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 64).toNat
      else ((if v.toNat < 2 ^ 63 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 64) + (2 ^ 64 : Int)).toNat)
      = v.toNat := by
    split <;> split <;> omega
  rw [hu, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt hv

/-! ## Primitive combinator roundtrips -/

theorem takeExact_append : ∀ (xs rest : List UInt8),
    takeExact xs.length (xs ++ rest) = some (xs, rest)
  | [], rest => rfl
  | b :: xs, rest => by
    simp [takeExact, takeExact_append xs rest]

theorem decodeN_flatMap {α : Type} (enc : α → List UInt8)
    (dec : List UInt8 → Option (α × List UInt8))
    (P : α → Prop)
    (hstep : ∀ x, P x → ∀ rest, dec (enc x ++ rest) = some (x, rest)) :
    ∀ (xs : List α), (∀ x ∈ xs, P x) →
      ∀ rest, decodeN dec xs.length (xs.flatMap enc ++ rest) = some (xs, rest)
  | [], _, rest => rfl
  | x :: xs, hP, rest => by
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decodeN]
    rw [hstep x (hP x List.mem_cons_self)]
    simp only [bind, Option.bind]
    rw [decodeN_flatMap enc dec P hstep xs (fun y hy => hP y (List.mem_cons_of_mem _ hy)) rest]
    rfl

theorem decodeVec_encodeVec {α : Type} (enc : α → List UInt8)
    (dec : List UInt8 → Option (α × List UInt8))
    (P : α → Prop)
    (hstep : ∀ x, P x → ∀ rest, dec (enc x ++ rest) = some (x, rest))
    (xs : List α) (hlen : xs.length < 2 ^ 32) (hP : ∀ x ∈ xs, P x) (rest : List UInt8) :
    decodeVec dec (encodeVec enc xs ++ rest) = some (xs, rest) := by
  simp only [decodeVec, encodeVec, List.append_assoc]
  rw [decodeU32_encodeULEB hlen]
  simp only [bind, Option.bind]
  exact decodeN_flatMap enc dec P hstep xs hP rest

theorem decodeBytes_encodeBytes (bs : List UInt8) (hlen : bs.length < 2 ^ 32) (rest : List UInt8) :
    decodeBytes (encodeBytes bs ++ rest) = some (bs, rest) := by
  simp only [decodeBytes, encodeBytes, List.append_assoc]
  rw [decodeU32_encodeULEB hlen]
  simp only [bind, Option.bind]
  exact takeExact_append bs rest

theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  cases s with | ofByteArray b h => simp [String.fromUTF8?, String.toUTF8, h]

theorem decodeName_encodeName (s : String) (hlen : s.toUTF8.data.toList.length < 2 ^ 32)
    (rest : List UInt8) :
    decodeName (encodeName s ++ rest) = some (s, rest) := by
  simp only [decodeName, encodeName]
  rw [decodeBytes_encodeBytes _ hlen rest]
  simp only [bind, Option.bind, Array.toArray_toList]
  have hba : ByteArray.mk s.toUTF8.data = s.toUTF8 := rfl
  rw [hba, fromUTF8?_toUTF8]
  rfl

theorem decodeValType_encodeValType (t : ValType) (rest : List UInt8) :
    decodeValType (encodeValType t ++ rest) = some (t, rest) := by
  cases t <;> rfl

theorem decodeBlockType_encodeBlockType (bt : BlockType) (rest : List UInt8) :
    decodeBlockType (encodeBlockType bt ++ rest) = some (bt, rest) := by
  cases bt with
  | empty => rfl
  | val t => cases t <;> rfl

/-! ## Binary well-formedness predicates -/

def MemArg.BinWf (m : MemArg) : Prop :=
  m.align < 64 ∧ m.memIdx < 2 ^ 32 ∧ m.offset < 2 ^ 64

theorem decodeMemArg_encodeMemArg {m : MemArg} (hm : m.BinWf) (rest : List UInt8) :
    decodeMemArg (encodeMemArg m ++ rest) = some (m, rest) := by
  rcases m with ⟨al, mi, off⟩
  obtain ⟨ha, hmi, hoff⟩ := hm
  dsimp only at ha hmi hoff
  unfold decodeMemArg encodeMemArg
  by_cases h0 : mi = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, List.append_assoc]
    rw [decodeU32_encodeULEB (by omega)]
    simp only [bind, Option.bind, ha, ↓reduceIte]
    rw [decodeU64_encodeULEB hoff]
    rfl
  · have hne : (mi == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rw [decodeU32_encodeULEB (by omega)]
    have hnotlt : ¬ al + 64 < 64 := by omega
    have hlt128 : al + 64 < 128 := by omega
    simp only [bind, Option.bind, hnotlt, ↓reduceIte, hlt128]
    rw [decodeU32_encodeULEB hmi]
    dsimp only []
    rw [decodeU64_encodeULEB hoff]
    dsimp only [pure]
    rw [show al + 64 - 64 = al by omega]

mutual

def Instr.BinWf : Instr → Prop
  | .block _ body => InstrsBinWf body
  | .loop _ body => InstrsBinWf body
  | .if_ _ thn els => InstrsBinWf thn ∧ InstrsBinWf els
  | .br l => l < 2 ^ 32
  | .br_if l => l < 2 ^ 32
  | .call x => x < 2 ^ 32
  | .call_indirect ty tbl => ty < 2 ^ 32 ∧ tbl < 2 ^ 32
  | .local_get x => x < 2 ^ 32
  | .local_set x => x < 2 ^ 32
  | .local_tee x => x < 2 ^ 32
  | .global_get x => x < 2 ^ 32
  | .global_set x => x < 2 ^ 32
  | .i64_load m => m.BinWf
  | .i32_load8_u m => m.BinWf
  | .i64_load8_u m => m.BinWf
  | .i64_load32_u m => m.BinWf
  | .i64_store m => m.BinWf
  | .i32_store8 m => m.BinWf
  | .i64_store8 m => m.BinWf
  | .i64_store32 m => m.BinWf
  | .memory_size x => x < 2 ^ 32
  | .memory_grow x => x < 2 ^ 32
  | _ => True

def InstrsBinWf : List Instr → Prop
  | [] => True
  | i :: is => i.BinWf ∧ InstrsBinWf is

end

/-- Every encoded instruction is at least 1 byte long. -/
theorem encodeInstr_length_pos (i : Instr) : 1 ≤ (encodeInstr i).length := by
  cases i <;> simp [encodeInstr] <;> split <;> simp

private theorem encodeBlockType_length (bt : BlockType) : (encodeBlockType bt).length = 1 := by
  cases bt with
  | empty => rfl
  | val t => cases t <;> rfl

private theorem if_op_ne {α : Type} (op : UInt8) (allowElse : Bool) (a b c : α)
    (h1 : (op == 0x0B) = false) (h2 : (op == 0x05) = false) :
    (if op == 0x0B then a else if allowElse && (op == 0x05) then b else c) = c := by
  simp [h1, h2]

/-- Instruction-list roundtrip: for any fuel at least `(encodeInstrs is).length + 1`,
    decoding `encodeInstrs is ++ term :: rest` stops cleanly at `term` (`0x0B`, or
    `0x05` when `allowElse = true`). -/
theorem decodeInstrsUntil_encodeInstrs :
    ∀ (fuel : Nat) (is : List Instr) (allowElse : Bool) (term : UInt8) (rest : List UInt8),
      InstrsBinWf is →
      (encodeInstrs is).length + 1 ≤ fuel →
      (term = 0x0B ∨ (allowElse = true ∧ term = 0x05)) →
      decodeInstrsUntil fuel allowElse (encodeInstrs is ++ term :: rest) = some (is, term, rest) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro is allowElse term rest hwf hlen hterm
    cases is with
    | nil =>
      simp only [encodeInstrs, List.nil_append, decodeInstrsUntil]
      rcases hterm with rfl | ⟨rfl, rfl⟩ <;> simp
    | cons i is =>
      obtain ⟨hwi, hwis⟩ := hwf
      simp only [encodeInstrs, List.append_assoc] at hlen ⊢
      have hlen_rest : (encodeInstrs is).length + 1 ≤ fuel := by
        have := encodeInstr_length_pos i
        simp only [List.length_append] at hlen
        omega
      cases i with
      | block bt body =>
        simp only [encodeInstr, List.append_assoc, List.cons_append, List.nil_append,
          decodeInstrsUntil] at hlen ⊢
        rw [if_op_ne _ _ _ _ _ (by decide) (by decide)]
        rw [decodeBlockType_encodeBlockType]
        simp only [bind, Option.bind]
        have hlen_b : (encodeInstrs body).length + 1 ≤ fuel := by
          have := encodeBlockType_length bt
          simp only [List.length_append, List.length_cons] at hlen
          omega
        rw [ih body false 0x0B (encodeInstrs is ++ term :: rest) hwi hlen_b (Or.inl rfl)]
        simp only [beq_self_eq_true, ↓reduceIte, pure]
        rw [ih is allowElse term rest hwis hlen_rest hterm]
      | loop bt body =>
        simp only [encodeInstr, List.append_assoc, List.cons_append, List.nil_append,
          decodeInstrsUntil] at hlen ⊢
        rw [if_op_ne _ _ _ _ _ (by decide) (by decide)]
        rw [decodeBlockType_encodeBlockType]
        simp only [bind, Option.bind]
        have hlen_b : (encodeInstrs body).length + 1 ≤ fuel := by
          have := encodeBlockType_length bt
          simp only [List.length_append, List.length_cons] at hlen
          omega
        rw [ih body false 0x0B (encodeInstrs is ++ term :: rest) hwi hlen_b (Or.inl rfl)]
        simp only [beq_self_eq_true, ↓reduceIte, pure]
        rw [ih is allowElse term rest hwis hlen_rest hterm]
      | if_ bt thn els =>
        obtain ⟨hwThn, hwEls⟩ := hwi
        have hbtLen := encodeBlockType_length bt
        cases els with
        | nil =>
          simp only [encodeInstr, List.isEmpty_nil, ↓reduceIte, List.append_assoc,
            List.cons_append, List.nil_append, decodeInstrsUntil] at hlen ⊢
          rw [if_op_ne _ _ _ _ _ (by decide) (by decide)]
          rw [decodeBlockType_encodeBlockType]
          simp only [bind, Option.bind]
          have hlen_t : (encodeInstrs thn).length + 1 ≤ fuel := by
            simp only [List.length_append, List.length_cons, hbtLen] at hlen
            omega
          rw [ih thn true 0x0B (encodeInstrs is ++ term :: rest) hwThn hlen_t (Or.inl rfl)]
          simp only [beq_self_eq_true, ↓reduceIte, pure]
          rw [ih is allowElse term rest hwis hlen_rest hterm]
        | cons e es =>
          have hne : (e :: es).isEmpty = false := rfl
          simp only [encodeInstr, hne, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
            List.cons_append, List.nil_append, decodeInstrsUntil] at hlen ⊢
          rw [if_op_ne _ _ _ _ _ (by decide) (by decide)]
          rw [decodeBlockType_encodeBlockType]
          simp only [bind, Option.bind]
          have hlen_t : (encodeInstrs thn).length + 1 ≤ fuel := by
            simp only [List.length_append, List.length_cons, hbtLen] at hlen
            omega
          have hlen_e : (encodeInstrs (e :: es)).length + 1 ≤ fuel := by
            simp only [List.length_append, List.length_cons, hbtLen] at hlen
            omega
          rw [ih thn true 0x05 (encodeInstrs (e :: es) ++ 0x0B :: (encodeInstrs is ++ term :: rest))
            hwThn hlen_t (Or.inr ⟨rfl, rfl⟩)]
          dsimp only []
          rw [show ((0x05 : UInt8) == 0x0B) = false by decide]
          simp only [Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
          rw [ih (e :: es) false 0x0B (encodeInstrs is ++ term :: rest) hwEls hlen_e (Or.inl rfl)]
          simp only [beq_self_eq_true, ↓reduceIte, pure]
          rw [ih is allowElse term rest hwis hlen_rest hterm]
      | br _ | br_if _ | call _ | local_get _ | local_set _ | local_tee _
      | global_get _ | global_set _ | memory_size _ | memory_grow _ =>
        simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstrsUntil]
        all_goals (
          rw [if_op_ne _ _ _ _ _ (by decide) (by decide)]
          rw [decodeU32_encodeULEB hwi]
          simp only [bind, Option.bind, pure]
          rw [ih is allowElse term rest hwis hlen_rest hterm])
      | call_indirect _ _ =>
        simp only [encodeInstr, List.cons_append, List.nil_append, List.append_assoc, decodeInstrsUntil]
        rw [if_op_ne _ _ _ _ _ (by decide) (by decide)]
        rw [decodeU32_encodeULEB hwi.1]
        simp only [bind, Option.bind]
        rw [decodeU32_encodeULEB hwi.2]
        simp only [pure]
        rw [ih is allowElse term rest hwis hlen_rest hterm]
      | i64_load _ | i32_load8_u _ | i64_load8_u _ | i64_load32_u _
      | i64_store _ | i32_store8 _ | i64_store8 _ | i64_store32 _ =>
        simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstrsUntil]
        all_goals (
          rw [if_op_ne _ _ _ _ _ (by decide) (by decide)]
          rw [decodeMemArg_encodeMemArg hwi]
          simp only [bind, Option.bind, pure]
          rw [ih is allowElse term rest hwis hlen_rest hterm])
      | i32_const _ =>
        simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstrsUntil]
        rw [if_op_ne _ _ _ _ _ (by decide) (by decide)]
        rw [decodeSLEB32_encodeSLEB32]; simp only [bind, Option.bind, pure]
        rw [ih is allowElse term rest hwis hlen_rest hterm]
      | i64_const _ =>
        simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstrsUntil]
        rw [if_op_ne _ _ _ _ _ (by decide) (by decide)]
        rw [decodeSLEB64_encodeSLEB64]; simp only [bind, Option.bind, pure]
        rw [ih is allowElse term rest hwis hlen_rest hterm]
      | unreachable | nop | ret | drop
      | i32_eqz | i32_eq | i32_ne | i32_lt_u | i32_gt_u | i32_le_u | i32_ge_u
      | i32_add | i32_sub | i32_mul | i32_and | i32_or | i32_shl | i32_shr_u
      | i64_eqz | i64_eq | i64_ne | i64_lt_s | i64_lt_u | i64_gt_s | i64_gt_u
      | i64_le_s | i64_le_u | i64_ge_s | i64_ge_u
      | i64_add | i64_sub | i64_mul | i64_and | i64_or | i64_xor | i64_shl | i64_shr_u
      | i32_wrap_i64 | i64_extend_i32_u =>
        simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstrsUntil]
        all_goals (
          rw [if_op_ne _ _ _ _ _ (by decide) (by decide)]
          simp only [bind, Option.bind, pure]
          rw [ih is allowElse term rest hwis hlen_rest hterm])

/-! ## Section roundtrips -/

def FuncType.BinWf (ft : FuncType) : Prop :=
  ft.params.length < 2 ^ 32 ∧ ft.results.length < 2 ^ 32

def Limits.BinWf (lim : Limits) : Prop :=
  let bound := if lim.is64 then 2 ^ 64 else 2 ^ 32
  lim.min < bound ∧ ∀ mx, lim.max = some mx → mx < bound

def ExportDesc.BinWf : ExportDesc → Prop
  | .func i => i < 2 ^ 32
  | .table i => i < 2 ^ 32
  | .mem i => i < 2 ^ 32
  | .glob i => i < 2 ^ 32

def Export.BinWf (e : Export) : Prop :=
  e.name.toUTF8.data.toList.length < 2 ^ 32 ∧ e.desc.BinWf

def Table.BinWf (lim : Limits) : Prop :=
  lim.is64 = false ∧ lim.BinWf

def ElemSeg.BinWf (e : ElemSeg) : Prop :=
  e.tableIdx < 2 ^ 32 ∧ e.funcs.length < 2 ^ 32 ∧ ∀ fnIdx ∈ e.funcs, fnIdx < 2 ^ 32

def Func.BinWf (f : Func) : Prop :=
  f.typeIdx < 2 ^ 32 ∧
  f.locals.length < 2 ^ 32 ∧
  (∀ p ∈ f.locals, p.1 < 2 ^ 32) ∧
  localCount f.locals < 2 ^ 32 ∧
  InstrsBinWf f.body ∧
  (encodeVec encodeLocalDecl f.locals ++ encodeInstrs f.body ++ [0x0B]).length < 2 ^ 32

def DataSeg.BinWf (d : DataSeg) : Prop :=
  d.memIdx < 2 ^ 32 ∧ d.bytes.data.toList.length < 2 ^ 32 ∧
  (d.is64 = true ∨ d.offset.toNat < 2 ^ 32)

structure Module.BinWf (m : Module) : Prop where
  typesLen : m.types.length < 2 ^ 32
  typesWf : ∀ ft ∈ m.types, ft.BinWf
  typesSecLen : (encodeVec encodeFuncType m.types).length < 2 ^ 32
  funcsLen : m.funcs.length < 2 ^ 32
  funcsWf : ∀ f ∈ m.funcs, f.BinWf
  fnSecLen : (encodeVec (fun f => encodeULEB f.typeIdx) m.funcs).length < 2 ^ 32
  codeSecLen : (encodeVec encodeCode m.funcs).length < 2 ^ 32
  tablesLen : m.tables.length < 2 ^ 32
  tablesWf : ∀ lim ∈ m.tables, Table.BinWf lim
  tablesSecLen : (encodeVec encodeTable m.tables).length < 2 ^ 32
  memsLen : m.mems.length < 2 ^ 32
  memsWf : ∀ lim ∈ m.mems, lim.BinWf
  memsSecLen : (encodeVec encodeLimits m.mems).length < 2 ^ 32
  globalsLen : m.globals.length < 2 ^ 32
  globalsSecLen : (encodeVec encodeGlobal m.globals).length < 2 ^ 32
  exportsLen : m.exports.length < 2 ^ 32
  exportsWf : ∀ e ∈ m.exports, e.BinWf
  exportsSecLen : (encodeVec encodeExport m.exports).length < 2 ^ 32
  elemsLen : m.elems.length < 2 ^ 32
  elemsWf : ∀ e ∈ m.elems, e.BinWf
  elemsSecLen : (encodeVec encodeElemSeg m.elems).length < 2 ^ 32
  dataLen : m.data.length < 2 ^ 32
  dataWf : ∀ d ∈ m.data, d.BinWf
  dataSecLen : (encodeVec encodeDataSeg m.data).length < 2 ^ 32

theorem decodeFuncType_encodeFuncType {ft : FuncType} (h : ft.BinWf) (rest : List UInt8) :
    decodeFuncType (encodeFuncType ft ++ rest) = some (ft, rest) := by
  simp only [decodeFuncType, encodeFuncType, List.cons_append, List.nil_append, List.append_assoc]
  rw [decodeVec_encodeVec encodeValType decodeValType (fun _ => True)
    (fun t _ r => decodeValType_encodeValType t r) ft.params h.1 (fun _ _ => trivial)]
  simp only [bind, Option.bind]
  rw [decodeVec_encodeVec encodeValType decodeValType (fun _ => True)
    (fun t _ r => decodeValType_encodeValType t r) ft.results h.2 (fun _ _ => trivial)]
  rfl

theorem decodeLimits_encodeLimits {lim : Limits} (h : lim.BinWf) (rest : List UInt8) :
    decodeLimits (encodeLimits lim ++ rest) = some (lim, rest) := by
  rcases lim with ⟨mn, mx, is64⟩
  cases is64 with
  | false =>
    obtain ⟨hmn, hmx⟩ := h
    dsimp only at hmn hmx
    have hmn64 : mn < 2 ^ 64 := by simp at hmn; omega
    cases mx with
    | none =>
      simp only [decodeLimits, encodeLimits, List.cons_append, List.nil_append]
      rw [decodeU64_encodeULEB hmn64]; rfl
    | some m =>
      have hmx64 : m < 2 ^ 64 := by have hm := hmx m rfl; simp at hm; omega
      simp only [decodeLimits, encodeLimits, List.cons_append, List.nil_append, List.append_assoc]
      rw [decodeU64_encodeULEB hmn64]
      simp only [bind, Option.bind]
      rw [decodeU64_encodeULEB hmx64]; rfl
  | true =>
    obtain ⟨hmn, hmx⟩ := h
    dsimp only at hmn hmx
    cases mx with
    | none =>
      simp only [decodeLimits, encodeLimits, List.cons_append, List.nil_append]
      rw [decodeU64_encodeULEB hmn]; rfl
    | some m =>
      simp only [decodeLimits, encodeLimits, List.cons_append, List.nil_append, List.append_assoc]
      rw [decodeU64_encodeULEB hmn]
      simp only [bind, Option.bind]
      rw [decodeU64_encodeULEB (hmx m rfl)]; rfl

theorem decodeTable_encodeTable {lim : Limits} (h : Table.BinWf lim) (rest : List UInt8) :
    decodeTable (encodeTable lim ++ rest) = some (lim, rest) := by
  simp only [decodeTable, encodeTable, List.cons_append, List.nil_append]
  rw [decodeLimits_encodeLimits h.2 rest]
  simp [h.1]

theorem decodeConstInit_encodeConstInit (v : Val) (rest : List UInt8) :
    decodeConstInit (encodeConstInit v ++ rest) = some (v, rest) := by
  cases v with
  | i32 w =>
    simp only [decodeConstInit, encodeConstInit, List.cons_append, List.nil_append, List.append_assoc]
    rw [decodeSLEB32_encodeSLEB32]; rfl
  | i64 w =>
    simp only [decodeConstInit, encodeConstInit, List.cons_append, List.nil_append, List.append_assoc]
    rw [decodeSLEB64_encodeSLEB64]; rfl

theorem decodeGlobal_encodeGlobal (g : Global) (rest : List UInt8) :
    decodeGlobal (encodeGlobal g ++ rest) = some (g, rest) := by
  rcases g with ⟨ty, isMut, init⟩
  simp only [decodeGlobal, encodeGlobal, List.append_assoc]
  rw [decodeValType_encodeValType]
  cases isMut
  · simp only [bind, Option.bind, List.cons_append, List.nil_append, Bool.false_eq_true, ↓reduceIte]
    rw [decodeConstInit_encodeConstInit]; rfl
  · simp only [bind, Option.bind, List.cons_append, List.nil_append, ↓reduceIte]
    rw [decodeConstInit_encodeConstInit]; rfl

theorem decodeExportDesc_encodeExportDesc {d : ExportDesc} (h : d.BinWf) (rest : List UInt8) :
    decodeExportDesc (encodeExportDesc d ++ rest) = some (d, rest) := by
  cases d <;> simp only [decodeExportDesc, encodeExportDesc, List.cons_append, List.nil_append]
  all_goals (rw [decodeU32_encodeULEB h]; rfl)

theorem decodeExport_encodeExport {e : Export} (h : e.BinWf) (rest : List UInt8) :
    decodeExport (encodeExport e ++ rest) = some (e, rest) := by
  simp only [decodeExport, encodeExport, List.append_assoc]
  rw [decodeName_encodeName e.name h.1]
  simp only [bind, Option.bind]
  rw [decodeExportDesc_encodeExportDesc h.2]; rfl

theorem decodeElemSeg_encodeElemSeg {e : ElemSeg} (h : e.BinWf) (rest : List UInt8) :
    decodeElemSeg (encodeElemSeg e ++ rest) = some (e, rest) := by
  rcases e with ⟨tidx, off, funcs⟩
  obtain ⟨htidx, hflen, hfwf⟩ := h
  dsimp only at htidx hflen hfwf
  simp only [decodeElemSeg, encodeElemSeg]
  by_cases h0 : tidx = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
    rw [decodeSLEB32_encodeSLEB32]
    simp only [bind, Option.bind]
    rw [decodeVec_encodeVec encodeULEB decodeU32 (fun x => x < 2 ^ 32)
      (fun _ hx r => decodeU32_encodeULEB hx r) funcs hflen hfwf]
    rfl
  · have hne : (tidx == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
    rw [decodeU32_encodeULEB htidx]
    simp only [bind, Option.bind]
    rw [decodeSLEB32_encodeSLEB32]
    simp only []
    rw [decodeVec_encodeVec encodeULEB decodeU32 (fun x => x < 2 ^ 32)
      (fun _ hx r => decodeU32_encodeULEB hx r) funcs hflen hfwf]
    rfl

theorem decodeLocalDecl_encodeLocalDecl {p : Nat × ValType} (h : p.1 < 2 ^ 32) (rest : List UInt8) :
    decodeLocalDecl (encodeLocalDecl p ++ rest) = some (p, rest) := by
  rcases p with ⟨cnt, ty⟩
  simp only [decodeLocalDecl, encodeLocalDecl, List.append_assoc]
  rw [decodeU32_encodeULEB h]
  simp only [bind, Option.bind]
  rw [decodeValType_encodeValType]; rfl

theorem decodeCodeBody_encodeCode {f : Func} (h : f.BinWf) (rest : List UInt8) :
    decodeCodeBody (encodeCode f ++ rest) = some ((f.locals, f.body), rest) := by
  obtain ⟨_, hll, hlp, hlc, hwb, hblen⟩ := h
  have hblen' : (encodeVec encodeLocalDecl f.locals ++ (encodeInstrs f.body ++ [0x0B])).length < 2 ^ 32 := by
    simpa [List.append_assoc] using hblen
  simp only [decodeCodeBody, encodeCode, List.append_assoc]
  rw [decodeU32_encodeULEB hblen']
  simp only [bind, Option.bind]
  have htake := takeExact_append (encodeVec encodeLocalDecl f.locals ++ (encodeInstrs f.body ++ [0x0B])) rest
  simp only [List.append_assoc] at htake
  rw [htake]
  dsimp only []
  rw [decodeVec_encodeVec encodeLocalDecl decodeLocalDecl (fun p => p.1 < 2 ^ 32)
    (fun p hp r => decodeLocalDecl_encodeLocalDecl hp r) f.locals hll hlp]
  dsimp only []
  have hnotge : ¬ (localCount f.locals ≥ 2 ^ 32) := by omega
  simp only [hnotge, ↓reduceIte]
  have hfuel : (encodeInstrs f.body).length + 1 ≤ (encodeInstrs f.body ++ [0x0B]).length + 1 := by
    simp
  rw [decodeInstrsUntil_encodeInstrs _ f.body false 0x0B [] hwb hfuel (Or.inl rfl)]
  rfl

private theorem u64_toUInt32_toUInt64 {v : UInt64} (hv : v.toNat < 2 ^ 32) :
    v.toUInt32.toUInt64 = v := by
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  exact Nat.mod_eq_of_lt hv

theorem decodeDataSeg_encodeDataSeg {d : DataSeg} (h : d.BinWf) (rest : List UInt8) :
    decodeDataSeg (encodeDataSeg d ++ rest) = some (d, rest) := by
  rcases d with ⟨midx, off, ⟨raw⟩, is64⟩
  obtain ⟨hmi, hblen, hoff⟩ := h
  dsimp only at hmi hblen hoff
  cases is64 with
  | false =>
    have hoff32 : off.toNat < 2 ^ 32 := by
      rcases hoff with hfalse | hlt
      · cases hfalse
      · exact hlt
    have hrt : off.toUInt32.toUInt64 = off := u64_toUInt32_toUInt64 hoff32
    simp only [decodeDataSeg, encodeDataSeg, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    by_cases h0 : midx = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      rw [decodeSLEB32_encodeSLEB32]
      simp only [bind, Option.bind]
      rw [decodeBytes_encodeBytes _ hblen]
      simp only [Array.toArray_toList, hrt, pure]
    · have hne : (midx == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      rw [decodeU32_encodeULEB hmi]
      simp only [bind, Option.bind]
      rw [decodeSLEB32_encodeSLEB32]
      simp only []
      rw [decodeBytes_encodeBytes _ hblen]
      simp only [Array.toArray_toList, hrt, pure]
  | true =>
    simp only [decodeDataSeg, encodeDataSeg, ↓reduceIte, List.append_assoc]
    by_cases h0 : midx = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      rw [decodeSLEB64_encodeSLEB64]
      simp only [bind, Option.bind]
      rw [decodeBytes_encodeBytes _ hblen]
      simp only [Array.toArray_toList, pure]
    · have hne : (midx == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      rw [decodeU32_encodeULEB hmi]
      simp only [bind, Option.bind]
      rw [decodeSLEB64_encodeSLEB64]
      simp only []
      rw [decodeBytes_encodeBytes _ hblen]
      simp only [Array.toArray_toList, pure]

theorem decodeOptSection_encodeOptSection {α : Type}
    (secId : UInt8) (xs : List α)
    (enc : α → List UInt8) (dec : List UInt8 → Option (α × List UInt8))
    (P : α → Prop)
    (hstep : ∀ x, P x → ∀ rest, dec (enc x ++ rest) = some (x, rest))
    (hlen : xs.length < 2 ^ 32) (hP : ∀ x ∈ xs, P x)
    (hsecLen : (encodeVec enc xs).length < 2 ^ 32)
    (rest : List UInt8) (hrest : ∀ b tl, rest = b :: tl → b ≠ secId) :
    decodeOptSection secId dec (encodeOptSection secId xs enc ++ rest) = some (xs, rest) := by
  cases xs with
  | nil =>
    simp only [encodeOptSection, List.isEmpty_nil, ↓reduceIte, List.nil_append, decodeOptSection]
    cases rest with
    | nil => rfl
    | cons b tl =>
      have hne : (b == secId) = false := beq_false_of_ne (hrest b tl rfl)
      simp [hne]
  | cons x xs =>
    simp only [encodeOptSection, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      encodeSection, List.cons_append, List.nil_append, List.append_assoc, decodeOptSection,
      beq_self_eq_true]
    rw [decodeU32_encodeULEB hsecLen]
    simp only [bind, Option.bind]
    rw [takeExact_append]
    have hv := decodeVec_encodeVec enc dec P hstep (x :: xs) hlen hP []
    rw [List.append_nil] at hv
    dsimp only []
    rw [hv]
    rfl

theorem zipFuncs_map (fs : List Func) :
    zipFuncs (fs.map (·.typeIdx)) (fs.map (fun f => (f.locals, f.body))) = some fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp [zipFuncs, ih]

private theorem head_encodeOptSection_eq {α : Type} (secId : UInt8) (xs : List α)
    (enc : α → List UInt8) (rest : List UInt8) (b : UInt8) (tl : List UInt8)
    (h : encodeOptSection secId xs enc ++ rest = b :: tl) :
    b = secId ∨ rest = b :: tl := by
  cases xs with
  | nil => exact Or.inr (by simpa [encodeOptSection] using h)
  | cons x xs =>
    simp only [encodeOptSection, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      encodeSection, List.cons_append, List.nil_append, List.append_assoc] at h
    exact Or.inl (List.cons.inj h).1.symm

private def encodeCodePair (p : List (Nat × ValType) × List Instr) : List UInt8 :=
  encodeCode { typeIdx := 0, locals := p.1, body := p.2 }

private theorem encodeCode_eq_pair (f : Func) :
    encodeCode f = encodeCodePair (f.locals, f.body) := rfl

private theorem encodeVec_encodeCode_map (fs : List Func) :
    encodeVec encodeCode fs = encodeVec encodeCodePair (fs.map fun f => (f.locals, f.body)) := by
  simp only [encodeVec, List.length_map, List.flatMap_map]
  rfl

private theorem head_optSec_ne {α : Type} (secId target : UInt8) (xs : List α)
    (enc : α → List UInt8) (rest : List UInt8) (hne : secId ≠ target)
    (hrest : ∀ b tl, rest = b :: tl → b ≠ target) :
    ∀ b tl, encodeOptSection secId xs enc ++ rest = b :: tl → b ≠ target := by
  intro b tl h
  rcases head_encodeOptSection_eq secId xs enc rest b tl h with rfl | hr
  · exact hne
  · exact hrest b tl hr

/-- **Main binary codec roundtrip theorem**:
    decoding the encoded bytes of any binary-well-formed `Wasm.Module` recovers the exact module. -/
theorem decodeModule_encodeModule (m : Module) (hwf : m.BinWf) :
    decodeModule (encodeModule m) = some m := by
  simp only [decodeModule, encodeModule, wasmHeader, List.cons_append, List.nil_append, List.append_assoc]
  have hfnEq : encodeOptSection 0x03 m.funcs (fun f => encodeULEB f.typeIdx) =
      encodeOptSection 0x03 (m.funcs.map (·.typeIdx)) encodeULEB := by
    cases m.funcs <;> simp [encodeOptSection, encodeSection, encodeVec, List.flatMap_map]
  have hcodeEq : encodeOptSection 0x0A m.funcs encodeCode =
      encodeOptSection 0x0A (m.funcs.map fun f => (f.locals, f.body)) encodeCodePair := by
    cases m.funcs with
    | nil => rfl
    | cons f fs =>
      simp only [encodeOptSection, List.isEmpty_cons, List.map_cons, Bool.false_eq_true,
        ↓reduceIte, encodeSection, encodeVec_encodeCode_map]
  have hnil : ∀ (t : UInt8) b tl, ([] : List UInt8) = b :: tl → b ≠ t := fun _ _ _ h => nomatch h
  have hrest_data : ∀ (t : UInt8), (0x0B : UInt8) ≠ t →
      ∀ b tl, encodeOptSection 0x0B m.data encodeDataSeg = b :: tl → b ≠ t := fun t hne b tl h =>
    head_optSec_ne 0x0B t m.data encodeDataSeg [] hne (hnil t) b tl (by simpa using h)
  rw [decodeOptSection_encodeOptSection 0x01 m.types encodeFuncType decodeFuncType
    FuncType.BinWf (fun _ h r => decodeFuncType_encodeFuncType h r)
    hwf.typesLen hwf.typesWf hwf.typesSecLen _
    (head_optSec_ne 0x03 0x01 _ _ _ (by decide) <|
     head_optSec_ne 0x04 0x01 _ _ _ (by decide) <|
     head_optSec_ne 0x05 0x01 _ _ _ (by decide) <|
     head_optSec_ne 0x06 0x01 _ _ _ (by decide) <|
     head_optSec_ne 0x07 0x01 _ _ _ (by decide) <|
     head_optSec_ne 0x09 0x01 _ _ _ (by decide) <|
     head_optSec_ne 0x0A 0x01 _ _ _ (by decide) (hrest_data 0x01 (by decide)))]
  simp only [bind, Option.bind]
  rw [hfnEq]
  rw [decodeOptSection_encodeOptSection 0x03 (m.funcs.map (·.typeIdx)) encodeULEB decodeU32
    (fun t => t < 2 ^ 32) (fun _ h r => decodeU32_encodeULEB h r)
    (by simpa using hwf.funcsLen)
    (by intro t ht; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht; exact (hwf.funcsWf f hf).1)
    (by simpa [encodeVec, List.flatMap_map] using hwf.fnSecLen) _
    (head_optSec_ne 0x04 0x03 _ _ _ (by decide) <|
     head_optSec_ne 0x05 0x03 _ _ _ (by decide) <|
     head_optSec_ne 0x06 0x03 _ _ _ (by decide) <|
     head_optSec_ne 0x07 0x03 _ _ _ (by decide) <|
     head_optSec_ne 0x09 0x03 _ _ _ (by decide) <|
     head_optSec_ne 0x0A 0x03 _ _ _ (by decide) (hrest_data 0x03 (by decide)))]
  dsimp only []
  rw [decodeOptSection_encodeOptSection 0x04 m.tables encodeTable decodeTable
    Table.BinWf (fun _ h r => decodeTable_encodeTable h r)
    hwf.tablesLen hwf.tablesWf hwf.tablesSecLen _
    (head_optSec_ne 0x05 0x04 _ _ _ (by decide) <|
     head_optSec_ne 0x06 0x04 _ _ _ (by decide) <|
     head_optSec_ne 0x07 0x04 _ _ _ (by decide) <|
     head_optSec_ne 0x09 0x04 _ _ _ (by decide) <|
     head_optSec_ne 0x0A 0x04 _ _ _ (by decide) (hrest_data 0x04 (by decide)))]
  dsimp only []
  rw [decodeOptSection_encodeOptSection 0x05 m.mems encodeLimits decodeLimits
    Limits.BinWf (fun _ h r => decodeLimits_encodeLimits h r)
    hwf.memsLen hwf.memsWf hwf.memsSecLen _
    (head_optSec_ne 0x06 0x05 _ _ _ (by decide) <|
     head_optSec_ne 0x07 0x05 _ _ _ (by decide) <|
     head_optSec_ne 0x09 0x05 _ _ _ (by decide) <|
     head_optSec_ne 0x0A 0x05 _ _ _ (by decide) (hrest_data 0x05 (by decide)))]
  dsimp only []
  rw [decodeOptSection_encodeOptSection 0x06 m.globals encodeGlobal decodeGlobal
    (fun _ => True) (fun g _ r => decodeGlobal_encodeGlobal g r)
    hwf.globalsLen (fun _ _ => trivial) hwf.globalsSecLen _
    (head_optSec_ne 0x07 0x06 _ _ _ (by decide) <|
     head_optSec_ne 0x09 0x06 _ _ _ (by decide) <|
     head_optSec_ne 0x0A 0x06 _ _ _ (by decide) (hrest_data 0x06 (by decide)))]
  dsimp only []
  rw [decodeOptSection_encodeOptSection 0x07 m.exports encodeExport decodeExport
    Export.BinWf (fun _ h r => decodeExport_encodeExport h r)
    hwf.exportsLen hwf.exportsWf hwf.exportsSecLen _
    (head_optSec_ne 0x09 0x07 _ _ _ (by decide) <|
     head_optSec_ne 0x0A 0x07 _ _ _ (by decide) (hrest_data 0x07 (by decide)))]
  dsimp only []
  rw [decodeOptSection_encodeOptSection 0x09 m.elems encodeElemSeg decodeElemSeg
    ElemSeg.BinWf (fun _ h r => decodeElemSeg_encodeElemSeg h r)
    hwf.elemsLen hwf.elemsWf hwf.elemsSecLen _
    (head_optSec_ne 0x0A 0x09 _ _ _ (by decide) (hrest_data 0x09 (by decide)))]
  dsimp only []
  rw [hcodeEq]
  rw [decodeOptSection_encodeOptSection 0x0A (m.funcs.map fun f => (f.locals, f.body))
    encodeCodePair decodeCodeBody
    (fun p => ({ typeIdx := 0, locals := p.1, body := p.2 } : Func).BinWf)
    (fun p hp r => decodeCodeBody_encodeCode hp r)
    (by simpa using hwf.funcsLen)
    (by
      intro p hp
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
      obtain ⟨_, h2, h3, h4, h5⟩ := hwf.funcsWf f hf
      exact ⟨by show (0 : Nat) < 2 ^ 32; decide, h2, h3, h4, h5⟩)
    (by rw [← encodeVec_encodeCode_map]; exact hwf.codeSecLen) _
    (hrest_data 0x0A (by decide))]
  dsimp only []
  have hdata := decodeOptSection_encodeOptSection 0x0B m.data encodeDataSeg decodeDataSeg
    DataSeg.BinWf (fun _ h r => decodeDataSeg_encodeDataSeg h r)
    hwf.dataLen hwf.dataWf hwf.dataSecLen [] (hnil 0x0B)
  rw [List.append_nil] at hdata
  rw [hdata]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zipFuncs_map]
  rfl

theorem decodeModuleBytes_encodeModuleBytes (m : Module) (hwf : m.BinWf) :
    decodeModuleBytes (encodeModuleBytes m) = some m := by
  simp [decodeModuleBytes, encodeModuleBytes, decodeModule_encodeModule m hwf]

end ConAguaWasm.Wasm
