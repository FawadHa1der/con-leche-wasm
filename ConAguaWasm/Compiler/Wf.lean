import ConAguaWasm.Compiler.IterCfg
import ConAguaWasm.Wasm.Roundtrip

/-!
# Program Well-Formedness for the L → Wasm Compiler (`ConAguaWasm.Compiler.Wf`)

Provides a fast, kernel-decidable well-formedness checker `progWasmWf` ensuring that:
- Every variable access fits in `[0, fd.nlocals)` and `fd.nparams ≤ fd.nlocals`.
- Every byte/word/tiered array access is in the domain of `tab` (`dom8`, `dom64`, `dom64 (tier1 a)`).
- Every constant byte string `d` in `ldc`/`ld8x8`/`copy8w`/`scan8` occurs in `tab.rom` (`romHas`),
  and every `scan8` lookup table `c` has length `256`.
- Every `ret` and `call` respects `tab.nres`, every global `g.id < tab.ng`.
- Every `call` resolves in `fnTree` to a function in `p` with matching parameter arity.
- Every index fits in Wasm's 32-bit binary encoding bounds (`BinWf`).
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-! ## ROM substring check -/

/-- Decidable check that byte list `d` appears at `L.romIdx d rom` inside `rom`. -/
def romHas (d rom : List UInt8) : Bool :=
  let off := L.romIdx d rom
  decide (off + d.length ≤ rom.length) && d.isPrefixOf (rom.drop off)

private theorem isPrefixOf_getElem : ∀ (d r : List UInt8),
    d.isPrefixOf r = true →
    d.length ≤ r.length ∧ ∀ k (hk : k < d.length), r[k]? = some d[k]
  | [], _, _ => ⟨Nat.zero_le _, fun _ hk => nomatch hk⟩
  | _ :: _, [], h => by simp [List.isPrefixOf] at h
  | a :: d, b :: r, h => by
    simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hrest⟩ := h
    obtain ⟨hlen, hget⟩ := isPrefixOf_getElem d r hrest
    refine ⟨by simp; omega, fun k hk => ?_⟩
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.getElem?_cons_succ, List.getElem_cons_succ]
      exact hget k (by simp at hk; omega)

theorem romHas_spec {d rom : List UInt8} (h : romHas d rom = true) :
    L.romIdx d rom + d.length ≤ rom.length ∧
    ∀ k (hk : k < d.length), rom[L.romIdx d rom + k]? = some d[k] := by
  simp only [romHas, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbound, hpref⟩ := h
  obtain ⟨_, hget⟩ := isPrefixOf_getElem d (rom.drop (L.romIdx d rom)) hpref
  refine ⟨hbound, fun k hk => ?_⟩
  have hg := hget k hk
  simp only [List.getElem?_drop] at hg
  exact hg

/-! ## AST well-formedness checkers -/

def bsrcWf (tab : L.Tab) : L.BSrc → Bool
  | .arr a => tab.dom8 a
  | .rom d => romHas d tab.rom

/-- Domain check for 32-bit tiered accesses: a static tier-0 literal `.const 0`
    only accesses tier 0 (`tab.dom64 ↑a`), whereas a dynamic tier accesses both tiers
    (`tab.dom64 (L.tier1 a)`). Matches `ConAgua`'s `Tab.tier32Ok`. -/
def tier32Dom (tab : L.Tab) (a : L.ArrId) : L.Expr → Bool
  | .const v => if v == 0 then tab.dom64 ↑a else tab.dom64 (L.tier1 a)
  | _ => tab.dom64 (L.tier1 a)

theorem tier32Dom_cases {tab : L.Tab} {a : L.ArrId} {t : L.Expr}
    (h : tier32Dom tab a t = true) :
    (t = .const 0 ∧ tab.dom64 ↑a = true) ∨ tab.dom64 (L.tier1 a) = true := by
  cases t with
  | const v =>
    by_cases hv : v = 0
    · subst hv; simp [tier32Dom] at h; exact .inl ⟨rfl, h⟩
    · simp [tier32Dom, hv] at h; exact .inr h
  | _ => exact .inr h

theorem tier32Dom_dom0 {tab : L.Tab} {a : L.ArrId} {t : L.Expr}
    (h : tier32Dom tab a t = true) : tab.dom64 ↑a = true := by
  rcases tier32Dom_cases h with ⟨_, h0⟩ | h1
  · exact h0
  · exact (tab.adj64 a h1).1

def exprWf (tab : L.Tab) (nloc : Nat) : L.Expr → Bool
  | .const _ => true
  | .var x => decide (x < nloc)
  | .bin _ a b => exprWf tab nloc a && exprWf tab nloc b
  | .ld8 a i => tab.dom8 a && exprWf tab nloc i
  | .ld64 a i => tab.dom64 ↑a && exprWf tab nloc i
  | .len8 a => tab.dom8 a
  | .len64 a => tab.dom64 ↑a
  | .cmpw _ a b => exprWf tab nloc a && exprWf tab nloc b
  | .ldc d i => romHas d tab.rom && exprWf tab nloc i
  | .glob g => decide (g.id < tab.ng)
  | .ld64t a t i => tab.dom64 (L.tier1 a) && exprWf tab nloc t && exprWf tab nloc i
  | .len64t a t => tab.dom64 (L.tier1 a) && exprWf tab nloc t
  | .ld8x8 s i => bsrcWf tab s && exprWf tab nloc i
  | .ld32t a t i => tier32Dom tab a t && exprWf tab nloc t && exprWf tab nloc i
  | .ld32h a t i _ => tab.dom64 (L.tier1 a) && exprWf tab nloc t && exprWf tab nloc i

def warrWf (tab : L.Tab) (nloc : Nat) : L.WArr → Bool
  | .plain a => tab.dom64 ↑a
  | .tier a t => tab.dom64 (L.tier1 a) && exprWf tab nloc t

def condWf (tab : L.Tab) (nloc : Nat) : L.Cond → Bool
  | .cmp _ a b => exprWf tab nloc a && exprWf tab nloc b
  | .and p q => condWf tab nloc p && condWf tab nloc q
  | .or p q => condWf tab nloc p && condWf tab nloc q
  | .not p => condWf tab nloc p

def stmtWf (tab : L.Tab) (fnTree : L.NTree) (paramArity : Array Nat) (nloc : Nat) : L.Stmt → Bool
  | .skip => true
  | .set x e => decide (x < nloc) && exprWf tab nloc e
  | .st8 a i e => tab.dom8 a && exprWf tab nloc i && exprWf tab nloc e
  | .st64 a i e => tab.dom64 ↑a && exprWf tab nloc i && exprWf tab nloc e
  | .st64t a t i e => tab.dom64 (L.tier1 a) && exprWf tab nloc t && exprWf tab nloc i && exprWf tab nloc e
  | .st32t a t i e => tier32Dom tab a t && exprWf tab nloc t && exprWf tab nloc i && exprWf tab nloc e
  | .gset g e => decide (g.id < tab.ng) && exprWf tab nloc e
  | .seq s t => stmtWf tab fnTree paramArity nloc s && stmtWf tab fnTree paramArity nloc t
  | .ite c s t => condWf tab nloc c && stmtWf tab fnTree paramArity nloc s && stmtWf tab fnTree paramArity nloc t
  | .while c s => condWf tab nloc c && stmtWf tab fnTree paramArity nloc s
  | .brk => true
  | .ret es => decide (es.length ≤ tab.nres) && es.all (exprWf tab nloc)
  | .abort e => exprWf tab nloc e
  | .call xs f args =>
    decide (xs.length ≤ tab.nres) &&
    xs.all (fun x => decide (x < nloc)) &&
    args.all (exprWf tab nloc) &&
    match fnTree.find (L.nameCode f) with
    | some idx => paramArity[idx]? == some args.length
    | none => false
  | .copy64 d di s si n =>
    warrWf tab nloc d && exprWf tab nloc di && warrWf tab nloc s && exprWf tab nloc si && exprWf tab nloc n
  | .copy8w d di s si n =>
    warrWf tab nloc d && exprWf tab nloc di && bsrcWf tab s && exprWf tab nloc si && exprWf tab nloc n
  | .scan8 x s i e c =>
    decide (x < nloc) && bsrcWf tab s && exprWf tab nloc i && exprWf tab nloc e &&
    decide (c.length = 256) && romHas c tab.rom

def fnWf (tab : L.Tab) (fnTree : L.NTree) (paramArity : Array Nat) (fd : L.FunDecl) : Bool :=
  decide (fd.nparams ≤ fd.nlocals) &&
  decide (3 + fd.nlocals ≤ capWords) &&
  stmtWf tab fnTree paramArity fd.nlocals fd.body

/-- Parameter arity array of a program `p`. -/
def progParamArity (p : L.Prog) : Array Nat :=
  (p.map fun (_, fd) => fd.nparams).toArray

theorem progParamArity_getElem? (p : L.Prog) (i : Nat) :
    (progParamArity p)[i]? = (p[i]?).map (·.2.nparams) := by
  simp [progParamArity]

/-- Complete compiler well-formedness predicate for `(tab, fnTree, p)` (Prop version). -/
structure ProgWasmWf (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) : Prop where
  treeEq : fnIdxTree p = some fnTree
  romLt : tab.rom.length < maxByteLen
  memsLt : tab.nb + tab.nw + 4 < 2 ^ 32
  globsLt : 4 + tab.nres + tab.ng + tab.nb + tab.nw + 8 < 2 ^ 32
  fnsLt : 5 + 3 * tab.nb + 11 * tab.nw + 2 + p.length + 7 < 2 ^ 32
  maxParamsLt : progMaxParams p + 6 < 2 ^ 32
  allFns : ∀ f fd, (f, fd) ∈ p → fnWf tab fnTree (progParamArity p) fd = true

theorem progMaxParams_ge (p : L.Prog) : 4 ≤ progMaxParams p := by
  unfold progMaxParams
  suffices ∀ (l : L.Prog) (acc : Nat), acc ≤ l.foldl (fun a (_, fd) => max a fd.nparams) acc by
    exact this p 4
  intro l
  induction l with
  | nil => intro acc; exact Nat.le_refl _
  | cons hd tl ih =>
    intro acc
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem progMaxParams_ge_mem {p : L.Prog} {f : L.FnName} {fd : L.FunDecl} (h : (f, fd) ∈ p) :
    fd.nparams ≤ progMaxParams p := by
  unfold progMaxParams
  suffices ∀ (l : L.Prog) (acc : Nat), (f, fd) ∈ l →
      fd.nparams ≤ l.foldl (fun a (_, d) => max a d.nparams) acc by
    exact this p 4 h
  intro l
  induction l with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    intro acc hm
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · suffices ∀ (l' : L.Prog) (a : Nat), a ≤ l'.foldl (fun x (_, d) => max x d.nparams) a by
        exact Nat.le_trans (Nat.le_max_right _ _) (this tl _)
      intro l'
      induction l' with
      | nil => intro a; exact Nat.le_refl _
      | cons _ t' ih' => intro a; simp only [List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left _ _) (ih' _)
    · exact ih _ htl

theorem progMaxLocals_ge_mem {p : L.Prog} {f : L.FnName} {fd : L.FunDecl} (h : (f, fd) ∈ p) :
    fd.nlocals ≤ progMaxLocals p := by
  unfold progMaxLocals
  suffices ∀ (l : L.Prog) (acc : Nat), (f, fd) ∈ l →
      fd.nlocals ≤ l.foldl (fun a (_, d) => max a d.nlocals) acc by
    exact this p 0 h
  intro l
  induction l with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    intro acc hm
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · suffices ∀ (l' : L.Prog) (a : Nat), a ≤ l'.foldl (fun x (_, d) => max x d.nlocals) a by
        exact Nat.le_trans (Nat.le_max_right _ _) (this tl _)
      intro l'
      induction l' with
      | nil => intro a; exact Nat.le_refl _
      | cons _ t' ih' => intro a; simp only [List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left _ _) (ih' _)
    · exact ih _ htl

theorem progMaxLocals_le {p : L.Prog} {bound : Nat}
    (h : ∀ f fd, (f, fd) ∈ p → fd.nlocals ≤ bound) : progMaxLocals p ≤ bound := by
  unfold progMaxLocals
  suffices ∀ (l : L.Prog) (acc : Nat), acc ≤ bound →
      (∀ f fd, (f, fd) ∈ l → fd.nlocals ≤ bound) →
      l.foldl (fun a (_, d) => max a d.nlocals) acc ≤ bound by
    exact this p 0 (Nat.zero_le _) h
  intro l
  induction l with
  | nil => intro acc hacc _; exact hacc
  | cons hd tl ih =>
    intro acc hacc hall
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨hacc, hall hd.1 hd.2 List.mem_cons_self⟩
    · intro f fd hf; exact hall f fd (List.mem_cons_of_mem _ hf)

/-- Helper lemma: `fnIdxTree` lookup resolves to an element of `p` with matching arity. -/
theorem fnTree_find_spec {p : L.Prog} {fnTree : L.NTree}
    (htree : fnIdxTree p = some fnTree) {f : L.FnName} {idx : Nat}
    (hfind : fnTree.find (L.nameCode f) = some idx) :
    ∃ fd, p[idx]? = some (f, fd) ∧ p.lookup f = some fd ∧ (f, fd) ∈ p := by
  have ⟨_, hspec, _⟩ := fnIdxTreeGo_spec 0 p fnTree htree
  obtain ⟨_, fd, hget, hlook⟩ := hspec f idx hfind
  simp only [Nat.sub_zero] at hget
  exact ⟨fd, hget, hlook, List.mem_of_getElem? hget⟩

/-! ## Binary well-formedness (`InstrsBinWf`) for helpers & compiled code -/

theorem InstrsBinWf_append {xs ys : List Instr} (hx : InstrsBinWf xs) (hy : InstrsBinWf ys) :
    InstrsBinWf (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih => exact ⟨hx.1, ih hx.2⟩

theorem InstrsBinWf_flatMap {α : Type} {f : α → List Instr} {xs : List α}
    (h : ∀ x ∈ xs, InstrsBinWf (f x)) : InstrsBinWf (xs.flatMap f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact InstrsBinWf_append (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem InstrsBinWf_replicate {n : Nat} {i : Instr} (hi : i.BinWf) :
    InstrsBinWf (List.replicate n i) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨hi, ih⟩

theorem InstrsBinWf_map {α : Type} {f : α → Instr} {xs : List α}
    (h : ∀ x ∈ xs, (f x).BinWf) : InstrsBinWf (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

end ConAguaWasm.Compiler
