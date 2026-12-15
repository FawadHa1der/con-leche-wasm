import ConAguaWasm.Compiler.Wf

/-!
# Split Well-Formedness Checking (`ConAguaWasm.Bridge.WfSplit`)

Factors `fnWf` into:
1. `fnWfNoRom`: checks everything except `romHas d tab.rom` (fast kernel reduction per chunk).
2. `stmtRoms`: collects every byte string `d` referenced by `ldc`, `ld8x8 (.rom d)`,
   `copy8w _ _ (.rom d)`, or `scan8` (source and 256-byte lookup table).

Deduplicating `stmtRoms` across `checkerProgI` ensures each long ROM string (such as the
15.7 KiB prelude string shared by 113 functions) has `romHas d checkerTab.rom = true`
checked only ONCE by Lean's kernel instead of hundreds of times.
-/

namespace ConAguaWasm.Bridge

open ConAguaWasm.Compiler

/-! ## ROM string collectors -/

def bsrcRoms : L.BSrc → List (List UInt8)
  | .arr _ => []
  | .rom d => [d]

def exprRoms : L.Expr → List (List UInt8)
  | .const _ => []
  | .var _ => []
  | .bin _ a b => exprRoms a ++ exprRoms b
  | .ld8 _ i => exprRoms i
  | .ld64 _ i => exprRoms i
  | .len8 _ => []
  | .len64 _ => []
  | .cmpw _ a b => exprRoms a ++ exprRoms b
  | .ldc d i => d :: exprRoms i
  | .glob _ => []
  | .ld64t _ t i => exprRoms t ++ exprRoms i
  | .len64t _ t => exprRoms t
  | .ld8x8 s i => bsrcRoms s ++ exprRoms i
  | .ld32t _ t i => exprRoms t ++ exprRoms i
  | .ld32h _ t i _ => exprRoms t ++ exprRoms i

def warrRoms : L.WArr → List (List UInt8)
  | .plain _ => []
  | .tier _ t => exprRoms t

def condRoms : L.Cond → List (List UInt8)
  | .cmp _ a b => exprRoms a ++ exprRoms b
  | .and p q => condRoms p ++ condRoms q
  | .or p q => condRoms p ++ condRoms q
  | .not p => condRoms p

def stmtRoms : L.Stmt → List (List UInt8)
  | .skip => []
  | .set _ e => exprRoms e
  | .st8 _ i e => exprRoms i ++ exprRoms e
  | .st64 _ i e => exprRoms i ++ exprRoms e
  | .st64t _ t i e => exprRoms t ++ exprRoms i ++ exprRoms e
  | .st32t _ t i e => exprRoms t ++ exprRoms i ++ exprRoms e
  | .gset _ e => exprRoms e
  | .seq s t => stmtRoms s ++ stmtRoms t
  | .ite c s t => condRoms c ++ stmtRoms s ++ stmtRoms t
  | .while c s => condRoms c ++ stmtRoms s
  | .brk => []
  | .ret es => es.flatMap exprRoms
  | .abort e => exprRoms e
  | .call _ _ args => args.flatMap exprRoms
  | .copy64 d di s si n => warrRoms d ++ exprRoms di ++ warrRoms s ++ exprRoms si ++ exprRoms n
  | .copy8w d di s si n => warrRoms d ++ exprRoms di ++ bsrcRoms s ++ exprRoms si ++ exprRoms n
  | .scan8 _ s i e c => c :: (bsrcRoms s ++ exprRoms i ++ exprRoms e)

/-! ## ROM-free well-formedness checkers -/

def bsrcWfNoRom (tab : L.Tab) : L.BSrc → Bool
  | .arr a => tab.dom8 a
  | .rom _ => true

def exprWfNoRom (tab : L.Tab) (nloc : Nat) : L.Expr → Bool
  | .const _ => true
  | .var x => decide (x < nloc)
  | .bin _ a b => exprWfNoRom tab nloc a && exprWfNoRom tab nloc b
  | .ld8 a i => tab.dom8 a && exprWfNoRom tab nloc i
  | .ld64 a i => tab.dom64 ↑a && exprWfNoRom tab nloc i
  | .len8 a => tab.dom8 a
  | .len64 a => tab.dom64 ↑a
  | .cmpw _ a b => exprWfNoRom tab nloc a && exprWfNoRom tab nloc b
  | .ldc _ i => exprWfNoRom tab nloc i
  | .glob g => decide (g.id < tab.ng)
  | .ld64t a t i => tab.dom64 (L.tier1 a) && exprWfNoRom tab nloc t && exprWfNoRom tab nloc i
  | .len64t a t => tab.dom64 (L.tier1 a) && exprWfNoRom tab nloc t
  | .ld8x8 s i => bsrcWfNoRom tab s && exprWfNoRom tab nloc i
  | .ld32t a t i => tier32Dom tab a t && exprWfNoRom tab nloc t && exprWfNoRom tab nloc i
  | .ld32h a t i _ => tab.dom64 (L.tier1 a) && exprWfNoRom tab nloc t && exprWfNoRom tab nloc i

def warrWfNoRom (tab : L.Tab) (nloc : Nat) : L.WArr → Bool
  | .plain a => tab.dom64 ↑a
  | .tier a t => tab.dom64 (L.tier1 a) && exprWfNoRom tab nloc t

def condWfNoRom (tab : L.Tab) (nloc : Nat) : L.Cond → Bool
  | .cmp _ a b => exprWfNoRom tab nloc a && exprWfNoRom tab nloc b
  | .and p q => condWfNoRom tab nloc p && condWfNoRom tab nloc q
  | .or p q => condWfNoRom tab nloc p && condWfNoRom tab nloc q
  | .not p => condWfNoRom tab nloc p

def stmtWfNoRom (tab : L.Tab) (fnTree : L.NTree) (paramArity : Array Nat) (nloc : Nat) : L.Stmt → Bool
  | .skip => true
  | .set x e => decide (x < nloc) && exprWfNoRom tab nloc e
  | .st8 a i e => tab.dom8 a && exprWfNoRom tab nloc i && exprWfNoRom tab nloc e
  | .st64 a i e => tab.dom64 ↑a && exprWfNoRom tab nloc i && exprWfNoRom tab nloc e
  | .st64t a t i e => tab.dom64 (L.tier1 a) && exprWfNoRom tab nloc t && exprWfNoRom tab nloc i && exprWfNoRom tab nloc e
  | .st32t a t i e => tier32Dom tab a t && exprWfNoRom tab nloc t && exprWfNoRom tab nloc i && exprWfNoRom tab nloc e
  | .gset g e => decide (g.id < tab.ng) && exprWfNoRom tab nloc e
  | .seq s t => stmtWfNoRom tab fnTree paramArity nloc s && stmtWfNoRom tab fnTree paramArity nloc t
  | .ite c s t => condWfNoRom tab nloc c && stmtWfNoRom tab fnTree paramArity nloc s && stmtWfNoRom tab fnTree paramArity nloc t
  | .while c s => condWfNoRom tab nloc c && stmtWfNoRom tab fnTree paramArity nloc s
  | .brk => true
  | .ret es => decide (es.length ≤ tab.nres) && es.all (exprWfNoRom tab nloc)
  | .abort e => exprWfNoRom tab nloc e
  | .call xs f args =>
    decide (xs.length ≤ tab.nres) &&
    xs.all (fun x => decide (x < nloc)) &&
    args.all (exprWfNoRom tab nloc) &&
    match fnTree.find (L.nameCode f) with
    | some idx => paramArity[idx]? == some args.length
    | none => false
  | .copy64 d di s si n =>
    warrWfNoRom tab nloc d && exprWfNoRom tab nloc di && warrWfNoRom tab nloc s && exprWfNoRom tab nloc si && exprWfNoRom tab nloc n
  | .copy8w d di s si n =>
    warrWfNoRom tab nloc d && exprWfNoRom tab nloc di && bsrcWfNoRom tab s && exprWfNoRom tab nloc si && exprWfNoRom tab nloc n
  | .scan8 x s i e c =>
    decide (x < nloc) && bsrcWfNoRom tab s && exprWfNoRom tab nloc i && exprWfNoRom tab nloc e &&
    decide (c.length = 256)

def fnWfNoRom (tab : L.Tab) (fnTree : L.NTree) (paramArity : Array Nat) (fd : L.FunDecl) : Bool :=
  decide (fd.nparams ≤ fd.nlocals) &&
  decide (3 + fd.nlocals ≤ capWords) &&
  stmtWfNoRom tab fnTree paramArity fd.nlocals fd.body

/-! ## Recomposition soundness theorems -/

theorem bsrcWf_of_noRom {tab : L.Tab} : ∀ {s : L.BSrc},
    bsrcWfNoRom tab s = true →
    (∀ d ∈ bsrcRoms s, romHas d tab.rom = true) →
    bsrcWf tab s = true
  | .arr _, h, _ => h
  | .rom d, _, hrom => hrom d List.mem_cons_self

theorem exprWf_of_noRom {tab : L.Tab} {nloc : Nat} : ∀ {e : L.Expr},
    exprWfNoRom tab nloc e = true →
    (∀ d ∈ exprRoms e, romHas d tab.rom = true) →
    exprWf tab nloc e = true
  | .const _, _, _ => rfl
  | .var _, h, _ => h
  | .bin _ a b, h, hrom => by
    simp only [exprWfNoRom, exprWf, Bool.and_eq_true] at h ⊢
    exact ⟨exprWf_of_noRom h.1 (fun d hd => hrom d (List.mem_append_left _ hd)),
           exprWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .ld8 _ i, h, hrom => by
    simp only [exprWfNoRom, exprWf, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprWf_of_noRom h.2 hrom⟩
  | .ld64 _ i, h, hrom => by
    simp only [exprWfNoRom, exprWf, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprWf_of_noRom h.2 hrom⟩
  | .len8 _, h, _ => h
  | .len64 _, h, _ => h
  | .cmpw _ a b, h, hrom => by
    simp only [exprWfNoRom, exprWf, Bool.and_eq_true] at h ⊢
    exact ⟨exprWf_of_noRom h.1 (fun d hd => hrom d (List.mem_append_left _ hd)),
           exprWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .ldc d i, h, hrom => by
    simp only [exprWfNoRom, exprWf, Bool.and_eq_true] at h ⊢
    exact ⟨hrom d List.mem_cons_self, exprWf_of_noRom h (fun d' hd' => hrom d' (List.mem_cons_of_mem _ hd'))⟩
  | .glob _, h, _ => h
  | .ld64t _ t i, h, hrom => by
    simp only [exprWfNoRom, exprWf, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, exprWf_of_noRom h.1.2 (fun d hd => hrom d (List.mem_append_left _ hd))⟩,
           exprWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .len64t _ t, h, hrom => by
    simp only [exprWfNoRom, exprWf, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprWf_of_noRom h.2 hrom⟩
  | .ld8x8 s i, h, hrom => by
    simp only [exprWfNoRom, exprWf, Bool.and_eq_true] at h ⊢
    exact ⟨bsrcWf_of_noRom h.1 (fun d hd => hrom d (List.mem_append_left _ hd)),
           exprWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .ld32t _ t i, h, hrom => by
    simp only [exprWfNoRom, exprWf, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, exprWf_of_noRom h.1.2 (fun d hd => hrom d (List.mem_append_left _ hd))⟩,
           exprWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .ld32h _ t i _, h, hrom => by
    simp only [exprWfNoRom, exprWf, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, exprWf_of_noRom h.1.2 (fun d hd => hrom d (List.mem_append_left _ hd))⟩,
           exprWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩

theorem warrWf_of_noRom {tab : L.Tab} {nloc : Nat} : ∀ {w : L.WArr},
    warrWfNoRom tab nloc w = true →
    (∀ d ∈ warrRoms w, romHas d tab.rom = true) →
    warrWf tab nloc w = true
  | .plain _, h, _ => h
  | .tier _ t, h, hrom => by
    simp only [warrWfNoRom, warrWf, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprWf_of_noRom h.2 hrom⟩

theorem condWf_of_noRom {tab : L.Tab} {nloc : Nat} : ∀ {c : L.Cond},
    condWfNoRom tab nloc c = true →
    (∀ d ∈ condRoms c, romHas d tab.rom = true) →
    condWf tab nloc c = true
  | .cmp _ a b, h, hrom => by
    simp only [condWfNoRom, condWf, Bool.and_eq_true] at h ⊢
    exact ⟨exprWf_of_noRom h.1 (fun d hd => hrom d (List.mem_append_left _ hd)),
           exprWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .and p q, h, hrom => by
    simp only [condWfNoRom, condWf, Bool.and_eq_true] at h ⊢
    exact ⟨condWf_of_noRom h.1 (fun d hd => hrom d (List.mem_append_left _ hd)),
           condWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .or p q, h, hrom => by
    simp only [condWfNoRom, condWf, Bool.and_eq_true] at h ⊢
    exact ⟨condWf_of_noRom h.1 (fun d hd => hrom d (List.mem_append_left _ hd)),
           condWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .not p, h, hrom => by
    simp only [condWfNoRom, condWf] at h ⊢
    exact condWf_of_noRom h hrom

theorem stmtWf_of_noRom {tab : L.Tab} {fnTree : L.NTree} {arity : Array Nat} {nloc : Nat} : ∀ {s : L.Stmt},
    stmtWfNoRom tab fnTree arity nloc s = true →
    (∀ d ∈ stmtRoms s, romHas d tab.rom = true) →
    stmtWf tab fnTree arity nloc s = true
  | .skip, _, _ => rfl
  | .set _ e, h, hrom => by
    simp only [stmtWfNoRom, stmtWf, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprWf_of_noRom h.2 hrom⟩
  | .st8 _ i e, h, hrom => by
    simp only [stmtWfNoRom, stmtWf, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, exprWf_of_noRom h.1.2 (fun d hd => hrom d (List.mem_append_left _ hd))⟩,
           exprWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .st64 _ i e, h, hrom => by
    simp only [stmtWfNoRom, stmtWf, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, exprWf_of_noRom h.1.2 (fun d hd => hrom d (List.mem_append_left _ hd))⟩,
           exprWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .st64t _ t i e, h, hrom => by
    simp only [stmtWfNoRom, stmtWf, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, exprWf_of_noRom h.1.1.2 (fun d hd => hrom d (List.mem_append_left _ (List.mem_append_left _ hd)))⟩,
            exprWf_of_noRom h.1.2 (fun d hd => hrom d (List.mem_append_left _ (List.mem_append_right _ hd)))⟩,
           exprWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .st32t _ t i e, h, hrom => by
    simp only [stmtWfNoRom, stmtWf, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, exprWf_of_noRom h.1.1.2 (fun d hd => hrom d (List.mem_append_left _ (List.mem_append_left _ hd)))⟩,
            exprWf_of_noRom h.1.2 (fun d hd => hrom d (List.mem_append_left _ (List.mem_append_right _ hd)))⟩,
           exprWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .gset _ e, h, hrom => by
    simp only [stmtWfNoRom, stmtWf, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprWf_of_noRom h.2 hrom⟩
  | .seq s t, h, hrom => by
    simp only [stmtWfNoRom, stmtWf, Bool.and_eq_true] at h ⊢
    exact ⟨stmtWf_of_noRom h.1 (fun d hd => hrom d (List.mem_append_left _ hd)),
           stmtWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .ite c s t, h, hrom => by
    simp only [stmtWfNoRom, stmtWf, Bool.and_eq_true] at h ⊢
    exact ⟨⟨condWf_of_noRom h.1.1 (fun d hd => hrom d (List.mem_append_left _ (List.mem_append_left _ hd))),
            stmtWf_of_noRom h.1.2 (fun d hd => hrom d (List.mem_append_left _ (List.mem_append_right _ hd)))⟩,
           stmtWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .while c s, h, hrom => by
    simp only [stmtWfNoRom, stmtWf, Bool.and_eq_true] at h ⊢
    exact ⟨condWf_of_noRom h.1 (fun d hd => hrom d (List.mem_append_left _ hd)),
           stmtWf_of_noRom h.2 (fun d hd => hrom d (List.mem_append_right _ hd))⟩
  | .brk, _, _ => rfl
  | .ret es, h, hrom => by
    simp only [stmtWfNoRom, stmtWf, Bool.and_eq_true, List.all_eq_true] at h ⊢
    exact ⟨h.1, fun e he => exprWf_of_noRom (h.2 e he)
      (fun d hd => hrom d (List.mem_flatMap.mpr ⟨e, he, hd⟩))⟩
  | .abort e, h, hrom => exprWf_of_noRom h hrom
  | .call xs f args, h, hrom => by
    simp only [stmtWfNoRom, stmtWf, Bool.and_eq_true, List.all_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, fun e he => exprWf_of_noRom (h.1.2 e he)
      (fun d hd => hrom d (List.mem_flatMap.mpr ⟨e, he, hd⟩))⟩, h.2⟩
  | .copy64 d di s si n, h, hrom => by
    simp only [stmtWfNoRom, stmtWf, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨warrWf_of_noRom h.1.1.1.1 (fun x hx => hrom x (by simp [stmtRoms, hx])),
              exprWf_of_noRom h.1.1.1.2 (fun x hx => hrom x (by simp [stmtRoms, hx]))⟩,
             warrWf_of_noRom h.1.1.2 (fun x hx => hrom x (by simp [stmtRoms, hx]))⟩,
            exprWf_of_noRom h.1.2 (fun x hx => hrom x (by simp [stmtRoms, hx]))⟩,
           exprWf_of_noRom h.2 (fun x hx => hrom x (by simp [stmtRoms, hx]))⟩
  | .copy8w d di s si n, h, hrom => by
    simp only [stmtWfNoRom, stmtWf, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨warrWf_of_noRom h.1.1.1.1 (fun x hx => hrom x (by simp [stmtRoms, hx])),
              exprWf_of_noRom h.1.1.1.2 (fun x hx => hrom x (by simp [stmtRoms, hx]))⟩,
             bsrcWf_of_noRom h.1.1.2 (fun x hx => hrom x (by simp [stmtRoms, hx]))⟩,
            exprWf_of_noRom h.1.2 (fun x hx => hrom x (by simp [stmtRoms, hx]))⟩,
           exprWf_of_noRom h.2 (fun x hx => hrom x (by simp [stmtRoms, hx]))⟩
  | .scan8 x s i e c, h, hrom => by
    simp only [stmtWfNoRom, stmtWf, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨h.1.1.1.1, bsrcWf_of_noRom h.1.1.1.2 (fun z hz => hrom z (by simp [stmtRoms, hz]))⟩,
               exprWf_of_noRom h.1.1.2 (fun z hz => hrom z (by simp [stmtRoms, hz]))⟩,
              exprWf_of_noRom h.1.2 (fun z hz => hrom z (by simp [stmtRoms, hz]))⟩,
             h.2⟩,
           hrom c List.mem_cons_self⟩

theorem fnWf_of_noRom {tab : L.Tab} {fnTree : L.NTree} {arity : Array Nat} {fd : L.FunDecl}
    (hno : fnWfNoRom tab fnTree arity fd = true)
    (hrom : ∀ d ∈ stmtRoms fd.body, romHas d tab.rom = true) :
    fnWf tab fnTree arity fd = true := by
  simp only [fnWfNoRom, fnWf, Bool.and_eq_true] at hno ⊢
  exact ⟨hno.1, stmtWf_of_noRom hno.2 hrom⟩

/-- Convenience combinator for meta-constructed chunk proofs:
    if every element of `chunk` satisfies `fnWfNoRom` and its `stmtRoms` satisfy `romHas`,
    then every element of `chunk` satisfies `fnWf`. -/
theorem chunk_fnWf_of_parts {tab : L.Tab} {fnTree : L.NTree} {arity : Array Nat}
    {chunk : L.Prog}
    (hno : chunk.all (fun x => fnWfNoRom tab fnTree arity x.2) = true)
    (hroms : ∀ x ∈ chunk, ∀ d ∈ stmtRoms x.2.body, romHas d tab.rom = true) :
    ∀ x ∈ chunk, fnWf tab fnTree arity x.2 = true := fun x hx =>
  fnWf_of_noRom (List.all_eq_true.mp hno x hx) (hroms x hx)

theorem forall_mem_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => nomatch h

theorem forall_mem_cons_of {α : Type} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | htl
  · exact ha
  · exact hl x htl

theorem forall_mem_flatten_of {α : Type} {P : α → Prop} {cs : List (List α)}
    (h : ∀ c ∈ cs, ∀ x ∈ c, P x) : ∀ x ∈ cs.flatten, P x := fun x hx => by
  obtain ⟨c, hc, hxc⟩ := List.mem_flatten.mp hx
  exact h c hc x hxc

/-- Helper for combining `List.flatten` proofs one chunk at a time. -/
theorem flatten_cons_of {α : Type} {a a' : List α} {l l' : List (List α)}
    (ha : a = a') (hl : l.flatten = l'.flatten) :
    (a :: l).flatten = (a' :: l').flatten := by
  simp [ha, hl]

/-- Helper for `List.map` + `List.flatten` congruence one element at a time. -/
theorem map_flatten_cons_of {α β : Type} {f : α → List β} {x : α} {xs : List α}
    {b : List β} {bs : List (List β)}
    (hx : f x = b) (hxs : (xs.map f).flatten = bs.flatten) :
    ((x :: xs).map f).flatten = (b :: bs).flatten := by
  simp [hx, hxs]

theorem list_length_flatten_nil {α : Type} :
    (([] : List (List α)).flatten).length = 0 := rfl

theorem list_length_flatten_cons_of {α : Type} {a : List α} {l : List (List α)} {n m : Nat}
    (ha : a.length = n) (hl : l.flatten.length = m) :
    (a :: l).flatten.length = n + m := by
  simp [ha, hl]

theorem list_length_append_of {α : Type} {a b : List α} {n m : Nat}
    (ha : a.length = n) (hb : b.length = m) :
    (a ++ b).length = n + m := by
  simp [ha, hb]

theorem map_flatten_chunks_nil {α β : Type} (f : α → List β) :
    (([] : List (List α)).flatten.map f).flatten = ([] : List (List β)).flatten := rfl

theorem map_flatten_chunks_cons {α β : Type} {f : α → List β}
    {c : List α} {cs : List (List α)} {b : List β} {bs : List (List β)}
    (hc : (c.map f).flatten = b) (hcs : (cs.flatten.map f).flatten = bs.flatten) :
    (((c :: cs).flatten).map f).flatten = (b :: bs).flatten := by
  rw [List.flatten_cons, List.map_append, List.flatten_append, hc, hcs]; rfl

theorem map_zipIdx_flatten_nil {α β : Type} (f : α × Nat → List β) (lo : Nat) :
    ((([] : List α).zipIdx lo).map f).flatten = ([] : List (List β)).flatten := rfl

theorem map_zipIdx_flatten_cons_of {α β : Type} {f : α × Nat → List β} {lo : Nat}
    {x : α} {xs : List α} {b : List β} {bs : List (List β)}
    (hx : f (x, lo) = b) (hxs : ((xs.zipIdx (lo + 1)).map f).flatten = bs.flatten) :
    (((x :: xs).zipIdx lo).map f).flatten = (b :: bs).flatten := by
  simp [hx, hxs]

theorem map_zipIdx_flatten_append_of {α β : Type} {f : α × Nat → List β} {lo hi : Nat}
    {c rest : List α} {b : List β} {bs : List (List β)}
    (hlen : lo + c.length = hi)
    (hc : ((c.zipIdx lo).map f).flatten = b)
    (hrest : ((rest.zipIdx hi).map f).flatten = bs.flatten) :
    (((c ++ rest).zipIdx lo).map f).flatten = (b :: bs).flatten := by
  rw [List.zipIdx_append, hlen, List.map_append, List.flatten_append, hc, hrest]; rfl

theorem all_zipIdx_nil {α : Type} (P : α × Nat → Bool) (lo : Nat) :
    (([] : List α).zipIdx lo).all P = true := rfl

theorem all_zipIdx_append_of {α : Type} {P : α × Nat → Bool} {lo hi : Nat}
    {c rest : List α} (hlen : lo + c.length = hi)
    (hc : (c.zipIdx lo).all P = true) (hrest : (rest.zipIdx hi).all P = true) :
    ((c ++ rest).zipIdx lo).all P = true := by
  rw [List.zipIdx_append, hlen, List.all_append, hc, hrest]; rfl

end ConAguaWasm.Bridge
