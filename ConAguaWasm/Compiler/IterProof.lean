import ConAguaWasm.Compiler.IterFrame

/-!
# Simulation Proofs for Iterative Trampoline & CFG Lowering (`ConAguaWasm.Compiler.IterProof`)

Proves end-to-end simulation of the iterative trampoline (`fnTrampoline`) and CFG-lowered
functions (`compileCfgFn`) over ALL Wasm interpreter fuels and ALL non-deterministic `GrowOracle`s:
- **Section 3:** Monotone continuation semantics (`SemFn`, `SemMono`, `seqSem`) and correctness
  of `lowerStmtToCfg` / `lowerFnToCfg` (`lowerFnToCfg_spec`).
- **Section 4:** Binary dispatch tree (`evalInstrs_compileCfgDispatch`), CFG loop and step
  function (`evalLoop_cfgBody`, `evalCall_cfgFn`), trampoline activation stack invariant
  (`StackFramesRel`, `unwindStack`, `evalLoop_trampoline`), and top-level trampoline
  soundness (`evalCall_fnTrampoline`, handling both direct and iterative entry functions).
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-! ## Small arithmetic & store utilities -/

private theorem directRank_cfg_nodeCount {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {mod : Module} (hp : ProgModWf tab Lyt fnTree p mod)
    {idx : Nat} {f : L.FnName} {fd : L.FunDecl}
    (hget : p[idx]? = some (f, fd)) (hcfg : hp.directRank.getD idx 0 = 0) :
    stmtNodeCount fd.body < 2 ^ 30 := by
  have hwf := hp.rankWf
  simp only [directRankWf, List.all_eq_true] at hwf
  have hmem : ((f, fd), idx) ∈ p.zipIdx := by
    have hgetZ : (p.zipIdx)[idx]? = some ((f, fd), idx) := by
      simp [List.getElem?_zipIdx, hget]
    exact List.mem_of_getElem? hgetZ
  have hfn := hwf ((f, fd), idx) hmem
  simp only [fnDirectRankWf, beq_iff_eq, hcfg, ↓reduceIte, decide_eq_true_eq] at hfn
  exact hfn

private theorem u64_ne_sentinel_of_lt {n : Nat} (hlt : n < 2 ^ 32) :
    (UInt64.ofNat n == 0xFFFFFFFFFFFFFFFF) = false := by
  apply beq_false_of_ne
  intro h
  have := congrArg UInt64.toNat h
  rw [u64_ofNat_toNat_of_lt (by omega)] at this
  simp only [show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 by decide] at this
  omega

private theorem u64_toUInt32_ofNat_of_lt {n : Nat} (hlt : n < 2 ^ 32) :
    (UInt64.ofNat n).toUInt32.toNat = n := by
  rw [UInt64.toNat_toUInt32, u64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hlt]

private theorem u64_add_ofNat_toNat {a : UInt64} {b : Nat} (h : a.toNat + b < 2 ^ 64) :
    (a + UInt64.ofNat b).toNat = a.toNat + b := by
  rw [UInt64.toNat_add, u64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt h]

private theorem u64_sub_one_toNat {F : UInt64} (h : F ≠ 0) :
    (F - 1).toNat + 1 = F.toNat := by
  have hpos : 0 < F.toNat := by
    cases h0 : F.toNat with
    | zero => exact absurd (UInt64.toNat_inj.mp h0) h
    | succ _ => omega
  have h1le : (1 : UInt64) ≤ F := by
    rw [UInt64.le_iff_toNat_le, show (1 : UInt64).toNat = 1 by decide]; omega
  rw [UInt64.toNat_sub_of_le F 1 h1le, show (1 : UInt64).toNat = 1 by decide]; omega

private theorem readU64LE_preserved_by_grow {sm sm' : MemInst}
    (hsz : sm.data.size ≤ sm'.data.size)
    (hbytes : ∀ k (hk : k < sm.data.size), sm'.data[k]'(Nat.lt_of_lt_of_le hk hsz) = sm.data[k])
    (w : Nat) (hw : 8 * w + 8 ≤ sm.data.size) :
    readU64LE sm'.data (8 * w) = readU64LE sm.data (8 * w) :=
  readU64LE_congr (by omega) hw fun k hk => hbytes (8 * w + k) (by omega)

private theorem setLocs_mem' (st : L.St) (xs : List L.Var) (vs : List L.Word) :
    (L.St.setLocs st xs vs).mem = st.mem := by
  induction xs generalizing st vs with
  | nil => rfl
  | cons x xs ih =>
    simp only [L.St.setLocs, L.St.setLoc]
    exact ih _ _

private theorem evalInstr_local_tee_i64 (mod : Module) (oracle : GrowOracle) (fuel fnRet : Nat)
    (lbls : List Nat) {x : Nat} {w0 v : L.Word}
    (stk : List Val) (locs : Array Val) (st : Store)
    (hget : locs[x]? = some (.i64 w0)) :
    evalInstr mod oracle fuel fnRet lbls (.local_tee x) (.i64 v :: stk) locs st =
      .normal (.i64 v :: stk) (locs.set x (.i64 v) (Array.getElem?_eq_some_iff.mp hget).1) st := by
  have ⟨hlt, hval⟩ := Array.getElem?_eq_some_iff.mp hget
  simp only [evalInstr, stepInstr, hlt, ↓reduceDIte, hval, Val.ty, beq_self_eq_true, ↓reduceIte]

/-! ## Section 3: Monotone Continuation Semantics & CFG Lowering Correctness -/

/-- Fuel-indexed semantic continuation for an intra-procedural CFG program point. -/
abbrev SemFn := Nat → L.St → Except L.Err (L.Sig × L.St)

/-- Fuel monotonicity: any non-`outOfFuel` result persists at every larger L fuel. -/
def SemMono (sem : SemFn) : Prop :=
  ∀ {n m : Nat}, n ≤ m → ∀ st r, sem n st = r → r ≠ .error .outOfFuel → sem m st = r

/-- Sequential composition of statement `s` with normal continuation `kNorm` and optional
    enclosing-loop break continuation `kBrk`. -/
def seqSem (p : L.Prog) (s : L.Stmt) (kNorm : SemFn) (kBrk : Option SemFn) : SemFn :=
  fun n st =>
    match (L.exec p n s).run st with
    | .error e => .error e
    | .ok (.normal, st1) => kNorm n st1
    | .ok (.ret vs, st1) => .ok (.ret vs, st1)
    | .ok (.brk, st1) =>
      match kBrk with
      | none => .ok (.brk, st1)
      | some kb => kb n st1

theorem seqSem_mono {p : L.Prog} {s : L.Stmt} {kNorm : SemFn} {kBrk : Option SemFn}
    (hNorm : SemMono kNorm) (hBrk : ∀ kb, kBrk = some kb → SemMono kb) :
    SemMono (seqSem p s kNorm kBrk) := by
  intro n m hle st r h hne
  simp only [seqSem] at h ⊢
  cases hs : (L.exec p n s).run st with
  | error e =>
    rw [hs] at h; subst h
    rw [L.exec_mono hle s st (.error e) hs hne]
  | ok p1 =>
    obtain ⟨sig, st1⟩ := p1
    rw [hs] at h
    rw [L.exec_mono hle s st (.ok (sig, st1)) hs (by simp)]
    cases sig with
    | normal => exact hNorm hle st1 r h hne
    | ret vs => exact h
    | brk =>
      cases hk : kBrk with
      | none => rw [hk] at h; exact h
      | some kb => rw [hk] at h; exact hBrk kb hk hle st1 r h hne

theorem seqSem_seq (p : L.Prog) (s1 s2 : L.Stmt) (kNorm : SemFn) (kBrk : Option SemFn)
    (n : Nat) (st : L.St) :
    seqSem p (.seq s1 s2) kNorm kBrk n st =
      seqSem p s1 (seqSem p s2 kNorm kBrk) kBrk n st := by
  cases n with
  | zero =>
    simp [seqSem, L.exec, StateT.run, StateT.lift, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map]
  | succ n' =>
    simp only [seqSem, L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind]
    cases L.step p (L.exec p n') s1 st with
    | error e => rfl
    | ok p1 =>
      obtain ⟨sig, st1⟩ := p1
      cases sig with
      | normal => rfl
      | ret vs => rfl
      | brk => rfl

theorem seqSem_ite (p : L.Prog) (c : L.Cond) (s1 s2 : L.Stmt) (kNorm : SemFn) (kBrk : Option SemFn)
    {n : Nat} (hn : 0 < n) (st : L.St) (b : Bool) (hc : (L.evalC c).run st = .ok (b, st)) :
    seqSem p (.ite c s1 s2) kNorm kBrk n st =
      (if b then seqSem p s1 kNorm kBrk else seqSem p s2 kNorm kBrk) n st := by
  cases n with
  | zero => omega
  | succ n' =>
    simp only [seqSem, L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hc ⊢
    rw [hc]; dsimp only []
    cases b <;> rfl

/-- Continuation after one iteration of `.while c body` finishes normally (consuming 1 L fuel). -/
def whileTickSem (p : L.Prog) (c : L.Cond) (body : L.Stmt) (kNorm : SemFn) (kBrk : Option SemFn) : SemFn :=
  fun n st =>
    match n with
    | 0 => .error .outOfFuel
    | n' + 1 =>
      match (L.exec p n' (.while c body)).run st with
      | .error e => .error e
      | .ok (.normal, st1) => kNorm (n' + 1) st1
      | .ok (.ret vs, st1) => .ok (.ret vs, st1)
      | .ok (.brk, st1) =>
        match kBrk with
        | none => .ok (.brk, st1)
        | some kb => kb (n' + 1) st1

theorem whileTickSem_mono {p : L.Prog} {c : L.Cond} {body : L.Stmt} {kNorm : SemFn}
    {kBrk : Option SemFn} (hNorm : SemMono kNorm) (hBrk : ∀ kb, kBrk = some kb → SemMono kb) :
    SemMono (whileTickSem p c body kNorm kBrk) := by
  intro n m hle st r h hne
  cases n with
  | zero => simp only [whileTickSem] at h; exact absurd h.symm hne
  | succ n' =>
    cases m with
    | zero => omega
    | succ m' =>
      simp only [whileTickSem] at h ⊢
      cases hw : (L.exec p n' (.while c body)).run st with
      | error e =>
        rw [hw] at h; subst h
        rw [L.exec_mono (by omega) (.while c body) st (.error e) hw hne]
      | ok p1 =>
        obtain ⟨sig, st1⟩ := p1
        rw [hw] at h
        rw [L.exec_mono (by omega) (.while c body) st (.ok (sig, st1)) hw (by simp)]
        cases sig with
        | normal => exact hNorm (by omega) st1 r h hne
        | ret vs => exact h
        | brk =>
          cases hk : kBrk with
          | none => rw [hk] at h; exact h
          | some kb => rw [hk] at h; exact hBrk kb hk (by omega) st1 r h hne

theorem seqSem_while (p : L.Prog) (c : L.Cond) (body : L.Stmt) (kNorm : SemFn) (kBrk : Option SemFn)
    {n : Nat} (hn : 0 < n) (st : L.St) (b : Bool) (hc : (L.evalC c).run st = .ok (b, st)) :
    seqSem p (.while c body) kNorm kBrk n st =
      (if b then seqSem p body (whileTickSem p c body kNorm kBrk) (some kNorm) else kNorm) n st := by
  cases n with
  | zero => omega
  | succ n' =>
    simp only [seqSem, L.exec, L.step, StateT.run, bind, StateT.bind, Except.bind] at hc ⊢
    rw [hc]; dsimp only []
    cases b with
    | false => rfl
    | true =>
      simp only [↓reduceIte, seqSem, L.exec, StateT.run, bind, StateT.bind, Except.bind, pure, whileTickSem]
      cases L.step p (L.exec p n') body st with
      | error e => rfl
      | ok p1 =>
        obtain ⟨sig, st1⟩ := p1
        cases sig <;> rfl

theorem whileTickSem_of_hdr {p : L.Prog} {c : L.Cond} {body : L.Stmt} {kNorm : SemFn}
    {kBrk : Option SemFn} (hNorm : SemMono kNorm) (hBrk : ∀ kb, kBrk = some kb → SemMono kb)
    {n : Nat} {st : L.St} {r : Except L.Err (L.Sig × L.St)}
    (h : seqSem p (.while c body) kNorm kBrk n st = r) (hne : r ≠ .error .outOfFuel) :
    whileTickSem p c body kNorm kBrk (n + 1) st = r := by
  simp only [seqSem, whileTickSem] at h ⊢
  cases hw : (L.exec p n (.while c body)).run st with
  | error e => rw [hw] at h; exact h
  | ok p1 =>
    obtain ⟨sig, st1⟩ := p1
    rw [hw] at h
    cases sig with
    | normal => exact hNorm (Nat.le_succ n) st1 r h hne
    | ret vs => exact h
    | brk =>
      cases hk : kBrk with
      | none => rw [hk] at h; exact h
      | some kb => rw [hk] at h; exact hBrk kb hk (Nat.le_succ n) st1 r h hne

theorem seqSem_call (p : L.Prog) (xs : List L.Var) (f : L.FnName) (args : List L.Expr)
    (kNorm : SemFn) (kBrk : Option SemFn) (n : Nat) (st : L.St)
    {calleeFd : L.FunDecl} {vs : List L.Word}
    (hlook : p.lookup f = some calleeFd)
    (hargs : (L.evalArgs args).run st = .ok (vs, st)) :
    seqSem p (.call xs f args) kNorm kBrk (n + 1) st =
      match (L.exec p n calleeFd.body).run { st with loc := L.Locals.init vs } with
      | .error e => .error e
      | .ok (sig, st2) => kNorm (n + 1) (L.St.setLocs { st2 with loc := st.loc } xs sig.retVal) := by
  simp only [seqSem, L.exec, L.step, L.invoke, L.lookupFn, L.callFn, StateT.run, bind, StateT.bind,
    Except.bind, pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, set,
    MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.get, StateT.set,
    StateT.modifyGet] at hargs ⊢
  rw [hargs]; dsimp only []; rw [hlook]
  simp only [StateT.pure, pure, Except.pure, L.setLocs, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  cases L.exec p n calleeFd.body { mem := st.mem, loc := L.Locals.init vs } with
  | error e => rfl
  | ok p1 =>
    obtain ⟨sig, st2⟩ := p1
    rfl

/-- Semantic meaning attached to a CFG block PC inside a lowered function. -/
inductive CfgMeaning where
  | run (sem : SemFn) (hmono : SemMono sem)
  | recv (xs : List L.Var) (sem : SemFn) (hmono : SemMono sem)

/-- Evaluate a `CfgMeaning` at L fuel `n` (using `rs` only when resuming at `.recv`). -/
def evalMeaning (n : Nat) : CfgMeaning → List L.Word → L.St → Except L.Err (L.Sig × L.St)
  | .run sem _, _, st => sem n st
  | .recv xs sem _, rs, st => sem n (L.St.setLocs st xs rs)

theorem evalMeaning_mono {mng : CfgMeaning} {n m : Nat} (hle : n ≤ m)
    {rs : List L.Word} {st : L.St} {r : Except L.Err (L.Sig × L.St)}
    (h : evalMeaning n mng rs st = r) (hne : r ≠ .error .outOfFuel) :
    evalMeaning m mng rs st = r := by
  cases mng with
  | run sem hm => exact hm hle st r h hne
  | recv xs sem hm => exact hm hle (L.St.setLocs st xs rs) r h hne

/-- Break-target compatibility between CFG `brkPC` and optional break continuation `kBrk`. -/
def BrkMatch (blocksSize : Nat) (meaning : Nat → CfgMeaning)
    (brkPC : Option Nat) (kBrk : Option SemFn) : Prop :=
  match brkPC, kBrk with
  | none, none => True
  | some bpc, some kb => bpc < blocksSize ∧ ∃ hmb, meaning bpc = .run kb hmb
  | _, _ => False

theorem BrkMatch.mono {sz1 sz2 : Nat} {m1 m2 : Nat → CfgMeaning} {brkPC : Option Nat}
    {kBrk : Option SemFn} (hle : sz1 ≤ sz2) (hagree : ∀ i < sz1, m2 i = m1 i)
    (h : BrkMatch sz1 m1 brkPC kBrk) : BrkMatch sz2 m2 brkPC kBrk := by
  unfold BrkMatch at h ⊢
  cases brkPC <;> cases kBrk <;> try exact h
  obtain ⟨hlt, hmb, hmeq⟩ := h
  exact ⟨Nat.lt_of_lt_of_le hlt hle, hmb, (hagree _ hlt).trans hmeq⟩

/-- Well-formedness and semantic soundness of one CFG block `blocks[pc]?`. -/
def CfgBlockWf (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (directRank : Array Nat)
    (nloc : Nat) (blocks : Array CfgBlock) (meaning : Nat → CfgMeaning) (pc : Nat) : Prop :=
  match blocks[pc]? with
  | none => False
  | some (.atom s nextPC brkPC) =>
    ∃ sem hm kNorm hmn kBrk,
      meaning pc = .run sem hm ∧
      (∀ n st, sem n st = seqSem p s kNorm kBrk n st) ∧
      stmtWf tab fnTree (progParamArity p) nloc s = true ∧
      stmtOnlyDirect fnTree directRank s = true ∧
      nextPC < blocks.size ∧ meaning nextPC = .run kNorm hmn ∧
      BrkMatch blocks.size meaning brkPC kBrk
  | some (.branch c thenPC elsePC) =>
    ∃ sem hm, meaning pc = .run sem hm ∧
      condWf tab nloc c = true ∧
      thenPC < blocks.size ∧ elsePC < blocks.size ∧
      ∃ st_ hmt se_ hme,
        meaning thenPC = .run st_ hmt ∧ meaning elsePC = .run se_ hme ∧
        ∀ (n : Nat) (st : L.St) (b : Bool),
          0 < n → (L.evalC c).run st = .ok (b, st) →
          sem n st = (if b then st_ else se_) n st
  | some (.whileTick hdrPC) =>
    ∃ sem hm, meaning pc = .run sem hm ∧
      hdrPC < blocks.size ∧
      ∃ sh hmh, meaning hdrPC = .run sh hmh ∧
        ∀ n st r, r ≠ .error .outOfFuel → sh n st = r → sem (n + 1) st = r
  | some (.call calleeIdx calleeNLocals args retPC) =>
    ∃ sem hm xs f calleeFd kNorm hmn,
      meaning pc = .run sem hm ∧
      p[calleeIdx]? = some (f, calleeFd) ∧
      p.lookup f = some calleeFd ∧
      directRank.getD calleeIdx 0 = 0 ∧
      calleeNLocals = calleeFd.nlocals ∧
      args.all (exprWf tab nloc) = true ∧
      args.length = calleeFd.nparams ∧
      retPC ≠ 0 ∧ retPC < blocks.size ∧
      meaning retPC = .recv xs kNorm hmn ∧
      ∀ n st vs, (L.evalArgs args).run st = .ok (vs, st) →
        sem (n + 1) st =
          match (L.exec p n calleeFd.body).run { st with loc := L.Locals.init vs } with
          | .error e => .error e
          | .ok (sig, st2) => kNorm (n + 1) (L.St.setLocs { st2 with loc := st.loc } xs sig.retVal)
  | some (.recv xs nextPC) =>
    ∃ kNorm hmn, meaning pc = .recv xs kNorm hmn ∧
      xs.length ≤ tab.nres ∧
      xs.all (fun x => decide (x < nloc)) = true ∧
      nextPC < blocks.size ∧ meaning nextPC = .run kNorm hmn
  | some .exit =>
    ∃ sem hm, meaning pc = .run sem hm ∧ ∀ n st, sem n st = .ok (.normal, st)

theorem CfgBlockWf.mono {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog} {directRank : Array Nat}
    {nloc : Nat} {b1 b2 : Array CfgBlock} {m1 m2 : Nat → CfgMeaning} {pc : Nat}
    (hle : b1.size ≤ b2.size) (hpc : pc < b1.size)
    (hb : b2[pc]? = b1[pc]?) (hm : ∀ i < b1.size, m2 i = m1 i)
    (hwf : CfgBlockWf tab fnTree p directRank nloc b1 m1 pc) :
    CfgBlockWf tab fnTree p directRank nloc b2 m2 pc := by
  unfold CfgBlockWf at hwf ⊢
  rw [hb]
  cases hget : b1[pc]? with
  | none => rw [hget] at hwf; exact hwf
  | some blk =>
    rw [hget] at hwf
    cases blk with
    | atom s nextPC brkPC =>
      obtain ⟨sem, hms, kNorm, hmn, kBrk, hmp, hseq, hsw, hdir, hnt, hmn', hbrk⟩ := hwf
      exact ⟨sem, hms, kNorm, hmn, kBrk, (hm pc hpc).trans hmp, hseq, hsw, hdir,
        Nat.lt_of_lt_of_le hnt hle, (hm nextPC hnt).trans hmn', hbrk.mono hle hm⟩
    | branch c thenPC elsePC =>
      obtain ⟨sem, hms, hmp, hcw, ht, he, st_, hmt, se_, hme, hmt', hme', hsem⟩ := hwf
      exact ⟨sem, hms, (hm pc hpc).trans hmp, hcw, Nat.lt_of_lt_of_le ht hle,
        Nat.lt_of_lt_of_le he hle, st_, hmt, se_, hme,
        (hm thenPC ht).trans hmt', (hm elsePC he).trans hme', hsem⟩
    | whileTick hdrPC =>
      obtain ⟨sem, hms, hmp, hh, sh, hmh, hmh', htick⟩ := hwf
      exact ⟨sem, hms, (hm pc hpc).trans hmp, Nat.lt_of_lt_of_le hh hle,
        sh, hmh, (hm hdrPC hh).trans hmh', htick⟩
    | call calleeIdx calleeNLocals args retPC =>
      obtain ⟨sem, hms, xs, f, calleeFd, kNorm, hmn, hmp, hgetP, hlook, hrank, hnl,
        hargs, hlen, hne0, hrt, hmr, hsem⟩ := hwf
      exact ⟨sem, hms, xs, f, calleeFd, kNorm, hmn, (hm pc hpc).trans hmp, hgetP, hlook, hrank, hnl,
        hargs, hlen, hne0, Nat.lt_of_lt_of_le hrt hle, (hm retPC hrt).trans hmr, hsem⟩
    | recv xs nextPC =>
      obtain ⟨kNorm, hmn, hmp, hlen, hall, hnt, hmn'⟩ := hwf
      exact ⟨kNorm, hmn, (hm pc hpc).trans hmp, hlen, hall, Nat.lt_of_lt_of_le hnt hle,
        (hm nextPC hnt).trans hmn'⟩
    | exit =>
      obtain ⟨sem, hms, hmp, hok⟩ := hwf
      exact ⟨sem, hms, (hm pc hpc).trans hmp, hok⟩

private theorem lowerStmtToCfg_atom_spec {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog}
    {directRank : Array Nat} {nloc nextPC : Nat} {brkPC : Option Nat}
    {s : L.Stmt} {blocks : Array CfgBlock} {meaning : Nat → CfgMeaning}
    {kNorm : SemFn} {hmn : SemMono kNorm} {kBrk : Option SemFn}
    (hBrkMono : ∀ kb, kBrk = some kb → SemMono kb)
    (hnext : nextPC < blocks.size) (hmnEq : meaning nextPC = .run kNorm hmn)
    (hbrk : BrkMatch blocks.size meaning brkPC kBrk)
    (hwf : stmtWf tab fnTree (progParamArity p) nloc s = true)
    (hdir : stmtOnlyDirect fnTree directRank s = true) :
    let res := (blocks.size, blocks.push (.atom s nextPC brkPC))
    ∃ meaning' : Nat → CfgMeaning,
      blocks.size ≤ res.2.size ∧
      (∀ i < blocks.size, res.2[i]? = blocks[i]?) ∧
      (∀ i < blocks.size, meaning' i = meaning i) ∧
      res.1 < res.2.size ∧
      ∃ semEntry hme,
        meaning' res.1 = .run semEntry hme ∧
        (∀ n st, semEntry n st = seqSem p s kNorm kBrk n st) ∧
      (∀ pc, blocks.size ≤ pc → pc < res.2.size →
        CfgBlockWf tab fnTree p directRank nloc res.2 meaning' pc) := by
  let pc0 := blocks.size
  let b' := blocks.push (.atom s nextPC brkPC)
  let sem0 := seqSem p s kNorm kBrk
  have hm0 : SemMono sem0 := seqSem_mono hmn hBrkMono
  let m' : Nat → CfgMeaning := fun i => if i = pc0 then .run sem0 hm0 else meaning i
  refine ⟨m', by simp, fun i hi => by rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi],
    fun i hi => by simp [m', pc0, show i ≠ blocks.size by omega],
    by simp, sem0, hm0, by simp [m', pc0], fun _ _ => rfl, fun pc hlo hhi => ?_⟩
  have hpcEq : pc = pc0 := by simp [pc0] at hhi ⊢; omega
  subst hpcEq
  simp only [CfgBlockWf, pc0, Array.getElem?_push_size]
  exact ⟨sem0, hm0, kNorm, hmn, kBrk, by simp [m', pc0], fun _ _ => rfl, hwf, hdir,
    by simp; omega, by simp [m', pc0, show nextPC ≠ blocks.size by omega, hmnEq],
    hbrk.mono (by simp) (fun i hi => by simp [m', pc0, show i ≠ blocks.size by omega])⟩

/-- Correctness of `lowerStmtToCfg`: every newly emitted CFG block has a sound semantic meaning
    and preserves all previously emitted blocks and meanings. -/
theorem lowerStmtToCfg_spec {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog}
    (htree : fnIdxTree p = some fnTree) (directRank : Array Nat) (nloc : Nat) :
    ∀ (s : L.Stmt) (nextPC : Nat) (brkPC : Option Nat) (blocks : Array CfgBlock)
      (meaning : Nat → CfgMeaning) (kNorm : SemFn) (hmn : SemMono kNorm) (kBrk : Option SemFn),
      (∀ kb, kBrk = some kb → SemMono kb) →
      1 ≤ blocks.size →
      nextPC < blocks.size →
      meaning nextPC = .run kNorm hmn →
      BrkMatch blocks.size meaning brkPC kBrk →
      stmtWf tab fnTree (progParamArity p) nloc s = true →
      let res := lowerStmtToCfg fnTree (progNLocals p) directRank nextPC brkPC s blocks
      ∃ meaning' : Nat → CfgMeaning,
        blocks.size ≤ res.2.size ∧
        (∀ i < blocks.size, res.2[i]? = blocks[i]?) ∧
        (∀ i < blocks.size, meaning' i = meaning i) ∧
        res.1 < res.2.size ∧
        ∃ semEntry hme,
          meaning' res.1 = .run semEntry hme ∧
          (∀ n st, semEntry n st = seqSem p s kNorm kBrk n st) ∧
        (∀ pc, blocks.size ≤ pc → pc < res.2.size →
          CfgBlockWf tab fnTree p directRank nloc res.2 meaning' pc) := by
  intro s
  induction s with
  | seq s1 s2 ih1 ih2 =>
    intro nextPC brkPC blocks meaning kNorm hmn kBrk hBrkM hsz1 hnext hmnEq hbrk hwf
    unfold lowerStmtToCfg
    by_cases hdir : stmtOnlyDirect fnTree directRank (.seq s1 s2) = true
    · simp only [hdir, ↓reduceIte]
      exact lowerStmtToCfg_atom_spec hBrkM hnext hmnEq hbrk hwf hdir
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
      simp only [stmtWf, Bool.and_eq_true] at hwf
      let res2 := lowerStmtToCfg fnTree (progNLocals p) directRank nextPC brkPC s2 blocks
      obtain ⟨m1, hle1, hb1, hm1, hpc2, sem2, hm2, hmpc2, hsem2Eq, hwf1⟩ :=
        ih2 nextPC brkPC blocks meaning kNorm hmn kBrk hBrkM hsz1 hnext hmnEq hbrk hwf.2
      have hle1' : blocks.size ≤ res2.2.size := hle1
      have hbrk1 : BrkMatch res2.2.size m1 brkPC kBrk := hbrk.mono hle1 hm1
      obtain ⟨m2, hle2, hb2, hm2', hpc1, sem1, hm1', hmpc1, hsem1Eq, hwf2⟩ :=
        ih1 res2.1 brkPC res2.2 m1 sem2 hm2 kBrk hBrkM (by omega) hpc2 hmpc2 hbrk1 hwf.1
      refine ⟨m2, Nat.le_trans hle1 hle2,
        fun i hi => (hb2 i (Nat.lt_of_lt_of_le hi hle1)).trans (hb1 i hi),
        fun i hi => (hm2' i (Nat.lt_of_lt_of_le hi hle1)).trans (hm1 i hi),
        hpc1, sem1, hm1', hmpc1, ?_, fun pc hlo hhi => ?_⟩
      · intro n st
        rw [hsem1Eq n st, seqSem_seq]
        simp only [seqSem]
        cases (L.exec p n s1).run st with
        | error e => rfl
        | ok p1 =>
          obtain ⟨sig, st1⟩ := p1
          cases sig with
          | normal => exact hsem2Eq n st1
          | ret _ => rfl
          | brk => rfl
      · by_cases hlt : pc < res2.2.size
        · exact (hwf1 pc hlo hlt).mono hle2 hlt (hb2 pc hlt) hm2'
        · exact hwf2 pc (by omega) hhi
  | ite c s1 s2 ih1 ih2 =>
    intro nextPC brkPC blocks meaning kNorm hmn kBrk hBrkM hsz1 hnext hmnEq hbrk hwf
    unfold lowerStmtToCfg
    by_cases hdir : stmtOnlyDirect fnTree directRank (.ite c s1 s2) = true
    · simp only [hdir, ↓reduceIte]
      exact lowerStmtToCfg_atom_spec hBrkM hnext hmnEq hbrk hwf hdir
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
      simp only [stmtWf, Bool.and_eq_true] at hwf
      let res1 := lowerStmtToCfg fnTree (progNLocals p) directRank nextPC brkPC s1 blocks
      obtain ⟨m1, hle1, hb1, hm1, hpc1, sem1, hms1, hmpc1, hsem1Eq, hwf1⟩ :=
        ih1 nextPC brkPC blocks meaning kNorm hmn kBrk hBrkM hsz1 hnext hmnEq hbrk hwf.1.2
      have hnext1 : nextPC < res1.2.size := Nat.lt_of_lt_of_le hnext hle1
      have hmn1 : m1 nextPC = .run kNorm hmn := (hm1 nextPC hnext).trans hmnEq
      have hbrk1 : BrkMatch res1.2.size m1 brkPC kBrk := hbrk.mono hle1 hm1
      let res2 := lowerStmtToCfg fnTree (progNLocals p) directRank nextPC brkPC s2 res1.2
      obtain ⟨m2, hle2, hb2, hm2, hpc2, sem2, hms2, hmpc2, hsem2Eq, hwf2⟩ :=
        ih2 nextPC brkPC res1.2 m1 kNorm hmn kBrk hBrkM (by omega) hnext1 hmn1 hbrk1 hwf.2
      let pc0 := res2.2.size
      let b3 := res2.2.push (.branch c res1.1 res2.1)
      let sem0 := seqSem p (.ite c s1 s2) kNorm kBrk
      have hms0 : SemMono sem0 := seqSem_mono hmn hBrkM
      let m3 : Nat → CfgMeaning := fun i => if i = pc0 then .run sem0 hms0 else m2 i
      have hle12 : blocks.size ≤ res2.2.size := Nat.le_trans hle1 hle2
      have hpc1_2 : res1.1 < res2.2.size := Nat.lt_of_lt_of_le hpc1 hle2
      have hpc2' : res2.1 < res2.2.size := hpc2
      have hm3_lt : ∀ i < res2.2.size, m3 i = m2 i := fun i hi => by
        simp [m3, pc0, show i ≠ res2.2.size by omega]
      change ∃ meaning', blocks.size ≤ b3.size ∧
        (∀ i < blocks.size, b3[i]? = blocks[i]?) ∧
        (∀ i < blocks.size, meaning' i = meaning i) ∧
        pc0 < b3.size ∧
        ∃ semEntry hme, meaning' pc0 = .run semEntry hme ∧
          (∀ n st, semEntry n st = seqSem p (.ite c s1 s2) kNorm kBrk n st) ∧
          ∀ pc, blocks.size ≤ pc → pc < b3.size → CfgBlockWf tab fnTree p directRank nloc b3 meaning' pc
      refine ⟨m3, by simp [b3]; omega,
        fun i hi => by
          have hi2 : i < res2.2.size := Nat.lt_of_lt_of_le hi hle12
          have hpush : b3[i]? = res2.2[i]? := by
            simp only [b3]; rw [Array.getElem?_push_lt hi2, ← Array.getElem?_eq_getElem hi2]
          exact hpush.trans ((hb2 i (Nat.lt_of_lt_of_le hi hle1)).trans (hb1 i hi)),
        fun i hi => (hm3_lt i (Nat.lt_of_lt_of_le hi hle12)).trans
          ((hm2 i (Nat.lt_of_lt_of_le hi hle1)).trans (hm1 i hi)),
        by simp [b3, pc0], sem0, hms0, by simp [m3, pc0], fun _ _ => rfl, fun pc hlo hhi => ?_⟩
      by_cases hpcEq : pc = pc0
      · subst hpcEq
        have hget0 : b3[pc0]? = some (.branch c res1.1 res2.1) := by
          simp only [b3, pc0, Array.getElem?_push_size]
        simp only [CfgBlockWf, hget0]
        refine ⟨sem0, hms0, by simp [m3, pc0], hwf.1.1, by simp [b3]; omega, by simp [b3]; omega,
          sem1, hms1, sem2, hms2,
          (hm3_lt res1.1 hpc1_2).trans ((hm2 res1.1 hpc1).trans hmpc1),
          (hm3_lt res2.1 hpc2).trans hmpc2, fun n st b hn hc => ?_⟩
        dsimp only [sem0]
        rw [seqSem_ite p c s1 s2 kNorm kBrk hn st b hc]
        cases b <;> simp [hsem1Eq, hsem2Eq]
      · have hlt2 : pc < res2.2.size := by simp only [b3, pc0, Array.size_push] at hhi hpcEq; omega
        have hwfPc : CfgBlockWf tab fnTree p directRank nloc res2.2 m2 pc := by
          by_cases hlt1 : pc < res1.2.size
          · exact (hwf1 pc hlo hlt1).mono hle2 hlt1 (hb2 pc hlt1) hm2
          · exact hwf2 pc (by omega) hlt2
        have hgetPc : b3[pc]? = res2.2[pc]? := by
          simp only [b3]; rw [Array.getElem?_push_lt hlt2, ← Array.getElem?_eq_getElem hlt2]
        exact hwfPc.mono (by simp [b3]) hlt2 hgetPc hm3_lt
  | «while» c body ih =>
    intro nextPC brkPC blocks meaning kNorm hmn kBrk hBrkM hsz1 hnext hmnEq hbrk hwf
    unfold lowerStmtToCfg
    by_cases hdir : stmtOnlyDirect fnTree directRank (.while c body) = true
    · simp only [hdir, ↓reduceIte]
      exact lowerStmtToCfg_atom_spec hBrkM hnext hmnEq hbrk hwf hdir
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
      simp only [stmtWf, Bool.and_eq_true] at hwf
      let hdrPC := blocks.size
      let b0 := blocks.push .exit
      let tickPC := b0.size
      let b1 := b0.push (.whileTick hdrPC)
      have hb0sz : b0.size = blocks.size + 1 := by simp [b0]
      have hb1sz : b1.size = blocks.size + 2 := by simp [b1, b0]
      let semHdr := seqSem p (.while c body) kNorm kBrk
      have hmHdr : SemMono semHdr := seqSem_mono hmn hBrkM
      let semTick := whileTickSem p c body kNorm kBrk
      have hmTick : SemMono semTick := whileTickSem_mono hmn hBrkM
      let m1 : Nat → CfgMeaning := fun i =>
        if i = hdrPC then .run semHdr hmHdr
        else if i = tickPC then .run semTick hmTick
        else meaning i
      have htickLt : tickPC < b1.size := by simp [b1, tickPC]
      have hmtick : m1 tickPC = .run semTick hmTick := by
        simp [m1, hdrPC, tickPC, hb0sz]
      have hbrk1 : BrkMatch b1.size m1 (some nextPC) (some kNorm) := by
        refine ⟨by omega, hmn, ?_⟩
        simp [m1, hdrPC, tickPC, hb0sz, show nextPC ≠ blocks.size by omega,
          show nextPC ≠ blocks.size + 1 by omega, hmnEq]
      let res2 := lowerStmtToCfg fnTree (progNLocals p) directRank tickPC (some nextPC) body b1
      obtain ⟨m2, hle2, hb2, hm2, hbodyPC, semBody, hmBody, hmbodyPC, hsemBodyEq, hwf2⟩ :=
        ih tickPC (some nextPC) b1 m1 semTick hmTick (some kNorm)
          (fun kb h => by cases h; exact hmn) (by omega) htickLt hmtick hbrk1 hwf.2
      have hbodyPC' : res2.1 < res2.2.size := hbodyPC
      let b3 := res2.2.setIfInBounds hdrPC (.branch c res2.1 nextPC)
      have hb3sz : b3.size = res2.2.size := by simp [b3]
      have hhdrLt2 : hdrPC < res2.2.size := by change b1.size ≤ res2.2.size at hle2; omega
      have htickLt2 : tickPC < res2.2.size := by change b1.size ≤ res2.2.size at hle2; omega
      have hm1_lt : ∀ i < blocks.size, m1 i = meaning i := fun i hi => by
        simp [m1, hdrPC, tickPC, hb0sz, show i ≠ blocks.size by omega, show i ≠ blocks.size + 1 by omega]
      change ∃ meaning', blocks.size ≤ b3.size ∧
        (∀ i < blocks.size, b3[i]? = blocks[i]?) ∧
        (∀ i < blocks.size, meaning' i = meaning i) ∧
        hdrPC < b3.size ∧
        ∃ semEntry hme, meaning' hdrPC = .run semEntry hme ∧
          (∀ n st, semEntry n st = seqSem p (.while c body) kNorm kBrk n st) ∧
          ∀ pc, blocks.size ≤ pc → pc < b3.size → CfgBlockWf tab fnTree p directRank nloc b3 meaning' pc
      refine ⟨m2, by omega,
        fun i hi => by
          have hne : hdrPC ≠ i := by omega
          simp only [b3, Array.setIfInBounds, hhdrLt2, ↓reduceDIte, Array.getElem?_set_ne hhdrLt2 hne]
          change res2.2[i]? = blocks[i]?
          rw [show res2.2[i]? = b1[i]? from hb2 i (by omega)]
          have hi0 : i < b0.size := by omega
          simp only [b1]; rw [Array.getElem?_push_lt hi0, ← Array.getElem?_eq_getElem hi0]
          simp only [b0]; rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi],
        fun i hi => (hm2 i (by omega)).trans (hm1_lt i hi),
        by omega, semHdr, hmHdr,
        (hm2 hdrPC (by omega)).trans (by simp [m1, hdrPC]),
        fun _ _ => rfl, fun pc hlo hhi => ?_⟩
      by_cases hpcHdr : pc = hdrPC
      · subst hpcHdr
        have hgetHdr : b3[hdrPC]? = some (.branch c res2.1 nextPC) := by
          simp only [b3, Array.setIfInBounds, hhdrLt2, ↓reduceDIte, Array.getElem?_set_self hhdrLt2]
        simp only [CfgBlockWf, hgetHdr]
        refine ⟨semHdr, hmHdr, (hm2 hdrPC (by omega)).trans (by simp [m1, hdrPC]),
          hwf.1, by omega, by omega,
          semBody, hmBody, kNorm, hmn, hmbodyPC,
          (hm2 nextPC (by omega)).trans ((hm1_lt nextPC hnext).trans hmnEq),
          fun n st b hn hc => ?_⟩
        dsimp only [semHdr]
        rw [seqSem_while p c body kNorm kBrk hn st b hc]
        cases b <;> simp [hsemBodyEq, semTick]
      · by_cases hpcTick : pc = tickPC
        · subst hpcTick
          have hgetTick : b3[tickPC]? = some (.whileTick hdrPC) := by
            simp only [b3, Array.setIfInBounds, hhdrLt2, ↓reduceDIte,
              Array.getElem?_set_ne hhdrLt2 (show hdrPC ≠ tickPC by omega)]
            rw [show res2.2[tickPC]? = b1[tickPC]? from hb2 tickPC htickLt]
            simp [b1, tickPC]
          simp only [CfgBlockWf, hgetTick]
          exact ⟨semTick, hmTick, (hm2 tickPC htickLt).trans hmtick,
            by omega, semHdr, hmHdr, (hm2 hdrPC (by omega)).trans (by simp [m1, hdrPC]),
            fun n st r hne hsh => whileTickSem_of_hdr hmn hBrkM hsh hne⟩
        · have hpcGe : b1.size ≤ pc := by omega
          have hpcLt2 : pc < res2.2.size := by omega
          have hgetPc : b3[pc]? = res2.2[pc]? := by
            simp only [b3, Array.setIfInBounds, hhdrLt2, ↓reduceDIte,
              Array.getElem?_set_ne hhdrLt2 (Ne.symm hpcHdr)]
          exact (hwf2 pc hpcGe hpcLt2).mono (by omega) hpcLt2 hgetPc (fun _ _ => rfl)
  | call xs f args =>
    intro nextPC brkPC blocks meaning kNorm hmn kBrk hBrkM hsz1 hnext hmnEq hbrk hwf
    unfold lowerStmtToCfg
    by_cases hdir : stmtOnlyDirect fnTree directRank (.call xs f args) = true
    · simp only [hdir, ↓reduceIte]
      exact lowerStmtToCfg_atom_spec hBrkM hnext hmnEq hbrk hwf hdir
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
      have hwf0 := hwf
      simp only [stmtWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      cases hf : fnTree.find (L.nameCode f) with
      | none => rw [hf] at hwf; cases hwf.2
      | some calleeIdx =>
        simp only [stmtOnlyDirect, hf, decide_eq_true_eq] at hdir
        have hrank0 : directRank.getD calleeIdx 0 = 0 := by omega
        obtain ⟨calleeFd, hgetP, hlook, _⟩ := fnTree_find_spec htree hf
        have harity : (progParamArity p)[calleeIdx]? = some calleeFd.nparams := by
          simp [progParamArity, hgetP]
        have hargLen : args.length = calleeFd.nparams := by
          have h2 := hwf.2
          simp only [hf, harity, beq_iff_eq, Option.some.injEq] at h2; exact h2.symm
        have hnlEq : (progNLocals p).getD calleeIdx 0 = calleeFd.nlocals := by
          simp [progNLocals_getElem?, hgetP]
        let retPC := blocks.size
        let b1 := blocks.push (.recv xs nextPC)
        let callPC := b1.size
        let b2 := b1.push (.call calleeIdx ((progNLocals p).getD calleeIdx 0) args retPC)
        let semCall := seqSem p (.call xs f args) kNorm kBrk
        have hmCall : SemMono semCall := seqSem_mono hmn hBrkM
        let m2 : Nat → CfgMeaning := fun i =>
          if i = retPC then .recv xs kNorm hmn
          else if i = callPC then .run semCall hmCall
          else meaning i
        have hb1sz : b1.size = blocks.size + 1 := by simp [b1]
        have hb2sz : b2.size = blocks.size + 2 := by simp [b2, b1]
        have hm2_lt : ∀ i < blocks.size, m2 i = meaning i := fun i hi => by
          simp [m2, retPC, callPC, hb1sz, show i ≠ blocks.size by omega,
            show i ≠ blocks.size + 1 by omega]
        change ∃ meaning', blocks.size ≤ b2.size ∧
          (∀ i < blocks.size, b2[i]? = blocks[i]?) ∧
          (∀ i < blocks.size, meaning' i = meaning i) ∧
          callPC < b2.size ∧
          ∃ semEntry hme, meaning' callPC = .run semEntry hme ∧
            (∀ n st, semEntry n st = seqSem p (.call xs f args) kNorm kBrk n st) ∧
            ∀ pc, blocks.size ≤ pc → pc < b2.size → CfgBlockWf tab fnTree p directRank nloc b2 meaning' pc
        refine ⟨m2, by omega,
          fun i hi => by
            have hi1 : i < b1.size := by omega
            simp only [b2]; rw [Array.getElem?_push_lt hi1, ← Array.getElem?_eq_getElem hi1]
            simp only [b1]; rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi],
          hm2_lt, by omega, semCall, hmCall,
          by simp [m2, retPC, callPC, hb1sz],
          fun _ _ => rfl, fun pc hlo hhi => ?_⟩
        by_cases hpcRet : pc = retPC
        · subst hpcRet
          have hgetRet : b2[retPC]? = some (.recv xs nextPC) := by
            have hlt1 : retPC < b1.size := by omega
            simp only [b2]; rw [Array.getElem?_push_lt hlt1, ← Array.getElem?_eq_getElem hlt1]
            simp only [b1, retPC, Array.getElem?_push_size]
          simp only [CfgBlockWf, hgetRet]
          exact ⟨kNorm, hmn, by simp [m2, retPC], hwf.1.1.1, hwf.1.1.2,
            by omega, (hm2_lt nextPC hnext).trans hmnEq⟩
        · have hpcCall : pc = callPC := by omega
          subst hpcCall
          have hgetCall : b2[callPC]? = some (.call calleeIdx ((progNLocals p).getD calleeIdx 0) args retPC) := by
            simp only [b2, callPC, Array.getElem?_push_size]
          simp only [CfgBlockWf, hgetCall]
          exact ⟨semCall, hmCall, xs, f, calleeFd, kNorm, hmn,
            by simp [m2, retPC, callPC, hb1sz], hgetP, hlook, hrank0, hnlEq,
            hwf.1.2, hargLen, by omega, by omega, by simp [m2, retPC],
            fun n st vs hargs => seqSem_call p xs f args kNorm kBrk n st hlook hargs⟩
  | skip | set _ _ | st8 _ _ _ | st64 _ _ _ | st64t _ _ _ _ | st32t _ _ _ _
  | gset _ _ | brk | ret _ | abort _ | copy64 _ _ _ _ _ | copy8w _ _ _ _ _ | scan8 _ _ _ _ _ =>
    intro nextPC brkPC blocks meaning kNorm hmn kBrk hBrkM hsz1 hnext hmnEq hbrk hwf
    unfold lowerStmtToCfg
    simp only [stmtOnlyDirect, ↓reduceIte]
    exact lowerStmtToCfg_atom_spec hBrkM hnext hmnEq hbrk hwf rfl

/-- Correctness of `lowerFnToCfg`: the entry block computes `(L.exec p n fd.body).run st`
    and every block `pc < blocks.size` satisfies `CfgBlockWf`. -/
theorem lowerFnToCfg_spec {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog}
    (htree : fnIdxTree p = some fnTree) (directRank : Array Nat) {fd : L.FunDecl}
    (hbodyWf : stmtWf tab fnTree (progParamArity p) fd.nlocals fd.body = true) :
    let res := lowerFnToCfg fnTree (progNLocals p) directRank fd
    ∃ meaning : Nat → CfgMeaning,
      res.1 < res.2.size ∧
      (∃ semEntry hme,
        meaning res.1 = .run semEntry hme ∧
        ∀ n st, semEntry n st = (L.exec p n fd.body).run st) ∧
      (∀ pc < res.2.size, CfgBlockWf tab fnTree p directRank fd.nlocals res.2 meaning pc) := by
  let k0 : SemFn := fun _ st => .ok (.normal, st)
  have hm0 : SemMono k0 := fun _ _ _ h _ => h
  let m0 : Nat → CfgMeaning := fun _ => .run k0 hm0
  obtain ⟨meaning, hle, hb0, hm0Eq, hentry, semEntry, hme, hmentry, hsemEq, hwf⟩ :=
    lowerStmtToCfg_spec htree directRank fd.nlocals fd.body 0 none #[.exit] m0 k0 hm0 none
      (fun _ h => nomatch h) (by simp) (by simp) rfl trivial hbodyWf
  refine ⟨meaning, hentry, ⟨semEntry, hme, hmentry, fun n st => ?_⟩, fun pc hpc => ?_⟩
  · rw [hsemEq n st]
    simp only [seqSem, k0]
    cases (L.exec p n fd.body).run st with
    | error e => rfl
    | ok p1 => obtain ⟨sig, st1⟩ := p1; cases sig <;> rfl
  · by_cases h0 : pc = 0
    · subst h0
      have hget0 : (lowerFnToCfg fnTree (progNLocals p) directRank fd).2[0]? = some .exit := hb0 0 (by simp)
      simp only [CfgBlockWf, hget0]
      exact ⟨k0, hm0, hm0Eq 0 (by simp), fun _ _ => rfl⟩
    · exact hwf pc (by simp; omega) hpc

/-! ## Section 4A: Binary Dispatch Tree Soundness (`evalInstrs_compileCfgDispatch`) -/

/-- Uniform postcondition for executing one CFG block at dispatch depth `depth`. -/
def CfgStepOutcome (depth : Nat)
    (PNorm : Array Val → Store → Prop)
    (PBr : Array Val → Store → Prop)
    (PRet : Store → Prop) : Outcome → Prop
  | .exhausted => True
  | .trap => True
  | .normal [] locs' st' => PNorm locs' st'
  | .normal (_ :: _) _ _ => False
  | .br d [] locs' st' => d = depth + 1 ∧ PBr locs' st'
  | .br _ (_ :: _) _ _ => False
  | .ret [] st' => PRet st'
  | .ret (_ :: _) _ => False

theorem evalInstrs_compileCfgDispatch (tab : L.Tab) (Lyt : WasmLayout) (fnTree : L.NTree)
    (mod : Module) (oracle : GrowOracle) (fuel selfIdx sBase : Nat)
    (blocks : Array CfgBlock) (hszLt : blocks.size < 2 ^ 32)
    (pc : Nat) (locs : Array Val) (st : Store)
    (hpcLoc : locs[sBase + 6]? = some (.i64 (UInt64.ofNat pc)))
    (PNorm PBr : Array Val → Store → Prop) (PRet : Store → Prop)
    (hblk : ∀ (hpc : pc < blocks.size) (depth' : Nat) (lbls' : List Nat),
      CfgStepOutcome depth' PNorm PBr PRet
        (evalInstrs mod oracle fuel 0 lbls'
          (compileCfgBlock tab Lyt fnTree selfIdx sBase depth' blocks[pc]) [] locs st)) :
    ∀ (lo hi depth : Nat) (lbls : List Nat),
      lo ≤ pc → pc < hi → hi ≤ blocks.size →
      CfgStepOutcome depth PNorm PBr PRet
        (evalInstrs mod oracle fuel 0 lbls
          (compileCfgDispatch tab Lyt fnTree selfIdx sBase blocks lo hi depth) [] locs st) := by
  intro lo hi
  have hgo : ∀ (span lo hi depth : Nat) (lbls : List Nat),
      hi - lo = span → lo ≤ pc → pc < hi → hi ≤ blocks.size →
      CfgStepOutcome depth PNorm PBr PRet
        (evalInstrs mod oracle fuel 0 lbls
          (compileCfgDispatch tab Lyt fnTree selfIdx sBase blocks lo hi depth) [] locs st) := by
    intro span
    induction span using Nat.strongRecOn with
    | ind span ih =>
      intro lo hi depth lbls hspan hlo hhi hhiSz
      unfold compileCfgDispatch
      by_cases h1 : hi - lo ≤ 1
      · simp only [h1, ↓reduceDIte]
        have hloEq : lo = pc := by omega
        subst hloEq
        have hpcLt : lo < blocks.size := by omega
        rw [Array.getElem?_eq_getElem hpcLt]
        exact hblk hpcLt depth lbls
      · simp only [h1, ↓reduceDIte]
        let mid := lo + (hi - lo) / 2
        have hpcU : (UInt64.ofNat pc).toNat = pc := u64_ofNat_toNat_of_lt (by omega)
        have hmidU : (UInt64.ofNat mid).toNat = mid := u64_ofNat_toNat_of_lt (by omega)
        have hltU : decide (UInt64.ofNat pc < UInt64.ofNat (lo + (hi - lo) / 2)) = decide (pc < mid) := by
          simp only [UInt64.lt_iff_toNat_lt, hpcU, show (UInt64.ofNat (lo + (hi - lo) / 2)).toNat = mid from hmidU]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hpcLoc]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hltU]
        rw [evalInstrs_singleton]
        by_cases hcmp : pc < mid
        · simp only [hcmp, decide_true, boolToI32_true, evalInstr_if_empty_true]
          have hsub := ih (mid - lo) (by omega) lo mid (depth + 1) (0 :: lbls) rfl hlo hcmp (by omega)
          cases hr : evalInstrs mod oracle fuel 0 (0 :: lbls)
              (compileCfgDispatch tab Lyt fnTree selfIdx sBase blocks lo mid (depth + 1)) [] locs st with
          | exhausted => trivial
          | trap => trivial
          | normal stk' locs' st' =>
            rw [hr] at hsub
            cases stk' with
            | nil => exact hsub
            | cons _ _ => exact nomatch hsub
          | br d vals locs' st' =>
            rw [hr] at hsub
            cases vals with
            | cons _ _ => exact nomatch hsub
            | nil =>
              obtain ⟨hd, hpbr⟩ := hsub
              subst hd
              exact ⟨rfl, hpbr⟩
          | ret vals st' =>
            rw [hr] at hsub
            cases vals with
            | nil => exact hsub
            | cons _ _ => exact nomatch hsub
        · simp only [hcmp, decide_false, boolToI32_false, evalInstr_if_empty_false]
          have hsub := ih (hi - mid) (by omega) mid hi (depth + 1) (0 :: lbls) rfl (by omega) hhi hhiSz
          cases hr : evalInstrs mod oracle fuel 0 (0 :: lbls)
              (compileCfgDispatch tab Lyt fnTree selfIdx sBase blocks mid hi (depth + 1)) [] locs st with
          | exhausted => trivial
          | trap => trivial
          | normal stk' locs' st' =>
            rw [hr] at hsub
            cases stk' with
            | nil => exact hsub
            | cons _ _ => exact nomatch hsub
          | br d vals locs' st' =>
            rw [hr] at hsub
            cases vals with
            | cons _ _ => exact nomatch hsub
            | nil =>
              obtain ⟨hd, hpbr⟩ := hsub
              subst hd
              exact ⟨rfl, hpbr⟩
          | ret vals st' =>
            rw [hr] at hsub
            cases vals with
            | nil => exact hsub
            | cons _ _ => exact nomatch hsub
  intro depth lbls hlo hhi hhiSz
  exact hgo (hi - lo) lo hi depth lbls rfl hlo hhi hhiSz

/-! ## Section 4B: CFG Block Step, Loop & Function Soundness (`evalCall_cfgFn`) -/

/-- Postcondition for one `compileCfgFn` invocation (from `evalLoop_cfgBody` and `evalCall_cfgFn`).
    A CFG frame terminates in one of 4 sound ways:
    1. `gStatus = 1` (clean fuel/memory exhaustion),
    2. `gStatus = 2` (clean L abort `e ≠ .outOfFuel`),
    3. `gStatus = 0 ∧ gAction = 0` (frame returned cleanly with `gRes` populated and `TrampFrame`),
    4. `gStatus = 0 ∧ gAction = 1` (frame suspended on a non-direct child `.call`, with caller
       locals spilled, child header + args staged on `memStack`, and `gFP`/`gSP`/`gCurFn`/`gCurPC`
       updated for the child). -/
def CfgFnPost {tab : L.Tab} {Lyt : WasmLayout} {p : L.Prog} {frozenRO : Bool}
    (directRank : Array Nat) (selfIdx : Nat) (fd : L.FunDecl)
    (blocks : Array CfgBlock) (meaning : Nat → CfgMeaning)
    (mng0 : CfgMeaning) (rs0 : List L.Word)
    (m : L.Mem) (loc : L.Locals) (sm0 : MemInst) (st : Store) (fp sp F : L.Word) (st' : Store) : Prop :=
  st'.globals[Lyt.gStatus]? = some (.i32 1) ∨
  (st'.globals[Lyt.gStatus]? = some (.i32 2) ∧
    ∃ e k,
      st'.globals[Lyt.gErrcode]? = some (.i64 k) ∧
      evalMeaning (F.toNat + 1) mng0 rs0 ⟨m, loc⟩ = .error e ∧
      e ≠ .outOfFuel ∧ e.code = k) ∨
  (st'.globals[Lyt.gStatus]? = some (.i32 0) ∧
   st'.globals[Lyt.gAction]? = some (.i64 0) ∧
    ∃ sig m' loc' F',
      F'.toNat ≤ F.toNat ∧
      evalMeaning (F.toNat + 1) mng0 rs0 ⟨m, loc⟩ = .ok (sig, ⟨m', loc'⟩) ∧
      MemRel tab Lyt frozenRO m' st' ∧
      LFrame tab Lyt frozenRO m m' st st' ∧
      TrampFrame Lyt st st' ∧
      st'.globals[Lyt.gFuel]? = some (.i64 F') ∧
      (∀ i < Lyt.nres, st'.globals[Lyt.gRes i]? = some (.i64 (sig.retVal.getD i 0)))) ∨
  (st'.globals[Lyt.gStatus]? = some (.i32 0) ∧
   st'.globals[Lyt.gAction]? = some (.i64 1) ∧
    ∃ (m1 : L.Mem) (loc1 : L.Locals) (F_pre F1 : L.Word)
      (xs : List L.Var) (f : L.FnName) (calleeIdx : Nat) (calleeFd : L.FunDecl)
      (retPC : Nat) (kNorm : SemFn) (hmn : SemMono kNorm) (vs : List L.Word) (sm' : MemInst),
      F_pre.toNat ≤ F.toNat ∧
      F1.toNat + 1 = F_pre.toNat ∧
      p[calleeIdx]? = some (f, calleeFd) ∧
      p.lookup f = some calleeFd ∧
      directRank.getD calleeIdx 0 = 0 ∧
      vs.length = calleeFd.nparams ∧
      retPC ≠ 0 ∧ retPC < blocks.size ∧
      meaning retPC = .recv xs kNorm hmn ∧
      (∀ rCall, rCall ≠ .error .outOfFuel →
        (match (L.exec p F_pre.toNat calleeFd.body).run ⟨m1, L.Locals.init vs⟩ with
         | .error e => .error e
         | .ok (sig, st2) => kNorm (F_pre.toNat + 1) (L.St.setLocs ⟨st2.mem, loc1⟩ xs sig.retVal)) = rCall →
        evalMeaning (F.toNat + 1) mng0 rs0 ⟨m, loc⟩ = rCall) ∧
      MemRel tab Lyt frozenRO m1 st' ∧
      LFrame tab Lyt frozenRO m m1 st st' ∧
      st'.globals[Lyt.gFuel]? = some (.i64 F1) ∧
      st'.globals[Lyt.gFP]? = some (.i64 sp) ∧
      st'.globals[Lyt.gSP]? = some (.i64 (sp + UInt64.ofNat (3 + calleeFd.nlocals))) ∧
      st'.globals[Lyt.gCurFn]? = some (.i64 (UInt64.ofNat calleeIdx)) ∧
      st'.globals[Lyt.gCurPC]? = some (.i64 0) ∧
      st'.mems[Lyt.memStack]? = some sm' ∧
      StackMemWf sm' ∧
      sp.toNat + 3 + calleeFd.nlocals ≤ capWords ∧
      sp.toNat + 3 + calleeFd.nlocals ≤ sm'.pages * 8192 ∧
      readU64LE sm'.data (8 * sp.toNat) = some (UInt64.ofNat selfIdx) ∧
      readU64LE sm'.data (8 * (sp.toNat + 1)) = some (UInt64.ofNat retPC) ∧
      readU64LE sm'.data (8 * (sp.toNat + 2)) = some fp ∧
      (∀ j (hj : j < vs.length), readU64LE sm'.data (8 * (sp.toNat + 3 + j)) = some vs[j]) ∧
      (∀ j < fd.nlocals, readU64LE sm'.data (8 * (fp.toNat + 3 + j)) = some (loc1 j)) ∧
      (∀ w < fp.toNat + 3, readU64LE sm'.data (8 * w) = readU64LE sm0.data (8 * w)))

/-- Intermediate state upon exiting the CFG dispatch loop via `.br 1` (just before the shared
    spill epilogue in `compileCfgFn`). -/
private def CfgSuspendState {tab : L.Tab} {Lyt : WasmLayout} {p : L.Prog} {frozenRO : Bool}
    (directRank : Array Nat) (selfIdx : Nat) (fd : L.FunDecl)
    (blocks : Array CfgBlock) (meaning : Nat → CfgMeaning)
    (mng0 : CfgMeaning) (rs0 : List L.Word)
    (m : L.Mem) (loc : L.Locals) (sm0 : MemInst) (st : Store) (fp sp F : L.Word)
    (locs' : Array Val) (st' : Store) : Prop :=
  ∃ (m1 : L.Mem) (loc1 : L.Locals) (F_pre F1 : L.Word)
    (xs : List L.Var) (f : L.FnName) (calleeIdx : Nat) (calleeFd : L.FunDecl)
    (retPC : Nat) (kNorm : SemFn) (hmn : SemMono kNorm) (vs : List L.Word) (sm' : MemInst),
    F_pre.toNat ≤ F.toNat ∧
    F1.toNat + 1 = F_pre.toNat ∧
    p[calleeIdx]? = some (f, calleeFd) ∧
    p.lookup f = some calleeFd ∧
    directRank.getD calleeIdx 0 = 0 ∧
    vs.length = calleeFd.nparams ∧
    retPC ≠ 0 ∧ retPC < blocks.size ∧
    meaning retPC = .recv xs kNorm hmn ∧
    (∀ rCall, rCall ≠ .error .outOfFuel →
      (match (L.exec p F_pre.toNat calleeFd.body).run ⟨m1, L.Locals.init vs⟩ with
       | .error e => .error e
       | .ok (sig, st2) => kNorm (F_pre.toNat + 1) (L.St.setLocs ⟨st2.mem, loc1⟩ xs sig.retVal)) = rCall →
      evalMeaning (F.toNat + 1) mng0 rs0 ⟨m, loc⟩ = rCall) ∧
    MemRel tab Lyt frozenRO m1 st' ∧
    LFrame tab Lyt frozenRO m m1 st st' ∧
    LocRel fd.nlocals loc1 locs' ∧
    locs'.size = fd.nlocals + 7 ∧
    locs'[fd.nlocals]? = some (.i64 (UInt64.ofNat (3 + calleeFd.nlocals))) ∧
    st'.globals[Lyt.gFuel]? = some (.i64 F1) ∧
    st'.globals[Lyt.gFP]? = some (.i64 fp) ∧
    st'.globals[Lyt.gSP]? = some (.i64 sp) ∧
    st'.globals[Lyt.gCurFn]? = some (.i64 (UInt64.ofNat calleeIdx)) ∧
    st'.globals[Lyt.gCurPC]? = some (.i64 0) ∧
    st'.globals[Lyt.gAction]? = some (.i64 1) ∧
    st'.mems[Lyt.memStack]? = some sm' ∧
    StackMemWf sm' ∧
    sp.toNat + 3 + calleeFd.nlocals ≤ capWords ∧
    sp.toNat + 3 + calleeFd.nlocals ≤ sm'.pages * 8192 ∧
    readU64LE sm'.data (8 * sp.toNat) = some (UInt64.ofNat selfIdx) ∧
    readU64LE sm'.data (8 * (sp.toNat + 1)) = some (UInt64.ofNat retPC) ∧
    readU64LE sm'.data (8 * (sp.toNat + 2)) = some fp ∧
    (∀ j (hj : j < vs.length), readU64LE sm'.data (8 * (sp.toNat + 3 + j)) = some vs[j]) ∧
    (∀ w < sp.toNat, readU64LE sm'.data (8 * w) = readU64LE sm0.data (8 * w))

/-- Lift a `CfgSuspendState` (or direct return/abort/exhaustion) across one transition of
    `evalLoop_cfgBody` (stepping from `(pc, m, loc, F)` to `(pc', m', loc', F')`). -/
private theorem cfgFnPost_ret_of_step {tab : L.Tab} {Lyt : WasmLayout} {frozenRO : Bool}
    {mng0 mng1 : CfgMeaning} {rs0 rs1 : List L.Word}
    {m m1 : L.Mem} {loc loc1 : L.Locals} {st st1 st' : Store} {F F1 : L.Word}
    (hF1 : F1.toNat ≤ F.toNat)
    (hfr1 : LFrame tab Lyt frozenRO m m1 st st1)
    (htf1 : TrampFrame Lyt st st1)
    (hbridge : ∀ r, r ≠ .error .outOfFuel →
      evalMeaning (F1.toNat + 1) mng1 rs1 ⟨m1, loc1⟩ = r →
      evalMeaning (F.toNat + 1) mng0 rs0 ⟨m, loc⟩ = r)
    (hret :
      st'.globals[Lyt.gStatus]? = some (.i32 1) ∨
      (st'.globals[Lyt.gStatus]? = some (.i32 2) ∧
        ∃ e k, st'.globals[Lyt.gErrcode]? = some (.i64 k) ∧
          evalMeaning (F1.toNat + 1) mng1 rs1 ⟨m1, loc1⟩ = .error e ∧ e ≠ .outOfFuel ∧ e.code = k) ∨
      (st'.globals[Lyt.gStatus]? = some (.i32 0) ∧ st'.globals[Lyt.gAction]? = some (.i64 0) ∧
        ∃ sig m' loc' F',
          F'.toNat ≤ F1.toNat ∧
          evalMeaning (F1.toNat + 1) mng1 rs1 ⟨m1, loc1⟩ = .ok (sig, ⟨m', loc'⟩) ∧
          MemRel tab Lyt frozenRO m' st' ∧ LFrame tab Lyt frozenRO m1 m' st1 st' ∧
          TrampFrame Lyt st1 st' ∧ st'.globals[Lyt.gFuel]? = some (.i64 F') ∧
          (∀ i < Lyt.nres, st'.globals[Lyt.gRes i]? = some (.i64 (sig.retVal.getD i 0))))) :
    st'.globals[Lyt.gStatus]? = some (.i32 1) ∨
    (st'.globals[Lyt.gStatus]? = some (.i32 2) ∧
      ∃ e k, st'.globals[Lyt.gErrcode]? = some (.i64 k) ∧
        evalMeaning (F.toNat + 1) mng0 rs0 ⟨m, loc⟩ = .error e ∧ e ≠ .outOfFuel ∧ e.code = k) ∨
    (st'.globals[Lyt.gStatus]? = some (.i32 0) ∧ st'.globals[Lyt.gAction]? = some (.i64 0) ∧
      ∃ sig m' loc' F',
        F'.toNat ≤ F.toNat ∧
        evalMeaning (F.toNat + 1) mng0 rs0 ⟨m, loc⟩ = .ok (sig, ⟨m', loc'⟩) ∧
        MemRel tab Lyt frozenRO m' st' ∧ LFrame tab Lyt frozenRO m m' st st' ∧
        TrampFrame Lyt st st' ∧ st'.globals[Lyt.gFuel]? = some (.i64 F') ∧
        (∀ i < Lyt.nres, st'.globals[Lyt.gRes i]? = some (.i64 (sig.retVal.getD i 0)))) := by
  rcases hret with hs1 | ⟨hs2, e, k, hk, herr, hne, hcode⟩ |
    ⟨hs0, hact, sig, m', loc', F', hF', hok, hrel', hfr', htf', hfuel', hres'⟩
  · exact Or.inl hs1
  · exact Or.inr (Or.inl ⟨hs2, e, k, hk, hbridge (.error e) (by intro h; cases h; exact hne rfl) herr, hne, hcode⟩)
  · exact Or.inr (Or.inr ⟨hs0, hact, sig, m', loc', F', Nat.le_trans hF' hF1,
      hbridge (.ok (sig, ⟨m', loc'⟩)) (by simp) hok, hrel', hfr1.trans hfr', htf1.trans htf', hfuel', hres'⟩)

private theorem cfgSuspend_of_step {tab : L.Tab} {Lyt : WasmLayout} {p : L.Prog} {frozenRO : Bool}
    {directRank : Array Nat} {selfIdx : Nat} {fd : L.FunDecl}
    {blocks : Array CfgBlock} {meaning : Nat → CfgMeaning}
    {mng0 mng1 : CfgMeaning} {rs0 rs1 : List L.Word}
    {m m1 : L.Mem} {loc loc1 : L.Locals} {sm0 : MemInst} {st st1 st' : Store} {fp sp F F1 : L.Word}
    {locs' : Array Val}
    (hF1 : F1.toNat ≤ F.toNat)
    (hfr1 : LFrame tab Lyt frozenRO m m1 st st1)
    (hbridge : ∀ r, r ≠ .error .outOfFuel →
      evalMeaning (F1.toNat + 1) mng1 rs1 ⟨m1, loc1⟩ = r →
      evalMeaning (F.toNat + 1) mng0 rs0 ⟨m, loc⟩ = r)
    (hsusp : CfgSuspendState (tab := tab) (Lyt := Lyt) (p := p) (frozenRO := frozenRO)
      directRank selfIdx fd blocks meaning mng1 rs1 m1 loc1 sm0 st1 fp sp F1 locs' st') :
    CfgSuspendState (tab := tab) (Lyt := Lyt) (p := p) (frozenRO := frozenRO)
      directRank selfIdx fd blocks meaning mng0 rs0 m loc sm0 st fp sp F locs' st' := by
  obtain ⟨m2, loc2, F_pre, F2, xs, f, calleeIdx, calleeFd, retPC, kNorm, hmn, vs, sm',
    hFp, hF2, hgetP, hlook, hrank, hvlen, hne0, hrt, hmr, hbr2, hrel2, hfr2, hloc2,
    hsz2, hsb2, hfuel2, hfp2, hsp2, hfn2, hpc2, hact2, hsm2, hsm2Wf, hcap2, hfit2,
    hh0, hh1, hh2, hargs2, hout2⟩ := hsusp
  exact ⟨m2, loc2, F_pre, F2, xs, f, calleeIdx, calleeFd, retPC, kNorm, hmn, vs, sm',
    Nat.le_trans hFp hF1, hF2, hgetP, hlook, hrank, hvlen, hne0, hrt, hmr,
    fun rCall hne hcall => hbridge rCall hne (hbr2 rCall hne hcall),
    hrel2, hfr1.trans hfr2, hloc2, hsz2, hsb2, hfuel2, hfp2, hsp2, hfn2, hpc2, hact2,
    hsm2, hsm2Wf, hcap2, hfit2, hh0, hh1, hh2, hargs2, hout2⟩

/-- Soundness of executing one `compileCfgBlock` inside the CFG dispatch loop. -/
private theorem evalInstrs_cfgBlock {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {mod : Module} {frozenRO : Bool}
    (hp : ProgModWf tab Lyt fnTree p mod) (oracle : GrowOracle) (fuel : Nat)
    {selfIdx : Nat} {fd : L.FunDecl} {blocks : Array CfgBlock} {meaning : Nat → CfgMeaning}
    (_hszLt : blocks.size < 2 ^ 32)
    (hcfgWf : ∀ pc < blocks.size, CfgBlockWf tab fnTree p hp.directRank fd.nlocals blocks meaning pc)
    {pc : Nat} (hpc : pc < blocks.size) (rs : List L.Word)
    {m : L.Mem} {loc : L.Locals} {locs : Array Val} {sm : MemInst} {st : Store}
    {fp sp F : L.Word}
    (hrel : MemRel tab Lyt frozenRO m st)
    (hloc : LocRel fd.nlocals loc locs)
    (hlocsSz : locs.size = fd.nlocals + 7)
    (hfuel : st.globals[Lyt.gFuel]? = some (.i64 F))
    (hact0 : st.globals[Lyt.gAction]? = some (.i64 0))
    (hgfp : st.globals[Lyt.gFP]? = some (.i64 fp))
    (hgsp : st.globals[Lyt.gSP]? = some (.i64 sp))
    (hsm : st.mems[Lyt.memStack]? = some sm)
    (hsmWf : StackMemWf sm)
    (_hfpLe : fp.toNat + 3 + fd.nlocals ≤ sp.toNat)
    (hspCap : sp.toNat ≤ capWords)
    (hspFit : sp.toNat ≤ sm.pages * 8192)
    (hrecv : ∀ xs kNorm hmn, meaning pc = .recv xs kNorm hmn →
      ∀ i < Lyt.nres, st.globals[Lyt.gRes i]? = some (.i64 (rs.getD i 0)))
    (depth : Nat) (lbls : List Nat) :
    CfgStepOutcome depth
      (fun locs' st' =>
        ∃ pc' m' loc' F',
          pc' < blocks.size ∧
          (∃ s' hm', meaning pc' = .run s' hm') ∧
          F'.toNat ≤ F.toNat ∧
          (∀ r, r ≠ .error .outOfFuel →
            evalMeaning (F'.toNat + 1) (meaning pc') [] ⟨m', loc'⟩ = r →
            evalMeaning (F.toNat + 1) (meaning pc) rs ⟨m, loc⟩ = r) ∧
          MemRel tab Lyt frozenRO m' st' ∧
          LFrame tab Lyt frozenRO m m' st st' ∧
          TrampFrame Lyt st st' ∧
          LocRel fd.nlocals loc' locs' ∧
          locs'.size = fd.nlocals + 7 ∧
          locs'[fd.nlocals + 6]? = some (.i64 (UInt64.ofNat pc')) ∧
          st'.globals[Lyt.gFuel]? = some (.i64 F'))
      (fun locs' st' =>
        CfgSuspendState (tab := tab) (Lyt := Lyt) (p := p) (frozenRO := frozenRO)
          hp.directRank selfIdx fd blocks meaning (meaning pc) rs m loc sm st fp sp F locs' st')
      (fun st' =>
        st'.globals[Lyt.gStatus]? = some (.i32 1) ∨
        (st'.globals[Lyt.gStatus]? = some (.i32 2) ∧
          ∃ e k, st'.globals[Lyt.gErrcode]? = some (.i64 k) ∧
            evalMeaning (F.toNat + 1) (meaning pc) rs ⟨m, loc⟩ = .error e ∧
            e ≠ .outOfFuel ∧ e.code = k) ∨
        (st'.globals[Lyt.gStatus]? = some (.i32 0) ∧
         st'.globals[Lyt.gAction]? = some (.i64 0) ∧
          ∃ sig m' loc' F',
            F'.toNat ≤ F.toNat ∧
            evalMeaning (F.toNat + 1) (meaning pc) rs ⟨m, loc⟩ = .ok (sig, ⟨m', loc'⟩) ∧
            MemRel tab Lyt frozenRO m' st' ∧
            LFrame tab Lyt frozenRO m m' st st' ∧
            TrampFrame Lyt st st' ∧
            st'.globals[Lyt.gFuel]? = some (.i64 F') ∧
            (∀ i < Lyt.nres, st'.globals[Lyt.gRes i]? = some (.i64 (sig.retVal.getD i 0)))))
      (evalInstrs mod oracle fuel 0 lbls
        (compileCfgBlock tab Lyt fnTree selfIdx fd.nlocals depth blocks[pc]) [] locs st) := by
  have hm := hp.toModuleWfFor
  have hblkWf := hcfgWf pc hpc
  unfold CfgBlockWf at hblkWf
  rw [Array.getElem?_eq_getElem hpc] at hblkWf
  have hpcLtLocs : fd.nlocals + 6 < locs.size := by omega
  have hsetPcLoc : ∀ (loc' : L.Locals) (locs' : Array Val) (v : L.Word),
      LocRel fd.nlocals loc' locs' → locs'.size = fd.nlocals + 7 →
      ∃ locs'',
        evalInstrs mod oracle fuel 0 lbls [.i64_const v, .local_set (fd.nlocals + 6)] [] locs' st =
          .normal [] locs'' st ∧
        LocRel fd.nlocals loc' locs'' ∧ locs''.size = fd.nlocals + 7 ∧
        locs''[fd.nlocals + 6]? = some (.i64 v) := by
    intro loc' locs' v hl' hsz'
    have hlt6 : fd.nlocals + 6 < locs'.size := by omega
    obtain ⟨w6, hw6⟩ := hl'.allI64 (fd.nlocals + 6) hlt6
    have hg6 : locs'[fd.nlocals + 6]? = some (.i64 w6) := by rw [Array.getElem?_eq_getElem hlt6, hw6]
    let locs'' := locs'.set (fd.nlocals + 6) (.i64 v) hlt6
    refine ⟨locs'', ?_, ?_, by simp [locs'', hsz'], Array.getElem?_set_self hlt6⟩
    · rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle fuel 0 lbls [] locs' st hg6]
    · refine ⟨by simp [locs'', hsz'], fun i hi => ?_, fun x hx => ?_⟩
      · by_cases hi6 : i = fd.nlocals + 6
        · subst i; exact ⟨v, by simp [locs'']⟩
        · rw [Array.getElem_set_ne (h := Ne.symm hi6)]
          exact hl'.allI64 i (by simpa [locs''] using hi)
      · rw [Array.getElem?_set_ne hlt6 (by omega)]
        exact hl'.agree x hx
  cases hblkEq : blocks[pc] with
  | atom s nextPC brkPC =>
    rw [hblkEq] at hblkWf
    obtain ⟨sem, hms, kNorm, hmn, kBrk, hmp, hseq, hsw, hdir, hnt, hmnEq, hbrkM⟩ := hblkWf
    cases brkPC with
    | none =>
      simp only [BrkMatch] at hbrkM
      cases hkB : kBrk with
      | some _ => rw [hkB] at hbrkM; exact nomatch hbrkM
      | none =>
        simp only [compileCfgBlock]
        rw [evalInstrs_append]
        have hstPost := evalInstrs_compileStmt hp oracle fuel s fd.nlocals none lbls m loc locs st F
          hsw (fun _ h => nomatch h) hrel hloc hfuel hdir
        have ⟨hlb, hmg⟩ := compileStmt_frame_preserved hp oracle fuel lbls s none locs st hsw hdir
        cases hres : evalInstrs mod oracle fuel 0 lbls (compileStmt tab Lyt fnTree fd.nlocals none s) [] locs st with
        | exhausted => trivial
        | trap => trivial
        | br _ _ _ _ => rw [hres] at hstPost; exact nomatch hstPost.1
        | normal stk1 locs1 st1 =>
          rw [hres] at hstPost hlb hmg
          obtain ⟨rfl, m1, loc1, F1, hF1, hLs, hrel1, hfr1, hloc1, hfuel1⟩ := hstPost
          have htf1 : TrampFrame Lyt st st1 := TrampFrame.of_memGlobEq hmg
          have hsz1 : locs1.size = fd.nlocals + 7 := hlb.1.trans hlocsSz
          have hlt6 : fd.nlocals + 6 < locs1.size := by omega
          obtain ⟨w6, hw6⟩ := hloc1.allI64 (fd.nlocals + 6) hlt6
          have hg6 : locs1[fd.nlocals + 6]? = some (.i64 w6) := by rw [Array.getElem?_eq_getElem hlt6, hw6]
          let locs2 := locs1.set (fd.nlocals + 6) (.i64 (UInt64.ofNat nextPC)) hlt6
          have hset2 : evalInstrs mod oracle fuel 0 lbls
              [.i64_const (UInt64.ofNat nextPC), .local_set (fd.nlocals + 6)] [] locs1 st1 =
              .normal [] locs2 st1 := by
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
            rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle fuel 0 lbls [] locs1 st1 hg6]
          dsimp only []; rw [hset2]
          refine ⟨nextPC, m1, loc1, F1, hnt, ⟨kNorm, hmn, hmnEq⟩, hF1, ?_,
            hrel1, hfr1, htf1, ?_, by simp [locs2, hsz1], Array.getElem?_set_self hlt6, hfuel1⟩
          · intro r hne hr
            simp only [evalMeaning, hmp] at hr ⊢
            rw [hseq, seqSem, hLs]
            rw [hmnEq] at hr
            exact hmn (by omega) ⟨m1, loc1⟩ r hr hne
          · refine ⟨by simp [locs2, hsz1], fun i hi => ?_, fun x hx => ?_⟩
            · by_cases hi6 : i = fd.nlocals + 6
              · subst i; exact ⟨UInt64.ofNat nextPC, by simp [locs2]⟩
              · rw [Array.getElem_set_ne (h := Ne.symm hi6)]
                exact hloc1.allI64 i (by simpa [locs2] using hi)
            · rw [Array.getElem?_set_ne hlt6 (by omega)]
              exact hloc1.agree x hx
        | ret vals st1 =>
          rw [hres] at hstPost hmg
          obtain ⟨rfl, hs1 | ⟨hs2, e, k, _, hk, hLs, hne, hcode, _⟩ |
            ⟨hs0, sig, m1, loc1, F1, hF1, hLs, hsigNe, hrel1, hfr1, hfuel1, hres1⟩⟩ := hstPost
          · exact Or.inl hs1
          · refine Or.inr (Or.inl ⟨hs2, e, k, hk, ?_, hne, hcode⟩)
            simp only [evalMeaning, hmp]; rw [hseq, seqSem, hLs]
          · have htf1 : TrampFrame Lyt st st1 := TrampFrame.of_memGlobEq hmg
            have hact1 : st1.globals[Lyt.gAction]? = some (.i64 0) := by
              rw [htf1.trampGlobsEq Lyt.gAction
                (by simp [WasmLayout.gAction, WasmLayout.gFP])
                (by simp [WasmLayout.gAction, WasmLayout.totalGlobals])]
              exact hact0
            refine Or.inr (Or.inr ⟨hs0, hact1, sig, m1, loc1, F1, hF1, ?_, hrel1, hfr1, htf1, hfuel1, hres1⟩)
            simp only [evalMeaning, hmp]; rw [hseq, seqSem, hLs]
            cases sig with
            | normal => exact absurd rfl hsigNe
            | ret _ => rfl
            | brk => rw [hkB]
    | some bpc =>
      simp only [BrkMatch] at hbrkM
      cases hkB : kBrk with
      | none => rw [hkB] at hbrkM; exact nomatch hbrkM
      | some kb =>
        rw [hkB] at hbrkM
        obtain ⟨hbpcLt, hmb, hmbEq⟩ := hbrkM
        simp only [compileCfgBlock]
        rw [evalInstrs_singleton, evalInstr_block_empty, evalInstrs_cons, evalInstr_block_empty, evalInstrs_append]
        have hstPost := evalInstrs_compileStmt hp oracle fuel s fd.nlocals (some 0) (0 :: 0 :: lbls)
          m loc locs st F hsw (fun d hd => by cases hd; rfl) hrel hloc hfuel hdir
        have ⟨hlb, hmg⟩ := compileStmt_frame_preserved hp oracle fuel (0 :: 0 :: lbls) s (some 0) locs st hsw hdir
        cases hres : evalInstrs mod oracle fuel 0 (0 :: 0 :: lbls)
            (compileStmt tab Lyt fnTree fd.nlocals (some 0) s) [] locs st with
        | exhausted => trivial
        | trap => trivial
        | normal stk1 locs1 st1 =>
          rw [hres] at hstPost hlb hmg
          obtain ⟨rfl, m1, loc1, F1, hF1, hLs, hrel1, hfr1, hloc1, hfuel1⟩ := hstPost
          have htf1 : TrampFrame Lyt st st1 := TrampFrame.of_memGlobEq hmg
          have hsz1 : locs1.size = fd.nlocals + 7 := hlb.1.trans hlocsSz
          have hlt6 : fd.nlocals + 6 < locs1.size := by omega
          obtain ⟨w6, hw6⟩ := hloc1.allI64 (fd.nlocals + 6) hlt6
          have hg6 : locs1[fd.nlocals + 6]? = some (.i64 w6) := by rw [Array.getElem?_eq_getElem hlt6, hw6]
          let locs2 := locs1.set (fd.nlocals + 6) (.i64 (UInt64.ofNat nextPC)) hlt6
          have htail : evalInstrs mod oracle fuel 0 (0 :: 0 :: lbls)
              [.i64_const (UInt64.ofNat nextPC), .local_set (fd.nlocals + 6), .br 1] [] locs1 st1 =
              .br 1 [] locs2 st1 := by
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
            rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle fuel 0 (0 :: 0 :: lbls) [] locs1 st1 hg6]
            dsimp only []
            rw [evalInstrs_singleton]; simp [evalInstr, stepInstr, popN, locs2]
          dsimp only []; rw [htail]; dsimp only []
          refine ⟨nextPC, m1, loc1, F1, hnt, ⟨kNorm, hmn, hmnEq⟩, hF1, ?_,
            hrel1, hfr1, htf1, ?_, by simp [locs2, hsz1], Array.getElem?_set_self hlt6, hfuel1⟩
          · intro r hne hr
            simp only [evalMeaning, hmp] at hr ⊢
            rw [hseq, seqSem, hLs]
            rw [hmnEq] at hr
            exact hmn (by omega) ⟨m1, loc1⟩ r hr hne
          · refine ⟨by simp [locs2, hsz1], fun i hi => ?_, fun x hx => ?_⟩
            · by_cases hi6 : i = fd.nlocals + 6
              · subst i; exact ⟨UInt64.ofNat nextPC, by simp [locs2]⟩
              · rw [Array.getElem_set_ne (h := Ne.symm hi6)]
                exact hloc1.allI64 i (by simpa [locs2] using hi)
            · rw [Array.getElem?_set_ne hlt6 (by omega)]
              exact hloc1.agree x hx
        | br d vals locs1 st1 =>
          rw [hres] at hstPost hlb hmg
          obtain ⟨hd, rfl, m1, loc1, F1, hF1, hLs, hrel1, hfr1, hloc1, hfuel1⟩ := hstPost
          cases hd
          have htf1 : TrampFrame Lyt st st1 := TrampFrame.of_memGlobEq hmg
          have hsz1 : locs1.size = fd.nlocals + 7 := hlb.1.trans hlocsSz
          have hlt6 : fd.nlocals + 6 < locs1.size := by omega
          obtain ⟨w6, hw6⟩ := hloc1.allI64 (fd.nlocals + 6) hlt6
          have hg6 : locs1[fd.nlocals + 6]? = some (.i64 w6) := by rw [Array.getElem?_eq_getElem hlt6, hw6]
          let locs2 := locs1.set (fd.nlocals + 6) (.i64 (UInt64.ofNat bpc)) hlt6
          have htail : evalInstrs mod oracle fuel 0 (0 :: lbls)
              [.i64_const (UInt64.ofNat bpc), .local_set (fd.nlocals + 6)] [] locs1 st1 =
              .normal [] locs2 st1 := by
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
            rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle fuel 0 (0 :: lbls) [] locs1 st1 hg6]
          dsimp only []; rw [htail]; dsimp only []
          refine ⟨bpc, m1, loc1, F1, hbpcLt, ⟨kb, hmb, hmbEq⟩, hF1, ?_,
            hrel1, hfr1, htf1, ?_, by simp [locs2, hsz1], Array.getElem?_set_self hlt6, hfuel1⟩
          · intro r hne hr
            simp only [evalMeaning, hmp] at hr ⊢
            rw [hseq, seqSem, hLs, hkB]
            rw [hmbEq] at hr
            exact hmb (by omega) ⟨m1, loc1⟩ r hr hne
          · refine ⟨by simp [locs2, hsz1], fun i hi => ?_, fun x hx => ?_⟩
            · by_cases hi6 : i = fd.nlocals + 6
              · subst i; exact ⟨UInt64.ofNat bpc, by simp [locs2]⟩
              · rw [Array.getElem_set_ne (h := Ne.symm hi6)]
                exact hloc1.allI64 i (by simpa [locs2] using hi)
            · rw [Array.getElem?_set_ne hlt6 (by omega)]
              exact hloc1.agree x hx
        | ret vals st1 =>
          rw [hres] at hstPost hmg
          obtain ⟨rfl, hs1 | ⟨hs2, e, k, _, hk, hLs, hne, hcode, _⟩ |
            ⟨hs0, sig, m1, loc1, F1, hF1, hLs, ⟨rsRet, hsigRet⟩, hrel1, hfr1, hfuel1, hres1⟩⟩ := hstPost
          · exact Or.inl hs1
          · refine Or.inr (Or.inl ⟨hs2, e, k, hk, ?_, hne, hcode⟩)
            simp only [evalMeaning, hmp]; rw [hseq, seqSem, hLs]
          · subst hsigRet
            have htf1 : TrampFrame Lyt st st1 := TrampFrame.of_memGlobEq hmg
            have hact1 : st1.globals[Lyt.gAction]? = some (.i64 0) := by
              rw [htf1.trampGlobsEq Lyt.gAction
                (by simp [WasmLayout.gAction, WasmLayout.gFP])
                (by simp [WasmLayout.gAction, WasmLayout.totalGlobals])]
              exact hact0
            refine Or.inr (Or.inr ⟨hs0, hact1, .ret rsRet, m1, loc1, F1, hF1, ?_, hrel1, hfr1, htf1, hfuel1, hres1⟩)
            simp only [evalMeaning, hmp]; rw [hseq, seqSem, hLs]
  | branch c thenPC elsePC =>
    rw [hblkEq] at hblkWf
    obtain ⟨sem, hms, hmp, hcw, ht, he, st_, hmt, se_, hme, hmtEq, hmeEq, hsem⟩ := hblkWf
    simp only [compileCfgBlock]
    rw [evalInstrs_append]
    rcases evalInstrs_compileCond hm hrel hloc oracle fuel 0 lbls c hcw [] with
      hex | htr | ⟨b, hxc, hec⟩
    · rw [hex]; trivial
    · rw [htr]; trivial
    · rw [hxc]; dsimp only []; rw [evalInstrs_singleton]
      have hlt6 : fd.nlocals + 6 < locs.size := by omega
      obtain ⟨w6, hw6⟩ := hloc.allI64 (fd.nlocals + 6) hlt6
      have hg6 : locs[fd.nlocals + 6]? = some (.i64 w6) := by rw [Array.getElem?_eq_getElem hlt6, hw6]
      cases b with
      | true =>
        simp only [boolToI32_true, evalInstr_if_empty_true]
        let locs2 := locs.set (fd.nlocals + 6) (.i64 (UInt64.ofNat thenPC)) hlt6
        have hstep : evalInstrs mod oracle fuel 0 (0 :: lbls)
            [.i64_const (UInt64.ofNat thenPC), .local_set (fd.nlocals + 6)] [] locs st =
            .normal [] locs2 st := by
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle fuel 0 (0 :: lbls) [] locs st hg6]
        rw [hstep]; dsimp only []
        refine ⟨thenPC, m, loc, F, ht, ⟨st_, hmt, hmtEq⟩, Nat.le_refl _, ?_,
          hrel, LFrame.refl .., TrampFrame.refl .., ?_, by simp [locs2, hlocsSz],
          Array.getElem?_set_self hlt6, hfuel⟩
        · intro r _ hr
          simp only [evalMeaning, hmp, hmtEq] at hr ⊢
          rw [hsem (F.toNat + 1) ⟨m, loc⟩ true (Nat.succ_pos _) hec]; exact hr
        · refine ⟨by simp [locs2, hlocsSz], fun i hi => ?_, fun x hx => ?_⟩
          · by_cases hi6 : i = fd.nlocals + 6
            · subst i; exact ⟨UInt64.ofNat thenPC, by simp [locs2]⟩
            · rw [Array.getElem_set_ne (h := Ne.symm hi6)]
              exact hloc.allI64 i (by simpa [locs2] using hi)
          · rw [Array.getElem?_set_ne hlt6 (by omega)]
            exact hloc.agree x hx
      | false =>
        simp only [boolToI32_false, evalInstr_if_empty_false]
        let locs2 := locs.set (fd.nlocals + 6) (.i64 (UInt64.ofNat elsePC)) hlt6
        have hstep : evalInstrs mod oracle fuel 0 (0 :: lbls)
            [.i64_const (UInt64.ofNat elsePC), .local_set (fd.nlocals + 6)] [] locs st =
            .normal [] locs2 st := by
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle fuel 0 (0 :: lbls) [] locs st hg6]
        rw [hstep]; dsimp only []
        refine ⟨elsePC, m, loc, F, he, ⟨se_, hme, hmeEq⟩, Nat.le_refl _, ?_,
          hrel, LFrame.refl .., TrampFrame.refl .., ?_, by simp [locs2, hlocsSz],
          Array.getElem?_set_self hlt6, hfuel⟩
        · intro r _ hr
          simp only [evalMeaning, hmp, hmeEq] at hr ⊢
          rw [hsem (F.toNat + 1) ⟨m, loc⟩ false (Nat.succ_pos _) hec]; exact hr
        · refine ⟨by simp [locs2, hlocsSz], fun i hi => ?_, fun x hx => ?_⟩
          · by_cases hi6 : i = fd.nlocals + 6
            · subst i; exact ⟨UInt64.ofNat elsePC, by simp [locs2]⟩
            · rw [Array.getElem_set_ne (h := Ne.symm hi6)]
              exact hloc.allI64 i (by simpa [locs2] using hi)
          · rw [Array.getElem?_set_ne hlt6 (by omega)]
            exact hloc.agree x hx
  | whileTick hdrPC =>
    rw [hblkEq] at hblkWf
    obtain ⟨sem, hms, hmp, hh, sh, hmh, hmhEq, htick⟩ := hblkWf
    simp only [compileCfgBlock]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hfuel]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    by_cases hFz : F = 0
    · subst hFz
      have hstatLt : Lyt.gStatus < Lyt.totalGlobals := by
        simp [WasmLayout.gStatus, WasmLayout.totalGlobals, WasmLayout.gSolLen]
      have hstatVal := hrel.statusVal
      have hltS := (Array.getElem?_eq_some_iff.mp hstatVal).1
      rw [evalInstrs_cons]; simp only [beq_self_eq_true, boolToI32_true, evalInstr_if_empty_true]
      have hbr : evalInstrs mod oracle fuel 0 (0 :: lbls)
          [.i32_const 1, .global_set Lyt.gStatus, .ret] [] locs st =
          .ret [] { st with globals := st.globals.set Lyt.gStatus (.i32 1) hltS } := by
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        rw [evalInstrs_cons, evalInstr_global_set_i32 hm oracle fuel 0 (0 :: lbls) [] locs st hstatLt hstatVal]
        dsimp only []
        rw [evalInstrs_singleton]; simp [evalInstr, stepInstr, popN]
      rw [hbr]; dsimp only []
      exact Or.inl (Array.getElem?_set_self hltS)
    · have hbeqF : (F == 0) = false := beq_false_of_ne hFz
      rw [evalInstrs_cons]; simp only [hbeqF, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil]
      have hfuelGLt : Lyt.gFuel < Lyt.totalGlobals := by
        simp [WasmLayout.gFuel, WasmLayout.totalGlobals, WasmLayout.gSolLen]
      have hltF := (Array.getElem?_eq_some_iff.mp hfuel).1
      let F1 := F - 1
      let st1 : Store := { st with globals := st.globals.set Lyt.gFuel (.i64 F1) hltF }
      have ⟨hrel1, hfr1⟩ := hrel.setFuel hltF F1
      have htf1 : TrampFrame Lyt st st1 :=
        ⟨rfl, fun g hg1 _ => Array.getElem?_set_ne hltF
          (by simp only [WasmLayout.gFuel, WasmLayout.gFP, WasmLayout.gSolLen] at hg1 ⊢; omega), rfl⟩
      have hF1Nat : F1.toNat + 1 = F.toNat := u64_sub_one_toNat hFz
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hfuel]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle fuel 0 lbls [] locs st hfuelGLt hfuel]
      dsimp only []
      have hlt6 : fd.nlocals + 6 < locs.size := by omega
      obtain ⟨w6, hw6⟩ := hloc.allI64 (fd.nlocals + 6) hlt6
      have hg6 : locs[fd.nlocals + 6]? = some (.i64 w6) := by rw [Array.getElem?_eq_getElem hlt6, hw6]
      let locs2 := locs.set (fd.nlocals + 6) (.i64 (UInt64.ofNat hdrPC)) hlt6
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle fuel 0 lbls [] locs st1 hg6]
      refine ⟨hdrPC, m, loc, F1, hh, ⟨sh, hmh, hmhEq⟩, by omega, ?_,
        hrel1, hfr1, htf1, ?_, by simp [hlocsSz],
        Array.getElem?_set_self hlt6, Array.getElem?_set_self hltF⟩
      · intro r hne hr
        simp only [evalMeaning, hmp, hmhEq] at hr ⊢
        rw [hF1Nat] at hr
        exact htick F.toNat ⟨m, loc⟩ r hne hr
      · refine ⟨by simp [hlocsSz], fun i hi => ?_, fun x hx => ?_⟩
        · by_cases hi6 : i = fd.nlocals + 6
          · subst i; exact ⟨UInt64.ofNat hdrPC, by simp⟩
          · rw [Array.getElem_set_ne (h := Ne.symm hi6)]
            exact hloc.allI64 i (by simpa [locs2] using hi)
        · rw [Array.getElem?_set_ne hlt6 (by omega)]
          exact hloc.agree x hx
  | recv xs nextPC =>
    rw [hblkEq] at hblkWf
    obtain ⟨kNorm, hmn, hmp, hxsLen, hxsAll, hnt, hmnEq⟩ := hblkWf
    have hres := hrecv xs kNorm hmn hmp
    simp only [compileCfgBlock]
    rw [evalInstrs_append]
    obtain ⟨locs1, hev1, hloc1, hab1⟩ :=
      evalInstrs_recvLocs Lyt mod oracle fuel 0 lbls m st rs hres xs 0 loc locs
        (by rw [hm.nresEq]; omega) hxsAll hloc
    rw [hev1]; dsimp only []
    have hsz1 : locs1.size = fd.nlocals + 7 := hab1.1.trans hlocsSz
    obtain ⟨locs2, hev2, hloc2, hsz2, hpc2⟩ := hsetPcLoc _ locs1 (UInt64.ofNat nextPC) hloc1 hsz1
    rw [hev2]
    refine ⟨nextPC, m, (L.St.setLocs ⟨m, loc⟩ xs rs).loc, F, hnt, ⟨kNorm, hmn, hmnEq⟩,
      Nat.le_refl _, ?_, hrel, LFrame.refl .., TrampFrame.refl .., hloc2, hsz2, hpc2, hfuel⟩
    intro r _ hr
    simp only [evalMeaning, hmp, hmnEq] at hr ⊢
    have hstEq : (⟨m, (L.St.setLocs ⟨m, loc⟩ xs rs).loc⟩ : L.St) = L.St.setLocs ⟨m, loc⟩ xs rs := by
      cases hst : L.St.setLocs ⟨m, loc⟩ xs rs with
      | mk m_ l_ =>
        have hmEq : m_ = m := by have := setLocs_mem' ⟨m, loc⟩ xs rs; rw [hst] at this; exact this
        subst hmEq; rfl
    rw [hstEq] at hr; exact hr
  | exit =>
    rw [hblkEq] at hblkWf
    obtain ⟨sem, hms, hmp, hok⟩ := hblkWf
    simp only [compileCfgBlock]
    rw [evalInstrs_append]
    obtain ⟨st1, hz1, hrel1, hfr1, hfuel1, _, hres1⟩ :=
      evalInstrs_zeroResFrom hm oracle fuel 0 lbls 0 (Nat.zero_le _) [] locs st F hrel hfuel
    rw [hz1]; dsimp only []
    rw [evalInstrs_singleton]; simp only [evalInstr, stepInstr, popN, List.length_nil, Nat.le_refl,
      ↓reduceIte, List.take_zero, List.drop_zero]
    have htf1 : TrampFrame Lyt st st1 := by
      -- zeroResFrom only sets globals in [4, 4 + nres), all < gFP
      have hmg := evalInstrs_preservesMemGlob mod oracle Lyt.memStack Lyt.gFP
        (isDirectOrLHelper Lyt p.length hp.directRank) (directOrLHelper_preservesMemGlob hp)
        fuel 0 lbls (zeroResFrom Lyt 0) [] locs st (by
          simp only [zeroResFrom, List.all_eq_true, List.mem_flatMap, List.mem_range]
          rintro i ⟨k, hk, hi⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · simp [Instr.preservesMemGlob]
          · simp only [Instr.preservesMemGlob, decide_eq_true_eq, WasmLayout.gRes, WasmLayout.gFP, WasmLayout.gSolLen]
            omega)
      rw [hz1] at hmg
      exact TrampFrame.of_memGlobEq hmg
    have hact1 : st1.globals[Lyt.gAction]? = some (.i64 0) := by
      rw [htf1.trampGlobsEq Lyt.gAction
        (by simp [WasmLayout.gAction, WasmLayout.gFP])
        (by simp [WasmLayout.gAction, WasmLayout.totalGlobals])]
      exact hact0
    refine Or.inr (Or.inr ⟨hrel1.statusVal, hact1, .normal, m, loc, F, Nat.le_refl _, ?_,
      hrel1, hfr1, htf1, hfuel1, fun i hi => by
        simpa [L.Sig.retVal, L.Sig.retOr] using hres1 i (Nat.zero_le _) hi⟩)
    simp only [evalMeaning, hmp]; exact hok (F.toNat + 1) ⟨m, loc⟩
  | call calleeIdx calleeNLocals args retPC =>
    rw [hblkEq] at hblkWf
    obtain ⟨sem, hms, xs, f, calleeFd, kNorm, hmn, hmp, hgetP, hlook, hrank0, hnlEq,
      hargsWf, hargLen, hretNe0, hretLt, hretM, hsemCall⟩ := hblkWf
    subst hnlEq
    have hcalleeMem : (f, calleeFd) ∈ p := List.mem_of_getElem? hgetP
    have hcalleeNlMax : calleeFd.nlocals ≤ Lyt.maxLocals := hp.maxLocalsGeFn f calleeFd hcalleeMem
    have hcalleeNpLe : calleeFd.nparams ≤ calleeFd.nlocals := by
      have h := hp.allFns f calleeFd hcalleeMem
      simp only [fnWf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
    have hmax1 : 1 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    have hcapW : capWords = 2 ^ 31 := rfl
    have hneedSum : sp.toNat + (3 + calleeFd.nlocals) < 2 ^ 64 := by
      have := hp.maxLocalsLe; omega
    let needW := sp + UInt64.ofNat (3 + calleeFd.nlocals)
    have hneedNat : needW.toNat = sp.toNat + (3 + calleeFd.nlocals) := u64_add_ofNat_toNat hneedSum
    simp only [compileCfgBlock]
    rw [evalInstrs_append, evalInstrs_append]
    -- Step 1: call fnStackGrow(gSP + (3 + calleeFd.nlocals))
    have hpre1 : evalInstrs mod oracle fuel 0 lbls
        [.global_get Lyt.gSP, .i64_const (UInt64.ofNat (3 + calleeFd.nlocals)), .i64_add] [] locs st =
        .normal [.i64 needW] locs st := by
      simp only [evalInstrs, stepInstrs, stepInstr, hgsp]; rfl
    rw [show ([.global_get Lyt.gSP, .i64_const (UInt64.ofNat (3 + calleeFd.nlocals)), .i64_add,
        .call Lyt.fnStackGrow, .global_get Lyt.gStatus, .if_ .empty [.ret] []] : List Instr) =
      [.global_get Lyt.gSP, .i64_const (UInt64.ofNat (3 + calleeFd.nlocals)), .i64_add] ++
      [.call Lyt.fnStackGrow, .global_get Lyt.gStatus, .if_ .empty [.ret] []] from rfl]
    rw [evalInstrs_append, hpre1]; dsimp only []
    have hcallGrow : evalInstr mod oracle fuel 0 lbls (.call Lyt.fnStackGrow) [.i64 needW] locs st =
        match evalCall mod oracle fuel Lyt.fnStackGrow [.i64 needW] st with
        | .ok res st' => .normal res.reverse locs st'
        | .trap => .trap
        | .exhausted => .exhausted := by
      simp only [evalInstr, stepInstr, mod_fnStackGrow hm, hm.typesEq, WasmLayout.mkFnStackGrow,
        typeSection_tyVoid Lyt hmax1]
      simp [popN, valsMatchTypes, Val.ty]; rfl
    rw [evalInstrs_cons, hcallGrow]
    rcases evalCall_fnStackGrow hm hrel hp.frozenWLt oracle fuel needW with
      hex | ⟨st1, hgrowOk, hs1 | ⟨hgl1, hrel1, hfr1, hneedCap, sm0', sm1, hsm0', hsm1, hszGrow, hneedFit, hbytesGrow⟩⟩
    · rw [hex]; trivial
    · rw [hgrowOk]; simp only [List.reverse_nil]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs1]
      rw [evalInstrs_singleton, evalInstr_if_empty_true]
      simp only [evalInstrs, stepInstrs, stepInstr, popN, List.length_nil, Nat.le_refl, ↓reduceIte,
        List.take_zero, List.drop_zero]
      exact Or.inl hs1
    · rw [hgrowOk]; simp only [List.reverse_nil]
      rw [hsm] at hsm0'; cases hsm0'
      have hstat1 : st1.globals[Lyt.gStatus]? = some (.i32 0) := hrel1.statusVal
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hstat1]
      rw [evalInstrs_singleton, evalInstr_if_empty_false, evalInstrs_nil]
      dsimp only []
      obtain ⟨sm1', hsm1', hsm1Wf⟩ := hrel1.trampWf.stackMem
      rw [hsm1] at hsm1'; cases hsm1'
      have hspLtCap : sp.toNat < capWords := by omega
      have hspFit1 : sp.toNat + 3 + 0 + args.length ≤ sm1.pages * 8192 := by omega
      have hgsp1 : st1.globals[Lyt.gSP]? = some (.i64 sp) := by rw [hgl1]; exact hgsp
      -- Step 2: evaluate and store call arguments at memStack[sp + 3 .. sp + 3 + args.length)
      rcases evalInstrs_storeCallArgs hm hp.frozenWLt hloc oracle fuel 0 lbls hspLtCap
          args 0 sm1 st1 hargsWf hrel1 hsm1 hsm1Wf hgsp1 hspFit1 with
        hex | htr | ⟨vs, sm2, st2, hvlen, hevArgs, hLargs, hrel2, hfr2, hgl2, htb2, hsm2, hsm2Wf, hpg2, hrdArgs, houtArgs⟩
      · rw [hex]; trivial
      · rw [htr]; trivial
      · rw [hevArgs]; dsimp only []
        have hfuel2 : st2.globals[Lyt.gFuel]? = some (.i64 F) := by rw [hgl2, hgl1]; exact hfuel
        have hgfp2 : st2.globals[Lyt.gFP]? = some (.i64 fp) := by rw [hgl2, hgl1]; exact hgfp
        have hgsp2 : st2.globals[Lyt.gSP]? = some (.i64 sp) := by rw [hgl2, hgl1]; exact hgsp
        -- Step 3: fuel check & decrement
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hfuel2]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        by_cases hFz : F = 0
        · subst hFz
          have hstatLt : Lyt.gStatus < Lyt.totalGlobals := by
            simp [WasmLayout.gStatus, WasmLayout.totalGlobals, WasmLayout.gSolLen]
          have hstat2 := hrel2.statusVal
          have hltS := (Array.getElem?_eq_some_iff.mp hstat2).1
          rw [evalInstrs_cons]; simp only [beq_self_eq_true, boolToI32_true, evalInstr_if_empty_true]
          have hbr : evalInstrs mod oracle fuel 0 (0 :: lbls)
              [.i32_const 1, .global_set Lyt.gStatus, .ret] [] locs st2 =
              .ret [] { st2 with globals := st2.globals.set Lyt.gStatus (.i32 1) hltS } := by
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
            rw [evalInstrs_cons, evalInstr_global_set_i32 hm oracle fuel 0 (0 :: lbls) [] locs st2 hstatLt hstat2]
            dsimp only []
            rw [evalInstrs_singleton]; simp [evalInstr, stepInstr, popN]
          rw [hbr]; dsimp only []
          exact Or.inl (Array.getElem?_set_self hltS)
        · have hbeqF : (F == 0) = false := beq_false_of_ne hFz
          rw [evalInstrs_cons]; simp only [hbeqF, boolToI32_false, evalInstr_if_empty_false, evalInstrs_nil]
          have hfuelGLt : Lyt.gFuel < Lyt.totalGlobals := by
            simp [WasmLayout.gFuel, WasmLayout.totalGlobals, WasmLayout.gSolLen]
          have hltF2 := (Array.getElem?_eq_some_iff.mp hfuel2).1
          let F1 := F - 1
          let st3 : Store := { st2 with globals := st2.globals.set Lyt.gFuel (.i64 F1) hltF2 }
          have ⟨hrel3, hfr3⟩ := hrel2.setFuel hltF2 F1
          have hF1Nat : F1.toNat + 1 = F.toNat := u64_sub_one_toNat hFz
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hfuel2]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle fuel 0 lbls [] locs st2 hfuelGLt hfuel2]
          dsimp only []
          have hst3Eq : ({ st2 with globals := st2.globals.set Lyt.gFuel (.i64 (F - 1)) hltF2 } : Store) = st3 := rfl
          rw [hst3Eq]
          -- Step 4: store caller header (selfIdx, retPC, fp) at memStack[sp + 0..2]
          have hgsp3 : st3.globals[Lyt.gSP]? = some (.i64 sp) := by
            show (st2.globals.set Lyt.gFuel (.i64 F1) hltF2)[Lyt.gSP]? = some (.i64 sp)
            rw [Array.getElem?_set_ne hltF2 (by simp only [WasmLayout.gFuel, WasmLayout.gSP, WasmLayout.gSolLen]; omega)]
            exact hgsp2
          have hgfp3 : st3.globals[Lyt.gFP]? = some (.i64 fp) := by
            show (st2.globals.set Lyt.gFuel (.i64 F1) hltF2)[Lyt.gFP]? = some (.i64 fp)
            rw [Array.getElem?_set_ne hltF2 (by simp only [WasmLayout.gFuel, WasmLayout.gFP, WasmLayout.gSolLen]; omega)]
            exact hgfp2
          have hsbLt : fd.nlocals < locs.size := by omega
          obtain ⟨wsb, hwsb⟩ := hloc.allI64 fd.nlocals hsbLt
          have hgsb : locs[fd.nlocals]? = some (.i64 wsb) := by rw [Array.getElem?_eq_getElem hsbLt, hwsb]
          let locs1 := locs.set fd.nlocals (.i64 (sp <<< 3)) hsbLt
          have hloc1 : LocRel fd.nlocals loc locs1 := hloc.setScratch (Nat.le_refl _) (by omega) (sp <<< 3)
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgsp3]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons, evalInstr_local_tee_i64 mod oracle fuel 0 lbls [] locs st3 hgsb]
          dsimp only []
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          obtain ⟨sm4, st4, hst4, hrel4, hfr4, hgl4, htb4, hsm4, hsm4Wf, hpg4, hrd4, hout4⟩ :=
            evalInstr_storeStackWord hm hrel3 hp.frozenWLt oracle fuel 0 lbls (offWords := 0)
              (fp := sp) (v := UInt64.ofNat selfIdx) [] locs1 hsm2 hsm2Wf hspLtCap (by omega)
          change evalInstr mod oracle fuel 0 lbls
            (.i64_store { align := 3, memIdx := Lyt.memStack, offset := 0 })
            [.i64 (UInt64.ofNat selfIdx), .i64 (sp <<< 3)] locs1 st3 = _ at hst4
          rw [evalInstrs_cons, hst4]; dsimp only []
          have hgsb1 : locs1[fd.nlocals]? = some (.i64 (sp <<< 3)) := Array.getElem?_set_self hsbLt
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgsb1]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          obtain ⟨sm5, st5, hst5, hrel5, hfr5, hgl5, htb5, hsm5, hsm5Wf, hpg5, hrd5, hout5⟩ :=
            evalInstr_storeStackWord hm hrel4 hp.frozenWLt oracle fuel 0 lbls (offWords := 1)
              (fp := sp) (v := UInt64.ofNat retPC) [] locs1 hsm4 hsm4Wf hspLtCap (by omega)
          change evalInstr mod oracle fuel 0 lbls
            (.i64_store { align := 3, memIdx := Lyt.memStack, offset := 8 })
            [.i64 (UInt64.ofNat retPC), .i64 (sp <<< 3)] locs1 st4 = _ at hst5
          rw [evalInstrs_cons, hst5]; dsimp only []
          have hgfp5 : st5.globals[Lyt.gFP]? = some (.i64 fp) := by rw [hgl5, hgl4]; exact hgfp3
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgsb1]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgfp5]
          obtain ⟨sm6, st6, hst6, hrel6, hfr6, hgl6, htb6, hsm6, hsm6Wf, hpg6, hrd6, hout6⟩ :=
            evalInstr_storeStackWord hm hrel5 hp.frozenWLt oracle fuel 0 lbls (offWords := 2)
              (fp := sp) (v := fp) [] locs1 hsm5 hsm5Wf hspLtCap (by omega)
          change evalInstr mod oracle fuel 0 lbls
            (.i64_store { align := 3, memIdx := Lyt.memStack, offset := 16 })
            [.i64 fp, .i64 (sp <<< 3)] locs1 st5 = _ at hst6
          rw [evalInstrs_cons, hst6]; dsimp only []
          -- Step 5: set gCurFn := calleeIdx, gCurPC := 0, gAction := 1
          have hcfnGe : Lyt.gFP ≤ Lyt.gCurFn := by simp [WasmLayout.gFP, WasmLayout.gCurFn]
          have hcpcGe : Lyt.gFP ≤ Lyt.gCurPC := by simp [WasmLayout.gFP, WasmLayout.gCurPC]
          have hactGe : Lyt.gFP ≤ Lyt.gAction := by simp [WasmLayout.gFP, WasmLayout.gAction]
          have hcfnLt : Lyt.gCurFn < Lyt.totalGlobals := by simp [WasmLayout.gCurFn, WasmLayout.totalGlobals]
          have hcpcLt : Lyt.gCurPC < Lyt.totalGlobals := by simp [WasmLayout.gCurPC, WasmLayout.totalGlobals]
          have hactLt : Lyt.gAction < Lyt.totalGlobals := by simp [WasmLayout.gAction, WasmLayout.totalGlobals]
          obtain ⟨vcfn, hvcfn⟩ := hrel6.trampWf.trampGlobs Lyt.gCurFn hcfnGe hcfnLt
          have hltCfn := (Array.getElem?_eq_some_iff.mp hvcfn).1
          let st7 : Store := { st6 with globals := st6.globals.set Lyt.gCurFn (.i64 (UInt64.ofNat calleeIdx)) hltCfn }
          have ⟨hrel7, hfr7⟩ := hrel6.setTrampGlob hm hcfnGe hltCfn (UInt64.ofNat calleeIdx)
          obtain ⟨vcpc, hvcpc⟩ := hrel7.trampWf.trampGlobs Lyt.gCurPC hcpcGe hcpcLt
          have hltCpc := (Array.getElem?_eq_some_iff.mp hvcpc).1
          let st8 : Store := { st7 with globals := st7.globals.set Lyt.gCurPC (.i64 0) hltCpc }
          have ⟨hrel8, hfr8⟩ := hrel7.setTrampGlob hm hcpcGe hltCpc 0
          obtain ⟨vact, hvact⟩ := hrel8.trampWf.trampGlobs Lyt.gAction hactGe hactLt
          have hltAct := (Array.getElem?_eq_some_iff.mp hvact).1
          let st9 : Store := { st8 with globals := st8.globals.set Lyt.gAction (.i64 1) hltAct }
          have ⟨hrel9, hfr9⟩ := hrel8.setTrampGlob hm hactGe hltAct 1
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle fuel 0 lbls [] locs1 st6 hcfnLt hvcfn]
          dsimp only []
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle fuel 0 lbls [] locs1 st7 hcpcLt hvcpc]
          dsimp only []
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle fuel 0 lbls [] locs1 st8 hactLt hvact]
          dsimp only []
          -- Step 6: local_set sBase := 3 + calleeFd.nlocals; br (depth + 1)
          have hsbLt1 : fd.nlocals < locs1.size := by simp [locs1, hsbLt]
          let locs2 := locs1.set fd.nlocals (.i64 (UInt64.ofNat (3 + calleeFd.nlocals))) hsbLt1
          have hloc2 : LocRel fd.nlocals loc locs2 := hloc1.setScratch (Nat.le_refl _) (by omega) _
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons, evalInstr_local_set_i64 mod oracle fuel 0 lbls [] locs1 st9 hgsb1]
          dsimp only []
          rw [evalInstrs_singleton]
          -- Wait: `br (depth + 1)` requires `lbls[depth + 1]? = some 0` or else returns `.trap` (which is `True`!)
          cases hlbl : lbls[depth + 1]? with
          | none => simp [evalInstr, stepInstr, hlbl, CfgStepOutcome]
          | some ar =>
            cases ar with
            | succ _ => simp [evalInstr, stepInstr, hlbl, popN, CfgStepOutcome]
            | zero =>
              simp only [evalInstr, stepInstr, hlbl, popN, List.length_nil, Nat.le_refl,
                ↓reduceIte, List.take_zero, List.drop_zero]
              refine ⟨rfl, m, loc, F, F1, xs, f, calleeIdx, calleeFd, retPC, kNorm, hmn, vs, sm6,
                Nat.le_refl _, hF1Nat, hgetP, hlook, hrank0, hvlen.trans hargLen,
                hretNe0, hretLt, hretM, ?_, hrel9,
                hfr1.trans (hfr2.trans (hfr3.trans (hfr4.trans (hfr5.trans (hfr6.trans (hfr7.trans (hfr8.trans hfr9))))))),
                hloc2, by simp [locs1, hlocsSz], Array.getElem?_set_self hsbLt1,
                ?_, ?_, ?_, ?_, ?_, Array.getElem?_set_self hltAct,
                hsm6, hsm6Wf, by omega, by omega, ?_, ?_, hrd6, ?_, ?_⟩
              · intro rCall _ hcall
                simp only [evalMeaning, hmp]
                have hsc := hsemCall F.toNat ⟨m, loc⟩ vs hLargs
                rw [hsc]; exact hcall
              · simp only [st9, st8, st7]
                rw [Array.getElem?_set_ne hltAct (by simp [WasmLayout.gAction, WasmLayout.gFuel, WasmLayout.gSolLen]),
                    Array.getElem?_set_ne hltCpc (by simp [WasmLayout.gCurPC, WasmLayout.gFuel, WasmLayout.gSolLen]),
                    Array.getElem?_set_ne hltCfn (by simp [WasmLayout.gCurFn, WasmLayout.gFuel, WasmLayout.gSolLen]),
                    hgl6, hgl5, hgl4]
                exact Array.getElem?_set_self hltF2
              · simp only [st9, st8, st7]
                rw [Array.getElem?_set_ne hltAct (by simp [WasmLayout.gAction, WasmLayout.gFP]),
                    Array.getElem?_set_ne hltCpc (by simp [WasmLayout.gCurPC, WasmLayout.gFP]),
                    Array.getElem?_set_ne hltCfn (by simp [WasmLayout.gCurFn, WasmLayout.gFP]),
                    hgl6, hgl5, hgl4]
                exact hgfp3
              · simp only [st9, st8, st7]
                rw [Array.getElem?_set_ne hltAct (by simp [WasmLayout.gAction, WasmLayout.gSP]),
                    Array.getElem?_set_ne hltCpc (by simp [WasmLayout.gCurPC, WasmLayout.gSP]),
                    Array.getElem?_set_ne hltCfn (by simp [WasmLayout.gCurFn, WasmLayout.gSP]),
                    hgl6, hgl5, hgl4]
                exact hgsp3
              · simp only [st9, st8, st7]
                rw [Array.getElem?_set_ne hltAct (by simp [WasmLayout.gAction, WasmLayout.gCurFn]),
                    Array.getElem?_set_ne hltCpc (by simp [WasmLayout.gCurPC, WasmLayout.gCurFn])]
                exact Array.getElem?_set_self hltCfn
              · simp only [st9, st8]
                rw [Array.getElem?_set_ne hltAct (by simp [WasmLayout.gAction, WasmLayout.gCurPC])]
                exact Array.getElem?_set_self hltCpc
              · rw [hout6 sp.toNat (by omega), hout5 sp.toNat (by omega)]
                simpa using hrd4
              · rw [hout6 (sp.toNat + 1) (by omega)]
                exact hrd5
              · intro j hj
                rw [hout6 (sp.toNat + 3 + j) (by omega), hout5 (sp.toNat + 3 + j) (by omega),
                    hout4 (sp.toNat + 3 + j) (by omega)]
                simpa using hrdArgs j hj
              · intro w hw
                rw [hout6 w (by omega), hout5 w (by omega), hout4 w (by omega),
                    houtArgs w (by omega)]
                have h8w : 8 * w + 8 ≤ sm.data.size := by
                  rw [hsmWf.1.1]; simp only [pageSize]; omega
                exact readU64LE_preserved_by_grow hszGrow hbytesGrow w h8w

/-- Soundness of the inner CFG dispatch `loop` inside `compileCfgFn`. -/
private theorem evalLoop_cfgBody {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {mod : Module} {frozenRO : Bool}
    (hp : ProgModWf tab Lyt fnTree p mod) (oracle : GrowOracle)
    {selfIdx : Nat} {fd : L.FunDecl} {blocks : Array CfgBlock} {meaning : Nat → CfgMeaning}
    (hszLt : blocks.size < 2 ^ 32)
    (hcfgWf : ∀ pc < blocks.size, CfgBlockWf tab fnTree p hp.directRank fd.nlocals blocks meaning pc) :
    ∀ (wasmFuel : Nat) (pc : Nat) (rs : List L.Word)
      (m : L.Mem) (loc : L.Locals) (locs : Array Val) (sm : MemInst) (st : Store)
      (fp sp F : L.Word),
      pc < blocks.size →
      MemRel tab Lyt frozenRO m st →
      LocRel fd.nlocals loc locs →
      locs.size = fd.nlocals + 7 →
      locs[fd.nlocals + 6]? = some (.i64 (UInt64.ofNat pc)) →
      st.globals[Lyt.gFuel]? = some (.i64 F) →
      st.globals[Lyt.gAction]? = some (.i64 0) →
      st.globals[Lyt.gFP]? = some (.i64 fp) →
      st.globals[Lyt.gSP]? = some (.i64 sp) →
      st.mems[Lyt.memStack]? = some sm →
      StackMemWf sm →
      fp.toNat + 3 + fd.nlocals ≤ sp.toNat →
      sp.toNat ≤ capWords →
      sp.toNat ≤ sm.pages * 8192 →
      (∀ xs kNorm hmn, meaning pc = .recv xs kNorm hmn →
        ∀ i < Lyt.nres, st.globals[Lyt.gRes i]? = some (.i64 (rs.getD i 0))) →
      match evalLoop mod oracle wasmFuel .empty
          (compileCfgDispatch tab Lyt fnTree selfIdx fd.nlocals blocks 0 blocks.size 0 ++ [.br 0])
          0 [0, 0] locs st with
      | .exhausted => True
      | .trap => True
      | .normal _ _ _ => False
      | .br d vals locs' st' =>
        d = 0 ∧ vals = [] ∧
        CfgSuspendState (tab := tab) (Lyt := Lyt) (p := p) (frozenRO := frozenRO)
          hp.directRank selfIdx fd blocks meaning (meaning pc) rs m loc sm st fp sp F locs' st'
      | .ret vals st' =>
        vals = [] ∧
        (st'.globals[Lyt.gStatus]? = some (.i32 1) ∨
         (st'.globals[Lyt.gStatus]? = some (.i32 2) ∧
           ∃ e k, st'.globals[Lyt.gErrcode]? = some (.i64 k) ∧
             evalMeaning (F.toNat + 1) (meaning pc) rs ⟨m, loc⟩ = .error e ∧
             e ≠ .outOfFuel ∧ e.code = k) ∨
         (st'.globals[Lyt.gStatus]? = some (.i32 0) ∧
          st'.globals[Lyt.gAction]? = some (.i64 0) ∧
           ∃ sig m' loc' F',
             F'.toNat ≤ F.toNat ∧
             evalMeaning (F.toNat + 1) (meaning pc) rs ⟨m, loc⟩ = .ok (sig, ⟨m', loc'⟩) ∧
             MemRel tab Lyt frozenRO m' st' ∧
             LFrame tab Lyt frozenRO m m' st st' ∧
             TrampFrame Lyt st st' ∧
             st'.globals[Lyt.gFuel]? = some (.i64 F') ∧
             (∀ i < Lyt.nres, st'.globals[Lyt.gRes i]? = some (.i64 (sig.retVal.getD i 0)))))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | wasmFuel + 1, pc, rs, m, loc, locs, sm, st, fp, sp, F,
    hpc, hrel, hloc, hlocsSz, hpcLoc, hfuel, hact0, hgfp, hgsp, hsm, hsmWf, hfpLe, hspCap, hspFit, hrecv => by
    have hdisp := evalInstrs_compileCfgDispatch tab Lyt fnTree mod oracle wasmFuel selfIdx fd.nlocals
      blocks hszLt pc locs st hpcLoc _ _ _
      (fun hpc' depth' lbls' =>
        evalInstrs_cfgBlock hp oracle wasmFuel hszLt hcfgWf hpc' rs hrel hloc hlocsSz
          hfuel hact0 hgfp hgsp hsm hsmWf hfpLe hspCap hspFit hrecv depth' lbls')
      0 blocks.size 0 [0, 0, 0] (Nat.zero_le _) hpc (Nat.le_refl _)
    simp only [evalLoop, stepInstr]
    have hstepEq : stepInstrs mod oracle (evalLoop mod oracle wasmFuel) (evalCall mod oracle wasmFuel)
        0 [0, 0, 0] (compileCfgDispatch tab Lyt fnTree selfIdx fd.nlocals blocks 0 blocks.size 0 ++ [.br 0])
        [] locs st =
        evalInstrs mod oracle wasmFuel 0 [0, 0, 0]
          (compileCfgDispatch tab Lyt fnTree selfIdx fd.nlocals blocks 0 blocks.size 0 ++ [.br 0])
          [] locs st := rfl
    rw [hstepEq, evalInstrs_append]
    cases hr : evalInstrs mod oracle wasmFuel 0 [0, 0, 0]
        (compileCfgDispatch tab Lyt fnTree selfIdx fd.nlocals blocks 0 blocks.size 0) [] locs st with
    | exhausted => trivial
    | trap => trivial
    | br d vals locs' st' =>
      rw [hr] at hdisp
      cases vals with
      | cons _ _ => exact nomatch hdisp
      | nil =>
        obtain ⟨hd, hsusp⟩ := hdisp
        subst hd
        exact ⟨rfl, rfl, hsusp⟩
    | ret vals st' =>
      rw [hr] at hdisp
      cases vals with
      | cons _ _ => exact nomatch hdisp
      | nil => exact ⟨rfl, hdisp⟩
    | normal stk1 locs1 st1 =>
      rw [hr] at hdisp
      cases stk1 with
      | cons _ _ => exact nomatch hdisp
      | nil =>
        obtain ⟨pc1, m1, loc1, F1, hpc1, ⟨s1, hm1, hm1Eq⟩, hF1, hbr1, hrel1, hfr1, htf1, hloc1, hsz1, hpcLoc1, hfuel1⟩ := hdisp
        dsimp only []
        have hbr0 : evalInstrs mod oracle wasmFuel 0 [0, 0, 0] [.br 0] [] locs1 st1 = .br 0 [] locs1 st1 := by
          simp [evalInstrs, stepInstrs, stepInstr, popN]
        rw [hbr0]; dsimp only []
        have hact1 : st1.globals[Lyt.gAction]? = some (.i64 0) := by
          rw [htf1.trampGlobsEq Lyt.gAction (by simp [WasmLayout.gAction, WasmLayout.gFP])
            (by simp [WasmLayout.gAction, WasmLayout.totalGlobals])]
          exact hact0
        have hgfp1 : st1.globals[Lyt.gFP]? = some (.i64 fp) := by
          rw [htf1.trampGlobsEq Lyt.gFP (Nat.le_refl _) (by simp [WasmLayout.gFP, WasmLayout.totalGlobals])]
          exact hgfp
        have hgsp1 : st1.globals[Lyt.gSP]? = some (.i64 sp) := by
          rw [htf1.trampGlobsEq Lyt.gSP (by simp [WasmLayout.gSP, WasmLayout.gFP])
            (by simp [WasmLayout.gSP, WasmLayout.totalGlobals])]
          exact hgsp
        have hsm1 : st1.mems[Lyt.memStack]? = some sm := htf1.stackMemEq.trans hsm
        have hrec := evalLoop_cfgBody hp oracle (selfIdx := selfIdx) hszLt hcfgWf wasmFuel pc1 [] m1 loc1 locs1 sm st1
          fp sp F1 hpc1 hrel1 hloc1 hsz1 hpcLoc1 hfuel1 hact1 hgfp1 hgsp1 hsm1 hsmWf hfpLe hspCap hspFit
          (fun _ _ _ h => by rw [hm1Eq] at h; cases h)
        cases hloop : evalLoop mod oracle wasmFuel .empty
            (compileCfgDispatch tab Lyt fnTree selfIdx fd.nlocals blocks 0 blocks.size 0 ++ [.br 0])
            0 [0, 0] locs1 st1 with
        | exhausted => trivial
        | trap => trivial
        | normal _ _ _ => rw [hloop] at hrec; exact hrec
        | br d vals locs2 st2 =>
          rw [hloop] at hrec
          obtain ⟨rfl, rfl, hsusp⟩ := hrec
          exact ⟨rfl, rfl, cfgSuspend_of_step hF1 hfr1 hbr1 hsusp⟩
        | ret vals st2 =>
          rw [hloop] at hrec
          obtain ⟨rfl, hret⟩ := hrec
          exact ⟨rfl, cfgFnPost_ret_of_step hF1 hfr1 htf1 hbr1 hret⟩

/-- Soundness of calling one CFG-compiled L function (`compileCfgFn`) via `evalCall`.
    Works identically for both fresh entry (`curPC = 0`, loading `fd.nparams` args)
    and caller resumption (`curPC ≠ 0`, loading all `fd.nlocals` spilled locals). -/
theorem evalCall_cfgFn {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {mod : Module} {frozenRO : Bool}
    (hp : ProgModWf tab Lyt fnTree p mod) (oracle : GrowOracle) (wasmFuel : Nat)
    {selfIdx : Nat} {f : L.FnName} {fd : L.FunDecl}
    (hget : p[selfIdx]? = some (f, fd))
    (hcfg : hp.directRank.getD selfIdx 0 = 0)
    {m : L.Mem} {loc : L.Locals} {sm : MemInst} {st : Store}
    {fp sp curPC F : L.Word}
    {entryPC : Nat} {blocks : Array CfgBlock} {meaning : Nat → CfgMeaning}
    (hlower : lowerFnToCfg fnTree (progNLocals p) hp.directRank fd = (entryPC, blocks))
    (hentryLt : entryPC < blocks.size)
    (hentryRun : ∃ semE hme, meaning entryPC = .run semE hme)
    (hcfgWf : ∀ pc < blocks.size, CfgBlockWf tab fnTree p hp.directRank fd.nlocals blocks meaning pc)
    (hrel : MemRel tab Lyt frozenRO m st)
    (hfuel : st.globals[Lyt.gFuel]? = some (.i64 F))
    (hact0 : st.globals[Lyt.gAction]? = some (.i64 0))
    (hgfp : st.globals[Lyt.gFP]? = some (.i64 fp))
    (hgsp : st.globals[Lyt.gSP]? = some (.i64 sp))
    (hgpc : st.globals[Lyt.gCurPC]? = some (.i64 curPC))
    (hsm : st.mems[Lyt.memStack]? = some sm)
    (hsmWf : StackMemWf sm)
    (hfpLe : fp.toNat + 3 + fd.nlocals ≤ sp.toNat)
    (hspCap : sp.toNat ≤ capWords)
    (hspFit : sp.toNat ≤ sm.pages * 8192)
    {startPC : Nat} {rs : List L.Word}
    (hmode :
      (curPC = 0 ∧ startPC = entryPC ∧
        ∃ vs : List L.Word, vs.length = fd.nparams ∧ loc = L.Locals.init vs ∧
          ∀ j (hj : j < vs.length), readU64LE sm.data (8 * (fp.toNat + 3 + j)) = some vs[j]) ∨
      (curPC ≠ 0 ∧ startPC = curPC.toNat ∧ startPC < blocks.size ∧
        (∀ j < fd.nlocals, readU64LE sm.data (8 * (fp.toNat + 3 + j)) = some (loc j)) ∧
        (∃ xs kNorm hmn, meaning startPC = .recv xs kNorm hmn) ∧
        (∀ i < Lyt.nres, st.globals[Lyt.gRes i]? = some (.i64 (rs.getD i 0))))) :
    evalCall mod oracle wasmFuel (Lyt.fnOfL selfIdx) [] st = .exhausted ∨
    evalCall mod oracle wasmFuel (Lyt.fnOfL selfIdx) [] st = .trap ∨
    ∃ st',
      evalCall mod oracle wasmFuel (Lyt.fnOfL selfIdx) [] st = .ok [] st' ∧
      CfgFnPost (tab := tab) (Lyt := Lyt) (p := p) (frozenRO := frozenRO)
        hp.directRank selfIdx fd blocks meaning (meaning startPC) rs m loc sm st fp sp F st' := by
  cases wasmFuel with
  | zero => exact Or.inl rfl
  | succ wf' =>
    have hm := hp.toModuleWfFor
    have hmemP : (f, fd) ∈ p := List.mem_of_getElem? hget
    have hfdWf := hp.allFns f fd hmemP
    simp only [fnWf, Bool.and_eq_true, decide_eq_true_eq] at hfdWf
    obtain ⟨⟨hnpLe, _⟩, _⟩ := hfdWf
    have hnc := directRank_cfg_nodeCount hp hget hcfg
    have hszLe := lowerFnToCfg_size_le fnTree (progNLocals p) hp.directRank fd
    rw [hlower] at hszLe; dsimp only [] at hszLe
    have hszLt : blocks.size < 2 ^ 32 := by omega
    have hfpLtCap : fp.toNat < capWords := by omega
    let locs0 : Array Val := Array.replicate (fd.nlocals + 7) (.i64 0)
    have hflat : (compileCfgFn tab Lyt fnTree (progNLocals p) hp.directRank selfIdx fd).flatLocals.map ValType.defaultVal =
        List.replicate (fd.nlocals + 7) (.i64 0) := by
      simp [compileCfgFn, Func.flatLocals, List.map_replicate, ValType.defaultVal]
    have hcallUnf : evalCall mod oracle (wf' + 1) (Lyt.fnOfL selfIdx) [] st =
        match evalInstrs mod oracle wf' 0 [0]
            (compileCfgFn tab Lyt fnTree (progNLocals p) hp.directRank selfIdx fd).body [] locs0 st with
        | .normal [] _ st' => .ok [] st'
        | .normal (_ :: _) _ _ => .trap
        | .br 0 [] _ st' => .ok [] st'
        | .br 0 (_ :: _) _ _ => .trap
        | .br (_ + 1) _ _ _ => .trap
        | .ret [] st' => .ok [] st'
        | .ret (_ :: _) _ => .trap
        | .trap => .trap
        | .exhausted => .exhausted := by
      have hcty : (compileCfgFn tab Lyt fnTree (progNLocals p) hp.directRank selfIdx fd).typeIdx = Lyt.tyVoid 0 := rfl
      simp only [evalCall, mod_fnOfL_cfg hp hget hcfg, hm.typesEq, hcty,
        typeSection_tyVoid Lyt (Nat.zero_le _), List.replicate_zero, valsMatchTypes, ↓reduceIte,
        List.nil_append, hflat, List.length_nil]
      have hlocsEq : (List.replicate (fd.nlocals + 7) (Val.i64 0)).toArray = locs0 := by
        simp [locs0]
      rw [hlocsEq]
      change (match evalInstrs mod oracle wf' 0 [0]
            (compileCfgFn tab Lyt fnTree (progNLocals p) hp.directRank selfIdx fd).body [] locs0 st with
          | .normal stk _ st' =>
            if stk.length == 0 && valsMatchTypes stk.reverse [] then CallResult.ok stk.reverse st' else CallResult.trap
          | .br 0 stk _ st' =>
            if stk.length == 0 && valsMatchTypes stk.reverse [] then CallResult.ok stk.reverse st' else CallResult.trap
          | .br (_ + 1) _ _ _ => CallResult.trap
          | .ret vals st' =>
            if vals.length == 0 && valsMatchTypes vals.reverse [] then CallResult.ok vals.reverse st' else CallResult.trap
          | .trap => CallResult.trap
          | .exhausted => CallResult.exhausted) = _
      generalize evalInstrs mod oracle wf' 0 [0]
          (compileCfgFn tab Lyt fnTree (progNLocals p) hp.directRank selfIdx fd).body [] locs0 st = out
      cases out with
      | normal stk' _ _ => cases stk' <;> rfl
      | br d vals _ _ => cases d with | zero => cases vals <;> rfl | succ _ => rfl
      | ret vals _ => cases vals <;> rfl
      | trap => rfl
      | exhausted => rfl
    rw [hcallUnf]
    -- Unfold body of compileCfgFn using hlower
    have hbodyEq : (compileCfgFn tab Lyt fnTree (progNLocals p) hp.directRank selfIdx fd).body =
        [ .global_get Lyt.gCurPC, .i64_eqz,
          .if_ .empty
            (emitLoadLocals Lyt fd.nlocals fd.nparams ++ [.i64_const (UInt64.ofNat entryPC), .local_set (fd.nlocals + 6)])
            (emitLoadLocals Lyt fd.nlocals fd.nlocals ++ [.global_get Lyt.gCurPC, .local_set (fd.nlocals + 6)]),
          .block .empty [
            .loop .empty (
              compileCfgDispatch tab Lyt fnTree selfIdx fd.nlocals blocks 0 blocks.size 0 ++ [.br 0]
            )
          ] ] ++
        emitSpillLocals Lyt (fd.nlocals + 1) fd.nlocals ++
        [ .global_get Lyt.gSP, .local_tee (fd.nlocals + 1),
          .global_set Lyt.gFP,
          .local_get (fd.nlocals + 1), .local_get fd.nlocals, .i64_add,
          .global_set Lyt.gSP ] := by
      simp [compileCfgFn, hlower]
    rw [hbodyEq, evalInstrs_append, evalInstrs_append]
    -- Step 1: load frame locals and initialize pcLoc
    have hall0 : ∀ i (hi : i < locs0.size), ∃ w, locs0[i] = .i64 w := fun i hi =>
      ⟨0, by simp [locs0]⟩
    have hprologue : ∃ locs1,
        evalInstrs mod oracle wf' 0 [0]
          [.global_get Lyt.gCurPC, .i64_eqz,
           .if_ .empty
             (emitLoadLocals Lyt fd.nlocals fd.nparams ++ [.i64_const (UInt64.ofNat entryPC), .local_set (fd.nlocals + 6)])
             (emitLoadLocals Lyt fd.nlocals fd.nlocals ++ [.global_get Lyt.gCurPC, .local_set (fd.nlocals + 6)])]
          [] locs0 st = .normal [] locs1 st ∧
        LocRel fd.nlocals loc locs1 ∧
        locs1.size = fd.nlocals + 7 ∧
        locs1[fd.nlocals + 6]? = some (.i64 (UInt64.ofNat startPC)) ∧
        startPC < blocks.size ∧
        (∀ xs kNorm hmn, meaning startPC = .recv xs kNorm hmn →
          ∀ i < Lyt.nres, st.globals[Lyt.gRes i]? = some (.i64 (rs.getD i 0))) := by
      rcases hmode with ⟨rfl, hstEq, vs, hvlen, rfl, hrdVs⟩ | ⟨hne0, hstEq, hstLt, hrdLoc, _, hres⟩
      · -- Fresh call (curPC = 0): load nparams args
        subst startPC
        have hvals : ∀ k < fd.nparams, readU64LE sm.data (8 * (fp.toNat + 3 + k)) = some (L.Locals.init vs k) := by
          intro k hk
          have hk' : k < vs.length := by omega
          simpa [L.Locals.init, List.getElem?_eq_getElem hk'] using hrdVs k hk'
        obtain ⟨locsA, hevA, hszA, hallA, hloadA, hkeepA⟩ :=
          evalInstrs_emitLoadLocals mod oracle wf' 0 [0, 0] Lyt fd.nlocals fd.nparams locs0 st
            (L.Locals.init vs) hsm hsmWf.2.1 hgfp hfpLtCap hnpLe (by simp [locs0]) hall0 hvals
        have hlt6 : fd.nlocals + 6 < locsA.size := by simp [hszA, locs0]
        obtain ⟨w6, hw6⟩ := hallA (fd.nlocals + 6) hlt6
        have hg6 : locsA[fd.nlocals + 6]? = some (.i64 w6) := by rw [Array.getElem?_eq_getElem hlt6, hw6]
        let locs1 := locsA.set (fd.nlocals + 6) (.i64 (UInt64.ofNat entryPC)) hlt6
        have hif : evalInstrs mod oracle wf' 0 [0]
            [.global_get Lyt.gCurPC, .i64_eqz,
             .if_ .empty
               (emitLoadLocals Lyt fd.nlocals fd.nparams ++ [.i64_const (UInt64.ofNat entryPC), .local_set (fd.nlocals + 6)])
               (emitLoadLocals Lyt fd.nlocals fd.nlocals ++ [.global_get Lyt.gCurPC, .local_set (fd.nlocals + 6)])]
            [] locs0 st = .normal [] locs1 st := by
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgpc]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, beq_self_eq_true, boolToI32_true]
          rw [evalInstrs_singleton, evalInstr_if_empty_true, evalInstrs_append, hevA]; dsimp only []
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle wf' 0 [0, 0] [] locsA st hg6]
        refine ⟨locs1, hif, ?_, by simp [locs1, hszA, locs0], Array.getElem?_set_self hlt6, hentryLt, ?_⟩
        · refine ⟨by simp [locs1, hszA, locs0], fun i hi => ?_, fun x hx => ?_⟩
          · by_cases hi6 : i = fd.nlocals + 6
            · subst i; exact ⟨UInt64.ofNat entryPC, by simp [locs1]⟩
            · rw [Array.getElem_set_ne (h := Ne.symm hi6)]
              exact hallA i (by simpa [locs1] using hi)
          · rw [Array.getElem?_set_ne hlt6 (by omega)]
            by_cases hxp : x < fd.nparams
            · exact hloadA x hxp
            · rw [hkeepA x (by omega) (by omega)]
              have hge : vs.length ≤ x := by omega
              simp [locs0, show x < fd.nlocals + 7 by omega, L.Locals.init, List.getElem?_eq_none hge]
        · intro xs kNorm hmn hrecvM
          obtain ⟨_, _, hrunM⟩ := hentryRun
          rw [hrunM] at hrecvM; cases hrecvM
      · -- Resumption (curPC ≠ 0): load all nlocals spilled locals
        subst startPC
        obtain ⟨locsA, hevA, hszA, hallA, hloadA, _⟩ :=
          evalInstrs_emitLoadLocals mod oracle wf' 0 [0, 0] Lyt fd.nlocals fd.nlocals locs0 st
            loc hsm hsmWf.2.1 hgfp hfpLtCap (Nat.le_refl _) (by simp [locs0]) hall0 hrdLoc
        have hlt6 : fd.nlocals + 6 < locsA.size := by simp [hszA, locs0]
        obtain ⟨w6, hw6⟩ := hallA (fd.nlocals + 6) hlt6
        have hg6 : locsA[fd.nlocals + 6]? = some (.i64 w6) := by rw [Array.getElem?_eq_getElem hlt6, hw6]
        have hcurEq : UInt64.ofNat curPC.toNat = curPC := UInt64.ofNat_toNat
        let locs1 := locsA.set (fd.nlocals + 6) (.i64 curPC) hlt6
        have hbeqF : (curPC == 0) = false := beq_false_of_ne hne0
        have hif : evalInstrs mod oracle wf' 0 [0]
            [.global_get Lyt.gCurPC, .i64_eqz,
             .if_ .empty
               (emitLoadLocals Lyt fd.nlocals fd.nparams ++ [.i64_const (UInt64.ofNat entryPC), .local_set (fd.nlocals + 6)])
               (emitLoadLocals Lyt fd.nlocals fd.nlocals ++ [.global_get Lyt.gCurPC, .local_set (fd.nlocals + 6)])]
            [] locs0 st = .normal [] locs1 st := by
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgpc]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hbeqF, boolToI32_false]
          rw [evalInstrs_singleton, evalInstr_if_empty_false, evalInstrs_append, hevA]; dsimp only []
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgpc]
          rw [evalInstrs_singleton, evalInstr_local_set_i64 mod oracle wf' 0 [0, 0] [] locsA st hg6]
        refine ⟨locs1, hif, ?_, by simp [locs1, hszA, locs0], ?_, hstLt, fun _ _ _ _ => hres⟩
        · refine ⟨by simp [locs1, hszA, locs0], fun i hi => ?_, fun x hx => ?_⟩
          · by_cases hi6 : i = fd.nlocals + 6
            · subst i; exact ⟨curPC, by simp [locs1]⟩
            · rw [Array.getElem_set_ne (h := Ne.symm hi6)]
              exact hallA i (by simpa [locs1] using hi)
          · rw [Array.getElem?_set_ne hlt6 (by omega)]
            exact hloadA x hx
        · rw [hcurEq]; exact Array.getElem?_set_self hlt6
    obtain ⟨locs1, hpro, hloc1, hsz1, hpcLoc1, hstartLt, hrecvStart⟩ := hprologue
    rw [show ([.global_get Lyt.gCurPC, .i64_eqz,
          .if_ .empty
            (emitLoadLocals Lyt fd.nlocals fd.nparams ++ [.i64_const (UInt64.ofNat entryPC), .local_set (fd.nlocals + 6)])
            (emitLoadLocals Lyt fd.nlocals fd.nlocals ++ [.global_get Lyt.gCurPC, .local_set (fd.nlocals + 6)]),
          .block .empty [.loop .empty (compileCfgDispatch tab Lyt fnTree selfIdx fd.nlocals blocks 0 blocks.size 0 ++ [.br 0])]] : List Instr) =
        [.global_get Lyt.gCurPC, .i64_eqz,
         .if_ .empty
           (emitLoadLocals Lyt fd.nlocals fd.nparams ++ [.i64_const (UInt64.ofNat entryPC), .local_set (fd.nlocals + 6)])
           (emitLoadLocals Lyt fd.nlocals fd.nlocals ++ [.global_get Lyt.gCurPC, .local_set (fd.nlocals + 6)])] ++
        [.block .empty [.loop .empty (compileCfgDispatch tab Lyt fnTree selfIdx fd.nlocals blocks 0 blocks.size 0 ++ [.br 0])]] from rfl]
    rw [evalInstrs_append, hpro]; dsimp only []
    -- Step 2: run block { loop { dispatch; br 0 } }
    rw [evalInstrs_singleton, evalInstr_block_empty, evalInstrs_singleton]
    have hlpDef : evalInstr mod oracle wf' 0 [0, 0]
        (.loop .empty (compileCfgDispatch tab Lyt fnTree selfIdx fd.nlocals blocks 0 blocks.size 0 ++ [.br 0]))
        [] locs1 st =
        evalLoop mod oracle (wf' + 1) .empty
          (compileCfgDispatch tab Lyt fnTree selfIdx fd.nlocals blocks 0 blocks.size 0 ++ [.br 0])
          0 [0, 0] locs1 st := rfl
    rw [hlpDef]
    have hloopRes := evalLoop_cfgBody (selfIdx := selfIdx) hp oracle hszLt hcfgWf (wf' + 1) startPC rs m loc locs1 sm st
      fp sp F hstartLt hrel hloc1 hsz1 hpcLoc1 hfuel hact0 hgfp hgsp hsm hsmWf hfpLe hspCap hspFit hrecvStart
    cases hlp : evalLoop mod oracle (wf' + 1) .empty
        (compileCfgDispatch tab Lyt fnTree selfIdx fd.nlocals blocks 0 blocks.size 0 ++ [.br 0])
        0 [0, 0] locs1 st with
    | exhausted => exact Or.inl rfl
    | trap => exact Or.inr (Or.inl rfl)
    | normal _ _ _ => rw [hlp] at hloopRes; exact nomatch hloopRes
    | ret vals st' =>
      rw [hlp] at hloopRes
      obtain ⟨rfl, hret⟩ := hloopRes
      right; right
      refine ⟨st', rfl, ?_⟩
      rcases hret with hs1 | hs2 | hs0
      · exact Or.inl hs1
      · exact Or.inr (Or.inl hs2)
      · exact Or.inr (Or.inr (Or.inl hs0))
    | br d vals locs2 st2 =>
      rw [hlp] at hloopRes
      obtain ⟨rfl, rfl, hsusp⟩ := hloopRes
      dsimp only []
      -- Step 3: shared spill epilogue!
      obtain ⟨m1, loc1, F_pre, F1, xs, f', calleeIdx, calleeFd, retPC, kNorm, hmn, vs, sm2,
        hFp, hF1, hgetP, hlook, hrank0, hvlen, hretNe0, hretLt, hretM, hbr2, hrel2, hfr2,
        hloc2, hsz2, hsb2, hfuel2, hgfp2, hgsp2, hgfn2, hgpc2, hact2, hsm2, hsm2Wf,
        hcap2, hfit2, hh0, hh1, hh2, hargs2, hout2⟩ := hsusp
      obtain ⟨locs3, sm3, st3, hspill, hrel3, hfr3, hgl3, htb3, hsm3, hsm3Wf, hpg3,
        hspilled, houtSpill, hsz3, hall3, hkeep3⟩ :=
        evalInstrs_emitSpillLocals hm hrel2 hp.frozenWLt oracle wf' 0 [0] (fd.nlocals + 1) fd.nlocals
          loc1 locs2 hsm2 hsm2Wf hgfp2 hfpLtCap (by omega) (by omega) (by omega) hloc2.allI64 hloc2.agree
      rw [hspill]; dsimp only []
      -- Step 4: update gFP := gSP; gSP := gSP + sBase
      have hgsp3 : st3.globals[Lyt.gSP]? = some (.i64 sp) := by rw [hgl3]; exact hgsp2
      have hsb3 : locs3[fd.nlocals]? = some (.i64 (UInt64.ofNat (3 + calleeFd.nlocals))) := by
        rw [hkeep3 fd.nlocals (by omega)]; exact hsb2
      have hsb1Lt : fd.nlocals + 1 < locs3.size := by omega
      obtain ⟨ws1, hws1⟩ := hall3 (fd.nlocals + 1) hsb1Lt
      have hgs1 : locs3[fd.nlocals + 1]? = some (.i64 ws1) := by rw [Array.getElem?_eq_getElem hsb1Lt, hws1]
      let locs4 := locs3.set (fd.nlocals + 1) (.i64 sp) hsb1Lt
      have hfpGe : Lyt.gFP ≤ Lyt.gFP := Nat.le_refl _
      have hspGe : Lyt.gFP ≤ Lyt.gSP := by simp [WasmLayout.gFP, WasmLayout.gSP]
      have hfpLtG : Lyt.gFP < Lyt.totalGlobals := by simp [WasmLayout.gFP, WasmLayout.totalGlobals]
      have hspLtG : Lyt.gSP < Lyt.totalGlobals := by simp [WasmLayout.gSP, WasmLayout.totalGlobals]
      obtain ⟨vfp3, hvfp3⟩ := hrel3.trampWf.trampGlobs Lyt.gFP hfpGe hfpLtG
      have hltFp3 := (Array.getElem?_eq_some_iff.mp hvfp3).1
      let st4 : Store := { st3 with globals := st3.globals.set Lyt.gFP (.i64 sp) hltFp3 }
      have ⟨hrel4, hfr4⟩ := hrel3.setTrampGlob hm hfpGe hltFp3 sp
      obtain ⟨vsp4, hvsp4⟩ := hrel4.trampWf.trampGlobs Lyt.gSP hspGe hspLtG
      have hltSp4 := (Array.getElem?_eq_some_iff.mp hvsp4).1
      let spNew := sp + UInt64.ofNat (3 + calleeFd.nlocals)
      let st5 : Store := { st4 with globals := st4.globals.set Lyt.gSP (.i64 spNew) hltSp4 }
      have ⟨hrel5, hfr5⟩ := hrel4.setTrampGlob hm hspGe hltSp4 spNew
      have htail : evalInstrs mod oracle wf' 0 [0]
          [.global_get Lyt.gSP, .local_tee (fd.nlocals + 1), .global_set Lyt.gFP,
           .local_get (fd.nlocals + 1), .local_get fd.nlocals, .i64_add, .global_set Lyt.gSP]
          [] locs3 st3 = .normal [] locs4 st5 := by
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgsp3]
        rw [evalInstrs_cons, evalInstr_local_tee_i64 mod oracle wf' 0 [0] [] locs3 st3 hgs1]
        dsimp only []
        rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wf' 0 [0] [] locs4 st3 hfpLtG hvfp3]
        dsimp only []
        have hgs1' : locs4[fd.nlocals + 1]? = some (.i64 sp) := Array.getElem?_set_self hsb1Lt
        have hsb4 : locs4[fd.nlocals]? = some (.i64 (UInt64.ofNat (3 + calleeFd.nlocals))) := by
          rw [Array.getElem?_set_ne hsb1Lt (by omega)]; exact hsb3
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgs1']
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hsb4]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        rw [evalInstrs_singleton, evalInstr_global_set_i64 hm oracle wf' 0 [0] [] locs4 st4 hspLtG hvsp4]
      rw [htail]; dsimp only []
      right; right
      refine ⟨st5, rfl, Or.inr (Or.inr (Or.inr ⟨hrel5.statusVal, ?_,
        m1, loc1, F_pre, F1, xs, f', calleeIdx, calleeFd, retPC, kNorm, hmn, vs, sm3,
        hFp, hF1, hgetP, hlook, hrank0, hvlen, hretNe0, hretLt, hretM, hbr2,
        hrel5, hfr2.trans (hfr3.trans (hfr4.trans hfr5)),
        ?_, ?_, Array.getElem?_set_self hltSp4, ?_, ?_, hsm3, hsm3Wf, hcap2, by rw [hpg3]; exact hfit2,
        ?_, ?_, ?_, ?_, hspilled, ?_⟩))⟩
      · simp only [st5, st4]
        rw [Array.getElem?_set_ne hltSp4 (by simp [WasmLayout.gSP, WasmLayout.gAction]),
            Array.getElem?_set_ne hltFp3 (by simp [WasmLayout.gFP, WasmLayout.gAction]), hgl3]
        exact hact2
      · simp only [st5, st4]
        rw [Array.getElem?_set_ne hltSp4 (by simp [WasmLayout.gSP, WasmLayout.gFuel, WasmLayout.gSolLen]),
            Array.getElem?_set_ne hltFp3 (by simp [WasmLayout.gFP, WasmLayout.gFuel, WasmLayout.gSolLen]), hgl3]
        exact hfuel2
      · simp only [st5, st4]
        rw [Array.getElem?_set_ne hltSp4 (by simp [WasmLayout.gSP, WasmLayout.gFP])]
        exact Array.getElem?_set_self hltFp3
      · simp only [st5, st4]
        rw [Array.getElem?_set_ne hltSp4 (by simp [WasmLayout.gSP, WasmLayout.gCurFn]),
            Array.getElem?_set_ne hltFp3 (by simp [WasmLayout.gFP, WasmLayout.gCurFn]), hgl3]
        exact hgfn2
      · simp only [st5, st4]
        rw [Array.getElem?_set_ne hltSp4 (by simp [WasmLayout.gSP, WasmLayout.gCurPC]),
            Array.getElem?_set_ne hltFp3 (by simp [WasmLayout.gFP, WasmLayout.gCurPC]), hgl3]
        exact hgpc2
      · rw [houtSpill sp.toNat (by omega)]; exact hh0
      · rw [houtSpill (sp.toNat + 1) (by omega)]; exact hh1
      · rw [houtSpill (sp.toNat + 2) (by omega)]; exact hh2
      · intro j hj; rw [houtSpill (sp.toNat + 3 + j) (by omega)]; exact hargs2 j hj
      · intro w hw; rw [houtSpill w (by omega)]; exact hout2 w (by omega)

/-! ## Section 4C: Trampoline Activation Stack & Top-Level Soundness (`evalCall_fnTrampoline`) -/

/-- One suspended caller frame on `memStack`. -/
structure LogicalCaller where
  fnIdx : Nat
  f : L.FnName
  fd : L.FunDecl
  fp : L.Word
  sp : L.Word
  retPC : Nat
  loc : L.Locals
  xs : List L.Var
  kSem : SemFn
  kMono : SemMono kSem
  entryPC : Nat
  blocks : Array CfgBlock
  meaning : Nat → CfgMeaning

/-- Unwind a call stack of suspended `LogicalCaller` frames starting from the active frame's result `r`. -/
def unwindStack : Nat → List LogicalCaller → Except L.Err (L.Sig × L.St) → Except L.Err (L.Sig × L.St)
  | _, [], r => r
  | _, _ :: _, .error e => .error e
  | n, c :: rest, .ok (sig, stChild) =>
    unwindStack (n + 1) rest (c.kSem (n + 1) (L.St.setLocs ⟨stChild.mem, c.loc⟩ c.xs sig.retVal))

theorem unwindStack_error (n : Nat) (callers : List LogicalCaller) (e : L.Err) :
    unwindStack n callers (.error e) = .error e := by
  cases callers <;> rfl

theorem unwindStack_mono :
    ∀ (callers : List LogicalCaller) {n m : Nat} (_hle : n ≤ m)
      (r res : Except L.Err (L.Sig × L.St)),
      unwindStack n callers r = res →
      res ≠ .error .outOfFuel →
      unwindStack m callers r = res
  | [], _, _, _, _, _, h, _ => h
  | c :: rest, n, m, hle, r, res, h, hne => by
    cases r with
    | error e => exact h
    | ok p1 =>
      obtain ⟨sig, stChild⟩ := p1
      simp only [unwindStack] at h ⊢
      let r1 := c.kSem (n + 1) (L.St.setLocs ⟨stChild.mem, c.loc⟩ c.xs sig.retVal)
      have hr1Ne : r1 ≠ .error .outOfFuel := by
        intro hbad
        change unwindStack (n + 1) rest r1 = res at h
        rw [hbad, unwindStack_error] at h
        exact hne h.symm
      rw [c.kMono (by omega) _ r1 rfl hr1Ne]
      exact unwindStack_mono rest (by omega) r1 res h hne

/-- Representation invariant linking `callers : List LogicalCaller` to the words `< childFP + 3`
    in `memStack` (root sentinel at `0` plus every suspended caller's header and spilled locals). -/
def StackFramesRel (tab : L.Tab) (fnTree : L.NTree) (p : L.Prog) (directRank : Array Nat)
    (sm : MemInst) : List LogicalCaller → L.Word → Prop
  | [], fp =>
    fp = 0 ∧ readU64LE sm.data 0 = some 0xFFFFFFFFFFFFFFFF
  | c :: rest, childFP =>
    p[c.fnIdx]? = some (c.f, c.fd) ∧
    directRank.getD c.fnIdx 0 = 0 ∧
    lowerFnToCfg fnTree (progNLocals p) directRank c.fd = (c.entryPC, c.blocks) ∧
    c.entryPC < c.blocks.size ∧
    (∃ semE hme, c.meaning c.entryPC = .run semE hme) ∧
    (∀ pc < c.blocks.size, CfgBlockWf tab fnTree p directRank c.fd.nlocals c.blocks c.meaning pc) ∧
    c.fp.toNat + 3 + c.fd.nlocals ≤ c.sp.toNat ∧
    c.sp = childFP ∧
    c.retPC ≠ 0 ∧ c.retPC < c.blocks.size ∧
    c.meaning c.retPC = .recv c.xs c.kSem c.kMono ∧
    readU64LE sm.data (8 * childFP.toNat) = some (UInt64.ofNat c.fnIdx) ∧
    readU64LE sm.data (8 * (childFP.toNat + 1)) = some (UInt64.ofNat c.retPC) ∧
    readU64LE sm.data (8 * (childFP.toNat + 2)) = some c.fp ∧
    (∀ j < c.fd.nlocals, readU64LE sm.data (8 * (c.fp.toNat + 3 + j)) = some (c.loc j)) ∧
    StackFramesRel tab fnTree p directRank sm rest c.fp

/-- Any modification to `memStack` that preserves all words `< childFP + 3` preserves `StackFramesRel`. -/
theorem StackFramesRel.of_words_lt_eq {tab : L.Tab} {fnTree : L.NTree} {p : L.Prog}
    {directRank : Array Nat} {sm sm' : MemInst} :
    ∀ {callers : List LogicalCaller} {childFP : L.Word},
      StackFramesRel tab fnTree p directRank sm callers childFP →
      (∀ w < childFP.toNat + 3, readU64LE sm'.data (8 * w) = readU64LE sm.data (8 * w)) →
      StackFramesRel tab fnTree p directRank sm' callers childFP
  | [], fp, h, heq => by
    obtain ⟨rfl, hsent⟩ := h
    exact ⟨rfl, by simpa using (heq 0 (by simp)).trans hsent⟩
  | c :: rest, childFP,
    ⟨hgetP, hrank, hlow, hent, hentRun, hwf, hfpLe, hspEq, hretNe, hretLt, hretM,
     hh0, hh1, hh2, hspilled, hrest⟩, heq => by
    subst hspEq
    refine ⟨hgetP, hrank, hlow, hent, hentRun, hwf, hfpLe, rfl, hretNe, hretLt, hretM,
      (heq c.sp.toNat (by omega)).trans hh0,
      (heq (c.sp.toNat + 1) (by omega)).trans hh1,
      (heq (c.sp.toNat + 2) (by omega)).trans hh2,
      fun j hj => (heq (c.fp.toNat + 3 + j) (by omega)).trans (hspilled j hj),
      StackFramesRel.of_words_lt_eq hrest (fun w hw => heq w (by omega))⟩

/-- Trampoline loop body inside `mkFnTrampoline`. -/
private def trampolineLoopBody (Lyt : WasmLayout) : List Instr :=
  [ .i64_const 0, .global_set Lyt.gAction,
    .global_get Lyt.gCurFn, .i32_wrap_i64,
    .call_indirect (Lyt.tyVoid 0) 0,
    .global_get Lyt.gStatus, .if_ .empty [.ret] [],
    .global_get Lyt.gAction, .i64_const 0, .i64_ne, .br_if 0,
    .global_get Lyt.gFP, .i64_const 3, .i64_shl, .local_tee 1,
    .i64_load { align := 3, memIdx := Lyt.memStack, offset := 0 },
    .local_tee 2,
    .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq, .br_if 1,
    .local_get 2, .global_set Lyt.gCurFn,
    .local_get 1,
    .i64_load { align := 3, memIdx := Lyt.memStack, offset := 8 },
    .global_set Lyt.gCurPC,
    .global_get Lyt.gFP, .global_set Lyt.gSP,
    .local_get 1,
    .i64_load { align := 3, memIdx := Lyt.memStack, offset := 16 },
    .global_set Lyt.gFP,
    .br 0 ]

set_option maxHeartbeats 800000 in
/-- Soundness of the iterative trampoline dispatch `loop` for any active CFG frame and caller stack. -/
private theorem evalLoop_trampoline {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {mod : Module} {frozenRO : Bool}
    (hp : ProgModWf tab Lyt fnTree p mod) (oracle : GrowOracle) :
    ∀ (wasmFuel : Nat) (callers : List LogicalCaller)
      (curIdx : Nat) (curF : L.FnName) (curFd : L.FunDecl)
      (entryPC : Nat) (blocks : Array CfgBlock) (meaning : Nat → CfgMeaning)
      (startPC : Nat) (rs : List L.Word)
      (m : L.Mem) (loc : L.Locals) (locs : Array Val) (sm : MemInst) (st : Store)
      (fp sp curPC F : L.Word),
      p[curIdx]? = some (curF, curFd) →
      hp.directRank.getD curIdx 0 = 0 →
      lowerFnToCfg fnTree (progNLocals p) hp.directRank curFd = (entryPC, blocks) →
      entryPC < blocks.size →
      (∃ semE hme, meaning entryPC = .run semE hme) →
      (∀ pc < blocks.size, CfgBlockWf tab fnTree p hp.directRank curFd.nlocals blocks meaning pc) →
      MemRel tab Lyt frozenRO m st →
      locs.size = 3 →
      (∀ i (hi : i < locs.size), ∃ w, locs[i] = .i64 w) →
      st.globals[Lyt.gFuel]? = some (.i64 F) →
      st.globals[Lyt.gFP]? = some (.i64 fp) →
      st.globals[Lyt.gSP]? = some (.i64 sp) →
      st.globals[Lyt.gCurFn]? = some (.i64 (UInt64.ofNat curIdx)) →
      st.globals[Lyt.gCurPC]? = some (.i64 curPC) →
      st.mems[Lyt.memStack]? = some sm →
      StackMemWf sm →
      fp.toNat + 3 + curFd.nlocals ≤ sp.toNat →
      sp.toNat ≤ capWords →
      sp.toNat ≤ sm.pages * 8192 →
      StackFramesRel tab fnTree p hp.directRank sm callers fp →
      ((curPC = 0 ∧ startPC = entryPC ∧
          ∃ vs : List L.Word, vs.length = curFd.nparams ∧ loc = L.Locals.init vs ∧
            ∀ j (hj : j < vs.length), readU64LE sm.data (8 * (fp.toNat + 3 + j)) = some vs[j]) ∨
        (curPC ≠ 0 ∧ startPC = curPC.toNat ∧ startPC < blocks.size ∧
          (∀ j < curFd.nlocals, readU64LE sm.data (8 * (fp.toNat + 3 + j)) = some (loc j)) ∧
          (∃ xs kNorm hmn, meaning startPC = .recv xs kNorm hmn) ∧
          (∀ i < Lyt.nres, st.globals[Lyt.gRes i]? = some (.i64 (rs.getD i 0))))) →
      match evalLoop mod oracle wasmFuel .empty (trampolineLoopBody Lyt) 0 [0, 0] locs st with
      | .exhausted => True
      | .trap => True
      | .normal _ _ _ => False
      | .br d vals _ st' =>
        d = 0 ∧ vals = [] ∧
        st'.globals[Lyt.gStatus]? = some (.i32 0) ∧
        ∃ sig m' loc' F',
          F'.toNat ≤ F.toNat ∧
          unwindStack (F.toNat + 1) callers (evalMeaning (F.toNat + 1) (meaning startPC) rs ⟨m, loc⟩) =
            .ok (sig, ⟨m', loc'⟩) ∧
          MemRel tab Lyt frozenRO m' st' ∧
          LFrame tab Lyt frozenRO m m' st st' ∧
          st'.globals[Lyt.gFuel]? = some (.i64 F') ∧
          (∀ i < Lyt.nres, st'.globals[Lyt.gRes i]? = some (.i64 (sig.retVal.getD i 0)))
      | .ret vals st' =>
        vals = [] ∧
        (st'.globals[Lyt.gStatus]? = some (.i32 1) ∨
         (st'.globals[Lyt.gStatus]? = some (.i32 2) ∧
           ∃ e k, st'.globals[Lyt.gErrcode]? = some (.i64 k) ∧
             unwindStack (F.toNat + 1) callers (evalMeaning (F.toNat + 1) (meaning startPC) rs ⟨m, loc⟩) = .error e ∧
             e ≠ .outOfFuel ∧ e.code = k))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | wasmFuel + 1, callers, curIdx, curF, curFd, entryPC, blocks, meaning, startPC, rs,
    m, loc, locs, sm, st, fp, sp, curPC, F,
    hgetP, hrank0, hlower, hentryLt, hentryRun, hcfgWf, hrel, hlocsSz, hallLocs,
    hfuel, hgfp, hgsp, hgfn, hgpc, hsm, hsmWf, hfpLe, hspCap, hspFit, hstackRel, hmode => by
    have hm := hp.toModuleWfFor
    have hidxLt : curIdx < p.length := (List.getElem?_eq_some_iff.mp hgetP).1
    have hidx32 : curIdx < 2 ^ 32 := by have := hp.nFnsEq; have := hp.nFnsLt; omega
    -- Step 1: set gAction := 0
    have hactGe : Lyt.gFP ≤ Lyt.gAction := by simp [WasmLayout.gFP, WasmLayout.gAction]
    have hactLt : Lyt.gAction < Lyt.totalGlobals := by simp [WasmLayout.gAction, WasmLayout.totalGlobals]
    obtain ⟨vact0, hvact0⟩ := hrel.trampWf.trampGlobs Lyt.gAction hactGe hactLt
    have hltAct := (Array.getElem?_eq_some_iff.mp hvact0).1
    let st1 : Store := { st with globals := st.globals.set Lyt.gAction (.i64 0) hltAct }
    have ⟨hrel1, hfr1⟩ := hrel.setTrampGlob hm hactGe hltAct 0
    have hfuel1 : st1.globals[Lyt.gFuel]? = some (.i64 F) := by
      rw [Array.getElem?_set_ne hltAct (by simp [WasmLayout.gAction, WasmLayout.gFuel, WasmLayout.gSolLen])]; exact hfuel
    have hgfp1 : st1.globals[Lyt.gFP]? = some (.i64 fp) := by
      rw [Array.getElem?_set_ne hltAct (by simp [WasmLayout.gAction, WasmLayout.gFP])]; exact hgfp
    have hgsp1 : st1.globals[Lyt.gSP]? = some (.i64 sp) := by
      rw [Array.getElem?_set_ne hltAct (by simp [WasmLayout.gAction, WasmLayout.gSP])]; exact hgsp
    have hgfn1 : st1.globals[Lyt.gCurFn]? = some (.i64 (UInt64.ofNat curIdx)) := by
      rw [Array.getElem?_set_ne hltAct (by simp [WasmLayout.gAction, WasmLayout.gCurFn])]; exact hgfn
    have hgpc1 : st1.globals[Lyt.gCurPC]? = some (.i64 curPC) := by
      rw [Array.getElem?_set_ne hltAct (by simp [WasmLayout.gAction, WasmLayout.gCurPC])]; exact hgpc
    have hact1 : st1.globals[Lyt.gAction]? = some (.i64 0) := Array.getElem?_set_self hltAct
    have hmode1 :
        (curPC = 0 ∧ startPC = entryPC ∧
          ∃ vs : List L.Word, vs.length = curFd.nparams ∧ loc = L.Locals.init vs ∧
            ∀ j (hj : j < vs.length), readU64LE sm.data (8 * (fp.toNat + 3 + j)) = some vs[j]) ∨
        (curPC ≠ 0 ∧ startPC = curPC.toNat ∧ startPC < blocks.size ∧
          (∀ j < curFd.nlocals, readU64LE sm.data (8 * (fp.toNat + 3 + j)) = some (loc j)) ∧
          (∃ xs kNorm hmn, meaning startPC = .recv xs kNorm hmn) ∧
          (∀ i < Lyt.nres, st1.globals[Lyt.gRes i]? = some (.i64 (rs.getD i 0)))) := by
      rcases hmode with h0 | ⟨h1, h2, h3, h4, h5, hres⟩
      · exact Or.inl h0
      · refine Or.inr ⟨h1, h2, h3, h4, h5, fun i hi => ?_⟩
        rw [Array.getElem?_set_ne hltAct (by simp [WasmLayout.gAction, WasmLayout.gRes, WasmLayout.gSolLen]; omega)]
        exact hres i hi
    -- Step 2: unfold evalLoop and execute call_indirect
    simp only [evalLoop, stepInstr]
    have hstepEq : stepInstrs mod oracle (evalLoop mod oracle wasmFuel) (evalCall mod oracle wasmFuel)
        0 [0, 0, 0] (trampolineLoopBody Lyt) [] locs st =
        evalInstrs mod oracle wasmFuel 0 [0, 0, 0]
          [ .i64_const 0, .global_set Lyt.gAction,
            .global_get Lyt.gCurFn, .i32_wrap_i64,
            .call_indirect (Lyt.tyVoid 0) 0,
            .global_get Lyt.gStatus, .if_ .empty [.ret] [],
            .global_get Lyt.gAction, .i64_const 0, .i64_ne, .br_if 0,
            .global_get Lyt.gFP, .i64_const 3, .i64_shl, .local_tee 1,
            .i64_load { align := 3, memIdx := Lyt.memStack, offset := 0 },
            .local_tee 2,
            .i64_const 0xFFFFFFFFFFFFFFFF, .i64_eq, .br_if 1,
            .local_get 2, .global_set Lyt.gCurFn,
            .local_get 1,
            .i64_load { align := 3, memIdx := Lyt.memStack, offset := 8 },
            .global_set Lyt.gCurPC,
            .global_get Lyt.gFP, .global_set Lyt.gSP,
            .local_get 1,
            .i64_load { align := 3, memIdx := Lyt.memStack, offset := 16 },
            .global_set Lyt.gFP,
            .br 0 ] [] locs st := rfl
    rw [hstepEq]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wasmFuel 0 [0, 0, 0] [] locs st hactLt hvact0]
    dsimp only []
    have hst1Eq : ({ st with globals := st.globals.set Lyt.gAction (.i64 0) hltAct } : Store) = st1 := rfl
    rw [hst1Eq]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgfn1]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    have htbl0 : st1.tables[0]? = some (((List.range Lyt.nFns).map (fun i => some (Lyt.fnOfL i))).toArray) := by
      rw [hrel1.trampWf.tablesEq]; rfl
    have htblElem : (((List.range Lyt.nFns).map (fun i => some (Lyt.fnOfL i))).toArray)[(UInt64.ofNat curIdx).toUInt32.toNat]? =
        some (some (Lyt.fnOfL curIdx)) := by
      rw [u64_toUInt32_ofNat_of_lt hidx32]
      have hltN : curIdx < Lyt.nFns := by rw [hp.nFnsEq]; exact hidxLt
      simp [hltN]
    have hcallInd : evalInstr mod oracle wasmFuel 0 [0, 0, 0]
        (.call_indirect (Lyt.tyVoid 0) 0) [.i32 (UInt64.ofNat curIdx).toUInt32] locs st1 =
        match evalCall mod oracle wasmFuel (Lyt.fnOfL curIdx) [] st1 with
        | .ok res st' => .normal res.reverse locs st'
        | .trap => .trap
        | .exhausted => .exhausted := by
      have hcty : (compileCfgFn tab Lyt fnTree (progNLocals p) hp.directRank curIdx curFd).typeIdx = Lyt.tyVoid 0 := rfl
      simp only [evalInstr, stepInstr, hm.typesEq, typeSection_tyVoid Lyt (Nat.zero_le _),
        htbl0, htblElem, mod_fnOfL_cfg hp hgetP hrank0, hcty, beq_self_eq_true, ↓reduceIte,
        popN, List.length_nil, Nat.le_refl, List.take_zero, List.drop_zero,
        List.reverse_nil, List.replicate_zero, valsMatchTypes, List.append_nil]; rfl
    rw [evalInstrs_cons, hcallInd]
    rcases evalCall_cfgFn hp oracle wasmFuel hgetP hrank0 hlower hentryLt hentryRun hcfgWf
        hrel1 hfuel1 hact1 hgfp1 hgsp1 hgpc1 hsm hsmWf hfpLe hspCap hspFit hmode1 with
      hex | htr | ⟨st2, hcallOk, hpost⟩
    · rw [hex]; trivial
    · rw [htr]; trivial
    · rw [hcallOk]; simp only [List.reverse_nil]
      rcases hpost with hs1 | ⟨hs2, e, k, hk, herr, hne, hcode⟩ |
        ⟨hs0, hact2, sig, m2, loc2, F2, hF2, hok, hrel2, hfr2, htf2, hfuel2, hres2⟩ |
        ⟨hs0, hact2, m1, loc1, F_pre, F1, xs, f', calleeIdx, calleeFd, retPC, kNorm, hmn, vs, sm2,
         hFp, hF1, hgetCallee, hlookCallee, hrankCallee, hvlen, hretNe0, hretLt, hretM, hbr2,
         hrel2, hfr2, hfuel2, hgfp2, hgsp2, hgfn2, hgpc2, hsm2, hsm2Wf, hcap2, hfit2,
         hh0, hh1, hh2, hargs2, hspilled, hout2⟩
      · -- Case 1: gStatus = 1 (exhaustion)
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs1]
        rw [evalInstrs_cons, evalInstr_if_empty_true]
        simp [evalInstrs, stepInstrs, stepInstr, popN, hs1]
      · -- Case 2: gStatus = 2 (abort)
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs2]
        rw [evalInstrs_cons, evalInstr_if_empty_nz (hc := by decide)]
        have hret : evalInstrs mod oracle wasmFuel 0 [0, 0, 0, 0] [.ret] [] locs st2 = .ret [] st2 := by
          simp [evalInstrs, stepInstrs, stepInstr, popN]
        rw [hret]; dsimp only []
        refine ⟨rfl, Or.inr ⟨hs2, e, k, hk, ?_, hne, hcode⟩⟩
        rw [herr, unwindStack_error]
      · -- Case 3: gStatus = 0, gAction = 0 (frame returned!)
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs0]
        rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hact2]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, bne_self_eq_false, boolToI32_false]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        -- Read caller header at memStack[fp * 8]
        have hgfp2 : st2.globals[Lyt.gFP]? = some (.i64 fp) := by
          rw [htf2.trampGlobsEq Lyt.gFP (Nat.le_refl _) (by simp [WasmLayout.gFP, WasmLayout.totalGlobals])]
          exact hgfp1
        have hsm2 : st2.mems[Lyt.memStack]? = some sm := htf2.stackMemEq.trans hsm
        have hfpLtCap : fp.toNat < capWords := by omega
        obtain ⟨wl1, hwl1⟩ := hallLocs 1 (by omega)
        have hgl1 : locs[1]? = some (.i64 wl1) := by rw [Array.getElem?_eq_getElem (by omega), hwl1]
        let locs1 := locs.set 1 (.i64 (fp <<< 3)) (by omega)
        obtain ⟨wl2, hwl2⟩ := hallLocs 2 (by omega)
        have hgl2 : locs1[2]? = some (.i64 wl2) := by
          rw [Array.getElem?_set_ne (by omega) (by omega), Array.getElem?_eq_getElem (by omega), hwl2]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgfp2]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        rw [evalInstrs_cons, evalInstr_local_tee_i64 mod oracle wasmFuel 0 [0, 0, 0] [] locs st2 hgl1]
        dsimp only []
        cases callers with
        | nil =>
          -- Root frame returned: sentinel 0xFFFFFFFFFFFFFFFF -> br_if 1 exits block!
          obtain ⟨rfl, hsent⟩ := hstackRel
          have hrd0 : readU64LE sm.data (8 * ((0 : UInt64).toNat + 0)) = some 0xFFFFFFFFFFFFFFFF := by
            simpa using hsent
          rw [evalInstrs_cons, evalInstr_loadStackWord mod oracle wasmFuel 0 [0, 0, 0] Lyt [] locs1 st2 hsm2 hsmWf.2.1 hfpLtCap hrd0]
          dsimp only []
          rw [evalInstrs_cons, evalInstr_local_tee_i64 mod oracle wasmFuel 0 [0, 0, 0] [] locs1 st2 hgl2]
          dsimp only []
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, beq_self_eq_true, boolToI32_true]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, show ((1 : UInt32) != 0) = true by decide,
            ↓reduceIte, popN, List.length_nil]
          refine ⟨rfl, rfl, hs0, sig, m2, loc2, F2, hF2, ?_, hrel2, hfr1.trans hfr2, hfuel2, hres2⟩
          simp only [unwindStack]; exact hok
        | cons c rest =>
          -- Non-root frame returned: pop caller c and resume at c.retPC!
          obtain ⟨hgetC, hrankC, hlowC, hentC, hentRunC, hwfC, hfpLeC, hspEqC, hretNeC, hretLtC,
            hretMC, hh0C, hh1C, hh2C, hspilledC, hrestC⟩ := hstackRel
          have hcLt : c.fnIdx < p.length := (List.getElem?_eq_some_iff.mp hgetC).1
          have hc32 : c.fnIdx < 2 ^ 32 := by have := hp.nFnsEq; have := hp.nFnsLt; omega
          have hrd0 : readU64LE sm.data (8 * (fp.toNat + 0)) = some (UInt64.ofNat c.fnIdx) := by
            simpa [hspEqC] using hh0C
          have hrd1 : readU64LE sm.data (8 * (fp.toNat + 1)) = some (UInt64.ofNat c.retPC) := by
            simpa [hspEqC] using hh1C
          have hrd2 : readU64LE sm.data (8 * (fp.toNat + 2)) = some c.fp := by
            simpa [hspEqC] using hh2C
          let locs2 := locs1.set 2 (.i64 (UInt64.ofNat c.fnIdx)) (by simp [locs1, hlocsSz])
          rw [evalInstrs_cons, evalInstr_loadStackWord mod oracle wasmFuel 0 [0, 0, 0] Lyt [] locs1 st2 hsm2 hsmWf.2.1 hfpLtCap hrd0]
          dsimp only []
          rw [evalInstrs_cons, evalInstr_local_tee_i64 mod oracle wasmFuel 0 [0, 0, 0] [] locs1 st2 hgl2]
          dsimp only []
          have hlocs2Eq : locs1.set 2 (.i64 (UInt64.ofNat c.fnIdx)) (by simp [locs1, hlocsSz]) = locs2 := rfl
          rw [hlocs2Eq]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, u64_ne_sentinel_of_lt hc32, boolToI32_false]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          -- Set gCurFn := c.fnIdx, gCurPC := c.retPC, gSP := fp (= c.sp), gFP := c.fp
          have hcfnGe : Lyt.gFP ≤ Lyt.gCurFn := by simp [WasmLayout.gFP, WasmLayout.gCurFn]
          have hcpcGe : Lyt.gFP ≤ Lyt.gCurPC := by simp [WasmLayout.gFP, WasmLayout.gCurPC]
          have hspGe : Lyt.gFP ≤ Lyt.gSP := by simp [WasmLayout.gFP, WasmLayout.gSP]
          have hfpGe : Lyt.gFP ≤ Lyt.gFP := Nat.le_refl _
          have hcfnLt : Lyt.gCurFn < Lyt.totalGlobals := by simp [WasmLayout.gCurFn, WasmLayout.totalGlobals]
          have hcpcLt : Lyt.gCurPC < Lyt.totalGlobals := by simp [WasmLayout.gCurPC, WasmLayout.totalGlobals]
          have hspLt : Lyt.gSP < Lyt.totalGlobals := by simp [WasmLayout.gSP, WasmLayout.totalGlobals]
          have hfpLtG : Lyt.gFP < Lyt.totalGlobals := by simp [WasmLayout.gFP, WasmLayout.totalGlobals]
          obtain ⟨vcfn, hvcfn⟩ := hrel2.trampWf.trampGlobs Lyt.gCurFn hcfnGe hcfnLt
          have hltCfn := (Array.getElem?_eq_some_iff.mp hvcfn).1
          let st3 : Store := { st2 with globals := st2.globals.set Lyt.gCurFn (.i64 (UInt64.ofNat c.fnIdx)) hltCfn }
          have ⟨hrel3, hfr3⟩ := hrel2.setTrampGlob hm hcfnGe hltCfn (UInt64.ofNat c.fnIdx)
          obtain ⟨vcpc, hvcpc⟩ := hrel3.trampWf.trampGlobs Lyt.gCurPC hcpcGe hcpcLt
          have hltCpc := (Array.getElem?_eq_some_iff.mp hvcpc).1
          let st4 : Store := { st3 with globals := st3.globals.set Lyt.gCurPC (.i64 (UInt64.ofNat c.retPC)) hltCpc }
          have ⟨hrel4, hfr4⟩ := hrel3.setTrampGlob hm hcpcGe hltCpc (UInt64.ofNat c.retPC)
          obtain ⟨vsp, hvsp⟩ := hrel4.trampWf.trampGlobs Lyt.gSP hspGe hspLt
          have hltSp := (Array.getElem?_eq_some_iff.mp hvsp).1
          let st5 : Store := { st4 with globals := st4.globals.set Lyt.gSP (.i64 fp) hltSp }
          have ⟨hrel5, hfr5⟩ := hrel4.setTrampGlob hm hspGe hltSp fp
          obtain ⟨vfp, hvfp⟩ := hrel5.trampWf.trampGlobs Lyt.gFP hfpGe hfpLtG
          have hltFp := (Array.getElem?_eq_some_iff.mp hvfp).1
          let st6 : Store := { st5 with globals := st5.globals.set Lyt.gFP (.i64 c.fp) hltFp }
          have ⟨hrel6, hfr6⟩ := hrel5.setTrampGlob hm hfpGe hltFp c.fp
          have hgl2' : locs2[2]? = some (.i64 (UInt64.ofNat c.fnIdx)) := Array.getElem?_set_self _
          have hgl1' : locs2[1]? = some (.i64 (fp <<< 3)) := by
            rw [Array.getElem?_set_ne _ (by omega)]; exact Array.getElem?_set_self _
          have hgfp4 : st4.globals[Lyt.gFP]? = some (.i64 fp) := by
            simp only [st4, st3]
            rw [Array.getElem?_set_ne hltCpc (by simp [WasmLayout.gCurPC, WasmLayout.gFP]),
                Array.getElem?_set_ne hltCfn (by simp [WasmLayout.gCurFn, WasmLayout.gFP])]
            exact hgfp2
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgl2']
          rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wasmFuel 0 [0, 0, 0] [] locs2 st2 hcfnLt hvcfn]
          dsimp only []
          rw [show ({ st2 with globals := st2.globals.set Lyt.gCurFn (.i64 (UInt64.ofNat c.fnIdx)) hltCfn } : Store) = st3 from rfl]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgl1']
          rw [evalInstrs_cons, evalInstr_loadStackWord mod oracle wasmFuel 0 [0, 0, 0] Lyt [] locs2 st3 hsm2 hsmWf.2.1 hfpLtCap hrd1]
          dsimp only []
          rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wasmFuel 0 [0, 0, 0] [] locs2 st3 hcpcLt hvcpc]
          dsimp only []
          rw [show ({ st3 with globals := st3.globals.set Lyt.gCurPC (.i64 (UInt64.ofNat c.retPC)) hltCpc } : Store) = st4 from rfl]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgfp4]
          rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wasmFuel 0 [0, 0, 0] [] locs2 st4 hspLt hvsp]
          dsimp only []
          rw [show ({ st4 with globals := st4.globals.set Lyt.gSP (.i64 fp) hltSp } : Store) = st5 from rfl]
          rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgl1']
          rw [evalInstrs_cons, evalInstr_loadStackWord mod oracle wasmFuel 0 [0, 0, 0] Lyt [] locs2 st5 hsm2 hsmWf.2.1 hfpLtCap hrd2]
          dsimp only []
          rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wasmFuel 0 [0, 0, 0] [] locs2 st5 hfpLtG hvfp]
          dsimp only []
          rw [show ({ st5 with globals := st5.globals.set Lyt.gFP (.i64 c.fp) hltFp } : Store) = st6 from rfl]
          rw [evalInstrs_singleton]; simp only [evalInstr, stepInstr, List.getElem?_cons_zero, popN,
            List.length_nil, Nat.le_refl, ↓reduceIte, List.take_zero, List.drop_zero]
          -- Apply IH on caller c at c.retPC with rest!
          have hallLocs2 : ∀ i (hi : i < locs2.size), ∃ w, locs2[i] = .i64 w := by
            intro i hi
            have hi1 : i < locs1.size := by simpa [locs2] using hi
            have hi0 : i < locs.size := by simpa [locs1] using hi1
            by_cases h2 : i = 2
            · subst i; exact ⟨UInt64.ofNat c.fnIdx, by simp [locs2]⟩
            · have hstep2 : locs2[i]'hi = locs1[i]'hi1 :=
                Array.getElem_set_ne (by simp [locs1, hlocsSz]) hi1 (Ne.symm h2)
              rw [hstep2]
              by_cases h1 : i = 1
              · subst i; exact ⟨fp <<< 3, by simp [locs1]⟩
              · have hstep1 : locs1[i]'hi1 = locs[i]'hi0 :=
                  Array.getElem_set_ne (by omega) hi0 (Ne.symm h1)
                rw [hstep1]; exact hallLocs i hi0
          have hncC := directRank_cfg_nodeCount hp hgetC hrankC
          have hszLeC := lowerFnToCfg_size_le fnTree (progNLocals p) hp.directRank c.fd
          rw [hlowC] at hszLeC; dsimp only [] at hszLeC
          have hretPCNat : (UInt64.ofNat c.retPC).toNat = c.retPC := u64_ofNat_toNat_of_lt (by omega)
          have hretPCNe0 : UInt64.ofNat c.retPC ≠ 0 := by
            intro h; have := congrArg UInt64.toNat h; rw [hretPCNat] at this; exact hretNeC this
          have hfuel6 : st6.globals[Lyt.gFuel]? = some (.i64 F2) := by
            simp only [st6, st5, st4, st3]
            rw [Array.getElem?_set_ne hltFp (by simp [WasmLayout.gFP, WasmLayout.gFuel, WasmLayout.gSolLen]),
                Array.getElem?_set_ne hltSp (by simp [WasmLayout.gSP, WasmLayout.gFuel, WasmLayout.gSolLen]),
                Array.getElem?_set_ne hltCpc (by simp [WasmLayout.gCurPC, WasmLayout.gFuel, WasmLayout.gSolLen]),
                Array.getElem?_set_ne hltCfn (by simp [WasmLayout.gCurFn, WasmLayout.gFuel, WasmLayout.gSolLen])]
            exact hfuel2
          have hgsp6 : st6.globals[Lyt.gSP]? = some (.i64 c.sp) := by
            rw [hspEqC]; simp only [st6]
            rw [Array.getElem?_set_ne hltFp (by simp [WasmLayout.gFP, WasmLayout.gSP])]
            exact Array.getElem?_set_self hltSp
          have hgfn6 : st6.globals[Lyt.gCurFn]? = some (.i64 (UInt64.ofNat c.fnIdx)) := by
            simp only [st6, st5, st4]
            rw [Array.getElem?_set_ne hltFp (by simp [WasmLayout.gFP, WasmLayout.gCurFn]),
                Array.getElem?_set_ne hltSp (by simp [WasmLayout.gSP, WasmLayout.gCurFn]),
                Array.getElem?_set_ne hltCpc (by simp [WasmLayout.gCurPC, WasmLayout.gCurFn])]
            exact Array.getElem?_set_self hltCfn
          have hgpc6 : st6.globals[Lyt.gCurPC]? = some (.i64 (UInt64.ofNat c.retPC)) := by
            simp only [st6, st5]
            rw [Array.getElem?_set_ne hltFp (by simp [WasmLayout.gFP, WasmLayout.gCurPC]),
                Array.getElem?_set_ne hltSp (by simp [WasmLayout.gSP, WasmLayout.gCurPC])]
            exact Array.getElem?_set_self hltCpc
          have hres6 : ∀ i < Lyt.nres, st6.globals[Lyt.gRes i]? = some (.i64 (sig.retVal.getD i 0)) := by
            intro i hi; simp only [st6, st5, st4, st3]
            rw [Array.getElem?_set_ne hltFp (by simp [WasmLayout.gFP, WasmLayout.gRes, WasmLayout.gSolLen]; omega),
                Array.getElem?_set_ne hltSp (by simp [WasmLayout.gSP, WasmLayout.gRes, WasmLayout.gSolLen]; omega),
                Array.getElem?_set_ne hltCpc (by simp [WasmLayout.gCurPC, WasmLayout.gRes, WasmLayout.gSolLen]; omega),
                Array.getElem?_set_ne hltCfn (by simp [WasmLayout.gCurFn, WasmLayout.gRes, WasmLayout.gSolLen]; omega)]
            exact hres2 i hi
          have hrec := evalLoop_trampoline hp oracle wasmFuel rest c.fnIdx c.f c.fd
            c.entryPC c.blocks c.meaning c.retPC sig.retVal m2 c.loc locs2 sm st6 c.fp c.sp
            (UInt64.ofNat c.retPC) F2
            hgetC hrankC hlowC hentC hentRunC hwfC hrel6 (by simp [locs2, locs1, hlocsSz]) hallLocs2
            hfuel6 (Array.getElem?_set_self hltFp) hgsp6 hgfn6 hgpc6 hsm2 hsmWf
            hfpLeC (by rw [hspEqC]; omega) (by rw [hspEqC]; omega) hrestC
            (Or.inr ⟨hretPCNe0, hretPCNat.symm, hretLtC, hspilledC, ⟨c.xs, c.kSem, c.kMono, hretMC⟩, hres6⟩)
          have hlft : ∀ rFinal, rFinal ≠ .error .outOfFuel →
              unwindStack (F2.toNat + 1) rest (evalMeaning (F2.toNat + 1) (c.meaning c.retPC) sig.retVal ⟨m2, c.loc⟩) = rFinal →
              unwindStack (F.toNat + 1) (c :: rest) (evalMeaning (F.toNat + 1) (meaning startPC) rs ⟨m, loc⟩) = rFinal := by
            intro rFinal hne hfin
            rw [hok]; simp only [unwindStack]
            simp only [evalMeaning, hretMC] at hfin
            let r1 := c.kSem (F2.toNat + 1) (L.St.setLocs ⟨m2, c.loc⟩ c.xs sig.retVal)
            have hr1Ne : r1 ≠ .error .outOfFuel := by
              intro hbad
              change unwindStack (F2.toNat + 1) rest r1 = rFinal at hfin
              rw [hbad, unwindStack_error] at hfin; exact hne hfin.symm
            rw [c.kMono (by omega : F2.toNat + 1 ≤ F.toNat + 1 + 1) _ r1 rfl hr1Ne]
            exact unwindStack_mono rest (by omega) r1 rFinal hfin hne
          cases hlp2 : evalLoop mod oracle wasmFuel .empty (trampolineLoopBody Lyt) 0 [0, 0] locs2 st6 with
          | exhausted => trivial
          | trap => trivial
          | normal _ _ _ => rw [hlp2] at hrec; exact hrec
          | br d vals _ st' =>
            rw [hlp2] at hrec
            obtain ⟨rfl, rfl, hs0', sig', m', loc', F', hF', hunw', hrel', hfr', hfuel', hres'⟩ := hrec
            exact ⟨rfl, rfl, hs0', sig', m', loc', F', Nat.le_trans hF' hF2,
              hlft _ (by simp) hunw', hrel',
              hfr1.trans (hfr2.trans (hfr3.trans (hfr4.trans (hfr5.trans (hfr6.trans hfr'))))),
              hfuel', hres'⟩
          | ret vals st' =>
            rw [hlp2] at hrec
            obtain ⟨rfl, hs1' | ⟨hs2', e', k', hk', hunw', hne', hcode'⟩⟩ := hrec
            · exact ⟨rfl, Or.inl hs1'⟩
            · exact ⟨rfl, Or.inr ⟨hs2', e', k', hk',
                hlft (.error e') (by intro h; cases h; exact hne' rfl) hunw', hne', hcode'⟩⟩
      · -- Case 4: gStatus = 0, gAction = 1 (frame suspended on child call!)
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs0]
        rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hact2]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, show ((1 : UInt64) != 0) = true by decide, boolToI32_true]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, show ((1 : UInt32) != 0) = true by decide,
          ↓reduceIte, List.getElem?_cons_zero, popN, List.length_nil, Nat.le_refl, List.take_zero, List.drop_zero]
        -- Lower child calleeFd and build caller frame c
        have hcalleeMem : (f', calleeFd) ∈ p := List.mem_of_getElem? hgetCallee
        have hcalleeWf := hp.allFns f' calleeFd hcalleeMem
        simp only [fnWf, Bool.and_eq_true] at hcalleeWf
        obtain ⟨meaningChild, hchildEntLt, ⟨semChild, hmChild, hchildEntM, hchildSemEq⟩, hchildCfgWf⟩ :=
          lowerFnToCfg_spec hp.treeEq hp.directRank hcalleeWf.2
        let resChild := lowerFnToCfg fnTree (progNLocals p) hp.directRank calleeFd
        let c : LogicalCaller :=
          { fnIdx := curIdx, f := curF, fd := curFd, fp := fp, sp := sp,
            retPC := retPC, loc := loc1, xs := xs, kSem := kNorm, kMono := hmn,
            entryPC := entryPC, blocks := blocks, meaning := meaning }
        have hstackChild : StackFramesRel tab fnTree p hp.directRank sm2 (c :: callers) sp :=
          ⟨hgetP, hrank0, hlower, hentryLt, hentryRun, hcfgWf, hfpLe, rfl, hretNe0, hretLt, hretM,
           hh0, hh1, hh2, hspilled, hstackRel.of_words_lt_eq hout2⟩
        have hspNewNat : (sp + UInt64.ofNat (3 + calleeFd.nlocals)).toNat = sp.toNat + 3 + calleeFd.nlocals := by
          have := u64_add_ofNat_toNat (a := sp) (b := 3 + calleeFd.nlocals) (by have : capWords = 2 ^ 31 := rfl; omega)
          omega
        have hrec := evalLoop_trampoline hp oracle wasmFuel (c :: callers) calleeIdx f' calleeFd
          resChild.1 resChild.2 meaningChild resChild.1 [] m1 (L.Locals.init vs) locs sm2 st2
          sp (sp + UInt64.ofNat (3 + calleeFd.nlocals)) 0 F1
          hgetCallee hrankCallee rfl hchildEntLt ⟨semChild, hmChild, hchildEntM⟩ hchildCfgWf
          hrel2 hlocsSz hallLocs hfuel2 hgfp2 hgsp2 hgfn2 hgpc2 hsm2 hsm2Wf
          (by omega) (by omega) (by omega) hstackChild
          (Or.inl ⟨rfl, rfl, vs, hvlen, rfl, hargs2⟩)
        have hlft : ∀ rFinal, rFinal ≠ .error .outOfFuel →
            unwindStack (F1.toNat + 1) (c :: callers)
              (evalMeaning (F1.toNat + 1) (meaningChild resChild.1) [] ⟨m1, L.Locals.init vs⟩) = rFinal →
            unwindStack (F.toNat + 1) callers (evalMeaning (F.toNat + 1) (meaning startPC) rs ⟨m, loc⟩) = rFinal := by
          intro rFinal hne hfin
          dsimp only [resChild] at hfin
          simp only [evalMeaning, hchildEntM, hchildSemEq, hF1] at hfin
          let rCall : Except L.Err (L.Sig × L.St) :=
            match (L.exec p F_pre.toNat calleeFd.body).run ⟨m1, L.Locals.init vs⟩ with
            | .error e => .error e
            | .ok (sig, st2) => kNorm (F_pre.toNat + 1) (L.St.setLocs ⟨st2.mem, loc1⟩ xs sig.retVal)
          have hunwEq : unwindStack (F_pre.toNat + 1) callers rCall = rFinal := by
            cases hch : (L.exec p F_pre.toNat calleeFd.body).run ⟨m1, L.Locals.init vs⟩ with
            | error e =>
              rw [hch] at hfin; simp only [unwindStack] at hfin
              simp only [rCall, hch, unwindStack_error]; exact hfin
            | ok p1 =>
              obtain ⟨sig, st2⟩ := p1
              rw [hch] at hfin; simp only [unwindStack, c] at hfin
              simp only [rCall, hch]; exact hfin
          have hrCallNe : rCall ≠ .error .outOfFuel := by
            intro hbad; rw [hbad, unwindStack_error] at hunwEq; exact hne hunwEq.symm
          have heqStart := hbr2 rCall hrCallNe rfl
          rw [heqStart]
          exact unwindStack_mono callers (by omega : F_pre.toNat + 1 ≤ F.toNat + 1) rCall rFinal hunwEq hne
        cases hlp2 : evalLoop mod oracle wasmFuel .empty (trampolineLoopBody Lyt) 0 [0, 0] locs st2 with
        | exhausted => trivial
        | trap => trivial
        | normal _ _ _ => rw [hlp2] at hrec; exact hrec
        | br d vals _ st' =>
          rw [hlp2] at hrec
          obtain ⟨rfl, rfl, hs0', sig', m', loc', F', hF', hunw', hrel', hfr', hfuel', hres'⟩ := hrec
          exact ⟨rfl, rfl, hs0', sig', m', loc', F', by omega,
            hlft _ (by simp) hunw', hrel', hfr1.trans (hfr2.trans hfr'), hfuel', hres'⟩
        | ret vals st' =>
          rw [hlp2] at hrec
          obtain ⟨rfl, hs1' | ⟨hs2', e', k', hk', hunw', hne', hcode'⟩⟩ := hrec
          · exact ⟨rfl, Or.inl hs1'⟩
          · exact ⟨rfl, Or.inr ⟨hs2', e', k', hk',
              hlft (.error e') (by intro h; cases h; exact hne' rfl) hunw', hne', hcode'⟩⟩

/-- Top-level soundness of `fnTrampoline (entryIdx : i64) -> ()` for ANY 0-parameter L entry
    function (whether compiled directly or iteratively via CFG) over ALL fuels and `GrowOracle`s. -/
theorem evalCall_fnTrampoline {tab : L.Tab} {Lyt : WasmLayout} {fnTree : L.NTree}
    {p : L.Prog} {mod : Module} {frozenRO : Bool}
    (hp : ProgModWf tab Lyt fnTree p mod) (oracle : GrowOracle) (wasmFuel : Nat)
    {entryIdx : Nat} {entryFn : L.FnName} {entryFd : L.FunDecl}
    (hget : p[entryIdx]? = some (entryFn, entryFd))
    (hlook : p.lookup entryFn = some entryFd)
    (hnp : entryFd.nparams = 0)
    {m : L.Mem} {st : Store} {F : L.Word}
    (hrel : MemRel tab Lyt frozenRO m st)
    (hfuel : st.globals[Lyt.gFuel]? = some (.i64 F)) :
    evalCall mod oracle wasmFuel Lyt.fnTrampoline [.i64 (UInt64.ofNat entryIdx)] st = .exhausted ∨
    evalCall mod oracle wasmFuel Lyt.fnTrampoline [.i64 (UInt64.ofNat entryIdx)] st = .trap ∨
    ∃ st',
      evalCall mod oracle wasmFuel Lyt.fnTrampoline [.i64 (UInt64.ofNat entryIdx)] st = .ok [] st' ∧
      (st'.globals[Lyt.gStatus]? = some (.i32 1) ∨
       (st'.globals[Lyt.gStatus]? = some (.i32 2) ∧
        ∃ e k,
          st'.globals[Lyt.gErrcode]? = some (.i64 k) ∧
          L.run p (F.toNat + 1) entryFn [] m = .error e ∧
          e ≠ .outOfFuel ∧ e.code = k) ∨
       (st'.globals[Lyt.gStatus]? = some (.i32 0) ∧
        ∃ rs m' F',
          F'.toNat ≤ F.toNat ∧
          L.run p (F.toNat + 1) entryFn [] m = .ok (rs, m') ∧
          MemRel tab Lyt frozenRO m' st' ∧
          LFrame tab Lyt frozenRO m m' st st' ∧
          st'.globals[Lyt.gFuel]? = some (.i64 F') ∧
          (∀ i < Lyt.nres, st'.globals[Lyt.gRes i]? = some (.i64 (rs.getD i 0))))) := by
  cases wasmFuel with
  | zero => exact Or.inl rfl
  | succ wf' =>
    have hm := hp.toModuleWfFor
    have hmax1 : 1 ≤ Lyt.maxParams := by have := hm.maxParamsGe; omega
    have hidxLt : entryIdx < p.length := (List.getElem?_eq_some_iff.mp hget).1
    have hidx32 : entryIdx < 2 ^ 32 := by have := hp.nFnsEq; have := hp.nFnsLt; omega
    have hmemP : (entryFn, entryFd) ∈ p := List.mem_of_getElem? hget
    have hnlMax : entryFd.nlocals ≤ Lyt.maxLocals := hp.maxLocalsGeFn entryFn entryFd hmemP
    have hrootCap : 3 + Lyt.maxLocals ≤ capWords := hp.maxLocalsLe
    have hcapW : capWords = 2 ^ 31 := rfl
    let locs0 : Array Val := #[.i64 (UInt64.ofNat entryIdx), .i64 0, .i64 0]
    have hcallUnf : evalCall mod oracle (wf' + 1) Lyt.fnTrampoline [.i64 (UInt64.ofNat entryIdx)] st =
        match evalInstrs mod oracle wf' 0 [0] Lyt.mkFnTrampoline.body [] locs0 st with
        | .normal [] _ st' => .ok [] st'
        | .normal (_ :: _) _ _ => .trap
        | .br 0 [] _ st' => .ok [] st'
        | .br 0 (_ :: _) _ _ => .trap
        | .br (_ + 1) _ _ _ => .trap
        | .ret [] st' => .ok [] st'
        | .ret (_ :: _) _ => .trap
        | .trap => .trap
        | .exhausted => .exhausted := by
      have htyT : Lyt.mkFnTrampoline.typeIdx = Lyt.tyVoid 1 := rfl
      have hflT : Lyt.mkFnTrampoline.flatLocals.map ValType.defaultVal = [.i64 0, .i64 0] := rfl
      simp only [evalCall, mod_fnTrampoline hm, hm.typesEq, htyT,
        typeSection_tyVoid Lyt hmax1, List.replicate_one, valsMatchTypes,
        Val.ty, beq_self_eq_true, Bool.and_self, ↓reduceIte, hflT,
        List.cons_append, List.nil_append, List.length_nil]
      change (match evalInstrs mod oracle wf' 0 [0] Lyt.mkFnTrampoline.body [] locs0 st with
          | .normal stk _ st' =>
            if stk.length == 0 && valsMatchTypes stk.reverse [] then CallResult.ok stk.reverse st' else CallResult.trap
          | .br 0 stk _ st' =>
            if stk.length == 0 && valsMatchTypes stk.reverse [] then CallResult.ok stk.reverse st' else CallResult.trap
          | .br (_ + 1) _ _ _ => CallResult.trap
          | .ret vals st' =>
            if vals.length == 0 && valsMatchTypes vals.reverse [] then CallResult.ok vals.reverse st' else CallResult.trap
          | .trap => CallResult.trap
          | .exhausted => CallResult.exhausted) = _
      generalize evalInstrs mod oracle wf' 0 [0] Lyt.mkFnTrampoline.body [] locs0 st = out
      cases out with
      | normal stk' _ _ => cases stk' <;> rfl
      | br d vals _ _ => cases d with | zero => cases vals <;> rfl | succ _ => rfl
      | ret vals _ => cases vals <;> rfl
      | trap => rfl
      | exhausted => rfl
    rw [hcallUnf]
    -- Step 1: grow memStack to 3 + Lyt.maxLocals words
    have hbodySplit : Lyt.mkFnTrampoline.body =
        [.i64_const (UInt64.ofNat (3 + Lyt.maxLocals)), .call Lyt.fnStackGrow,
         .global_get Lyt.gStatus, .if_ .empty [.ret] [],
         .i64_const 0, .i64_const 0xFFFFFFFFFFFFFFFF,
         .i64_store { align := 3, memIdx := Lyt.memStack, offset := 0 },
         .i64_const 0, .i64_const 0,
         .i64_store { align := 3, memIdx := Lyt.memStack, offset := 8 },
         .i64_const 0, .i64_const 0,
         .i64_store { align := 3, memIdx := Lyt.memStack, offset := 16 },
         .i64_const 0, .global_set Lyt.gFP,
         .i64_const (UInt64.ofNat (3 + Lyt.maxLocals)), .global_set Lyt.gSP,
         .local_get 0, .global_set Lyt.gCurFn,
         .i64_const 0, .global_set Lyt.gCurPC,
         .block .empty [.loop .empty (trampolineLoopBody Lyt)]] := rfl
    rw [hbodySplit]
    rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
    have hcallGrow : evalInstr mod oracle wf' 0 [0] (.call Lyt.fnStackGrow)
        [.i64 (UInt64.ofNat (3 + Lyt.maxLocals))] locs0 st =
        match evalCall mod oracle wf' Lyt.fnStackGrow [.i64 (UInt64.ofNat (3 + Lyt.maxLocals))] st with
        | .ok res st' => .normal res.reverse locs0 st'
        | .trap => .trap
        | .exhausted => .exhausted := by
      simp only [evalInstr, stepInstr, mod_fnStackGrow hm, hm.typesEq, WasmLayout.mkFnStackGrow,
        typeSection_tyVoid Lyt hmax1]
      simp [popN, valsMatchTypes, Val.ty]; rfl
    rw [evalInstrs_cons, hcallGrow]
    rcases evalCall_fnStackGrow hm hrel hp.frozenWLt oracle wf' (UInt64.ofNat (3 + Lyt.maxLocals)) with
      hex | ⟨st1, hgrowOk, hs1 | ⟨hgl1, hrel1, hfr1, _, _, sm1, _, hsm1, _, hrootFit, _⟩⟩
    · rw [hex]; exact Or.inl rfl
    · rw [hgrowOk]; simp only [List.reverse_nil]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs1]
      rw [evalInstrs_cons, evalInstr_if_empty_true]
      simp [evalInstrs, stepInstrs, stepInstr, popN, hs1]
    · rw [hgrowOk]; simp only [List.reverse_nil]
      have hstat1 := hrel1.statusVal
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hstat1]
      rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
      obtain ⟨sm1', hsm1', hsm1Wf⟩ := hrel1.trampWf.stackMem
      rw [hsm1] at hsm1'; cases hsm1'
      have hrootNat : (UInt64.ofNat (3 + Lyt.maxLocals)).toNat = 3 + Lyt.maxLocals :=
        u64_ofNat_toNat_of_lt (by omega)
      rw [hrootNat] at hrootFit
      have h0lt : (0 : UInt64).toNat < capWords := by simp [capWords]
      have h0shl : ((0 : UInt64) <<< 3) = 0 := by decide
      -- Step 2: store root sentinel (0xFFFFFFFFFFFFFFFF, 0, 0) at memStack[0..2]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      obtain ⟨sm2, st2, hst2, hrel2, hfr2, hgl2, _, hsm2, hsm2Wf, hpg2, hrd2, _⟩ :=
        evalInstr_storeStackWord hm hrel1 hp.frozenWLt oracle wf' 0 [0] (offWords := 0)
          (fp := 0) (v := 0xFFFFFFFFFFFFFFFF) [] locs0 hsm1 hsm1Wf h0lt (by simp; omega)
      rw [h0shl] at hst2; change evalInstr mod oracle wf' 0 [0]
        (.i64_store { align := 3, memIdx := Lyt.memStack, offset := 0 })
        [.i64 0xFFFFFFFFFFFFFFFF, .i64 0] locs0 st1 = _ at hst2
      rw [evalInstrs_cons, hst2]; dsimp only []
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      obtain ⟨sm3, st3, hst3, hrel3, hfr3, hgl3, _, hsm3, hsm3Wf, hpg3, _, hout3⟩ :=
        evalInstr_storeStackWord hm hrel2 hp.frozenWLt oracle wf' 0 [0] (offWords := 1)
          (fp := 0) (v := 0) [] locs0 hsm2 hsm2Wf h0lt (by simp; omega)
      rw [h0shl] at hst3; change evalInstr mod oracle wf' 0 [0]
        (.i64_store { align := 3, memIdx := Lyt.memStack, offset := 8 })
        [.i64 0, .i64 0] locs0 st2 = _ at hst3
      rw [evalInstrs_cons, hst3]; dsimp only []
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      obtain ⟨sm4, st4, hst4, hrel4, hfr4, hgl4, _, hsm4, hsm4Wf, hpg4, _, hout4⟩ :=
        evalInstr_storeStackWord hm hrel3 hp.frozenWLt oracle wf' 0 [0] (offWords := 2)
          (fp := 0) (v := 0) [] locs0 hsm3 hsm3Wf h0lt (by simp; omega)
      rw [h0shl] at hst4; change evalInstr mod oracle wf' 0 [0]
        (.i64_store { align := 3, memIdx := Lyt.memStack, offset := 16 })
        [.i64 0, .i64 0] locs0 st3 = _ at hst4
      rw [evalInstrs_cons, hst4]; dsimp only []
      have hsent4 : readU64LE sm4.data 0 = some 0xFFFFFFFFFFFFFFFF := by
        have h0 := (hout4 0 (by simp)).trans ((hout3 0 (by simp)).trans hrd2)
        simpa using h0
      -- Step 3: initialize gFP := 0, gSP := 3 + maxLocals, gCurFn := entryIdx, gCurPC := 0
      have hfpGe : Lyt.gFP ≤ Lyt.gFP := Nat.le_refl _
      have hspGe : Lyt.gFP ≤ Lyt.gSP := by simp [WasmLayout.gFP, WasmLayout.gSP]
      have hcfnGe : Lyt.gFP ≤ Lyt.gCurFn := by simp [WasmLayout.gFP, WasmLayout.gCurFn]
      have hcpcGe : Lyt.gFP ≤ Lyt.gCurPC := by simp [WasmLayout.gFP, WasmLayout.gCurPC]
      have hfpLtG : Lyt.gFP < Lyt.totalGlobals := by simp [WasmLayout.gFP, WasmLayout.totalGlobals]
      have hspLtG : Lyt.gSP < Lyt.totalGlobals := by simp [WasmLayout.gSP, WasmLayout.totalGlobals]
      have hcfnLt : Lyt.gCurFn < Lyt.totalGlobals := by simp [WasmLayout.gCurFn, WasmLayout.totalGlobals]
      have hcpcLt : Lyt.gCurPC < Lyt.totalGlobals := by simp [WasmLayout.gCurPC, WasmLayout.totalGlobals]
      obtain ⟨vfp, hvfp⟩ := hrel4.trampWf.trampGlobs Lyt.gFP hfpGe hfpLtG
      have hltFp := (Array.getElem?_eq_some_iff.mp hvfp).1
      let st5 : Store := { st4 with globals := st4.globals.set Lyt.gFP (.i64 0) hltFp }
      have ⟨hrel5, hfr5⟩ := hrel4.setTrampGlob hm hfpGe hltFp 0
      obtain ⟨vsp, hvsp⟩ := hrel5.trampWf.trampGlobs Lyt.gSP hspGe hspLtG
      have hltSp := (Array.getElem?_eq_some_iff.mp hvsp).1
      let st6 : Store := { st5 with globals := st5.globals.set Lyt.gSP (.i64 (UInt64.ofNat (3 + Lyt.maxLocals))) hltSp }
      have ⟨hrel6, hfr6⟩ := hrel5.setTrampGlob hm hspGe hltSp (UInt64.ofNat (3 + Lyt.maxLocals))
      obtain ⟨vcfn, hvcfn⟩ := hrel6.trampWf.trampGlobs Lyt.gCurFn hcfnGe hcfnLt
      have hltCfn := (Array.getElem?_eq_some_iff.mp hvcfn).1
      let st7 : Store := { st6 with globals := st6.globals.set Lyt.gCurFn (.i64 (UInt64.ofNat entryIdx)) hltCfn }
      have ⟨hrel7, hfr7⟩ := hrel6.setTrampGlob hm hcfnGe hltCfn (UInt64.ofNat entryIdx)
      obtain ⟨vcpc, hvcpc⟩ := hrel7.trampWf.trampGlobs Lyt.gCurPC hcpcGe hcpcLt
      have hltCpc := (Array.getElem?_eq_some_iff.mp hvcpc).1
      let st8 : Store := { st7 with globals := st7.globals.set Lyt.gCurPC (.i64 0) hltCpc }
      have ⟨hrel8, hfr8⟩ := hrel7.setTrampGlob hm hcpcGe hltCpc 0
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wf' 0 [0] [] locs0 st4 hfpLtG hvfp]
      dsimp only []
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wf' 0 [0] [] locs0 st5 hspLtG hvsp]
      dsimp only []
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, locs0, toArray_getElem?_zero]
      rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wf' 0 [0] [] locs0 st6 hcfnLt hvcfn]
      dsimp only []
      rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
      rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wf' 0 [0] [] locs0 st7 hcpcLt hvcpc]
      dsimp only []
      have hfrPre : LFrame tab Lyt frozenRO m m st st8 :=
        hfr1.trans (hfr2.trans (hfr3.trans (hfr4.trans (hfr5.trans (hfr6.trans (hfr7.trans hfr8))))))
      have hfuel8 : st8.globals[Lyt.gFuel]? = some (.i64 F) := by
        simp only [st8, st7, st6, st5]
        rw [Array.getElem?_set_ne hltCpc (by simp [WasmLayout.gCurPC, WasmLayout.gFuel, WasmLayout.gSolLen]),
            Array.getElem?_set_ne hltCfn (by simp [WasmLayout.gCurFn, WasmLayout.gFuel, WasmLayout.gSolLen]),
            Array.getElem?_set_ne hltSp (by simp [WasmLayout.gSP, WasmLayout.gFuel, WasmLayout.gSolLen]),
            Array.getElem?_set_ne hltFp (by simp [WasmLayout.gFP, WasmLayout.gFuel, WasmLayout.gSolLen]),
            hgl4, hgl3, hgl2, hgl1]
        exact hfuel
      have hgfp8 : st8.globals[Lyt.gFP]? = some (.i64 0) := by
        simp only [st8, st7, st6]
        rw [Array.getElem?_set_ne hltCpc (by simp [WasmLayout.gCurPC, WasmLayout.gFP]),
            Array.getElem?_set_ne hltCfn (by simp [WasmLayout.gCurFn, WasmLayout.gFP]),
            Array.getElem?_set_ne hltSp (by simp [WasmLayout.gSP, WasmLayout.gFP])]
        exact Array.getElem?_set_self hltFp
      have hgsp8 : st8.globals[Lyt.gSP]? = some (.i64 (UInt64.ofNat (3 + Lyt.maxLocals))) := by
        simp only [st8, st7]
        rw [Array.getElem?_set_ne hltCpc (by simp [WasmLayout.gCurPC, WasmLayout.gSP]),
            Array.getElem?_set_ne hltCfn (by simp [WasmLayout.gCurFn, WasmLayout.gSP])]
        exact Array.getElem?_set_self hltSp
      have hgfn8 : st8.globals[Lyt.gCurFn]? = some (.i64 (UInt64.ofNat entryIdx)) := by
        simp only [st8]
        rw [Array.getElem?_set_ne hltCpc (by simp [WasmLayout.gCurPC, WasmLayout.gCurFn])]
        exact Array.getElem?_set_self hltCfn
      have hgpc8 : st8.globals[Lyt.gCurPC]? = some (.i64 0) := Array.getElem?_set_self hltCpc
      -- Step 4: enter block { loop { trampolineLoopBody } }
      rw [evalInstrs_singleton, evalInstr_block_empty, evalInstrs_singleton]
      -- Case split on whether entryIdx is direct (rank > 0) or iterative CFG (rank = 0)
      by_cases hdir : 0 < hp.directRank.getD entryIdx 0
      · -- Direct entry function: 1 iteration of trampoline loop
        rw [evalInstr_loop_empty]
        have hactGe : Lyt.gFP ≤ Lyt.gAction := by simp [WasmLayout.gFP, WasmLayout.gAction]
        have hactLt : Lyt.gAction < Lyt.totalGlobals := by simp [WasmLayout.gAction, WasmLayout.totalGlobals]
        obtain ⟨vact, hvact⟩ := hrel8.trampWf.trampGlobs Lyt.gAction hactGe hactLt
        have hltAct := (Array.getElem?_eq_some_iff.mp hvact).1
        let st9 : Store := { st8 with globals := st8.globals.set Lyt.gAction (.i64 0) hltAct }
        have ⟨hrel9, hfr9⟩ := hrel8.setTrampGlob hm hactGe hltAct 0
        have hfuel9 : st9.globals[Lyt.gFuel]? = some (.i64 F) := by
          rw [Array.getElem?_set_ne hltAct (by simp [WasmLayout.gAction, WasmLayout.gFuel, WasmLayout.gSolLen])]; exact hfuel8
        have hgfn9 : st9.globals[Lyt.gCurFn]? = some (.i64 (UInt64.ofNat entryIdx)) := by
          rw [Array.getElem?_set_ne hltAct (by simp [WasmLayout.gAction, WasmLayout.gCurFn])]; exact hgfn8
        have hgfp9 : st9.globals[Lyt.gFP]? = some (.i64 0) := by
          rw [Array.getElem?_set_ne hltAct (by simp [WasmLayout.gAction, WasmLayout.gFP])]; exact hgfp8
        have hact9 : st9.globals[Lyt.gAction]? = some (.i64 0) := Array.getElem?_set_self hltAct
        unfold trampolineLoopBody
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        rw [evalInstrs_cons, evalInstr_global_set_i64 hm oracle wf' 0 [0, 0, 0] [] locs0 st8 hactLt hvact]
        dsimp only []
        have hst9Eq : ({ st8 with globals := st8.globals.set Lyt.gAction (.i64 0) hltAct } : Store) = st9 := rfl
        rw [hst9Eq]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgfn9]
        rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
        have htbl0 : st9.tables[0]? = some (((List.range Lyt.nFns).map (fun i => some (Lyt.fnOfL i))).toArray) := by
          rw [hrel9.trampWf.tablesEq]; rfl
        have htblElem : (((List.range Lyt.nFns).map (fun i => some (Lyt.fnOfL i))).toArray)[(UInt64.ofNat entryIdx).toUInt32.toNat]? =
            some (some (Lyt.fnOfL entryIdx)) := by
          rw [u64_toUInt32_ofNat_of_lt hidx32]
          have hltN : entryIdx < Lyt.nFns := by rw [hp.nFnsEq]; exact hidxLt
          simp [hltN]
        have hcty : (compileFn tab Lyt fnTree entryFd).typeIdx = Lyt.tyVoid 0 := by simp [compileFn, hnp]
        have hcallInd : evalInstr mod oracle wf' 0 [0, 0, 0]
            (.call_indirect (Lyt.tyVoid 0) 0) [.i32 (UInt64.ofNat entryIdx).toUInt32] locs0 st9 =
            match evalCall mod oracle wf' (Lyt.fnOfL entryIdx) [] st9 with
            | .ok res st' => .normal res.reverse locs0 st'
            | .trap => .trap
            | .exhausted => .exhausted := by
          simp only [evalInstr, stepInstr, hm.typesEq, typeSection_tyVoid Lyt (Nat.zero_le _),
            htbl0, htblElem, mod_fnOfL_direct hp hget hdir, hcty, beq_self_eq_true, ↓reduceIte,
            popN, List.length_nil, Nat.le_refl, List.take_zero, List.drop_zero,
            List.reverse_nil, List.replicate_zero, valsMatchTypes, List.append_nil]; rfl
        rw [evalInstrs_cons, hcallInd]
        have htfCall := evalCall_direct_trampFrame hp oracle wf' hidxLt hdir [] st9
        rcases evalCall_compileFn hp oracle wf' hget hlook hdir [] (by simp [hnp]) hrel9 hfuel9 with
          hex | htr | ⟨st10, hok10, hpost10⟩
        · simp only [List.map_nil] at hex; rw [hex]; exact Or.inl rfl
        · simp only [List.map_nil] at htr; rw [htr]; exact Or.inr (Or.inl rfl)
        · simp only [List.map_nil] at hok10
          rw [hok10] at htfCall ⊢
          simp only [List.reverse_nil]
          have htf10 : TrampFrame Lyt st9 st10 := TrampFrame.of_memGlobEq htfCall
          rcases hpost10 with hs1 | ⟨hs2, e, k, _, hk, hrun, hne, hcode, _⟩ |
            ⟨hs0, rs, m', F', hF', hrun, hrel', hfr', hfuel', hres'⟩
          · rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs1]
            rw [evalInstrs_cons, evalInstr_if_empty_true]
            simp [evalInstrs, stepInstrs, stepInstr, popN, hs1]
          · rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs2]
            rw [evalInstrs_cons, evalInstr_if_empty_nz (hc := by decide)]
            have hret : evalInstrs mod oracle wf' 0 [0, 0, 0, 0] [.ret] [] locs0 st10 = .ret [] st10 := by
              simp [evalInstrs, stepInstrs, stepInstr, popN]
            rw [hret]; dsimp only []
            exact Or.inr (Or.inr ⟨st10, rfl, Or.inr (Or.inl ⟨hs2, e, k, hk, hrun, hne, hcode⟩)⟩)
          · have hact10 : st10.globals[Lyt.gAction]? = some (.i64 0) := by
              rw [htf10.trampGlobsEq Lyt.gAction hactGe hactLt]; exact hact9
            have hgfp10 : st10.globals[Lyt.gFP]? = some (.i64 0) := by
              rw [htf10.trampGlobsEq Lyt.gFP hfpGe hfpLtG]; exact hgfp9
            have hsm10 : st10.mems[Lyt.memStack]? = some sm4 := htf10.stackMemEq.trans hsm4
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hs0]
            rw [evalInstrs_cons, evalInstr_if_empty_false, evalInstrs_nil]; dsimp only []
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hact10]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, bne_self_eq_false, boolToI32_false]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, hgfp10]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
            have hgl1 : locs0[1]? = some (.i64 0) := rfl
            rw [evalInstrs_cons, evalInstr_local_tee_i64 mod oracle wf' 0 [0, 0, 0] [] locs0 st10 hgl1]
            dsimp only []
            have hrd0 : readU64LE sm4.data (8 * ((0 : UInt64).toNat + 0)) = some 0xFFFFFFFFFFFFFFFF := by
              simpa using hsent4
            have hld0 := evalInstr_loadStackWord mod oracle wf' 0 [0, 0, 0] Lyt []
              (locs0.set 1 (.i64 ((0 : UInt64) <<< 3)) (by simp [locs0])) st10 hsm10 hsm4Wf.2.1 h0lt hrd0
            change evalInstr mod oracle wf' 0 [0, 0, 0]
              (.i64_load { align := 3, memIdx := Lyt.memStack, offset := 0 })
              [.i64 ((0 : UInt64) <<< 3)] _ st10 = _ at hld0
            rw [evalInstrs_cons, hld0]
            dsimp only []
            have hgl2 : (locs0.set 1 (.i64 ((0 : UInt64) <<< 3)) (by simp [locs0]))[2]? = some (.i64 0) := rfl
            rw [evalInstrs_cons, evalInstr_local_tee_i64 mod oracle wf' 0 [0, 0, 0] [] _ st10 hgl2]
            dsimp only []
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, beq_self_eq_true, boolToI32_true]
            rw [evalInstrs_cons]; simp only [evalInstr, stepInstr, show ((1 : UInt32) != 0) = true by decide,
              ↓reduceIte, popN, List.length_nil]
            exact Or.inr (Or.inr ⟨st10, rfl, Or.inr (Or.inr ⟨hs0, rs, m', F', hF', hrun, hrel',
              hfrPre.trans (hfr9.trans hfr'), hfuel', hres'⟩)⟩)
      · -- Iterative CFG entry function: enter evalLoop_trampoline with callers = []
        have hlpDef : evalInstr mod oracle wf' 0 [0, 0] (.loop .empty (trampolineLoopBody Lyt)) [] locs0 st8 =
            evalLoop mod oracle (wf' + 1) .empty (trampolineLoopBody Lyt) 0 [0, 0] locs0 st8 := rfl
        rw [hlpDef]
        have hrank0 : hp.directRank.getD entryIdx 0 = 0 := by omega
        have hfdWf := hp.allFns entryFn entryFd hmemP
        simp only [fnWf, Bool.and_eq_true] at hfdWf
        obtain ⟨meaning, hentryLt, ⟨semEntry, hmEntry, hmentry, hsemEq⟩, hcfgWf⟩ :=
          lowerFnToCfg_spec hp.treeEq hp.directRank hfdWf.2
        let resE := lowerFnToCfg fnTree (progNLocals p) hp.directRank entryFd
        have hallLocs0 : ∀ i (hi : i < locs0.size), ∃ w, locs0[i] = .i64 w := by
          intro i hi; match i with | 0 => exact ⟨_, rfl⟩ | 1 => exact ⟨_, rfl⟩ | 2 => exact ⟨_, rfl⟩ | _ + 3 => simp [locs0] at hi; omega
        have hlpRes := evalLoop_trampoline hp oracle (wf' + 1) [] entryIdx entryFn entryFd
          resE.1 resE.2 meaning resE.1 [] m (L.Locals.init []) locs0 sm4 st8
          0 (UInt64.ofNat (3 + Lyt.maxLocals)) 0 F
          hget hrank0 rfl hentryLt ⟨semEntry, hmEntry, hmentry⟩ hcfgWf
          hrel8 rfl hallLocs0 hfuel8 hgfp8 hgsp8 hgfn8 hgpc8 hsm4 hsm4Wf
          (by rw [hrootNat]; simp; omega) (by omega) (by rw [hrootNat, hpg4, hpg3, hpg2]; exact hrootFit)
          ⟨rfl, hsent4⟩
          (Or.inl ⟨rfl, rfl, [], hnp.symm, rfl, fun _ hj => nomatch hj⟩)
        have hrunEq : ∀ r,
            unwindStack (F.toNat + 1) [] (evalMeaning (F.toNat + 1) (meaning resE.1) [] ⟨m, L.Locals.init []⟩) = r →
            (L.exec p (F.toNat + 1) entryFd.body).run ⟨m, L.Locals.init []⟩ = r := by
          intro r hr
          dsimp only [resE] at hr
          simpa only [unwindStack, evalMeaning, hmentry, hsemEq] using hr
        cases hlp : evalLoop mod oracle (wf' + 1) .empty (trampolineLoopBody Lyt) 0 [0, 0] locs0 st8 with
        | exhausted => exact Or.inl rfl
        | trap => exact Or.inr (Or.inl rfl)
        | normal _ _ _ => rw [hlp] at hlpRes; exact nomatch hlpRes
        | br d vals _ st' =>
          rw [hlp] at hlpRes
          obtain ⟨rfl, rfl, hs0, sig, m', loc', F', hF', hunw, hrel', hfr', hfuel', hres'⟩ := hlpRes
          right; right
          refine ⟨st', rfl, Or.inr (Or.inr ⟨hs0, sig.retVal, m', F', hF', ?_, hrel',
            hfrPre.trans hfr', hfuel', hres'⟩)⟩
          have hLb := hrunEq _ hunw
          simp only [L.run, L.invoke, L.lookupFn, L.callFn, hlook, StateT.run, bind, StateT.bind,
            Except.bind, pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, set,
            MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.get, StateT.set,
            StateT.modifyGet, Except.map] at hLb ⊢
          rw [hLb]
        | ret vals st' =>
          rw [hlp] at hlpRes
          obtain ⟨rfl, hs1 | ⟨hs2, e, k, hk, hunw, hne, hcode⟩⟩ := hlpRes
          · exact Or.inr (Or.inr ⟨st', rfl, Or.inl hs1⟩)
          · right; right
            refine ⟨st', rfl, Or.inr (Or.inl ⟨hs2, e, k, hk, ?_, hne, hcode⟩)⟩
            have hLb := hrunEq _ hunw
            simp only [L.run, L.invoke, L.lookupFn, L.callFn, hlook, StateT.run, bind, StateT.bind,
              Except.bind, pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, set,
              MonadStateOf.set, StateT.get, StateT.set, Except.map] at hLb ⊢
            rw [hLb]

end ConAguaWasm.Compiler
