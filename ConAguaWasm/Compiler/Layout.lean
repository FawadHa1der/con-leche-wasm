import ConAgua.L.Tab
import ConAgua.L.NameTree
import ConAguaWasm.Wasm.Syntax

/-!
# WebAssembly Target Layout for L (`ConAguaWasm.Compiler.Layout`)

Maps an `L.Tab` and an `L.Prog` to WebAssembly 3.0 `memory64` + `multi-memory`
indices, global variable indices, type indices, and helper/function indices.

Every L byte array and every L `TieredArray` gets its own isolated 64-bit
Wasm 3.0 `memory64` linear memory, so array disjointness holds by construction
without any descriptor table, pointer arithmetic, or separation logic.
-/

namespace ConAguaWasm.Compiler

open ConAguaWasm.Wasm

/-- Logical word capacity of every Wasm64 word-array linear memory:
    `2^31` 64-bit words = `16 GiB` = `262,144` Wasm 64 KiB pages (V8 `memory64` max).
    Satisfies all `ConAgua` `cap_check`, `InputsOK`, and `CmpSzOk` bounds while keeping
    all 64-bit and 32-bit byte addresses strictly below `2^34 << 2^64`. -/
def capWords : Nat := 2 ^ 31

/-- Maximum pages per Wasm64 linear memory (`262144 * 65536 = 2^34 = capWords * 8 = 16 GiB`). -/
def capPages : Nat := 262144

/-- Maximum byte length for host input/pins/solution buffers (`16 GiB`). -/
def maxByteLen : Nat := 2 ^ 34

/-- Fixed Wasm compilation layout derived from `tab : L.Tab` and `prog : L.Prog`. -/
structure WasmLayout where
  nb : Nat
  nw : Nat
  nres : Nat
  ng : Nat
  romLen : Nat
  nFns : Nat
  maxParams : Nat
  maxLocals : Nat := 0
  /-- Word-array indices (`0 .. nw - 1`) that become read-only when `gFrozenRO ≠ 0` (parallel phase B). -/
  frozenW : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- Compute maximum parameter count across a program (at least 4 for helper/driver signatures). -/
def progMaxParams (p : L.Prog) : Nat :=
  p.foldl (fun acc (_, fd) => max acc fd.nparams) 4

/-- Compute maximum local variable count across a program. -/
def progMaxLocals (p : L.Prog) : Nat :=
  p.foldl (fun acc (_, fd) => max acc fd.nlocals) 0

/-- Build the `WasmLayout` for `(tab, prog)` and optional frozen word-array indices. -/
def layoutOf (tab : L.Tab) (p : L.Prog) (frozenW : List Nat := []) : WasmLayout where
  nb := tab.nb
  nw := tab.nw
  nres := tab.nres
  ng := tab.ng
  romLen := tab.romLen
  nFns := p.length
  maxParams := progMaxParams p
  maxLocals := progMaxLocals p
  frozenW := frozenW

namespace WasmLayout

variable (Lyt : WasmLayout)

/-! ## Linear memory indices (multi-memory) -/

/-- Byte array at descriptor position `p < nb` uses linear memory `p`. -/
def memByte (_ : WasmLayout) (p : Nat) : Nat := p

/-- Word array at descriptor position `nb + j` (`j < nw`) uses linear memory `nb + j`. -/
def memWord (j : Nat) : Nat := Lyt.nb + j

/-- Read-only linear memory holding `tab.rom` (initialized by active data segment). -/
def memRom : Nat := Lyt.nb + Lyt.nw

/-- Linear memory holding the solution bytes `bS` in `--compare` mode. -/
def memSol : Nat := Lyt.nb + Lyt.nw + 1

/-- Linear memory holding the frozen buffer in parallel (`ca_check_b`) mode. -/
def memBuf : Nat := Lyt.nb + Lyt.nw + 2

/-- Dedicated 16 GiB Wasm64 linear memory holding explicit activation frames for iterative execution. -/
def memStack : Nat := Lyt.nb + Lyt.nw + 3

/-- Total number of linear memories in the Wasm module. -/
def totalMems : Nat := Lyt.nb + Lyt.nw + 4

/-- Pages needed to hold `romLen` bytes. -/
def romPages : Nat := (Lyt.romLen + 65535) / 65536

/-! ## Global variable indices -/

/-- Status global (`mut i32`): `0 = ok`, `1 = exhausted (outOfFuel)`, `2 = abort`. -/
def gStatus (_ : WasmLayout) : Nat := 0

/-- Read-only guard for frozen arrays during parallel phase B (`mut i32`):
    `0 = writable`, `1 = stores to `frozenW` trap`. -/
def gFrozenRO (_ : WasmLayout) : Nat := 1

/-- Error code global (`mut i64`): holds abort code `k` when `gStatus = 2`. -/
def gErrcode (_ : WasmLayout) : Nat := 2

/-- Remaining L fuel counter (`mut i64`). -/
def gFuel (_ : WasmLayout) : Nat := 3

/-- Return value slot `i` (`i < nres`, `mut i64`). -/
def gRes (_ : WasmLayout) (i : Nat) : Nat := 4 + i

/-- L global variable `g` (`g < ng`, `mut i64`). -/
def gVar (g : Nat) : Nat := 4 + Lyt.nres + g

/-- Logical element length of array at position `p < nb + nw` (`mut i64`). -/
def gLen (p : Nat) : Nat := 4 + Lyt.nres + Lyt.ng + p

/-- Logical byte length of `memSol` in `--compare` mode (`mut i64`). -/
def gSolLen : Nat := 4 + Lyt.nres + Lyt.ng + Lyt.nb + Lyt.nw

/-- Logical word length of `memBuf` in parallel mode (`mut i64`). -/
def gBufLen : Nat := Lyt.gSolLen + 1

/-- Loaded frozen-buffer phase on a worker (`mut i64`): `0 = unloaded`, `1 = phase 1`, `2 = phase 2`. -/
def gBufPhase : Nat := Lyt.gSolLen + 2

/-- Iterative trampoline frame pointer (word index in `memStack`, `mut i64`). -/
def gFP : Nat := Lyt.gSolLen + 3

/-- Iterative trampoline stack pointer (word index of next free slot in `memStack`, `mut i64`). -/
def gSP : Nat := Lyt.gSolLen + 4

/-- Iterative trampoline active L function index (`0 .. nFns - 1`, `mut i64`). -/
def gCurFn : Nat := Lyt.gSolLen + 5

/-- Iterative trampoline active CFG PC (`0` = fresh entry, `≥ 1` = resume after child call, `mut i64`). -/
def gCurPC : Nat := Lyt.gSolLen + 6

/-- Iterative trampoline step action (`0` = returned/completed, `1` = suspended on child call, `mut i64`). -/
def gAction : Nat := Lyt.gSolLen + 7

/-- Total number of globals in the Wasm module. -/
def totalGlobals : Nat := Lyt.gSolLen + 8

/-! ## Type section indices -/

/-- Void function taking `k` `i64` parameters (`0 ≤ k ≤ maxParams`). -/
def tyVoid (_ : WasmLayout) (k : Nat) : Nat := k

/-- `[i64] -> [i64]` (memory load helpers). -/
def tyI64ToI64 : Nat := Lyt.maxParams + 1

/-- `[i64, i64] -> [i64]` (`mulhi`, tiered loads, `ca_start`, `ca_start_a`, `ca_check_b`). -/
def tyI64I64ToI64 : Nat := Lyt.maxParams + 2

/-- `[i64, i32] -> [i64]` (`ld32h`). -/
def tyI64I32ToI64 : Nat := Lyt.maxParams + 3

/-- `[i64, i64, i32] -> [i64]` (`ld32ht`). -/
def tyI64I64I32ToI64 : Nat := Lyt.maxParams + 4

/-- `[i64, i64, i64] -> [i64]` (`ca_start_c`, `ca_start_ac`). -/
def tyI64I64I64ToI64 : Nat := Lyt.maxParams + 5

/-- Complete Type section list. -/
def typeSection : List FuncType :=
  (List.range (Lyt.maxParams + 1)).map (fun k => { params := List.replicate k .i64, results := [] }) ++
  [ { params := [.i64], results := [.i64] },
    { params := [.i64, .i64], results := [.i64] },
    { params := [.i64, .i32], results := [.i64] },
    { params := [.i64, .i64, .i32], results := [.i64] },
    { params := [.i64, .i64, .i64], results := [.i64] } ]

/-! ## Helper, compiled-L, and driver function indices -/

/-- Helper 0: exact 128-bit unsigned high-word multiply `(a, b) -> mulhi(a, b)`. -/
def fnMulhi (_ : WasmLayout) : Nat := 0
/-- ROM byte load `(idx) -> u64`. -/
def fnLdRom (_ : WasmLayout) : Nat := 1
/-- ROM little-endian 8-byte load `(idx) -> u64`. -/
def fnLdRom8x8 (_ : WasmLayout) : Nat := 2
/-- Bounds-checked ROM slice byte load `(off, len, idx) -> u64`. -/
def fnLdRomSlice (_ : WasmLayout) : Nat := 3
/-- Bounds-checked ROM slice 8-byte LE load `(off, len, idx) -> u64`. -/
def fnLdRom8x8Slice (_ : WasmLayout) : Nat := 4
/-- Byte array `p` load `(idx) -> u64`. -/
def fnLd8 (_ : WasmLayout) (p : Nat) : Nat := 5 + p
/-- Byte array `p` store `(idx, val) -> ()`. -/
def fnSt8 (p : Nat) : Nat := 5 + Lyt.nb + p
/-- Byte array `p` little-endian 8-byte load `(idx) -> u64`. -/
def fnLd8x8 (p : Nat) : Nat := 5 + 2 * Lyt.nb + p

def wordFnBase : Nat := 5 + 3 * Lyt.nb

/-- Word array `j` (`mem = nb + j`) 64-bit load `(idx) -> u64`. -/
def fnLd64 (j : Nat) : Nat := Lyt.wordFnBase + j
/-- Word array `j` 64-bit store `(idx, val) -> ()`. -/
def fnSt64 (j : Nat) : Nat := Lyt.wordFnBase + Lyt.nw + j
/-- Word array `j` 32-bit element load `(idx) -> u64`. -/
def fnLd32 (j : Nat) : Nat := Lyt.wordFnBase + 2 * Lyt.nw + j
/-- Word array `j` 32-bit element store `(idx, val) -> ()`. -/
def fnSt32 (j : Nat) : Nat := Lyt.wordFnBase + 3 * Lyt.nw + j
/-- Word array `j` 32-bit half load `(idx, hi) -> u64`. -/
def fnLd32h (j : Nat) : Nat := Lyt.wordFnBase + 4 * Lyt.nw + j
/-- Tiered word array `j` 64-bit load `(t, idx) -> u64`. -/
def fnLd64t (j : Nat) : Nat := Lyt.wordFnBase + 5 * Lyt.nw + j
/-- Tiered word array `j` 64-bit store `(t, idx, val) -> ()`. -/
def fnSt64t (j : Nat) : Nat := Lyt.wordFnBase + 6 * Lyt.nw + j
/-- Tiered word array `j` 32-bit load `(t, idx) -> u64`. -/
def fnLd32t (j : Nat) : Nat := Lyt.wordFnBase + 7 * Lyt.nw + j
/-- Tiered word array `j` 32-bit store `(t, idx, val) -> ()`. -/
def fnSt32t (j : Nat) : Nat := Lyt.wordFnBase + 8 * Lyt.nw + j
/-- Tiered word array `j` 32-bit half load `(t, idx, hi) -> u64`. -/
def fnLd32ht (j : Nat) : Nat := Lyt.wordFnBase + 9 * Lyt.nw + j
/-- Tiered word array `j` logical length `(t) -> u64`. -/
def fnLen64t (j : Nat) : Nat := Lyt.wordFnBase + 10 * Lyt.nw + j
/-- Demand-grow `memStack` to hold at least `needWords` 64-bit words `(needWords) -> ()`.
    Sets `gStatus := 1` (clean exhaustion) if `needWords > capWords` or host `memory.grow` fails. -/
def fnStackGrow : Nat := Lyt.wordFnBase + 11 * Lyt.nw
/-- Iterative `call_indirect` trampoline `(entryIdx) -> ()` executing any L function in O(1) host stack depth. -/
def fnTrampoline : Nat := Lyt.wordFnBase + 11 * Lyt.nw + 1

/-- Total number of helper functions before the compiled L functions. -/
def helperCount : Nat := Lyt.wordFnBase + 11 * Lyt.nw + 2

/-- Wasm function index of the `idx`-th L function in `prog`. -/
def fnOfL (idx : Nat) : Nat := Lyt.helperCount + idx

/-- Base index of driver functions appended after all compiled L functions. -/
def drvBase : Nat := Lyt.helperCount + Lyt.nFns

def fnCopyInFromSol : Nat := Lyt.drvBase + 0
def fnCopyHdrfFromOut : Nat := Lyt.drvBase + 1
def fnCaStart : Nat := Lyt.drvBase + 2
def fnCaStartC : Nat := Lyt.drvBase + 3
def fnCaStartA : Nat := Lyt.drvBase + 4
def fnCaStartAC : Nat := Lyt.drvBase + 5
def fnCaCheckB : Nat := Lyt.drvBase + 6

/-! ## Table, element, memory, and global declarations for the Wasm module -/

/-- Single 32-bit `funcref` dispatch table (`table 0`) holding all `nFns` compiled L functions. -/
def tableSection : List Limits :=
  [{ min := Lyt.nFns, max := some Lyt.nFns, is64 := false }]

/-- Active element segment populating `table 0` at offset `0` with `[fnOfL 0, ..., fnOfL (nFns - 1)]`. -/
def elemSection : List ElemSeg :=
  [{ tableIdx := 0, offset := 0, funcs := (List.range Lyt.nFns).map Lyt.fnOfL }]

def memSection : List Limits :=
  List.replicate (Lyt.nb + Lyt.nw) { min := 0, max := some capPages, is64 := true } ++
  [ { min := Lyt.romPages, max := some Lyt.romPages, is64 := true },
    { min := 0, max := some capPages, is64 := true },
    { min := 0, max := some capPages, is64 := true },
    { min := 0, max := some capPages, is64 := true } ]

def globalSection : List Global :=
  [ { ty := .i32, mutable := true, init := .i32 0 },
    { ty := .i32, mutable := true, init := .i32 0 },
    { ty := .i64, mutable := true, init := .i64 0 },
    { ty := .i64, mutable := true, init := .i64 0 } ] ++
  List.replicate (Lyt.nres + Lyt.ng + Lyt.nb + Lyt.nw + 8)
    { ty := .i64, mutable := true, init := .i64 0 }

end WasmLayout

/-! ## Function name → index search tree -/

/-- Build an `L.NTree` mapping `L.nameCode f` to the 0-based index of `f` in `p`.
    Returns `none` if any function name occurs twice. -/
def fnIdxTreeGo : Nat → L.Prog → Option L.NTree
  | _, [] => some .leaf
  | i, (f, _) :: rest => (fnIdxTreeGo (i + 1) rest).bind (·.insert (L.nameCode f) i)

def fnIdxTree (p : L.Prog) : Option L.NTree := fnIdxTreeGo 0 p

theorem fnIdxTreeGo_spec : ∀ (base : Nat) (p : L.Prog) (t : L.NTree),
    fnIdxTreeGo base p = some t →
    (p.map (·.1)).Nodup ∧
    (∀ f i, t.find (L.nameCode f) = some i →
      base ≤ i ∧ ∃ fd, p[i - base]? = some (f, fd) ∧ p.lookup f = some fd) ∧
    (∀ f fd, p.lookup f = some fd →
      ∃ i, base ≤ i ∧ t.find (L.nameCode f) = some i ∧ p[i - base]? = some (f, fd))
  | base, [], t, h => by
    simp only [fnIdxTreeGo, Option.some.injEq] at h; subst h
    refine ⟨List.nodup_nil, ?_, ?_⟩
    · intro _ _ hf; simp [L.NTree.find] at hf
    · intro _ _ hl; simp at hl
  | base, (f, fd) :: rest, t, h => by
    simp only [fnIdxTreeGo, Option.bind_eq_some_iff] at h
    obtain ⟨t0, h0, hi⟩ := h
    obtain ⟨hnd, hfind, hlook⟩ := fnIdxTreeGo_spec (base + 1) rest t0 h0
    obtain ⟨hnone, hft⟩ := L.NTree.find_insert hi
    have hfNotIn : f ∉ rest.map (·.1) := by
      intro hmem
      obtain ⟨⟨g, gd⟩, hgMem, hgf⟩ := List.mem_map.mp hmem
      dsimp at hgf
      subst hgf
      have hne : rest.lookup g ≠ none := by
        intro hln
        have := List.lookup_eq_none_iff.mp hln (g, gd) hgMem
        simp at this
      cases hlf : rest.lookup g with
      | none => exact hne hlf
      | some fd' =>
        obtain ⟨i, _, hfi, _⟩ := hlook g fd' hlf
        rw [hnone] at hfi; cases hfi
    refine ⟨List.nodup_cons.mpr ⟨hfNotIn, hnd⟩, ?_, ?_⟩
    · intro g i hgi
      rw [hft] at hgi
      by_cases heq : L.nameCode g = L.nameCode f
      · have hgf : g = f := L.nameCode_inj heq
        subst hgf
        simp only [↓reduceIte, Option.some.injEq] at hgi
        subst hgi
        exact ⟨Nat.le_refl _, fd, by simp, by simp⟩
      · simp only [heq, ↓reduceIte] at hgi
        obtain ⟨hge, fd', hget, hl⟩ := hfind g i hgi
        have hgf : g ≠ f := fun e => heq (by rw [e])
        have hidx : i - base = (i - (base + 1)) + 1 := by omega
        refine ⟨by omega, fd', by rw [hidx]; simpa using hget, ?_⟩
        simp [List.lookup_cons, beq_false_of_ne hgf, hl]
    · intro g gd hlg
      simp only [List.lookup_cons] at hlg
      by_cases hgf : g = f
      · subst hgf
        simp only [beq_self_eq_true, Option.some.injEq] at hlg
        subst hlg
        exact ⟨base, Nat.le_refl _, by rw [hft]; simp, by simp⟩
      · simp only [beq_false_of_ne hgf] at hlg
        obtain ⟨i, hge, hfi, hget⟩ := hlook g gd hlg
        have hnc : L.nameCode g ≠ L.nameCode f := fun e => hgf (L.nameCode_inj e)
        have hidx : i - base = (i - (base + 1)) + 1 := by omega
        exact ⟨i, by omega, by rw [hft]; simp [hnc, hfi], by rw [hidx]; simpa using hget⟩

theorem fnIdxTree_spec {p : L.Prog} {t : L.NTree} (h : fnIdxTree p = some t) :
    (p.map (·.1)).Nodup ∧
    (∀ f i, t.find (L.nameCode f) = some i →
      ∃ fd, p[i]? = some (f, fd) ∧ p.lookup f = some fd) ∧
    (∀ f fd, p.lookup f = some fd →
      ∃ i, t.find (L.nameCode f) = some i ∧ p[i]? = some (f, fd)) := by
  obtain ⟨hnd, h1, h2⟩ := fnIdxTreeGo_spec 0 p t h
  exact ⟨hnd, fun f i hi => (h1 f i hi).2, fun f fd hl => by obtain ⟨i, _, a, b⟩ := h2 f fd hl; exact ⟨i, a, b⟩⟩

end ConAguaWasm.Compiler
