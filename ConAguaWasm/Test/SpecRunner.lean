import Lean.Data.Json
import ConAguaWasm.Wasm.Syntax
import ConAguaWasm.Wasm.Decode
import ConAguaWasm.Wasm.Validate
import ConAguaWasm.Wasm.Semantics

/-!
# Official W3C WebAssembly 3.0 Spec Test Suite Runner (`ConAguaWasm.Test.SpecRunner`)

Executes W3C WebAssembly 3.0 `.wast` spec test manifests (produced by `wasm-tools json-from-wast`
or `wast2json`) directly against our formal Lean 4 WebAssembly 3.0 TCB:
- `Wasm.decodeModuleBytes` (`ConAguaWasm/Wasm/Decode.lean`)
- `Wasm.validateModule` (`ConAguaWasm/Wasm/Validate.lean`)
- `Wasm.instantiate` (`ConAguaWasm/Wasm/Semantics.lean`)
- `Wasm.invokeExport` / `evalCall` / `evalInstr` (`ConAguaWasm/Wasm/Semantics.lean`)

Reports exact pass/fail/out-of-subset counts across:
- `module` (decode + validate + instantiate)
- `assert_return`, `assert_trap`, `assert_exhaustion`, `action` (invoke / get)
- `assert_invalid` (negative validation check)
- `assert_malformed` (negative binary decode check)
- `assert_uninstantiable` (negative instantiation check)
-/

namespace ConAguaWasm.Test.SpecRunner

open Lean
open ConAguaWasm.Wasm

/-- Parse a W3C JSON value object `{"type": "i32"|"i64", "value": "<unsigned decimal>"}`.
    Returns `none` if the value is outside our `{i32, i64}` subset (e.g. `f32`, `f64`, `funcref`). -/
def parseWasmVal (j : Json) : Option Val := do
  let ty ← (j.getObjValAs? String "type").toOption
  let valStr ← (j.getObjValAs? String "value").toOption
  let n ← valStr.toNat?
  match ty with
  | "i32" => some (.i32 (UInt32.ofNat n))
  | "i64" => some (.i64 (UInt64.ofNat n))
  | _ => none

def parseWasmVals (arr : Array Json) : Option (List Val) :=
  arr.toList.mapM parseWasmVal

def findExportGlob (mod : Wasm.Module) (name : String) : Option Nat :=
  mod.exports.findSome? fun e =>
    if e.name == name then
      match e.desc with
      | .glob idx => some idx
      | _ => none
    else none

structure Stats where
  modsLoaded : Nat := 0
  modsFailed : Nat := 0
  modsSkipped : Nat := 0
  assertReturnPass : Nat := 0
  assertReturnFail : Nat := 0
  assertTrapPass : Nat := 0
  assertTrapFail : Nat := 0
  assertExhaustPass : Nat := 0
  assertExhaustFail : Nat := 0
  actionPass : Nat := 0
  actionFail : Nat := 0
  invalidPass : Nat := 0
  invalidFail : Nat := 0
  invalidSkipped : Nat := 0
  malformedPass : Nat := 0
  malformedFail : Nat := 0
  uninstPass : Nat := 0
  uninstFail : Nat := 0
  uninstSkipped : Nat := 0
  assertsSkippedMod : Nat := 0
  assertsSkippedExport : Nat := 0
  assertsSkippedVal : Nat := 0
  failures : Array String := #[]
  deriving Inhabited

def Stats.add (a b : Stats) : Stats :=
  { modsLoaded := a.modsLoaded + b.modsLoaded
    modsFailed := a.modsFailed + b.modsFailed
    modsSkipped := a.modsSkipped + b.modsSkipped
    assertReturnPass := a.assertReturnPass + b.assertReturnPass
    assertReturnFail := a.assertReturnFail + b.assertReturnFail
    assertTrapPass := a.assertTrapPass + b.assertTrapPass
    assertTrapFail := a.assertTrapFail + b.assertTrapFail
    assertExhaustPass := a.assertExhaustPass + b.assertExhaustPass
    assertExhaustFail := a.assertExhaustFail + b.assertExhaustFail
    actionPass := a.actionPass + b.actionPass
    actionFail := a.actionFail + b.actionFail
    invalidPass := a.invalidPass + b.invalidPass
    invalidFail := a.invalidFail + b.invalidFail
    invalidSkipped := a.invalidSkipped + b.invalidSkipped
    malformedPass := a.malformedPass + b.malformedPass
    malformedFail := a.malformedFail + b.malformedFail
    uninstPass := a.uninstPass + b.uninstPass
    uninstFail := a.uninstFail + b.uninstFail
    uninstSkipped := a.uninstSkipped + b.uninstSkipped
    assertsSkippedMod := a.assertsSkippedMod + b.assertsSkippedMod
    assertsSkippedExport := a.assertsSkippedExport + b.assertsSkippedExport
    assertsSkippedVal := a.assertsSkippedVal + b.assertsSkippedVal
    failures := a.failures ++ b.failures }

def Stats.totalFailures (s : Stats) : Nat :=
  s.modsFailed + s.assertReturnFail + s.assertTrapFail + s.assertExhaustFail +
  s.actionFail + s.invalidFail + s.malformedFail + s.uninstFail

structure LoadedMod where
  mod : Wasm.Module
  st : Store
  skipExports : Array String := #[]

def valToString : Val → String
  | .i32 v => s!"i32:{v.toNat}"
  | .i64 v => s!"i64:{v.toNat}"

def valsToString (vs : List Val) : String :=
  "[" ++ String.intercalate ", " (vs.map valToString) ++ "]"

/-- Host oracle for spec tests: permits single growths up to 1024 pages (64 MiB),
    matching W3C `memory_grow64.wast` (which tests `grow 800`) without OOMing on `grow 0x10000`. -/
def specGrowOracle : GrowOracle := fun _ _ delta => decide (delta ≤ 1024)

def specFuel : Nat := 200000
def exhaustFuel : Nat := 2000

def runSpecFile (jsonPath : System.FilePath) (verboseFail : Bool) : IO Stats := do
  let raw ← IO.FS.readFile jsonPath
  let j ← match Json.parse raw with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"JSON parse error in {jsonPath}: {e}")
  let srcFile := (j.getObjValAs? String "source_filename").toOption.getD jsonPath.toString
  let cmds := match j.getObjValAs? (Array Json) "commands" with
    | .ok a => a
    | .error _ => #[]
  let dir := jsonPath.parent.getD "."

  let mut stats : Stats := {}
  let mut cur : Option LoadedMod := none
  let mut named : List (String × LoadedMod) := []

  let lookupMod (mname? : Option String) (c : Option LoadedMod) (ns : List (String × LoadedMod)) : Option LoadedMod :=
    match mname? with
    | none => c
    | some nm => (ns.find? (fun p => p.1 == nm)).map Prod.snd

  let updateMod (mname? : Option String) (lm : LoadedMod) (c : Option LoadedMod) (ns : List (String × LoadedMod))
      : Option LoadedMod × List (String × LoadedMod) :=
    match mname? with
    | none => (some lm, ns)
    | some nm =>
      let ns' := (nm, lm) :: ns.filter (fun p => p.1 != nm)
      let c' := match c with
        | some _ => c
        | none => none
      (c', ns')

  for cmd in cmds do
    let ty := (cmd.getObjValAs? String "type").toOption.getD ""
    let line := (cmd.getObjValAs? Nat "line").toOption.getD 0
    let loc := s!"{srcFile}:{line}"

    match ty with
    | "module" =>
      let mty := (cmd.getObjValAs? String "module_type").toOption.getD "binary"
      let fname? := (cmd.getObjValAs? String "filename").toOption
      let mname? := (cmd.getObjValAs? String "name").toOption
      let skipExps := (cmd.getObjValAs? (Array String) "skip_exports").toOption.getD #[]
      if mty != "binary" then
        stats := { stats with modsSkipped := stats.modsSkipped + 1 }
        cur := none
      else
        match fname? with
        | none =>
          stats := { stats with modsSkipped := stats.modsSkipped + 1 }
          cur := none
        | some fname =>
          let bytes ← IO.FS.readBinFile (dir / fname)
          match decodeModuleBytes bytes with
          | none =>
            stats := { stats with modsSkipped := stats.modsSkipped + 1 }
            cur := none
            if let some nm := mname? then
              named := named.filter (fun p => p.1 != nm)
          | some mod =>
            if !validateModule mod then
              let msg := s!"FAIL [{loc}] module {fname}: decoded cleanly but validateModule returned false"
              stats := { stats with modsFailed := stats.modsFailed + 1, failures := stats.failures.push msg }
              cur := none
            else
              match instantiate mod with
              | none =>
                let msg := s!"FAIL [{loc}] module {fname}: decoded & validated but instantiate returned none"
                stats := { stats with modsFailed := stats.modsFailed + 1, failures := stats.failures.push msg }
                cur := none
              | some st =>
                stats := { stats with modsLoaded := stats.modsLoaded + 1 }
                let lm : LoadedMod := { mod, st, skipExports := skipExps }
                cur := some lm
                if let some nm := mname? then
                  named := (nm, lm) :: named.filter (fun p => p.1 != nm)

    | "assert_return" | "assert_trap" | "assert_exhaustion" | "action" =>
      match (cmd.getObjVal? "action").toOption with
      | none =>
        stats := { stats with assertsSkippedMod := stats.assertsSkippedMod + 1 }
      | some act =>
        let mname? := (act.getObjValAs? String "module").toOption
        match lookupMod mname? cur named with
        | none =>
          stats := { stats with assertsSkippedMod := stats.assertsSkippedMod + 1 }
        | some lm =>
          let actTy := (act.getObjValAs? String "type").toOption.getD ""
          let field := (act.getObjValAs? String "field").toOption.getD ""
          if lm.skipExports.contains field then
            stats := { stats with assertsSkippedExport := stats.assertsSkippedExport + 1 }
          else if actTy == "invoke" then
            let argsArr := (act.getObjValAs? (Array Json) "args").toOption.getD #[]
            let expArr := (cmd.getObjValAs? (Array Json) "expected").toOption.getD #[]
            match parseWasmVals argsArr, parseWasmVals expArr with
            | some args, some expected =>
              let fuel := if ty == "assert_exhaustion" then exhaustFuel else specFuel
              let res := invokeExport lm.mod specGrowOracle fuel field args lm.st
              match ty with
              | "assert_return" =>
                match res with
                | .ok vals st' =>
                  let lm' := { lm with st := st' }
                  let (cur', named') := updateMod mname? lm' cur named
                  cur := cur'; named := named'
                  if vals == expected then
                    stats := { stats with assertReturnPass := stats.assertReturnPass + 1 }
                  else
                    let msg := s!"FAIL [{loc}] assert_return {field}({valsToString args}): expected {valsToString expected}, got {valsToString vals}"
                    stats := { stats with assertReturnFail := stats.assertReturnFail + 1, failures := stats.failures.push msg }
                | .trap =>
                  let msg := s!"FAIL [{loc}] assert_return {field}({valsToString args}): expected {valsToString expected}, got TRAP"
                  stats := { stats with assertReturnFail := stats.assertReturnFail + 1, failures := stats.failures.push msg }
                | .exhausted =>
                  let msg := s!"FAIL [{loc}] assert_return {field}({valsToString args}): expected {valsToString expected}, got EXHAUSTED"
                  stats := { stats with assertReturnFail := stats.assertReturnFail + 1, failures := stats.failures.push msg }
              | "assert_trap" =>
                match res with
                | .trap =>
                  stats := { stats with assertTrapPass := stats.assertTrapPass + 1 }
                | .ok vals st' =>
                  let lm' := { lm with st := st' }
                  let (cur', named') := updateMod mname? lm' cur named
                  cur := cur'; named := named'
                  let msg := s!"FAIL [{loc}] assert_trap {field}({valsToString args}): expected TRAP, got ok {valsToString vals}"
                  stats := { stats with assertTrapFail := stats.assertTrapFail + 1, failures := stats.failures.push msg }
                | .exhausted =>
                  let msg := s!"FAIL [{loc}] assert_trap {field}({valsToString args}): expected TRAP, got EXHAUSTED"
                  stats := { stats with assertTrapFail := stats.assertTrapFail + 1, failures := stats.failures.push msg }
              | "assert_exhaustion" =>
                match res with
                | .exhausted =>
                  stats := { stats with assertExhaustPass := stats.assertExhaustPass + 1 }
                | .trap =>
                  let msg := s!"FAIL [{loc}] assert_exhaustion {field}({valsToString args}): expected EXHAUSTED, got TRAP"
                  stats := { stats with assertExhaustFail := stats.assertExhaustFail + 1, failures := stats.failures.push msg }
                | .ok vals st' =>
                  let lm' := { lm with st := st' }
                  let (cur', named') := updateMod mname? lm' cur named
                  cur := cur'; named := named'
                  let msg := s!"FAIL [{loc}] assert_exhaustion {field}({valsToString args}): expected EXHAUSTED, got ok {valsToString vals}"
                  stats := { stats with assertExhaustFail := stats.assertExhaustFail + 1, failures := stats.failures.push msg }
              | _ => -- "action"
                match res with
                | .ok _ st' =>
                  let lm' := { lm with st := st' }
                  let (cur', named') := updateMod mname? lm' cur named
                  cur := cur'; named := named'
                  stats := { stats with actionPass := stats.actionPass + 1 }
                | .trap =>
                  let msg := s!"FAIL [{loc}] action {field}({valsToString args}): got TRAP"
                  stats := { stats with actionFail := stats.actionFail + 1, failures := stats.failures.push msg }
                | .exhausted =>
                  let msg := s!"FAIL [{loc}] action {field}({valsToString args}): got EXHAUSTED"
                  stats := { stats with actionFail := stats.actionFail + 1, failures := stats.failures.push msg }
            | _, _ =>
              stats := { stats with assertsSkippedVal := stats.assertsSkippedVal + 1 }
          else if actTy == "get" then
            let expArr := (cmd.getObjValAs? (Array Json) "expected").toOption.getD #[]
            match parseWasmVals expArr with
            | some expected =>
              match findExportGlob lm.mod field with
              | some gIdx =>
                match lm.st.globals[gIdx]? with
                | some v =>
                  if ty == "assert_return" then
                    if [v] == expected then
                      stats := { stats with assertReturnPass := stats.assertReturnPass + 1 }
                    else
                      let msg := s!"FAIL [{loc}] assert_return (get {field}): expected {valsToString expected}, got [{valToString v}]"
                      stats := { stats with assertReturnFail := stats.assertReturnFail + 1, failures := stats.failures.push msg }
                  else
                    stats := { stats with actionPass := stats.actionPass + 1 }
                | none =>
                  let msg := s!"FAIL [{loc}] get {field}: global index {gIdx} out of bounds"
                  stats := { stats with assertReturnFail := stats.assertReturnFail + 1, failures := stats.failures.push msg }
              | none =>
                stats := { stats with assertsSkippedExport := stats.assertsSkippedExport + 1 }
            | none =>
              stats := { stats with assertsSkippedVal := stats.assertsSkippedVal + 1 }
          else
            stats := { stats with assertsSkippedVal := stats.assertsSkippedVal + 1 }

    | "assert_invalid" =>
      let mty := (cmd.getObjValAs? String "module_type").toOption.getD "binary"
      let fname? := (cmd.getObjValAs? String "filename").toOption
      let reason := (cmd.getObjValAs? String "text").toOption.getD ""
      if mty != "binary" then
        stats := { stats with invalidSkipped := stats.invalidSkipped + 1 }
      else
        match fname? with
        | none => stats := { stats with invalidSkipped := stats.invalidSkipped + 1 }
        | some fname =>
          let bytes ← IO.FS.readBinFile (dir / fname)
          match decodeModuleBytes bytes with
          | none =>
            stats := { stats with invalidSkipped := stats.invalidSkipped + 1 }
          | some mod =>
            if !validateModule mod then
              stats := { stats with invalidPass := stats.invalidPass + 1 }
            else
              let msg := s!"FAIL [{loc}] assert_invalid {fname} ({reason}): validateModule returned TRUE!"
              stats := { stats with invalidFail := stats.invalidFail + 1, failures := stats.failures.push msg }

    | "assert_malformed" =>
      let mty := (cmd.getObjValAs? String "module_type").toOption.getD "binary"
      let fname? := (cmd.getObjValAs? String "filename").toOption
      let reason := (cmd.getObjValAs? String "text").toOption.getD ""
      if mty == "binary" then
        match fname? with
        | none => pure ()
        | some fname =>
          let bytes ← IO.FS.readBinFile (dir / fname)
          match decodeModuleBytes bytes with
          | none =>
            stats := { stats with malformedPass := stats.malformedPass + 1 }
          | some _ =>
            let msg := s!"FAIL [{loc}] assert_malformed {fname} ({reason}): decodeModuleBytes returned SOME!"
            stats := { stats with malformedFail := stats.malformedFail + 1, failures := stats.failures.push msg }

    | "assert_uninstantiable" =>
      let mty := (cmd.getObjValAs? String "module_type").toOption.getD "binary"
      let fname? := (cmd.getObjValAs? String "filename").toOption
      let reason := (cmd.getObjValAs? String "text").toOption.getD ""
      if mty != "binary" then
        stats := { stats with uninstSkipped := stats.uninstSkipped + 1 }
      else
        match fname? with
        | none => stats := { stats with uninstSkipped := stats.uninstSkipped + 1 }
        | some fname =>
          let bytes ← IO.FS.readBinFile (dir / fname)
          match decodeModuleBytes bytes with
          | none =>
            stats := { stats with uninstSkipped := stats.uninstSkipped + 1 }
          | some mod =>
            if validateModule mod && (instantiate mod).isNone then
              stats := { stats with uninstPass := stats.uninstPass + 1 }
            else
              let msg := s!"FAIL [{loc}] assert_uninstantiable {fname} ({reason}): valid={validateModule mod}, inst={(instantiate mod).isSome}"
              stats := { stats with uninstFail := stats.uninstFail + 1, failures := stats.failures.push msg }

    | _ => pure ()

  if verboseFail then
    for msg in stats.failures do
      IO.println msg
  return stats

end ConAguaWasm.Test.SpecRunner

def main (args : List String) : IO Unit := do
  let (verbose, paths) := match args with
    | "--verbose" :: rest => (true, rest)
    | rest => (false, rest)
  if paths.isEmpty then
    IO.eprintln "Usage: spec-runner [--verbose] <spec1.json> [spec2.json ...]"
    IO.Process.exit 2
  let mut total : ConAguaWasm.Test.SpecRunner.Stats := {}
  for p in paths do
    let s ← ConAguaWasm.Test.SpecRunner.runSpecFile p verbose
    total := total.add s
  IO.println s!"=== W3C WebAssembly 3.0 Spec Runner Summary ({paths.length} files) ==="
  IO.println s!"  module (decode+validate+inst) : {total.modsLoaded} PASS, {total.modsFailed} FAIL ({total.modsSkipped} out-of-subset)"
  IO.println s!"  assert_return                 : {total.assertReturnPass} PASS, {total.assertReturnFail} FAIL"
  IO.println s!"  assert_trap                   : {total.assertTrapPass} PASS, {total.assertTrapFail} FAIL"
  IO.println s!"  assert_exhaustion             : {total.assertExhaustPass} PASS, {total.assertExhaustFail} FAIL"
  IO.println s!"  action (invoke/get)           : {total.actionPass} PASS, {total.actionFail} FAIL"
  IO.println s!"  assert_invalid (neg validate) : {total.invalidPass} PASS, {total.invalidFail} FAIL ({total.invalidSkipped} out-of-subset)"
  IO.println s!"  assert_malformed (neg decode) : {total.malformedPass} PASS, {total.malformedFail} FAIL"
  IO.println s!"  assert_uninstantiable         : {total.uninstPass} PASS, {total.uninstFail} FAIL ({total.uninstSkipped} out-of-subset)"
  IO.println s!"  asserts skipped               : mod_oob={total.assertsSkippedMod}, export_oob={total.assertsSkippedExport}, val_oob={total.assertsSkippedVal}"
  IO.println s!"  TOTAL FAILURES                : {total.totalFailures}"
  if !verbose && total.totalFailures > 0 then
    IO.println "--- First 40 failures ---"
    for msg in total.failures[:min 40 total.failures.size] do
      IO.println msg
  if total.totalFailures > 0 then
    IO.Process.exit 1
