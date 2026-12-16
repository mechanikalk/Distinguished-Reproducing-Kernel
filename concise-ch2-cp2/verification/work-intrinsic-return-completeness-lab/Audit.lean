import ArithmeticGuarded
import Lean

/-! Check both historical signatures syntactically, then audit the transitive
    dependencies of every explicitly listed declaration in this experiment. -/
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 20000

run_cmd do
  let env ← getEnv
  let targets := [
    (`Concise.ConstructiveScope.ArithmeticSearch.Complete, `Concise.ConstructiveScope.complete),
    (`Concise.ConstructiveScope.ArithmeticSearch.Derivation, `Concise.ConstructiveScope.derivation)]
  for (newName,oldName) in targets do
    let some (.defnInfo d) := env.checked.get.find? newName | throwError "missing {newName}"
    let some (.thmInfo c) := env.checked.get.find? oldName | throwError "missing {oldName}"
    unless d.value == c.type do throwError "type mismatch for {oldName}"
    logInfo m!"{newName} matches the type of {oldName}"
  let names ← IO.FS.readFile "selected.txt"
  let mut closure : CollectAxioms.State := {}
  let mut count := 0
  for line in names.splitOn "\n" do
    if line.isEmpty then continue
    let n := line.toName
    let some _ := env.checked.get.find? n | throwError "missing declaration {line}"
    let (_,s) := ((CollectAxioms.collect n).run env).run closure
    closure := s
    count := count + 1
  for (_,oldName) in targets do
    if closure.visited.contains oldName then throwError "used {oldName}"
  let mut mathlib : Array String := #[]
  let mut quotient := 0
  let deps ← IO.FS.Handle.mk "dependencies.tsv" .write
  for n in closure.visited.toList do
    let some c := env.checked.get.find? n | throwError "missing dependency {n}"
    if c.isAxiom then throwError "axiom {n}"
    if let .quotInfo _ := c then quotient := quotient + 1
    let mod := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD .anonymous
    if mod.toString.startsWith "Mathlib." then mathlib := mathlib.push n.toString
    deps.putStrLn s!"{n}\t{mod}\t{String.intercalate " " (c.getUsedConstantsAsSet.toList.map toString)}"
  deps.flush
  logInfo m!"{count} declarations. Closure size {closure.visited.toList.length}. Zero axioms. Quotient primitives {quotient}. Mathlib declarations {mathlib.size}."
  logInfo m!"Mathlib dependencies {mathlib.toList.mergeSort}"

#print axioms Concise.ConstructiveScope.complete
#print axioms Concise.ConstructiveScope.derivation
