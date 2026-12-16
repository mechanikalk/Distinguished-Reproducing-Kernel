import HistoricalEqualityBoundary
import Concise
import Lean
open Lean Elab Command Meta
set_option maxHeartbeats 0
set_option maxRecDepth 20000
run_cmd do
  let env ← getEnv
  let names ← IO.FS.readFile "selected.txt"
  let mut closure : CollectAxioms.State := {}
  let out ← IO.FS.Handle.mk "selected.tsv" .write
  for line in names.splitOn "\n" do
    if line.isEmpty then continue
    let n := line.toName
    let some c := env.checked.get.find? n | out.putStrLn s!"{line}\tmissing\t"; continue
    let refs := c.type.getUsedConstants
    for r in refs do
      let (_,s) := ((CollectAxioms.collect r).run env).run closure
      closure := s
    let shape ← liftTermElabM do
      forallTelescope c.type fun _ e => do
        let some (_,l,r) := e.eq? | return "other"
        if ← isDefEq l r then return "rfl"
        if ← isProp l then return "prop_eq"
        return "value_eq"
    out.putStrLn s!"{line}\t{shape}\t{String.intercalate " " (refs.toList.map toString)}"
  let graph ← IO.FS.Handle.mk "selected-graph.tsv" .write
  for n in closure.visited.toList do
    let some c := env.checked.get.find? n | throwError "missing dep {n}"
    let mod := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD .anonymous
    let deps := c.getUsedConstantsAsSet.toList
    graph.putStrLn s!"{n}\t{mod}\t{c.isAxiom}\t{String.intercalate " " (deps.map toString)}"

run_cmd do
  let env ← getEnv
  let some (.defnInfo h) := env.checked.get.find? `HistoricalEqualityBoundary.CrossAux
    | throwError "missing CrossAux"
  let some (.thmInfo c) := env.checked.get.find? `Concise.CrossPole.crossPole_eq_zero_iff._simp_1_1
    | throwError "missing generated theorem"
  let witness := h.value.instantiateLevelParams h.levelParams (c.levelParams.map Level.param)
  unless witness == c.type do throwError "different proposition"
  logInfo "CrossAux matches the historical theorem type after universe renaming"
