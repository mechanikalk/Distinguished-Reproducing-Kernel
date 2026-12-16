import DesignEntry
import Lean

/- A human-readable inventory for the exact declaration set replayed in
   the combined audit. Each edge is a direct constant reference. -/
open Lean
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def category : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"
  | .opaqueInfo _ => "opaque"

private def source? (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  return env.header.moduleNames[i]!


open Elab Command in
run_cmd do
  let env ← getEnv
  let mods := (← IO.FS.lines "modules.txt").map String.toName
  let mut seen : CollectAxioms.State := {}
  for (n, _) in env.constants.toList do
    if let some m := source? env n then
      if mods.contains m && (m != `ClaudeRing || n == `Concise.ClaudeModel.xring_probe) then
        let (_, st) := ((CollectAxioms.collect n).run env).run seen
        seen := st
  unless seen.axioms.isEmpty do throwError "Inventory includes an axiom"
  for n in seen.visited.toList.toArray.qsort Name.lt do
    let some c := env.checked.get.find? n | throwError "No declaration for {n}"
    let some m := source? env n | throwError "No owner for {n}"
    let names := c.getUsedConstantsAsSet.toList.toArray.qsort Name.lt
    let statement ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr c.type).pretty 110
    let record := Json.mkObj [("name", toJson n.toString), ("module", toJson m.toString),
      ("kind", toJson (category c)), ("type", toJson statement),
      ("uses", toJson (names.map Name.toString))]
    IO.println record.compress
