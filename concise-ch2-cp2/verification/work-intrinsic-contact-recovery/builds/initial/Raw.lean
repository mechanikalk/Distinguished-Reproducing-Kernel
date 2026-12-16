import ContactEntry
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
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if !mods.contains m then continue
    let data := env.header.moduleData[i]!
    unless data.constNames == data.constants.map ConstantInfo.name do
      throwError "Mismatched names in {m}"
    for n in data.constNames do
      unless source? env n == some m do throwError "Unexpected owner of {n}"
      let (_, st) := ((CollectAxioms.collect n).run env).run seen
      seen := st
  unless seen.axioms.isEmpty do throwError "Inventory includes an axiom"
  for n in seen.visited.toList.toArray.qsort Name.lt do
    let some c := env.checked.get.find? n | throwError "No declaration for {n}"
    let some m := source? env n | throwError "No owner for {n}"
    let names := c.getUsedConstantsAsSet.toList.toArray.qsort Name.lt
    let statement := ""
    let record := Json.mkObj [("name", toJson n.toString), ("module", toJson m.toString),
      ("kind", toJson (category c)), ("type", toJson statement),
      ("uses", toJson (names.map Name.toString))]
    IO.println record.compress
