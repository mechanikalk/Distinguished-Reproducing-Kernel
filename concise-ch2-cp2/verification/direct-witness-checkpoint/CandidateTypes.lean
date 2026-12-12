import Lean
import Concise.ConstructiveWitness
open Lean Elab Command
set_option pp.universes true
set_option pp.explicit true
run_cmd do
  let env ← getEnv
  let names := #[`Concise.ConstructiveWitness.decode_encoded,
    `Concise.ConstructiveWitness.decode_children_encoded, `Concise.ConstructiveWitness.check_encoded,
    `Concise.ConstructiveWitness.accepted_encoded, `Concise.ConstructiveWitness.legacy_accepts_encoded]
  let mut rows : Array Json := #[]
  for n in names do
    let some i := env.checked.get.find? n | throwError "Missing {n}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString),("universes",toJson (i.levelParams.map Name.toString)),
      ("type",toJson (reprStr i.type)),("axioms",toJson ((← collectAxioms n).map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2WitnessRoundtrip/Candidate/candidate-public-types.json" (Json.arr rows).pretty
  logInfo "Exported five complete candidate public types/universes"
