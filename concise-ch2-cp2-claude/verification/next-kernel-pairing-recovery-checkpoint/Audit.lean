import PairingRecovery
import Lean
set_option maxHeartbeats 0

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if env.header.moduleNames[idx]! == `PairingRecovery then some n else none).toArray.qsort Name.lt
  unless names.size ≥ 9 do throwError "Incomplete pairing theorem census {names.size}"
  let mut rows : Array Json := #[]
  for n in names do
    let some (.thmInfo _) := env.checked.get.find? n
      | throwError "Unexpected non-theorem in pairing proof module: {n}"
    let axes := (← collectAxioms n).qsort Name.lt
    unless axes.all (#[`propext, `Quot.sound, `Classical.choice].contains ·) do
      throwError "Unexpected axiom {n}: {axes}"
    rows := rows.push <| Json.mkObj [("name", toJson n.toString),
      ("axioms", toJson (axes.map Name.toString))]
  IO.println ((Json.mkObj [("status", toJson "passed"),
    ("owned_theorems", toJson names.size), ("rows", toJson rows)]).pretty)
