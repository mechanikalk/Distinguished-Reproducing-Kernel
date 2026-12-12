import NoncompactPairing
import Lean
set_option maxHeartbeats 0

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if env.header.moduleNames[idx]! == `NoncompactPairing then some n else none).toArray.qsort Name.lt
  for n in #[`Concise.NoncompactPairing.anchor, `Concise.NoncompactPairing.tail,
      `Concise.NoncompactPairing.affine_diagonal_expand,
      `Concise.NoncompactPairing.opposite_scales_in_ball,
      `Concise.NoncompactPairing.form_eq_of_ball_diagonal,
      `Concise.NoncompactPairing.noncompact_kernel_pairing_unique,
      `Concise.NoncompactPairing.noncompact_kernel_pairing_exists_unique,
      `Concise.NoncompactPairing.noncompact_kernel_projection_exists_unique,
      `Concise.NoncompactPairing.noncompact_kernel_quadrance_spread] do
    unless names.contains n do throwError "Missing source declaration {n}"
  let mut rows : Array Json := #[]
  for n in names do
    let kind ← match env.checked.get.find? n with
      | some (.thmInfo _) => pure "theorem"
      | some (.defnInfo _) => pure "definition"
      | _ => throwError "Unexpected declaration kind {n}"
    let axes := (← collectAxioms n).qsort Name.lt
    unless axes.all (#[`propext, `Quot.sound, `Classical.choice].contains ·) do
      throwError "Unexpected axiom {n}: {axes}"
    rows := rows.push <| Json.mkObj [("name", toJson n.toString),
      ("kind", toJson kind), ("axioms", toJson (axes.map Name.toString))]
  IO.println ((Json.mkObj [("status", toJson "passed"),
    ("owned_declarations", toJson names.size), ("rows", toJson rows)]).pretty)
