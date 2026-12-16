import ReturnColumnAxis
import ReturnColumnStrength
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 24000
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
run_cmd do
  let env ← getEnv
  let mut closure : CollectAxioms.State := {}
  for root in [``col_axis, ``col_axis_of_model, ``col_axis_of_cover, ``col_axis_bridge, ``col_axis_iff, ``col_solution_iff, ``col_model, ``col_codes, ``col_columns, ``col_sym, ``col_read, ``col_model_iff, ``col_model_sym, ``col_asymmetric, ``col_compose, ``col_bridge, ``col_frame, ``col_datum, ``col_phase, ``col_universal, ``col_quotients, ``col_universal_iff, ``col_predicate_iff, ``col_pred_ext, ``col_membership, ``col_literal_iff, ``col_literal_propext, ``col_literal_model] do
    let (_, c) := ((CollectAxioms.collect root).run env).run closure
    unless c.axioms.isEmpty do throwError s!"Axiom {root}"
    closure := c
  for n in closure.visited.toList do
    if [`Nat,`Bool,`Concise.FieldModel,`Concise.ClaudeModel,`Concise.Hamilton,`Concise.ThirdLab,`Concise.ThreeField,`Mathlib].any (fun p => p.isPrefixOf (privateToUserName n)) then throwError s!"Unexpected {n}"
  IO.println s!"Clean {closure.visited.toList.length}"
