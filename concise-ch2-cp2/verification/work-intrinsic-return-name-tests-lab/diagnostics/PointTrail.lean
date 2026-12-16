import ReturnPointFailure
import ReturnPointEvaluation
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 24000
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
run_cmd do
  let env ← getEnv
  let mut closure : CollectAxioms.State := {}
  for root in [``pt_names, ``pt_get, ``pt_pull, ``pt_marks, ``pt_bridge, ``pt_radial, ``pt_original, ``pt_at_unit, ``pt_turn, ``pt_line, ``pt_pair, ``pt_endpoints, ``pt_shift, ``pt_step, ``pt_repeat, ``pt_tests, ``pt_single, ``pt_opposite, ``pt_no_axis, ``pt_no_squares, ``pt_no_solution, ``pt_obstruction] do
    let (_, c) := ((CollectAxioms.collect root).run env).run closure
    unless c.axioms.isEmpty do throwError s!"Axiom {root}"
    if c.visited.contains `Nat || c.visited.contains `Bool then
      IO.println s!"Unexpected {root}"
    else
      closure := c
  for n in closure.visited.toList do
    if [`Nat,`Bool,`Concise.FieldModel,`Concise.ClaudeModel,`Concise.Hamilton,`Concise.ThirdLab,`Concise.ThreeField,`Mathlib].any (fun p => p.isPrefixOf (privateToUserName n)) then throwError s!"Unexpected {n}"
  IO.println s!"Clean {closure.visited.toList.length}"
