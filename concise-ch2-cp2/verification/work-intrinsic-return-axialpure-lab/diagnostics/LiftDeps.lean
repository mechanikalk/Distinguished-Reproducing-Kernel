import ReturnPureLift
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 24000
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
run_cmd do
  let env ← getEnv
  let mut closure : CollectAxioms.State := {}
  for root in [``pure_lift_solution] do
    let (_, c) := ((CollectAxioms.collect root).run env).run closure
    unless c.axioms.isEmpty do throwError s!"Axiom {root}"
    closure := c
  for n in closure.visited.toList do
    if [`Nat,`Bool,`Concise.FieldModel,`Concise.ClaudeModel,`Concise.Hamilton,`Concise.ThirdLab,`Concise.ThreeField,`Mathlib].any (fun p => p.isPrefixOf (privateToUserName n)) then throwError s!"Unexpected {n}"
  IO.println s!"Clean {closure.visited.toList.length}"
