import ReturnBareAxis
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 24000
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
run_cmd do
  let env ← getEnv
  let mut closure : CollectAxioms.State := {}
  for root in [``wa_square, ``wa_axis, ``wa_saturate, ``wa_square_of, ``wa_forward, ``wa_backward, ``wa_stage, ``wa_row, ``wa_positive, ``wa_reach, ``wa_simple, ``wa_distinct] do
    let (_, c) := ((CollectAxioms.collect root).run env).run closure
    unless c.axioms.isEmpty do throwError s!"Axiom {root}"
    closure := c
  for n in closure.visited.toList do
    if [`Nat,`Bool,`Concise.FieldModel,`Concise.ClaudeModel,`Concise.Hamilton,`Concise.ThirdLab,`Concise.ThreeField,`Mathlib].any (fun p => p.isPrefixOf (privateToUserName n)) then throwError s!"Unexpected {n}"
  IO.println s!"Clean {closure.visited.toList.length}"
