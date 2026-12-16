import ReturnBareTurnForward
import Lean
set_option genInjectivity false
set_option maxHeartbeats 0
set_option maxRecDepth 16000
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let roots : List Name := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wt_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wt_forget,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wt_required,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wt_overlap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wt_stage,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wt_relay,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wt_relay_of,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wt_bridge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wt_step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wt_forward_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wt_forward_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wt_every,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wt_restore]
  let mut closure : CollectAxioms.State := {}
  for r in roots do
    unless env.contains r do throwError "missing {r}"
    let (_, next) := ((CollectAxioms.collect r).run env).run closure
    unless next.axioms.isEmpty do throwError "axioms in {r}"
    closure := next
  let mut thms : Nat := 0
  for n in closure.visited.toList do
    let some info := env.checked.get.find? n | throwError "missing {n}"
    if let .thmInfo _ := info then thms := thms + 1
    if info.isAxiom || info.isUnsafe || info.isPartial then throwError "unsafe dependency {n}"
    if (`Nat).isPrefixOf n || (`Bool).isPrefixOf n then throwError "forbidden {n}"
    for fragment in ["FieldModel.", "ClaudeModel.", "ThirdLab.", "ThreeField.", "Hamilton.",
                     "ge_first", "gp_exists", "ge_pair_match",  "Projective.form", "rf_conditions", "Mathlib."] do
      if n.toString.contains fragment then throwError "unexpected dependency {n}"
  logInfo m!"{roots.length} roots, {closure.visited.toList.length} declarations, {thms} theorem proofs. Clean."
