import ReadingEntry
import Lean

/- Independent disclosure of the inputs to the criterion. Traverse
   definitions without traversing any proof of the criterion itself. -/
open Lean
open Concise.NativeIncidenceDiagram
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
set_option maxHeartbeats 0

open Elab Command in
run_cmd do
  let env ← getEnv
  let roots : List Name := [``Readings.Selected, ``OrbitSource, ``Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HasReturn, ``RowQuadrance,
    ``Readings.Reading, ``Readings.MovesFrame, ``Readings.Distinguishes, ``Readings.Determines,
    ``Readings.Recurrent, ``Readings.Recurs, ``Readings.Contacts, ``Readings.Compatible, ``Readings.Observed]
  let mut report := #[]
  for n in roots do
    let some _ := env.checked.get.find? n | throwError "Missing input {n}"
    let (_, deps) := ((CollectAxioms.collect n).run env).run {}
    unless deps.axioms.isEmpty do throwError "Axiom in {n}"
    let ids := deps.visited.toList.toArray.qsort Name.lt
    report := report.push (n.toString, toJson (ids.map Name.toString))
  IO.println (Json.mkObj report.toList).pretty
