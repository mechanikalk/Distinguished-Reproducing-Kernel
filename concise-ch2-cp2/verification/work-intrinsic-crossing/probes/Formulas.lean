import CrossEntry
import Lean

/-! Report the complete dependencies of each defining formula separately
from those needed to prove its correctness. -/
open Lean
set_option maxHeartbeats 0

open Elab Command in
run_cmd do
  let env ← getEnv
  let ns := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
  let roots : List Name := [`CrossAdd, `CrossAt, `Crossing, `CrossCube, `CrossDual, `CrossStar, `CrossPair, `CrossForm, `CrossDenominator, `CrossDomain, `CrossMetric, `CrossQuadrance, `CrossSpread, `CrossDifference, `CrossPower, `CrossBit, `CrossBoth, `CrossEitherBit, `CrossMul, `CrossSquare, `CrossStep, `CrossValue, `chordWord, `Chord]
  let mut report := #[]
  for n in roots do
    let name := ns ++ n
    let some (.defnInfo _) := env.checked.get.find? name | throwError "Missing formula {name}"
    let (_, deps) := ((CollectAxioms.collect name).run env).run {}
    unless deps.axioms.isEmpty do throwError "Axiom in {name}"
    let ids := deps.visited.toList.toArray.qsort Name.lt
    report := report.push (n.toString, toJson (ids.map Name.toString))
  IO.println (Json.mkObj report.toList).pretty
