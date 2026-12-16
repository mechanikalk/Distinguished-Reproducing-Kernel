import Lean
open Lean
run_cmd do
  let env ← getEnv
  let collectScope (pool : Std.HashMap Name ConstantInfo) (roots : List Name) :
      IO (Std.HashMap Name ConstantInfo) := do
    let mut closure : CollectAxioms.State := {}
    for r in roots do
      let (_, next) := ((CollectAxioms.collect r).run env).run closure
      unless next.axioms.isEmpty do throw (IO.userError s!"Axioms in scope {r}")
      closure := next
    let mut picked : Std.HashMap Name ConstantInfo := {}
    for n in closure.visited.toList do
      let some item := pool[n]? | throw (IO.userError s!"Unchecked scope member {n}")
      picked := picked.insert n item
    return picked
  let test ← collectScope {} []
  IO.println s!"empty subset size {test.size}"
