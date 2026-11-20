import Particles
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Audit every declaration originating in every local imported module,
including private helpers, definitions, instances and generated declarations.
Only Lean's standard logical axioms are allowed. -/
set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut particleCount := 0
  let mut theoremCount := 0
  let mut roots : Array Name := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Particles).isPrefixOf mod || (`Drk).isPrefixOf mod ||
        (`HilbertPolya).isPrefixOf mod do continue
    roots := roots.push name
    count := count + 1
    if (`Particles).isPrefixOf mod then
      particleCount := particleCount + 1
      if info matches .thmInfo _ then theoremCount := theoremCount + 1
  if count == 0 || particleCount == 0 then throwError "Empty declaration audit"
  -- Share the visited set across roots: this audits the same transitive union
  -- without repeatedly traversing the large common mathlib dependency graph.
  let action : Lean.CollectAxioms.M Unit := do
    for name in roots do Lean.CollectAxioms.collect name
  let (_, result) := (action.run env).run {}
  for a in result.axioms do
    unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
      throwError "Unapproved axiom in local declaration closure: {a}"
  logInfo m!"PARTICLE_AUDIT total={count} particle={particleCount} particleTheorems={theoremCount} allowed=propext,Classical.choice,Quot.sound"
