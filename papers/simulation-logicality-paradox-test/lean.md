# Lean Map: Simulation Logicality And The Paradox Test

Canonical Lean modules for this paper may eventually live under:

- `Drk.Papers.SimulationLogicality`
- `Drk.Papers.SimulationLogicality.Basic`
- `Drk.Papers.SimulationLogicality.Realization`
- `Drk.Papers.SimulationLogicality.Paradox`
- `Drk.Papers.SimulationLogicality.Perfect`
- `Drk.Papers.SimulationLogicality.Cost`

## Prospective Imports

The first pass should build on the logicality and CH2-admissibility layers:

- `Drk.Papers.LogicalityIncompleteness.Basic`
- `Drk.Papers.LogicalityIncompleteness.Admissibility`
- `Drk.Papers.CH2AdmissibilityMathematics.Basic`
- `Drk.Papers.CH2SectoralEntropicComplexity.Basic`

## Prospective Objects

- `BaseReality`: realized domain with admissible states, admissible
  transitions, and reproduction.
- `SimulatedWorld`: simulated states, transitions, observations, and a
  realization map.
- `RealizationMap`: maps simulated states/transitions into base
  states/transitions.
- `LogicalSimulation`: preservation of admissibility, transitions,
  reproduction, and observation typing.
- `PureFormalSimulation`: simulation syntax before admissible realization.
- `RealityValue`: imported or aliased from CH2-admissibility.
- `ObservedClaim`: typed claim/report inside an observed world.
- `GenuineObservedParadox`: co-realized incompatible claims under the same
  admissible typing.
- `FaithfulPresentation`: observation/presentation map preserving base
  logicality.
- `PerfectLogicalSimulation`: faithful simulation preserving all relevant
  value-domain relations.
- `ExactSimulationCost`: sectoral entropy cost of a faithful base
  realization.

## Prospective Theorems

- `simulation_subordination`
- `simulation_logicality`
- `logicalSimulation_no_genuineParadox`
- `no_free_simulation`
- `substrate_nonErasure`
- `simulation_scope_guardrail`
- `base_no_genuineParadox`
- `paradox_test`
- `paradox_artifact_not_baseFailure`
- `perfectSimulation_no_paradox`
- `paradox_indistinguishability`
- `simulation_not_disproved`
- `no_free_exact_simulation`
- `logicalSimulation_mirrors_base`

## Suggested Data Model

Start with a generic base interface:

```lean
structure BaseReality where
  State : Type u
  Admissible : State -> Prop
  Step : State -> State -> Prop
  reproduces :
    forall {a b : State}, Admissible a -> Step a b -> Admissible b
```

Then simulated worlds:

```lean
structure SimulatedWorld (B : BaseReality) where
  SState : Type u
  SAdmissible : SState -> Prop
  SStep : SState -> SState -> Prop
  realizeState : SState -> B.State
  realizes_admissible :
    forall {s}, SAdmissible s -> B.Admissible (realizeState s)
  realizes_step :
    forall {s t}, SStep s t -> B.Step (realizeState s) (realizeState t)
```

Logical simulation:

```lean
structure LogicalSimulation (B : BaseReality) (S : SimulatedWorld B) : Prop where
  sim_reproduces :
    forall {s t}, S.SAdmissible s -> S.SStep s t -> S.SAdmissible t
  base_preserves :
    forall {s t}, S.SAdmissible s -> S.SStep s t ->
      B.Admissible (S.realizeState t)
```

The second field may become redundant if it follows from `B.reproduces` and
`S.realizes_step`; keep it explicit in the first pass for readability.

## Paradox Interface Sketch

Represent claims as typed observations:

```lean
structure ObservedClaim (WState : Type u) where
  carrier : WState -> Prop
  negCarrier : WState -> Prop
  incompatible : forall w, carrier w -> negCarrier w -> False
```

Then a genuine paradox can be encoded as a contradiction between the
definition and an alleged co-realization.  More flexibly:

```lean
structure GenuineObservedParadox (WState : Type u) where
  A : WState -> Prop
  notA : WState -> Prop
  sameTyping : Prop
  realizedA : exists w, A w
  realizedNotA : exists w, notA w
  incompatible : forall w, A w -> notA w -> False
```

This will need tightening.  The intended mathematical content is same-domain,
same-typing co-realization, not merely two claims true at different states.

## Near-Term Formalization Path

1. Define `BaseReality`.
2. Define `SimulatedWorld` over a base.
3. Prove `simulation_subordination` from the realization fields.
4. Define `LogicalSimulation`.
5. Prove `simulation_logicality` by applying base reproduction and simulation
   preservation.
6. Define a strict `GenuineObservedParadox` predicate.
7. Prove `base_no_genuineParadox` as a contradiction with reproduction.
8. Define `FaithfulPresentation`.
9. Prove `paradox_test`: paradox plus faithful base presentation contradicts
   base logicality.
10. Define `PerfectLogicalSimulation` as faithful presentation plus logical
    simulation.
11. Prove `paradox_indistinguishability`.
12. Import sectoral complexity only for the final cost theorem.
13. State `no_free_exact_simulation` using an explicit monotonicity hypothesis:
    faithful realization does not lower preserved complexity.

## Guardrails

- Do not formalize simulation impossibility.
- The theorem is about logical simulations, not arbitrary formal simulators.
- Keep "paradox" strict enough that ordinary uncertainty or incompatible
  models do not trigger the test.
- Perfect logical simulation should remain consistent with all theorems.
- The cost theorem depends on a monotonicity assumption from the sectoral
  complexity framework.
- Avoid category-theory machinery until the map-based version is insufficient.
