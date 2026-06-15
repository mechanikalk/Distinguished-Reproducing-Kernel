# Lean Map: Sectoral Entropic Complexity In CH2

Canonical Lean modules for this paper may eventually live under:

- `Drk.Papers.CH2SectoralEntropicComplexity`
- `Drk.Papers.CH2SectoralEntropicComplexity.Basic`
- `Drk.Papers.CH2SectoralEntropicComplexity.Sectors`
- `Drk.Papers.CH2SectoralEntropicComplexity.Diagrams`
- `Drk.Papers.CH2SectoralEntropicComplexity.Infinity`
- `Drk.Papers.CH2SectoralEntropicComplexity.Work`

## Prospective Imports

The first pass should depend on abstract interfaces:

- `Drk.Papers.LogicalityIncompleteness.Basic`
- `Drk.Papers.CH2AdmissibilityMathematics.Basic`
- `Drk.Papers.NoFreeParameters.Basic`

Later passes can import geometry/analysis modules for geodesics, integrals,
and exponential decay.

## Prospective Objects

- `FormalPresentation`: syntactic description of a construction.
- `AdmissiblyEquivalentPresentations`: equivalence relation on presentations
  that realize the same admissible construction.
- `CH2AdmissibleConstruction`: structure with an admissible interpretation
  into the CH2 branch.
- `IntrinsicInvariant`: predicate saying a quantity is invariant under
  admissible equivalence.
- `CH2Sector`: sectoral interface with admissible states, admissible paths,
  entropy density, and interface rules.
- `SectorPath`: admissible transport/geodesic-like path in a sector.
- `SectoralEntropyCost`: entropy-density-weighted path cost.
- `SectorInterface`: admissible gluing data between incident sectoral pieces.
- `SectoralCompositionDiagram`: graph-like decomposition of a construction
  into sectoral paths.
- `DiagramCost`: edge entropy plus bridge/interface cost.
- `CH2Complexity`: infimum over diagram costs.
- `WorkWitness`: admissible work predicate realizing a computation or
  consensus transition.
- `WorkRealizedComputation`: computation whose valid transitions are
  determined by work witnesses.

## Prospective Theorems

- `existence_precedes_complexity`
- `presentationCost_not_intrinsic`
- `sectoralGeodesicCost_nonneg`
- `diagramCost_nonneg`
- `ch2Complexity_wellDefined`
- `complexity_finite_iff_finiteCostDiagram`
- `sector_determines_complexity`
- `complexity_subadditive_comp`
- `complexity_inf_decomposition`
- `syntacticLength_not_intrinsic`
- `cuspRay_entropy_finite`
- `infiniteSyntax_finiteComplexity`
- `hilbertHotel_sectoralCost`
- `gabrielHorn_sectoralCost`
- `workRealized_complexity`
- `poem_pow_witnessComplexity`
- `math_complexity_sectoral_entropy`

## Suggested Data Model

First keep the model lightweight and algebraic:

```lean
structure CH2Sector where
  State : Type u
  Admissible : State -> Prop
  Path : State -> State -> Type v
  pathAdmissible : {a b : State} -> Path a b -> Prop
  entropyCost : {a b : State} -> Path a b -> ENNReal

structure SectorEdge (Sectors : Type u) where
  sector : Sectors
  source : Nat
  target : Nat

structure SectoralDiagram (Sectors : Type u) where
  vertices : Finset Nat
  edges : Finset (SectorEdge Sectors)
  bridgeCost : Nat -> ENNReal
  edgeCost : SectorEdge Sectors -> ENNReal
```

Then define:

```lean
def diagramCost (D : SectoralDiagram Sectors) : ENNReal :=
  (D.edges.sum fun e => D.edgeCost e) +
  (D.vertices.sum fun v => D.bridgeCost v)
```

For `CH2Complexity`, use an infimum over a set of admissible diagrams:

```lean
def CH2Complexity (M : Construction) : ENNReal :=
  sInf {c : ENNReal | exists D, Realizes D M /\ c = diagramCost D}
```

The actual Lean signature will depend on the existing construction and
admissibility interfaces.

## Near-Term Formalization Path

1. Define `FormalPresentation` and admissible equivalence of presentations.
2. Define `IntrinsicInvariant` and prove that syntactic length is not
   intrinsic when equivalent presentations have unequal lengths.
3. Import or stub `CH2AdmissibleConstruction`.
4. Prove `existence_precedes_complexity` from the admissibility predicate.
5. Define `CH2Sector` with a generic `entropyCost` first; postpone analytic
   integrals.
6. Define finite `SectoralDiagram`.
7. Define `diagramCost` as a finite sum in `ENNReal`.
8. Define `CH2Complexity` as `sInf` over diagram costs.
9. Prove nonnegativity and the finite-cost criterion.
10. Prove compositional subadditivity by constructing a glued diagram.
11. Add a discrete exponential cusp model for Hilbert's hotel.
12. Prove the finite geometric-tail estimate for the shifted weighted rooms.
13. Add a continuous exponential estimate for cusp rays once integrals are
    available.
14. Define `WorkWitness` and state the PoEM/proof-of-work bridge as an
    abstract theorem over witness cost.

## Cusp Tail Sketch

Discrete version:

```lean
structure ExpCuspWeights where
  C : Real
  alpha : Real
  C_pos : 0 < C
  alpha_pos : 0 < alpha

def weight (W : ExpCuspWeights) (n : Nat) : Real :=
  W.C * Real.exp (-(W.alpha * (n + 1)))
```

Expected theorem:

```lean
theorem shifted_tail_le_total (W : ExpCuspWeights) :
    (tsum fun n => ENNReal.ofReal (weight W (n + 1))) <=
    (tsum fun n => ENNReal.ofReal (weight W n)) := by
  -- follows from positivity and tail inclusion / geometric decay
  sorry
```

Continuous version:

```lean
def rayDensity (C alpha t : Real) : Real :=
  C * Real.exp (-(alpha * t))
```

Expected theorem:

```lean
theorem exponential_ray_cost_finite
    {C alpha : Real} (hC : 0 < C) (ha : 0 < alpha) :
    IntegrableOn (fun t => rayDensity C alpha t) (Set.Ici 0) := by
  sorry
```

## Guardrails

- Keep geodesic language flexible until the CH2 geometry API is ready.
  Early formalization can use admissible paths with assigned entropy cost.
- Do not conflate "finite syntactic description" with "finite intrinsic
  complexity."  The latter requires finite sectoral diagram cost.
- Do not conflate "infinite syntax" with "infinite complexity."  The cusp
  examples are precisely counterexamples after admissible realization.
- Keep PoEM/proof-of-work claims scoped to systems where a work witness is an
  admissible transition predicate.
- Avoid importing category theory unless diagram composition genuinely needs
  it.  A finite graph model is enough for the first Lean pass.
