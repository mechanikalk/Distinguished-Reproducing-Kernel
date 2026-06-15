# Lean Map: Prime Equation

Update started: 2026-06-04.

The first formal pass should encode the updated Logicality/CH2 spine without
pretending that classical prime theory has already been rebuilt.  The goal is
to create the correct interfaces and theorem names, not to promote ordinary
`Nat.Prime` as the primitive object.

## Planned Canonical Modules

- `Drk.Papers.PrimeEquation`
- `Drk.Papers.PrimeEquation.Basic`
- `Drk.Papers.PrimeEquation.Logicality`
- `Drk.Papers.PrimeEquation.GaussianBranch`
- `Drk.Papers.PrimeEquation.Nodes`
- `Drk.Papers.PrimeEquation.PrimeNodes`
- `Drk.Papers.PrimeEquation.EulerFactors`
- `Drk.Papers.PrimeEquation.ZetaInterface`
- `Drk.Papers.PrimeEquation.RiemannBridge`

## Imports / Upstream Interfaces

First pass may use abstract interfaces for these until the upstream Lean APIs
are stable:

- `Drk.Papers.Logicality`
- `Drk.Papers.CH2AdmissibilityMathematics`
- `Drk.Papers.FirstArithmeticShadow`
- FPL/CH2 branch-selection data

Do not import classical prime theory as the source of the paper.  Classical
prime theory may appear later as a shadow theorem after the Gaussian branch is
typed.

## Core Structures

Suggested first declarations:

```lean
/-- A closure datum for an arithmetic branch.  The carrier and rules are
simultaneously generated, not stipulated independently. -/
structure ArithmeticClosureDatum where
  Basis : Type u
  State : Type v
  closes : State -> Basis -> State -> Prop
  admitted : State -> Prop
  reproduces_admissibility : Prop

/-- Abstract witness that the arithmetic branch is CH2-admissible. -/
structure CH2ArithmeticAdmissible (A : ArithmeticClosureDatum) where
  interpreted_in_CH2 : Prop
  preserves_closure_value : Prop

/-- The forced Gaussian branch selected by FPL/CH2 closure. -/
structure ForcedGaussianBranch where
  carrier : Type u
  add : carrier -> carrier -> carrier
  mul : carrier -> carrier -> carrier
  norm : carrier -> Nat
  closure_owned : carrier -> Prop
  stable_representative : carrier -> Prop

/-- An admitted Gaussian arithmetic node. -/
structure GaussianNodeAdmissible (G : ForcedGaussianBranch) where
  val : G.carrier
  closure_owned : G.closure_owned val
  stable : G.stable_representative val

/-- Gaussian-rational node data, localized only at admitted nonzero nodes. -/
structure GaussianRationalNode (G : ForcedGaussianBranch) where
  num : GaussianNodeAdmissible G
  den : GaussianNodeAdmissible G
  den_nonzero : Prop
  localization_admissible : Prop

/-- Unit layer of the Gaussian branch. -/
structure GaussianUnitLayer (G : ForcedGaussianBranch) where
  isUnit : GaussianNodeAdmissible G -> Prop
  unit_action : GaussianNodeAdmissible G -> GaussianNodeAdmissible G ->
    GaussianNodeAdmissible G
  preserves_admissibility : Prop

/-- Prime node: admitted nonunit node with only unit factorizations. -/
structure PrimeNode (G : ForcedGaussianBranch)
    (U : GaussianUnitLayer G) where
  node : GaussianNodeAdmissible G
  nonunit : ¬ U.isUnit node
  irreducible_admissibly : Prop
```

The actual Lean version should replace placeholder `Prop` fields with
structured factorization predicates once the branch carrier is chosen.

## Theorem Targets

- `primeAuthority_requires_logicality`
- `arithmeticCarrier_rules_simultaneously_generated`
- `ch2ArithmeticAdmissible_of_FPLBranch`
- `firstArithmeticShadow_imported`
- `forcedGaussianBranch_of_CH2`
- `gaussianNodeAdmissible_representativeStable`
- `gaussianRationalNode_localization_admissible`
- `gaussianUnitLayer_normOne`
- `primeNode_unitInvariant`
- `primeNode_representativeInvariant`
- `rationalPrime_shadow_split`
- `rationalPrime_shadow_inert`
- `rationalPrime_shadow_ramified`
- `eulerFactor_of_primeNode`
- `eulerProduct_admittedPrimeNodes`
- `dedekindZetaInterface_forcedGaussianBranch`
- `riemannZeta_shadow_of_dedekind`
- `primeEquation_closure`
- `primeFormula_outsideClosure_metalogical`

## Main Dependency Chain

```text
ArithmeticClosureDatum
  -> CH2ArithmeticAdmissible
  -> ForcedGaussianBranch
  -> GaussianNodeAdmissible
  -> GaussianUnitLayer
  -> PrimeNode
  -> EulerFactor
  -> DedekindZetaInterface
  -> RiemannBridge
```

## Formalization Guardrails

- Avoid `Nat.Prime` as a primitive.  It can appear only as a later shadow
  theorem.
- Keep unit equivalence explicit before stating invariance of prime-node
  status.
- Keep localization explicit before admitting Gaussian-rational nodes.
- Keep infinite products and zeta interfaces abstract until the admissible
  prime-node class is available.
- The Riemann bridge should not state RH.  It should only expose the typed
  dependencies consumed by the Riemann-hypothesis manuscript.

## First Implementation Pass

1. Create `Basic.lean` with `ArithmeticClosureDatum`.
2. Create `GaussianBranch.lean` with `ForcedGaussianBranch`.
3. Create `Nodes.lean` with `GaussianNodeAdmissible` and
   `GaussianRationalNode`.
4. Create `PrimeNodes.lean` with `GaussianUnitLayer` and `PrimeNode`.
5. State, but do not prove analytically, the Euler/Dedekind interfaces.
6. Add theorem stubs as `Prop` fields or `axiom`-free conditional theorems
   over imported assumptions.
