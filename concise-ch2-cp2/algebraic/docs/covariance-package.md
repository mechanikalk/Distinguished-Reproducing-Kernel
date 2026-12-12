# Projective-Unitary Covariance Package

Status: C2.5 manuscript layer developed; Lean Stage 6 checks the raw
algebraic preservation lemmas.

The algebraic calculus must be invariant under Hermitian projective isometries.
For the analytic complex model this means `U(2,1)` and its projectivization
`PU(2,1)`.  Over a general field with involution it means invertible linear
maps preserving the Hermitian form.

## Definition Target

An algebraic CH2 covariance map is an invertible semilinear-free linear map
`g : V -> V` satisfying

```text
h(g z, g w) = h(z,w).
```

The projective action sends `[z]` to `[g z]`.  Because `g` preserves
diagonal values, it preserves the negative/null/positive strata over `C` and
the null/chosen-polarity strata in the starred-field layer.

## Core Theorems

| ID | Status | Statement |
| --- | --- | --- |
| COV.1 | proved | `g` preserves projective equivalence. |
| COV.2 | proved | `g` preserves null, internal, and external/pole strata. |
| COV.3 | proved | `eta_H`, `q_H`, and the two-point Gram determinant are invariant. |
| COV.4 | proved | polar spread is invariant on positive-pole pairs. |
| COV.5 | proved | triple products are invariant, hence their phase classes are invariant. |
| COV.6 | proved | cross-ratios are invariant on denominator-nonzero quadruples. |
| COV.7 | proved | chain incidence `h(x,p)=0`, geodesics, chains, and chain cross-ratios are invariant. |
| COV.8 | proved | on the boundary, the induced map preserves the CR/contact class. |
| COV.9 | proved conditionally in ball chart | normalized ball kernels transform by automorphy factors once the standard ball automorphy factor is chosen. |

## Proof Strategy

COV.1--COV.7 are algebraic: substitute `h(gz,gw)=h(z,w)` into each
definition.  COV.8 is the same preservation applied to the tautological
boundary contact form `alpha_x(v)=Im h(v,x)`.  COV.9 is recorded in the
manuscript as the standard automorphy-factor calculation in a ball chart; the
global kernel-extension roadmap still handles boundary-limit compatibility and
the full analytic kernel package.

Lean-facing target:

```text
formalization/Stage6CH2CovarianceTarget.lean
```

First checked algebraic lemmas:

```text
RawCovariantHermitianForm.Isometry.pairing_map
RawCovariantHermitianForm.Isometry.pairingZero_map
RawCovariantHermitianForm.Isometry.pairNumerator_map
RawCovariantHermitianForm.Isometry.pairDenominator_map
RawCovariantHermitianForm.Isometry.gramDet2_map
RawCovariantHermitianForm.Isometry.tripleProduct_map
RawCovariantHermitianForm.Isometry.crossRatio_map
```
