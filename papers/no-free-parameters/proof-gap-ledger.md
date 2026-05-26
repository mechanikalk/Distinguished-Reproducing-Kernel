# FPL Proof Gap Ledger

This ledger tracks the five upstream theorem gaps exposed by comparing the
current Lean development with the stronger manuscript-level FPL narrative.

The current Lean theorem ladder is intentionally conditional: it proves the
final composition from structured inputs. The work below is about replacing
some of those inputs by derived theorem packages.

## Five Problems

1. **Well-posed exact closure.**
   Define the formal well-posedness package for exact closure, including the
   state space, closure transform, kernel component, admissible topology, and
   closure stability requirements.

2. **Regularity and separation from well-posedness.**
   Prove that well-posed exact closure supplies the analytic constraints needed
   by the DRK/FPL layers: holomorphic or analytic kernel sections, positive
   diagonal, admissible geometry, and point-separating normalized overlap.

3. **Scalar-only obstruction from the intended closure/residue operator.**
   Replace the current scalar-obstruction input by a theorem from the actual
   closure/residue construction, or explicitly keep FPL conditional on scalar
   obstruction.

4. **Rank-one exterior absorber from exact closure.**
   Replace the current rank-one exterior input by a theorem that exact closure
   selects a rank-one absorber. This absorber must be distinguished from the
   full Kähler Hessian, which is generally not rank one in the Bergman ball.

5. **Analytic boundary-transfer and factorization data.**
   Prove the boundary-transfer and factorization packages used by the BSO/GBR
   layers from the intended analytic boundary/residue construction.

## Problem 3: Scalar-Only Obstruction

### Current Lean Status

Lean currently treats scalar-only obstruction as structured input:

- `NoFreeParameters.ScalarOnlyObstruction`
- `BoundaryScalarObstruction.PurelyScalarBoundaryObstruction`
- `SelectionHypothesesData.scalarOnly`
- `UnifiedExactNormalizationData.scalarOnly`

Downstream FPL proofs consume this data correctly. Lean does not currently
claim that the displayed Bergman closure integral proves scalarity.

### Mathematical Risk

The review's proposed Bergman-ball calculation challenges the printed closure
formula: the leading boundary-divergent ratio may be nonconstant even in
complex dimension two. If that calculation applies to the intended operator,
then the manuscript must not claim scalarity from that formula.

### Fix Paths

Path A: **derive scalarity from a corrected closure/residue operator.**

- Define the intended closure/residue operator precisely.
- Identify the exact residue projection used by FPL.
- Prove that the residue projected by that operator is scalar under
  well-posed exact closure.
- Show that the review's nonconstant angular term is either outside the
  projected residue or is cancelled by a formally specified normalization.

Path B: **keep FPL conditional.**

- State the FPL theorem as:
  given exact non-projective closure, scalar-only obstruction, boundary
  rigidity, global topology, and exterior absorption data, the ladder selects
  canonical `CH^2`.
- Move any unproved scalarity derivation into a conjecture or companion target.
- Update prose so scalar obstruction is not presented as already derived from
  the displayed integral.

### Near-Term Work

1. Recompute the review's `B^2` angular-average test in a small checked note.
2. Decide whether the current displayed closure operator is the intended one.
3. If it is intended, formalize the counterterm/projection needed to recover
   scalar residue, or downgrade the scalarity claim to an assumption.
4. Add a Lean-facing source object, likely:
   `ClosureResidueData` or `ScalarClosureResidueData`, whose fields specify
   the operator, residue projection, and scalarity theorem.

## Problem 4: Rank-One Exterior Absorber

### Current Lean Status

Lean currently treats rank-one absorption as structured input:

- `SectionAbsorber.exteriorRank`
- `RankOneExteriorData.exteriorRank_eq_one`
- `ExteriorAbsorptionData.rankOneExterior`
- `ExteriorAbsorptionData.complexDimension_eq_two`

The actual dimension theorem is arithmetic:

`n - 1 = 1 -> n = 2`.

Lean does not prove that the full Kähler Hessian or the full
`partial partialbar` contrast form is rank one.

### Mathematical Risk

If the manuscript identifies the absorber with the full form
`partial partialbar d_A`, the rank-one claim is false in the standard Bergman
ball: at the basepoint this form is full rank. Therefore the absorber used by
FPL must be a different object, such as a selected channel/line-projected
exterior component.

### Fix Paths

Path A: **define a separate rank-one absorber selected by exact closure.**

- Introduce a formal absorber object distinct from the full Kähler metric.
- Give it a channel, image line, exterior rank, and boundary contact degree.
- Prove exact closure selects this absorber rather than the full Hessian.
- Then the existing Lean `RankOneExteriorData` can become the conclusion of
  that theorem instead of an input.

Path B: **weaken dimension selection.**

- State dimension forcing conditionally:
  if the exact branch admits a rank-one exterior absorber compatible with
  boundary contact degree, then `n = 2`.
- Make clear that full Bergman `partial partialbar d_A` is not the absorber
  used in the argument.

### Near-Term Work

1. Add a notation distinction in the manuscript:
   full Kähler form versus selected exterior absorber.
2. Decide what exact-closure selection principle should produce the absorber.
3. Add a Lean theorem target, likely:
   `WellPosedExactClosure.rankOneExteriorData`
   or
   `ExactClosureAbsorberData.toRankOneExteriorData`.
4. Preserve the existing arithmetic proof in `Dimension.lean`; only replace the
   upstream source of `RankOneExteriorData`.

