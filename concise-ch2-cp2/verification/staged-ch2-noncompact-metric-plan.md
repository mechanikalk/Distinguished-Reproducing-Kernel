# Noncompact metric prerequisite and remaining construction

This is a scratch research checkpoint, not a proof that the noncompact metric readout is complete.

## Exact source and domain

The copied manuscript `algebraic/compact-dual-invariants/tex/main.tex:287–310` defines the pair modulus and states the noncompact readout `cosh²(d₋/2)=η₋` on the CH² ball. Its proof at 314–327 cites standard projective distance formulas. The intended scale here is therefore **2 arcosh √η**. The compact undoubled convention is separate.

`Concise/SignedCarrier.lean:19` gives the actual first-slot-linear form `h(x,y)=x₀ conjugate(y₀)−x₁ conjugate(y₁)−x₂ conjugate(y₂)`. Its sign and coordinate order differ from the manuscript's negative lift in signature (2,1); both whole-form sign and coordinate permutation leave the pair modulus unchanged. The present geometric domain is **positive rays**, `h(x,x).re>0`, modulo nonzero complex scaling. Non-null vectors alone are insufficient. `Concise/FourFamilySelection.lean:70` uses the corresponding sum-of-norm-squares ball. The scratch affine-lift lemma verifies exactly this positivity condition for `(1,z₀,z₁)`.

## Available actual lemmas

- `Concise/SignedCarrier.lean:29,35`: affine pairing and homogeneous scalar covariance.
- `Concise/QuadranceSpread.lean:56,62,117`: literal projection, its orthogonality, and its actual signed norm. No metric hypothesis occurs in these results.
- `Concise/CompactProjectionOptimality.lean:25–48`: a template relating the actual compact pairing to Euclidean Cauchy–Schwarz. It does not supply a reverse inequality for the noncompact form.
- Mathlib `Analysis/InnerProductSpace/PiL2.lean`: complex Euclidean inner product and finite-coordinate norm identities; `norm_inner_le_norm` is ordinary Cauchy–Schwarz.
- Mathlib `Analysis/SpecialFunctions/Arcosh.lean:77–133`: `cosh_arcosh`, `arcosh_eq_zero_iff`, `sinh_arcosh`, `arcosh_cosh`, `arcosh_nonneg`, `arcosh_le_arcosh`, and `continuousOn_arcosh`.

No verified pre-existing reverse-Cauchy or positive-orthogonal-complement theorem was found in the searched project sources. `Drk/Papers/NoFreeParameters/KernelGeometryCover.lean:354–358` defines a CH² readout formula; its later geometric transfer theorems assume `MetricFromKernel`. Those are not a source of metric axioms for this construction.

## Bounded new result

`CH2PositiveCone.lean` compares the negative two-coordinate tail with its ordinary complex Euclidean inner product. For positive `y`, orthogonality `h(v,y)=0` implies `energy(v)≤0`, with equality only for `v=0`; hence nonzero orthogonal vectors have strictly negative norm. Applying this to the literal projection yields

`energy(x) energy(y) ≤ normSq(h(x,y))`,

with equality exactly when `x=(h(x,y)/h(y,y))•y`. Both positive guards then give `η≥1` and equality iff proportional. This is the separation and arcosh-domain ingredient. The reverse inequality itself needs only positivity of `y`; the intended metric restricts both arguments to positive rays.

## Remaining metric proof

1. Normalize positive representatives to diagonal value one and phase-align the first and third against the middle representative, respecting first-slot linearity. Their real overlaps with the middle are `a,b≥1`.
2. For `u=x−a y` and `v=z−b y` in `y`'s orthogonal complement, derive Cauchy–Schwarz for the positive-definite form `−h` on that subspace. Include zero residuals; do not add nonzero residual assumptions.
3. Obtain `|h(x,z)|≤ab+√(a²−1)√(b²−1)=cosh(arcosh a+arcosh b)`. Monotonicity of arcosh and the factor two give the triangle inequality. This is still a proof obligation, not an imported premise.
4. Descend by actual nonzero complex scaling to positive rays, or use the global affine ball chart with an explicit equivalence to those rays. Equality above provides separation. Establish symmetry, nonnegativity and the readout directly.
5. Prove compatibility with the natural ball/positive-ray quotient topology. Continuity of the formula is one direction; the converse needs estimates or a local chart argument. The compact proof's compact-to-Hausdorff shortcut does not apply to this noncompact domain.

These steps construct an actual metric on CH² positive rays. Identifying an independently specified tensor's path-length distance, proving completeness, or extending any statement to the whole indefinite projectivization are separate obligations. None is claimed at this checkpoint. Complex and real fields, analytic inequalities, quotient principles and Lean's kernel foundations remain explicit dependencies; this is not an axiom-free replacement for them.
