# Kernel geometry and covering: checked scope

The covering predicate is now a **conclusion** in
`Drk/Papers/NoFreeParameters/KernelGeometryCover.lean`. No covering axiom or
`sorry` is used. No datum definition has been strengthened.

The subsequent [kernel geometry bridge](kernel-geometry-bridge.md) derives
local charts, exact kernel return and preservation of the CH2 distance
formula for the constructed canonical return. It also connects verified
whole-state action formulas to admitted-domain covering using predecessors.
The arbitrary-target complete-copy theorem below retains its stated scope;
the bridge does not assume that every admitted state has a global ball chart.

## Complete geometric copy

`CH2_surjective_covering` uses:

1. A complete metric realization `M` of the whole two-complex-dimensional
   ball, with its given chart `χ`.
2. A connected target `N`.
3. The fixed CH2 kernel-distance formula on both spaces.
4. Exact kernel comparison under the copy map `f : M → N`.
5. Full-dimensional local charts for this copy map (`IsLocalHomeomorph f`).

It concludes that `f ∘ χ.symm` is a **surjective covering map** from the
simply connected CH2 ball to `N`, and preserves the specified CH2 distances.
The proof derives isometry from the same kernel values, closed image from
completeness, open image from local charts, and surjectivity from connectedness.
Because this map is globally isometric, the proof actually gives a
homeomorphism: this covering has one sheet.

The distance convention is fixed before evaluation:

\[
d(z,w)=2\operatorname{arcosh}\!\left[
\left(\frac{|K(z,z)|\,|K(w,w)|}{|K(z,w)|\,|K(w,z)|}\right)^{1/6}
\right],
\]

where the exponent applies **inside** `arcosh`; equivalently the expression
is `2 * arcosh ((|Kzz|*|Kww|/(|Kzw|*|Kwz|))^(1/6))`.
The kernel is the existing weight-three ball kernel. This is the metric
scale convention with holomorphic sectional curvature -1, following the
[complex hyperbolic distance formula in Parker's notes, section 2](https://www.maths.dur.ac.uk/users/j.r.parker/img/NCHG.pdf).
No kernel or measure is rescaled after reproduction. The metric realization
equalities remain explicit inputs; this file does not construct a Riemannian
metric instance or prove its equivalence to a tensor Hessian.

## Connection to the reproductive datum

`admittedReturn` is the existing produced whole-state action, restricted to
the admitted domain. `admittedReturn_surjective` proves that it is onto
using the datum's **predecessor clause**. Forward reproduction supplies
renewed admission.

`admitted_covering_of_scalar_conclusions` then connects the existing joint
return to a covering on that admitted domain. Its remaining realization
inputs are the metric readout and the formula identifying the returned
kernel section with the produced admitted state. It needs **no extra
surjectivity, openness, connectedness, or completeness assumption on the
admitted domain**. The existing Hilbert space is still complete, as in the
scalar-return theorem it consumes.

`admitted_covering_of_maintained_kernel` explicitly identifies this RKHS
kernel and metric with `P.kernel`, through the maintained-kernel realization
equality already used in the joint recursive development.

`admitted_recursive_covering_of_scalar_conclusions` proves that every
iterate of that same whole-state action is a covering. This is a theorem
about the admitted-state domain, not a replacement of the CH2 spatial
covering by a map on the Hilbert space.

## What has not been silently claimed

The complete-copy theorem starts with a whole complete CH2 copy. It does
not extend one small local patch to such a copy. The general Riemannian
local-isometry extension theorem remains outside this file.

The abstract `ClosureProposal` does not yet construct the point metric,
the full-dimensional geometric charts, or their identification with the
kernel realization. The covering implication is proved; extracting all
of these geometric inputs from the datum remains a separate connection.
In particular, the predecessor theorem alone does not identify the space
of admitted states with the geometry inside one state.

## Verification

Run from the v2 project root:

```sh
lake build Drk.Papers.NoFreeParameters
lake env lean -DwarningAsError=true checks/KernelGeometryCoverChecks.lean
```

The audit includes a non-identity sign-reversing return on the admitted
slice `{(1,t) : t ∈ ℝ}` of a two-coordinate whole-state space. Its fixed
linear kernel determines the slice metric. The admitted slice is not open
in the ambient plane; the covering is proved on the admitted domain using
predecessors. The test is not offered as a DRK selection counterexample.
