# Separate future target: existence of the completion map

This is a proposed next theorem, not part of the frozen `Concise.FrameCompletion`
candidate, not compiled evidence, and not a claim that the scalar field has
been derived. The canonical candidate retains exactly the checked predecessor
scope and proof bodies.

Let `O = ![1,0,0]`, `X = ![0,1,0]`, and let `L` be the existing `numberLine`.
Consider actual vector-calibrated auxiliary completions

`(O, X, r, O + X + r)` and `(O, X, t, O + X + t)`.

Require `¬ Incident r L` and `¬ Incident t L`. In the current homogeneous
model these are exactly `r 2 ≠ 0` and `t 2 ≠ 0`. They imply that each triple
`O,X,r` / `O,X,t` is a basis; no new independent-basis premise is needed.
The fourth point is explicitly the existing module sum. This keeps the
constructed unit point on `L` fixed, in addition to `O` and `X`.

The first useful target is:

```lean
-- Proposed statement, not a compiled declaration in this package.
theorem completion_equivalence_exists (r t : H)
    (hr : ¬ Incident r FrameCompletion.numberLine)
    (ht : ¬ Incident t FrameCompletion.numberLine) :
    ∃ E : H ≃ₗ[ℂ] H,
      (∀ v, Incident v FrameCompletion.numberLine → E v = v) ∧
      E r = t
```

The map can be constructed explicitly, without invoking an arithmetic
coordinate-correctness theorem:

`E(v) = v + (v 2 / r 2) • (t - r)`.

Its proposed inverse is

`F(v) = v + (v 2 / t 2) • (r - t)`.

Linearity follows from the existing field/module operations. The hypotheses
discharge the two exact inverse denominators. `E(v) 2 = v 2 * t 2 / r 2`
makes the two inverse equations direct field/module identities. For `v` on
`L`, the correction coefficient is zero, giving exact vector equality. At
`r`, the coefficient is one, giving `E(r)=t`.

This is an existence construction, not an extra map hypothesis and not a
claim that incidence alone supplied division. The arithmetic in this proof
constructs and checks a linear coordinate change inside the existing model;
the arithmetic operation outputs remain the original incidence trees.

A second lemma should define the two literal atom assignments with auxiliary
vectors `r,t`, prove their pointwise transport under `E`, and invoke the
existing generic `CarriedArithmetic.construction_transport`. Each recipe's
final meet with the unchanged number line proves fixed-line output incidence.
This yields same-input, same-projective-output independence for the two
normalized completions. Every original node's `Valid` premise must remain
or be discharged by a separately proved nondegeneracy result.

An alternative implementation uses actual bases and
`Module.Basis.equiv` / `Basis.equiv_apply` from pinned
`Mathlib/LinearAlgebra/Basis/Defs.lean:578–582`. The basis construction still
needs to derive independence and spanning from the two transverse guards;
merely accepting bases as new unproved geometric data would weaken the target.

## Exact remaining boundary

- These are vector-calibrated completions with the fourth point specified as
  `O+X+r`, not arbitrary four projective rays. To cover arbitrary projective
  completions with the same `O,I,∞`, one must separately prove the appropriate
  representative normalization and extension theorem.
- Off-line hypotheses are essential: a pointwise-fixed line cannot move an
  arbitrary vector on that line to a different vector.
- The map need not preserve the signed Hermitian form or the noncompact ball.
  This is a full-projective incidence result.
- Complex field/module operations, scalar division, linearity and Lean's
  inference rules remain explicit. No empty-axiom or foundation-elimination
  claim follows, and no new source-ledger promotion is proposed.

The bounded result would remove the currently supplied `E` premise for this
precisely described class of completions. It would not derive all field laws
from abstract projective incidence or reconstruct the fourth calibration
point from three uncalibrated rays.
