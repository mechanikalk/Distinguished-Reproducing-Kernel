# Exact hyperbolic kernel positivity

The two-module extension `NativeHyperbolicFiniteLimits` and
`NativeHyperbolicKernelPositive` upgrades the previously reviewed positive
truncations to positive semidefiniteness of the unchanged native hyperbolic
kernel on the actual Gaussian-rational ball.

`Converges` is an elementary rational epsilon definition using the existing
squared modulus. Finite sums and multiplication by a fixed scalar preserve it.
A sequence of nonnegative real Gaussian values has a nonnegative real limit:
the proof directly rules out a nonzero imaginary part and a negative real part
using rational square bounds. No topology or completion is imported.

The exact `NativeHyperbolicConvergence.native_ball_error_small` theorem supplies
the convergence of each kernel entry. Induction on actual finite row lists
transfers that convergence to their weighted Gram expression. Every truncated
Gram expression already has a proved nonnegative rational energy. Therefore
`NativeHyperbolicKernelPositive.exact_kernel_positive` proves:

For any finite list of Gaussian coefficients and points in the actual ball,
the Gram expression using `NativeJointGenericSentence.kernel ... false` equals
`ofRat e` for some rational `e ≥ 0`.

The ball membership conditions are explicit domain restrictions. No PSD,
convergence, inner-product, or rank hypothesis is supplied to this theorem.
This proves exact finite positive semidefiniteness. It does not construct an
infinite Hilbert completion, prove strict definiteness for arbitrary lists,
select the full complex scalar carrier, or establish primitive datum uniqueness.
The constructed Gaussian field and measured Lean axioms remain.

The original three sources, their README, summary and peer review are unchanged.
`exact-positive-summary.json` and `exact-positive-owned-axioms.json` record the
separate two-module extension. The latter counts all owned declarations,
including private proof helpers. This is bounded strict-build and builtin-axiom
evidence, not a fresh full external artifact-forest audit.
