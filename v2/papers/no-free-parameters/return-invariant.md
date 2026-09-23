# The invariant of mixed real and phase return

September 22, 2026. Author-directed investigation of which combinations of the
real and phase components exactly maintain K. The checked result is in
[ReturnInvariant.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean).
This is an analytic consequence for the specified transport family, not a new
selection postulate or a completed derivation of C7.

## Exact invariant

Let H be the Hilbert space of a nonzero complex positive kernel. The same
transport T acts on both evaluation sections, and exact return means

\[
\langle T k_z,T k_w\rangle=K(z,w).
\]

Density of the kernel sections makes this equivalent to T* T = I. Consider
the real two-term family T = a I + b Q, with Q the generator of a
differentiable family preserving this same kernel. Differentiating the full
pairing at the identity gives Q* = -Q. No determinant-frame or rank condition
is supplied in that step.

The operator calculation is

\[
T^*T=a^2 I-b^2Q^2.
\]

Consequently exact return within this family is equivalent to

\[
\boxed{a^2 I-b^2Q^2=I.}
\]

If b is nonzero, the relation reverses:

\[
Q^2=\frac{a^2-1}{b^2}I.
\]

This derives a quadratic operator identity without assuming a quadratic
algebra or the dimension of the response. If Q has a nonzero response vector,
metric positivity makes a² < 1, giving a positive frequency ω with

\[
Q^2=-\omega^2I,\qquad
\boxed{a^2+\omega^2b^2=1.}
\]

Conversely, for a skew-adjoint Q with this quadratic relation, the scalar
equation is necessary and sufficient for exact Gram-kernel return. There is
no rescaling of K, change of pairing, or measure adjustment in this result.

For J = Q/ω, write T = aI + βJ with β = ωb. The invariant is a² + β² = 1.
The previously proved Euler formula supplies a = cos(ωt), β = sin(ωt).
Thus 1 and i are particular preserving elements, not the only possibilities:
(3+4i)/5 preserves the kernel, whereas 1+i multiplies its Gram pairing by 2.

## Determinant and successive returns

On a cyclic plane with basis (u,Qu), the return has real matrix

\[
\begin{pmatrix}a&-\omega^2b\\b&a\end{pmatrix},
\qquad \det=a^2+\omega^2b^2.
\]

Its determinant-one condition is exactly the return invariant. The matrix
calculation does not assume that this plane exhausts the boundary response
or the whole state. The complex determinant of transport on a larger carrier
is a different quantity.

Composition uses the same Q:

\[
(aI+bQ)(cI+dQ)
=(ac-\omega^2bd)I+(ad+bc)Q.
\]

The invariant of these new coefficients is the product of the two original
invariants. Exact returns therefore compose without changing the kernel.
The existing [produced-response result](produced-response.md) separately
handles renewed whole-state admission; coefficient composition does not
replace that requirement or remove retained content from Σ′.

## What this contributes to selection

For each nonzero eigenvector Qv = iνv, the same exact two-term return forces
a² + ν²b² = 1. With b nonzero, two such modes must have equal squared
frequencies. This is a checked restriction on a common generator, not merely
a determinant identity checked on an arbitrarily chosen matrix.

September 22 clarification: counting copies is not a prerequisite for selection.
It belongs to the exhaustion-based dimension proof. Repeated copies of a
generator satisfying Q² = -ω²I satisfy the same invariant. Their number is not,
by itself, a failure of exact reproduction. Retained Σ′ content is likewise
not excluded merely because it has additional directions. A multiplicity
calculation matters only if it contributes to an actual datum constraint in
the candidate under consideration; it is not an additional requirement.

The active alternative is direct exclusion by the invariant, together with
the other consequences of the same datum. For a candidate R, derive its actual
kernel transport T_R from that construction. In the two-term representation,
the defect is

\[
D_R=T_R^*T_R-I=a_R^2I-b_R^2Q_R^2-I,
\qquad
\Delta_R(z,w)=\langle k_z,D_Rk_w\rangle.
\]

All C1–C6 constraints remain in force on the same R while computing this
defect. Solving the last scalar equation by an independently chosen pairing
or coefficient is not solving the conjunction. The ordinary canonical
composition zeros in the [reference calculation](kernel-defect-test.md)
are not candidate passes and do not challenge joint selection.

Here Δ_R is the change in the maintained Gram kernel. Density of the evaluation
sections makes exact Gram return equivalent to D_R = 0. A defect confined to
a separate produced-state component is not this kernel defect.

If the datum-derived constraints make D_R = 0 impossible for every competing
candidate, selection by exclusion does not require C7 or a proof of exhaustion.
The argument must concern the candidate's intrinsic construction and all
remaining datum-consistent choices, not a freely chosen failing transport.
The identity choice a=1, b=0 cannot supply a selection test by itself; the
relevant coefficients and nonzero response must come from the same action.
The selected candidate's full reproduction and the coverage of alternatives
remain part of an existence-and-uniqueness claim.

The invariant alone has no dimension-specific coefficient yet. The concrete
next calculation is how the joint datum fixes Q_R and the permitted return
coefficients across candidates. This is a direct reproduction question;
neither exhaustion nor counting copies is a gate on doing that calculation.

The two-term family is the family investigated here, following the author's
proposal to combine real and phase components. It has not been imposed as a
restriction on every admitted transport. An arbitrary kernel-preserving
exponential need not be a common two-term expression in its generator.
The remaining construction is to obtain the relevant return expression from
the same DRK action and evaluate its invariant with the other datum constraints.
The result supplies a route to quadratic closure and direct exclusion without
requiring C7. No candidate-specific exclusion or CH² selection is declared yet.

## Checked statements

The [direct kernel-defect calculation](kernel-defect-test.md) now exposes
the same invariant pointwise: Δ_T(z,w)=(a²+ω²b²−1)K(z,w). A single nonzero
value suffices for exclusion; no eigenvector or copy count is required.

`returns_iff_gram`, `skew_of_kernel_flow`, `gram_identity`,
`twoTerm_returns_iff`, `quadratic_of_return`, `quadratic_of_kernel_flow`,
`negative_quadratic_of_return`, `gram_of_quadratic`, `ellipse_iff_return`, `phase_return_iff`,
`eigenmode_invariant`, `frequency_square_eq`, `twoTerm_mul`, `returns_mul`,
`ellipse_multiplicative`, and `det_returnMatrix` keep the hypotheses visible.
The examples in [ReturnInvariantChecks.lean](../../checks/ReturnInvariantChecks.lean)
test mixed returns, off-invariant failure, frequency scaling, reverse closure,
composition, the b=0 degeneracy, and incompatible frequencies.

Full verification passed: `make check`, 2918 build jobs and 235 dependency
reports across fifteen check files. The sixteen new reports use only the
standard mathlib axioms, with no custom axiom or proof placeholder.
