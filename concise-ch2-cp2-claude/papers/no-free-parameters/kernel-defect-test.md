# Kernel defect within the joint requirements

September 22, 2026. The author's clarification is decisive: use the conjunction
of all the requirements on one construction. A direct defect calculation can
avoid unnecessary reconstruction, but it does not replace C1–C6 by the last
return equation. The kernel, action, metric, measure, response and recursive
admission must satisfy their joint constraints throughout the calculation.

## The actual selection question

For each candidate geometry X, investigate whether there exists one realization R
of that geometry satisfying C1(R) ∧ C2(R) ∧ C3(R) ∧ C4(R) ∧ C5(R) ∧ C6(R),
with these clauses understood as consequences of the same complete DRK datum.
Exact kernel return is already part of that conjunction. For exclusion, assume
the conjunction and derive incompatible restrictions; no logical independence
between the clauses is needed, and an arbitrary transport is not substituted.

The actionable calculation is to apply the already developed constraints
together to the canonical kernel and its return, then evaluate the resulting
defect. In particular A, B, Q, a and b below are not free parameters to choose
separately to make an isolated equation vanish. Metric/measure preservation,
nonzero response, the real–horizontal balance, Euler/quadratic consequences
where derived, and renewed admission constrain the same construction.
No additional condition on retained Σ′ content is introduced.

A nonzero defect forced by this conjunction excludes the candidate. A zero
from a separately supplied Bergman pairing says nothing about whether that
candidate satisfies the conjunction. C7 and counting copies are not required
if the joint C1–C6 constraints already exclude every alternative.

## The pointwise test now in Lean

For a transport of the kernel sections, set

\[
\Delta_T(z,w)=\langle Tk_z,Tk_w\rangle-K(z,w).
\]

[ReturnInvariant.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean)
now proves

\[
\Delta_T(z,w)=\langle k_z,(T^*T-I)k_w\rangle.
\]

Exact Gram return is equivalent to Δ_T vanishing at every pair. One nonzero
value excludes it. Density of the kernel sections also proves that any nonzero
Gram-operator defect is detected by some kernel pair; no spectral decomposition
is required to state or apply that test.

For the previously investigated family T=aI+bQ, Q*=-Q, Q²=-ω²I, the direct formula is

\[
\boxed{\Delta_T(z,w)=(a^2+\omega^2b^2-1)K(z,w).}
\]

Thus a known nonzero kernel value is enough once the coefficient has been
calculated. The check includes a nonzero defect of (48/25)K for ω=2, a=3/5,
b=4/5. This is a coefficient test, not a geometry assigned to those numbers.

## Reference component calculation: ordinary canonical composition

The calculations in this section are algebraic reference identities. They
are not the jointly constrained DRK defect and do not assign any candidate a
pass. In particular their CH³ zero is not evidence against the proposed joint
selection. The direct defect test above must be applied using the conjunction.

For a scalar integral return, use the pairing already prescribed by the
construction, including any bundle contraction, and calculate

\[
\Delta_X(z,w)=\int_X K_X(z,u)K_X(u,w)\,d\mu_X(u)-K_X(z,w).
\]

Integrability is part of the test. A divergent expression is not a zero
defect; see the existing raw-volume calculation in [joint-test.md](joint-test.md).
The displayed coefficient product assumes the scalar frames and contraction
used in the following source formulas.

For the complex ball, retain both positive existing constants explicitly:

\[
K_n(z,w)=A_n(1-z\cdot\bar w)^{-(n+1)},\qquad d\mu_n=B_n\,dV.
\]

The full scalar composition and its defect are

\[
K_n*_{\mu_n}K_n=c_nK_n,\qquad
c_n=A_nB_n\frac{\pi^n}{n!},\qquad
\boxed{\Delta_n=(c_n-1)K_n.}
\]

To obtain the same factor at every pair, expand the kernel in monomials. Its
coefficient for a multi-index α of degree m is (n+m)!/(n!α!), while the
unweighted ball moment is πⁿα!/(n+m)!. Their product is πⁿ/n!, independent
of α. Orthogonality eliminates cross terms; interior kernel pairings converge.
The underlying all-dimension kernel expansion is supported by
[Zhao–Zhu, Theorem 41, α=0](https://arxiv.org/pdf/math/0611093).

The compact formula already supplied in the parent paper is

\[
K_+(z,w)=A(1+z\cdot\bar w)^3,\qquad
d\mu_+(u)=B(1+|u|^2)^{-6}dV(u).
\]

Its ten monomials have coefficient 3!/(α!(3-m)!) and unweighted compact
moment π²α!(3-m)!/5!. Consequently c_+=ABπ²/20 and Δ_+=(c_+-1)K_+.
This uses the existing [determinant-line calculation](../../../papers/no-free-parameters/tex/compact-dual-kernel.tex),
without changing its metric or prescribed pairing.

| Reference formula | Scalar return factor | Ordinary coefficient normalization | Component defect only |
| --- | --- | --- | --- |
| CH¹ ball | ABπ | A=1, B=1/π | 0 |
| CH² ball | ABπ²/2 | A=1, B=2/π² | 0 |
| CH³ ball | ABπ³/6 | A=1, B=6/π³ | 0 |
| CHⁿ ball | ABπⁿ/n! | A=1, B=n!/πⁿ | 0 |
| CP² determinant sections | ABπ²/20 | A=1, B=20/π² | 0 |

The table evaluates the existing ordinary reproducing pairings; it does not
insert new normalizations to repair a DRK defect. A canonical reproducing
kernel returns itself under its defining pairing, so that identity alone
does not supply a dimension-specific exclusion. The independently supplied
Trial B in the earlier audit remains rejected as a full DRK construction;
its ordinary kernel identity is not reclassified as a DRK pass here.

If the DRK construction fixes a different returned-kernel formula, evaluate
that formula with its already fixed data. Neither the table nor the pointwise
Lean test requires replacing it by the ordinary reproducing projection.

These are the explicit kernel/pairing formulas located for this calculation.
The candidate list also includes real, quaternionic and octonionic spaces,
but no DRK-return defect for those rows has been calculated here.

## Remaining joint calculation

Use the canonical kernels with the constraints already derived from C1–C6,
on the same construction, to obtain the allowed return coefficients and
their defect. Where the conjunction fixes the return directly, substitute
that expression; do not independently prescribe a pairing or normalize away
its residual. If the joint constraints are already incompatible, no complete
whole-state construction or integral evaluation is needed for exclusion.

The present Lean addition proves how to detect a kernel defect. It does not
yet derive the candidate-specific simultaneous constraints or prove that
their only solution has CH² geometry. The ordinary reference table cannot
stand in for that missing joint calculation.

## Verification scope

Six new Lean theorems expose the defect, characterize its zero set, obtain
pointwise witnesses and specialize the invariant. Separate exact-rational
checks verify the scalar factor on 83 ball monomials through degree five in
dimensions 1–3 and all ten compact CP² monomials, using polynomial integration
in stick-breaking coordinates. These 93 finite checks confirm the coefficient
calculation; the ball's infinite-series argument is the analytic argument above,
not a new Lean integral theorem.

The full `make check` run passes: 2918 build jobs and 241 theorem dependency
reports, with 22 reports for the invariant/defect module. No new axiom or proof
placeholder was introduced. This validates the defect tools, not the still-open
candidate-specific conjunction or geometry selection.
