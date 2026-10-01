# C7, Euler return, and dimension two

September 23, 2026. This follows the author's instruction to build on C7,
using the established return results to derive complexity and then n=2.

The downstream implication is now implemented in
[C7Euler.lean](../../Drk/Papers/NoFreeParameters/C7Euler.lean). It derives
the complex response line instead of taking its rank as an independent input.
It also connects to the existing C7 return argument and actual recursion.

## The connected argument

The existing joint return theorem supplies the same nonzero response Q u,
positive frequency ω, and negative quadratic relation

\[
Q^2=-\omega^2I,\qquad \omega>0.
\]

Normalize J=Q/ω. The existing Euler calculation gives

\[
J^2=-I,\qquad e^{tQ}=\cos(\omega t)I+\sin(\omega t)J,
\qquad e^{(\pi/\omega)Q}+I=0.
\]

`generatedComplexEquiv` constructs an isomorphism
\(\mathbb R[Q]\cong\mathbb C\). The action of these return operators
then supplies complex scalar multiplication on the boundary response E.
`complexAction_extends_real` proves compatibility with its original real
scalar multiplication. There is no independently supplied complex structure
on E in the general theorem.

The RKHS connector keeps a boundary subspace V⊆H explicit.
`boundaryOfReturn` restricts the derived complex action using the existing
Q(V)⊆V condition, without changing V's vectors. The nonzero response seed
lies in V. Only this boundary is exhausted by C7; neither the whole RKHS H
nor the produced-state space is required to be a line.

For the nonzero response seed u, the generated absorber is calculated from
that action. `mem_generated_absorber_iff` proves its exact meaning:

\[
v\in L_Q(u)\quad\Longleftrightarrow\quad
\exists q\in\mathbb R[Q],\ q\,u=v.
\]

Under the derived complex action this is \(\mathbb C u\), whose complex
dimension is one because u≠0. C7 on this generated response is E=L_Q(u).
The existing `ResponseData.C7` predicate is used; a new single-channel
predicate is not added. `c7_iff_generated_exhaustion` verifies the equivalence
with exhaustion by the generated return orbit.

Consequently

\[
C7\quad\Longrightarrow\quad \dim_{\mathbb C}E=1.
\]

The existing geometric response count is then used on this same complex
response:

\[
\dim_{\mathbb C}E=n-1\quad\Longrightarrow\quad n-1=1
\quad\Longrightarrow\quad n=2.
\]

The algebra classification uses the established negative quadratic return
relation, not merely an isolated exponential endpoint. The Euler identity,
complex structure, and response dimension are consequences of the same
return construction together with C7.

## Reusing the existing C7 proof

The original finite-free proof uses

\[
v=2a\,Tv-T(Tv),\qquad T=aI+bQ.
\]

Its algebraic core has been factored into
`ResponseData.c7_of_return_identity`; `JointResponse.twoTerm_return_identity`
obtains the identity from the same exact skew return. The existing
`exhaustion_of_twoTerm_kernel_return` now calls that shared core with
**unchanged hypotheses**. Its non-C7 kernel-defect contradiction remains valid.

`boundary_c7_of_return_containment` applies the same proof to the calculated generated
absorber. The change of scalar action preserves the real coefficient 2a,
so the vector identity and the actual return T are unchanged. Thus the
downstream selection can use either an already established C7 proof or the
existing return-containment argument that establishes it.

| Entry theorem | Inputs used beyond the established joint scalar return | Result |
| --- | --- | --- |
| `boundary_selection_of_return_c7` | The preserved boundary V and its response seed; C7 for its generated absorber; the count n−1 on that boundary. | Generated algebra ≃ ℂ, complex structure, Euler identity, boundary rank one, n=2. |
| `boundary_dimension_two_of_return_containment` | The same boundary data, return containment used by the existing C7 proof, and geometric count. | Derives C7 through the shared proof, then n=2. |
| `recursive_boundary_dimension_two` | Those same boundary data, containment and count at the actual produced states. | Derives C7 and n=2 at every return. |

The general `c7_euler_selection` theorem starts with a real response module.
The boundary connectors above apply it to the setting of the existing return
results, permitting a proper boundary in a larger RKHS.

The frequency and quadratic identity are extracted from `ScalarConclusions`,
which can be supplied directly by `joint_recursive_consequences`. They are
not reintroduced as independent inputs to these connectors. No `SingleChannel`,
complex-line rank, finite-dimensional absorber, or angular-zero premise is used.
The complete produced-state space remains separate from the boundary response.

## Scope and verification

This proves the requested downstream selection implication for the generated
response model. C7 here is exhaustion by the return-generated absorber. An
arbitrary equality A=T(A) is not silently converted into cyclic exhaustion.
The return-containment connector retains the same construction obligation as
the original C7 argument. The geometric n−1 count concerns the induced complex
structure; the theorem does not identify it with a different ambient complex
action by assumption-free coercion. Existence and classification coverage of
full geometric DRK realizations are separate from this dimension implication.

[C7EulerChecks.lean](../../checks/C7EulerChecks.lean) starts with a real plane
and a real rotation operator. It computes the generated absorber, proves C7,
derives the complex action and Euler return, and applies selection.
It also verifies selection on a proper boundary subspace of a larger RKHS,
and separately checks that this boundary is not the whole ambient space.
[ConjunctiveReturnChecks.lean](../../checks/ConjunctiveReturnChecks.lean)
feeds the existing actual joint recursive result into both the C7-input route
and the shared C7-proof route. These are checks of the mathematical connections,
not claims of a new full DRK realization.

Full validation results are recorded in [the verification log](../../docs/verification.md).

`PYTHONUNBUFFERED=1 make check` passed: 2,920 build jobs, 17 check files and
291 theorem dependency reports. The new C7/Euler check file contributes 13
reports; the two shared C7 lemmas are also audited. Dependencies are limited
to `propext`, `Classical.choice` and `Quot.sound`. All 72 imported-file hashes,
three publication checksums, 461 monomial moments, five metric determinants,
five pair-invariance checks, nine matrices, 45 Jacobians and 225 kernel pairs
passed. All 138 checked local links across the eight updated status documents
resolve. No proof placeholder or custom axiom was added; the parent project
and frozen manuscripts were not edited.
