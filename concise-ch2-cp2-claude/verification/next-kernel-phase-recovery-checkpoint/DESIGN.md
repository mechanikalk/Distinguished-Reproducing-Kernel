# Phase recovery from physical-ball data

This is a private proposal. The current 112-source checkpoint and all frozen
candidates remain unchanged. Exact uniqueness of an arbitrary sesquilinear form
is not claimed: multiplication by a scalar c with c^3=1 preserves the response.

The proposed conclusion is B = c • signedForm false, where c is the measured
anchor value B(anchor,anchor) and c^3=1. Consequently c is nonzero and
c⁻¹ • B = signedForm false. Hermitian symmetry is a consequence of this
normalization, not a premise on B. The original B need not be Hermitian.

1. Prove a generic branch-selection lemma for two sesquilinear forms B,C with
   equal nonzero anchor values and equal diagonal cubes on the physical ball.
   Along each real affine ray, use the existing exact quadratic expansions Q(t)
   and R(t). The scalar function F(t)=Q(t)^2+Q(t)R(t)+R(t)^2 is continuous and its
   value at zero is 3*C(anchor,anchor)^2, hence is nonzero near zero. The ray is
   inside the physical ball for sufficiently small real t. Cubic equality then
   gives (Q(t)-R(t))*F(t)=0, so Q(t)=R(t) in that neighborhood.
2. Select a positive sufficiently small t and its negative from this common
   neighborhood. Equality at 0,+t,-t fixes all quadratic coefficients, yielding
   equality of all affine diagonals. The existing affine polarization theorem
   then supplies B=C, including vectors at infinity. No kernel equality outside
   the physical ball is assumed.
3. For arbitrary B satisfying the inverse-cubic kernel equation, evaluate the
   equation at the ball origin to derive c^3=1. Let C=c • signedForm false.
   Its anchor is c and its diagonal cubes agree with B on the ball. Apply the
   branch-selection lemma. This does not assume Hermitian symmetry.
4. Prove projector invariance under multiplication of a form by a nonzero
   complex scalar, by cancellation in its coefficient ratio. Derive equality
   with the canonical noncompact projector and its projection characterization,
   retaining the explicit nonnull-pole hypothesis for uniqueness.
5. Cancel the same nonzero scalar from retained/discarded norm ratios. Identify
   the established quadrance/spread expressions. As before, totalized scalar
   equalities do not remove the original geometric nonnull domains.

The generic continuity proof uses the displayed scalar quadratic polynomial,
not an unstated continuity assumption on an abstract form. The complex field,
real subfield/topology, conjugation, scalar/module operations, sesquilinearity,
affine chart, physical-ball domain, kernel and exponent3 remain foundations.
The kernel determines the pairing up to the explicit cube-root scalar and
fixes its normalized geometric invariants. No general datum fixed-point result,
scalar reconstruction, or internal ProofMember certification is claimed.

Implementation will stay in this private directory and import the frozen
PairingRecovery and NoncompactPairing artifacts. Successful strict compilation,
full owned-axiom and dependency audits remain separate requirements.
