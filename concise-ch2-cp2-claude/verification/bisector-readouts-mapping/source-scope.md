# Bisector readouts and pairing-preserving covariance: source scope

This review covers exactly CDI3966–3975 and CDI4023–4030, under the signed
three-dimensional carrier at3845–3866 and the bisector definitions at3945–3964.
No source status is changed by this review.

## Equal pair modulus

`Concise.BisectorReadouts.polynomial_zero_iff_pairEta` proves the literal
polynomial-zero equivalence. The focus domain retains h(a,a)h(b,b)≠0; the
test guard is exactly h(x,x)≠0. Clearing denominators introduces no extra
off-diagonal, distinctness, positivity, projection or physical-ball premise.
The normalized retained/discarded projection readouts also give equal quadrance
and equal point-line spread as proved consequences. They are not primitive
inputs and do not increase the named-source assertion count.

## Unitary covariance

`Concise.BisectorReadouts.bisector_pairing_preserving_image` starts with an
arbitrary function g and the sole map hypothesis h(gx,gy)=h(x,y). Its linear
recovery R is constructed from pairings against g(e0), g(e1), g(e2), with the
correct signed diagonal inverses. The equation R(gx)=x makes R surjective;
finite-dimensionality makes it injective. This derives linearity of g, then
bijectivity, and packages the same underlying g as a linear equivalence.
The conclusion is equality of actual projective set images, including both
inclusions and arbitrary isotropic test rays. The all-focus-ray statement
includes the source nonnull-focus domain.

## Scope and accounting

The two whole named assertions each have one clause component:33→35 whole
assertions and134→136 components; the three source corrections are unchanged.
The source inventory has194 CDI asserted environments and4 FPL asserted
environments. Current coverage is31 CDI+2 FPL, leaving163 CDI+2 FPL open.
After these mappings it is33 CDI+2 FPL, leaving161 CDI+2 FPL open.
The existing ledger prose saying “Thirty exact CDI assertions” and164 remaining
is stale; correcting that prose must use the actual source-separated counts.

Whole internal `SolutionMembership.ProofMember` certification remains absent:
formula and certificate fields must stay null. Existing complex arithmetic,
conjugation, signed Hermitian structure, modules, finite-dimensional algebra
and projectivization remain dependencies. This does not establish an
axiom-free scalar/geometric foundation.

## Frame calibration

The projective frame result contributes to obligation O08 only. From transverse
auxiliary representatives Y,S whose nonzero join contains the fixed unit I,
it derives the representative normalization and a linear equivalence fixing
the fixed number line. It removes supplied E and vector-sum calibration
premises for that scope. Fixed O,X,I, transversality, existing complex division
and modules, and every-node recursive `Valid` remain. No additional CDI/FPL
assertion is promoted without a separately identified exact source assertion.
