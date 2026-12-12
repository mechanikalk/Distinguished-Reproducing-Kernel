# Three complete projector correspondences

This review covers exactly the original CDI named assertions at3089–3104,
3141–3161 and3195–3219. It does not change any manuscript or ledger status.
Canonical source names are `Concise.TraceProjectors`,
`Concise.GenericTraceProjectors` and `Concise.ClosedProjectorCycles`.
The files preserve the previously checked draft bodies by exact import and
namespace substitutions. Root's fresh combined build, signatures, exhaustive
owned/public axiom audit and dependency routes are required before promotion.

## Objects and retained input data

CDI3071–3087 defines a projector on a three-dimensional complex signed Hermitian
carrier, with the first-slot-linear convention inherited from256–260. The
canonical generic module uses an arbitrary complex vector space V, an actual
sesquilinear form B, and the explicit symmetry B(y,x)=star(B(x,y)). The symmetry
specifies the input Hermitian form; it is not a projector, trace or descent law.
Its operator is an actual `Module.End ℂ V`, built from the linear functional
x↦B(x,z), and its trace is Mathlib's intrinsic `LinearMap.trace`. Dimension three
is explicit through `FiniteDimensional ℂ V` and `Module.finrank ℂ V=3` where
centering by1/3 needs it. No basis, signature classification or desired identity
is assumed. Global nondegeneracy is unnecessary; this stronger domain includes
the source signed nondegenerate carriers. The individual represented vectors
retain exactly B(z,z)≠0 (and B(w,w)≠0 for a pair).

`projector_action` proves the source operation x↦(B(x,z)/B(z,z))•z.
`centered` is literally P_z−(1/3)I. The signed matrix module independently uses
actual3×3 matrices for diag(1,ε,ε). `signed_matrix_projector` and
`signed_matrix_centered` identify those complete endomorphisms through
`Matrix.toLin'`; they are not merely equality of trace readouts.

## Projector descent: CDI3089–3104

Primary whole endpoint: `GenericTraceProjectors.projector_descent`.
It supplies all seven independent clauses:

1. Equality of the actual projective rays represented by any two nonisotropic
   vectors gives equality of their projector endomorphisms. The nonzero scalar
   relating representatives is derived from `Projectivization.mk_eq_mk_iff`.
2. P_z²=P_z.
3. tr(P_z)=1.
4. tr(M_z)=0.
5. P_z is B-self-adjoint for every pair of test vectors.
6. M_z is B-self-adjoint for every pair of test vectors.
7. iM_z has zero trace and is B-skew-adjoint for every pair of test vectors.

The seventh clause uses `SpecialUnitaryCondition`, exactly the defining
trace-zero/skew-adjoint equations identified by the manuscript proof3135–3138.
No additional Lie-subalgebra closure, exponential, tangent-group or moment-map
classification theorem is claimed. Those are not extra clauses of this named
proposition. The source's nonisotropic guard implies each vector is nonzero;
no positivity or ball-interior restriction is added. A standalone quotient-valued
projector function is unnecessary for the stated depends-only-on-[z] clause:
the theorem directly starts from equality in the actual projectivization.

## Pair modulus as projector trace: CDI3141–3161

Primary whole endpoint: `GenericTraceProjectors.pair_modulus_as_projector_trace`.
It proves both actual intrinsic trace formulas
tr(P_zP_w)=normSq(B(z,w))/(B(z,z)B(w,w)) and
tr(M_zM_w)=that quotient−1/3. The two original diagonal nonnull guards and
three-dimensional centering are retained. No distinctness, nonzero off-diagonal,
positive-energy or affine-chart premise is introduced. In particular orthogonal
pairs and either sign of a noncompact self-pairing remain included.

The raw uncentered identity is stronger under field totalization, but this does
not declare null representatives legal geometric projectors. Hermitian symmetry
converts B(w,z)B(z,w) to normSq(B(z,w)); multiplication order is not silently
replaced by a conjugated phase. The generic rank-one multiplication and intrinsic
rank-one trace proofs supply the two formulas independently of a pair-packet
trace assumption.

## Closed cycles as projector traces: CDI3195–3219

Whole endpoints: `ClosedProjectorCycles.closed_cycle_projector_trace` for the
arbitrary carrier, and `ClosedProjectorCycles.affine_closed_cycle_projector_trace`
for the source's last affine clause. The generic theorem requires m>0 and every
diagonal B(x_i,x_i)≠0 on an arbitrary finite-dimensional complex carrier. It
therefore covers the inherited source m≥2 regime and extends validly to m=1.
No empty-cycle identity is asserted: tr(I) would be dimension while the empty
scalar product is1. No distinctness, positivity or adjacent-edge nonzero
condition is needed for the homogeneous trace identity.

The affine endpoint explicitly retains the earlier definition2844–2865:
m≥2, every diagonal signed denominator nonzero and every adjacent signed
pairing nonzero. It includes both the existing `ClosedCycles.closedCycle` and
the literal product of `signedDenominator` ratios, with cyclic successor
`finRotate m`. The phase expression mentioned in that earlier definition is not
an additional conclusion of3195–3219 and is not newly promoted here.

`reverseProduct` is literally the reversed finite list product of projectors,
P_last⋯P_first, in the noncommutative endomorphism ring. Its stronger
`reverseProduct_rankOne` theorem first proves the full operator identity from
the source proof3222–3239: product of forward open edges divided by all diagonals,
times rankOne(last,first). Taking intrinsic trace supplies precisely B(last,first).
No operator commutativity, conjugated cycle, old pair-cycle theorem or old
triangle trace formula is used. `reverseMatrixProduct_toLin` preserves the
complete actual matrix product through a multiplicative equivalence.

## Conventions and boundaries

The source uses both h_-=−B_- and h_-=B_- affine conventions in different
sections. `projector_form_scale`, `closedCycle_form_scale` and
`reverseProduct_form_scale` prove invariance under any global nonzero form
factor, in particular−1. Thus the minus signs in the original proof3248–3250
cancel exactly. Hermitian first-slot linearity is preserved. The final affine
identity uses the original signed-denominator product, not a renamed scalar
surrogate. This mapping does not repair or promote unrelated cross-pole formulas.

All three whole assertions remain **not-certified** as internal
`SolutionMembership.ProofMember`: no internal sentence or accepted certificate
for them is supplied. Complex scalar/module laws, finite-dimensional intrinsic
trace, finite products/Nat induction and ordinary Lean foundations remain.
The generic theorems do not assume their desired conclusions, and the scoped
matrix specializations do not substitute for arbitrary-carrier generality.

The planned12 components are7 descent clauses,2 pair-trace clauses, and3 cycle
components (the operator-chain identity from the source proof, full homogeneous
trace, and final affine trace). Supporting change-of-representation and sign
bridges are not counted as additional whole assertions. After successful root
integration verification, totals would change from23 whole/103 components to
26 whole/115 components (24 CDI and2 FPL). All695 original source records,
source spans, hashes, definitions and other statuses remain unchanged.
