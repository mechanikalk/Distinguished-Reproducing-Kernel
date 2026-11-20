# Can the three nontrivial four-cycle phases label equivalent representations?

## Answer and exact carrier

Yes: the existing full modes generate three independent, equivalent
**quadratic-observable representations**, with actual successor phases -1, i,
and -i. Each has complex dimension eight and is the matrix-coefficient
representation associated with the traceless carrier conjugation action. The
same determinant-comparison group acts on all three. Its frame SU(2) and
covering circle act trivially here; its carrier SU(3) acts nontrivially.

This is not an identification of those representations with physical matter.
It is also not an equivalence between the original section phase eigenspaces,
or between the three nontrivial frozen-cycle fibers of the earlier full-mode
linear envelope. Those carriers are different and their obstruction remains.
The positive result proves existence of three explicit copies. It does not
prove that these are all copies, that choosing one per phase is canonical,
or that the construction selects three physical generations.

## Actual mode source and successor

Let m be an existing `ModeOrbit.Orbit Index` and H(m) its retained full carrier
frame. No new state field is introduced. The already calculated frame return
is J=[[0,1],[-1,0]] and q=diag(J,1). The new source bridge proves

    H(successor(m)) = H(m) q,
    H(act(P,B,m)) = P H(m).

The full successor itself has fourth power equal to the identity. Its action
on placement/frame/content readouts is reconstructed at every iterate by the
mode's generated return, which remains unchanged along the orbit.

For a determinant-one carrier matrix U, the map H -> H U is implemented as an
actual invertible map of modes. It preserves the admitted section state and
calculates the changed placement, rather than assuming one. It commutes with
comparison transformations. It generally does not commute with the successor;
that distinction allows it to intertwine comparison representations while
changing successor phase.

## The existing complete matter carrier cannot have one nontrivial phase

There is a stronger obstruction than the unequal frozen-fiber dimensions.
Every actual successor is the action of the mode's own generated comparison
pair:

    successor(m) = act(generatedComparison(m), m).

The pair depends on m; it is not one fixed group element for all modes.
Consequently every comparison-invariant scalar function on modes is fixed
by the actual successor. If that function also has a nontrivial successor
phase, it must vanish.

The existing ten-dimensional `MatterRepresentation.Matter` contains the
nonzero constant section, fixed by every comparison transformation. Its image
under any equivariant linear map to actual mode functions is therefore fixed
by successor. Such a map cannot be injective if its whole image is required
to have one nontrivial successor phase. This is proved for every content index
type by `original_matter_no_nontrivial_phase_embedding`.

Thus the answer for three complete copies of the existing section-matter
representation, each carrying one of these nontrivial phases, is negative
within actual scalar functions on the full mode space. The construction below
answers a different, positive question: equivalent observable representations
with different nontrivial phases do exist. It derives their carrier explicitly
rather than identifying it with the earlier matter carrier.

## Derived equivalent copies

Use an explicit unitary eigenbasis of q with eigenvalues i,-i,1. Its entries
are rational complex numbers; no spectral assumption is introduced. The three
input matrices are unitary conjugates of the matrix units E01, E02, and E12,
respectively. Their eigencharacters under X -> q X q† are calculated as

    q X_k q† = zeta_k X_k,       (zeta_0,zeta_1,zeta_2)=(-1,i,-i).

They are also conjugates of one common nonzero seed by explicitly constructed
SU(3) matrices U_k. For each linear functional L on carrier matrices, define
an actual function on full modes:

    f_(L,k)(m) = L(H(m) X_k H(m)†).

The component V_k is the range of this coefficient map, not an independently
supplied representation. Direct computation gives

    f_(L,k)(successor(m)) = zeta_k f_(L,k)(m).

Comparison acts on functions by pullback along its existing mode action. The
coefficient covariance proves V_k invariant. Pullback along the constructed
right translation H -> H U_k provides an invertible intertwiner V_0_base ->
V_k for the same comparison action. Distinct successor characters prove that
summing the three components is injective. Thus three copies really embed in
functions of the existing modes; they are not three renamed copies appended
to the state.

## Dimension and symmetry content

The SU(3) conjugacy orbit of an off-diagonal matrix unit spans exactly the
traceless 3-by-3 matrices. This is proved using concrete permutations, a
rational-complex unitary plane change, and the previously derived removal of
a unitary determinant by a scalar. The trace map and its explicit splitting
X -> X-tr(X)I/3 give dimension eight.

Evaluation on actual placed modes detects every functional on that span. This
identifies the common coefficient carrier with the dual of the traceless
carrier, proving dimension eight for every V_k. Scalar conjugation cancels,
and the coefficient cover-action theorem depends only on the SU(3) factor.
These are the color conjugation/adjoint-type observables, with frame-singlet
and zero circle-weight behavior. They are not the earlier full-mode
fundamental-color/section-content representation and do not supply spacetime
spin, chirality, physical electric charge, or mass assignments.

These constructions work for every existing content index type, including an
empty one. Therefore their existence comes from full-frame geometry, and does
not select a number of retained matter-content slots.

## Why the original phase fibers still fail the equivalence test

At a fixed actual generated tangent return R, the earlier linear coordinate
envelope has the derived operator

    T_R(W,F,c) = (W, R F, rho(R)c).

Every nontrivial eigenspace of T_R has zero placement. The mode's own pair
(carrierReturn,tangentReturn) is an existing comparison transformation that
preserves both return slots. On the phase-z fiber it acts by scalar z. Any
linear map respecting this symmetry between two distinct phase fibers must
vanish. Explicit frame witnesses prove the i and -i fibers nonzero even when
there are no content slots, so they cannot be equivariantly identified. With
empty content, the -1 fiber vanishes.

The new observable copies avoid no hypothesis of this result: they live in
global functions on the nonlinear full mode space. Their phase comes from the
actual successor pullback, which commutes with comparison transformations. It
is not the frozen operator acting on vectors in a single linearized fiber.

## Lean map and remaining identification

- `FullModeCycle`: actual readout/iterate bridge, regenerated return, full
  successor fourth-power identity.
- `PhaseMatterObstruction`: actual return-pair symmetry and no-intertwiner
  theorem on distinct nontrivial frozen fibers; invariant-observable and
  original-matter embedding obstructions, including empty-content cases.
- `ModePhaseGeometry`: derived full-frame successor and actual comparison-
  equivariant right translations.
- `ModePhaseMatrices`: certified phase seeds, conjugators and nonzero seed.
- `ModeMatrixCoefficients`: functions of actual modes, invariant coefficient
  carriers and derived comparison/cover action.
- `ModePhaseCopies`: equivariant identifications, actual successor characters,
  nonzero common carrier and independent direct sum.
- `AdjointCarrier`: exact generated traceless span, dimension eight and trace
  splitting.
- `ModePhaseAdjoint`: coefficient-carrier identification and dimension of each
  constructed copy.

The remaining generation claim needs a source-derived physical readout that
selects the relevant matter representation and these copies. The current
result establishes a concrete mechanism for repeated symmetry content with
different cycle phases, while keeping that physical identification open.


## Follow-up: quotienting the constant section

[The subsequent quotient calculation](CONSTANT_QUOTIENT_PHASES.md) removes the
invariant constant line and derives its nine-dimensional quotient action.
Opposite surviving degree parities supply a new obstruction: the whole
quotient cannot embed into any one actual successor-phase function space.
This does not affect the eight-dimensional observable copies constructed here.
