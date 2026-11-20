# Full-mode coordinates, color sectors, and the four-cycle

## What is constructed

The starting object is the existing `ModeOrbit.Orbit Index`, already proved to
be precisely the determinant-comparison orbit of the reconstructed normalized
modes. The orbit is a proper extension of the normalized construction; this
result does not change that earlier distinction.

A full mode is nonlinear data. We extract its actual carrier placement W, its
calculated frame F, and every retained section-content slot c. The readout is

    m ↦ (W, F, c) ∈ Mat₃(C) ⊕ Mat₂(C) ⊕ (Index → Matter).

`FullModeCoordinates.readout_injective` proves that this retains the entire
packet, including the phase, direction, kernel, full frame, and both generated
returns. These fields are recoverable, not discarded or independently added.
`readout_realize` proves that every W in SU(3), F in U(2), and existing content
c occurs in the original orbit. `FullModeSpan.generated_eq_top` then proves
that actual mode readouts span the displayed linear carrier. Arbitrary matrix
entries are linear combinations of actual readouts; they are not newly
admitted nonlinear modes.

For a determinant-comparison pair p=(P,B), the unique linear extension of the
actual mode action is

    (W,F,c) ↦ (P W diag(B,1)⁻¹, B F, ρ(B)c).

The extension is proved unique for this readout, equivariant on all modes,
and an honest group representation. It factors through the already established
Z6 quotient. No particle list, irreducibility, or multiplicity is supplied as
a premise. The matrix-spanning lemma uses mathlib's unitary-spanning theorem;
SU(3) spanning is derived by removing a unitary matrix's determinant using the
already constructed sixth root. This supplies a proof of irreducibility of
the fundamental carrier action.

## Exhaustive color decomposition

Restrict to the existing carrier SU(3), with B=1. Then W ↦ A W while F and c
are fixed. `FullModeColor.decomposition` is an explicit invertible linear map,
and `decomposition_equivariant` identifies the action on every summand:

    Space(Index)|SU(3) ≅ 3 · fundamental ⊕ (4 + 10 N) · trivial,
    dim Space(Index) = 13 + 10 N,  N = card Index.

The finite counts require only that the existing index type be finite. The
representation, injection, spanning, and equivariance are proved for arbitrary
Index. Both the fundamental and scalar summands are proved irreducible; their
different dimensions prove they are inequivalent. This is an exhaustive
irreducible decomposition for color on this linear coordinate carrier.

## Joint carrier/frame action

The existing carrier split Fin 2 ⊕ Fin 1 splits W into a 3-by-2 tangent block
T and its distinguished column w. `FullModeSectors.placementDecomposition`
proves this split invertible. The calculated actions are

    T ↦ P T B†,       w ↦ P w,       F ↦ B F.

In the determinant-equality covering convention P=z²A and B=z³V:

| Retained data | Joint action block | Dimension | Number of copies |
| --- | --- | ---: | ---: |
| Placement tangent columns | (3, 2*) with circle weight -1 | 6 | 1 |
| Distinguished placement column | (3, 1) with circle weight 2 | 3 | 1 |
| Ordered frame columns | (1, 2) with circle weight 3 | 2 | 2 |
| Content of degree d=0,1,2,3 | (1, Sym^d(2*)) with circle weight -3d | d+1 | N |

Here 2* denotes the dual frame action, and the weights are integer circle
characters, not asserted physical electric charges. The Lean theorems give
the explicit block actions and dimensions. The content blocks and color-only
summands have irreducibility proofs. Joint irreducibility of the six-dimensional
tensor block is not claimed by this extension. In particular, the three color
copies do not constitute three identical representations of the full group:
the two tangent columns mix under the frame group, while the distinguished
column has a different circle weight.

## The proposed four-cycle origin of generations

The four-cycle supplies an independent, concrete route to investigate.
`FourCycleSectors` splits all ten existing section coordinates by the calculated
quarter-return phase. `FourCycleBridge.actual_decomposition_return` constructs
an explicit invertible eigenbasis and uses the existing carried-frame
intertwiner to identify this decomposition with every admitted state's actual
regenerated return. It is not a hypothetical order-four operator or a new
spectral premise.

| Return phase | 1 | -1 | i | -i |
| --- | ---: | ---: | ---: | ---: |
| Full section-space multiplicity | 2 | 2 | 3 | 3 |

Thus the trivial character is distinguished and there are exactly three
nontrivial characters. Their full eigenspaces have dimensions 2,3,3, so they
are not three equivalent section carriers. This differs from the four-marker
orbit subspace, which supplies one coherent witness for each phase and does
not exhaust the ten-dimensional section space. The fixed sector is also not
just the degree-zero constant section.

A subsequent [full-mode observable construction](PHASE_LABELLED_COPIES.md)
now gives three independent equivalent eight-dimensional representations with
these nontrivial cycle labels. It uses quadratic functions of the retained full
frame, and proves their common comparison action and equivalences. It also
proves that the original frozen-coordinate fibers have a no-intertwiner
obstruction. Physical identification still requires deriving which matter
representation is repeated and why those particular copies are selected. Neither a fourth-power identity nor
removal of its fixed character supplies those identifications by itself.

## Exact scope

This is the faithful linear envelope of a specified readout of the full orbit.
It is not a proof that this envelope is a unique physical matter Hilbert space.
A different nonlinear observable, such as a conjugated return matrix, can
carry another linear representation; faithfulness does not make all observable
representations equal. Spacetime spin, particle species, chirality, physical
mass, and three physical generations remain unproved. The earlier section-only
classification remains valid: carrier SU(3) acts trivially on content alone.
The nontrivial color representation here comes from retaining placement.

New modules: `FullModeCoordinates`, `ColorMatrixSpan`, `FullModeSpan`,
`FullModeColor`, `FullModeSectors`, `FourCycleSectors`, `FourCycleBridge`.
No frozen upstream source or manuscript source is changed by this extension.
