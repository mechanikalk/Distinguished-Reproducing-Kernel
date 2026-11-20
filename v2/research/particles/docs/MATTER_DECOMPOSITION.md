# Representation carried by the existing mode content

The construction now supplies an exhaustive decomposition of its existing
linear section content. It does not assume a particle table, add a matter field
to the original state, or select a number of indexed content entries.

## Carrier and connection to the full modes

`MatterRepresentation.Matter` is literally `GlobalReturnSuccessor.sectionSpan true`.
The frozen compact-kernel proof identifies this span with all ten affine cubic
monomials. The new coordinate equivalence uses that proved equality; it does
not replace the kernel or assume a ten-dimensional particle space.

The frame action is the existing section transport:

    (rho(B) f)(z) = f(B* z),     B in U(2).

Here B* denotes conjugate transpose. `frameRepresentation` proves the identity
and composition laws and constructs the inverse. `comparisonRepresentation`
is the action on content extracted from the already constructed full compact
mode orbit. `contents_equivariant` proves the equality with the actual mode
action, while `contents_surjective` proves that every indexed section content
already occurs in that orbit. The frames and placements remain in the full
mode; the content map does not claim to retain all of those nonlinear data.

The normalized successor transports this same content with its generated
return matrix (`nextState_content`, `nextState_decomposition`). No new dynamics
is inserted.

## Exhaustive decomposition and multiplicities

The original monomials have total degrees 0, 1, 2, 3. `split` regroups their
already proved independent coordinates by degree. `decomposition` is an
invertible complex-linear equivalence from actual section content to the
product of the four blocks, and `decomposition_equivariant` proves that it
intertwines the existing action. Since there are finitely many blocks, this
product is the corresponding direct-sum decomposition.

Each block is concretely the homogeneous degree-d polynomial model of the
symmetric power of the dual two-component frame. The implementation uses
actual monomials and pullback, rather than a separate abstract symmetric-power
carrier or an asserted branching rule.

| Total degree d | Block dimension | Multiplicity per content entry | Circle weight n |
| --- | ---: | ---: | ---: |
| 0 | 1 | 1 | 0 |
| 1 | 2 | 1 | -3 |
| 2 | 3 | 1 | -6 |
| 3 | 4 | 1 | -9 |

`block_dimensions` derives the dimensions from the actual monomial index sets.
`block_irreducible` proves irreducibility under U(2); `block_su_irreducible`
proves it under the determinant-one frame group as well. Both use the precise
invariant-subspace predicate from `ScalarDescent`; `block_nonzero` separately
establishes positive dimension. No irreducibility hypothesis is supplied.

The proof uses two explicit unitary transformations: diag(i,1) and the real
rotation with entries 3/5 and 4/5. A four-term Fourier projector extracts each
monomial inside a fixed degree. The computed rotation matrix has no zero entry
within any degree block, so any nonzero invariant subspace contains every
monomial in that block. The matrix is proved to equal actual section pullback;
it is not an independently chosen representation matrix.

`EquivalentBlocks` includes intertwining of the actual action. Equivalence is
proved to hold exactly when the degrees agree, since the four dimensions are
distinct. `multiplicity_one` therefore counts one occurrence of each inequivalent
irreducible block in the derived decomposition; the multiplicities are not
definitions set to one.

For finite `Index`, `indexed_dimension` gives 10 times its cardinality, and
`indexed_multiplicity` gives that cardinality for each block. The state admits
arbitrary `Index`; these results do not select three indexed copies.

## Covering weights and color action

In the determinant-equality cover, the frame factor is B = z^3 V with V in
SU(2). On homogeneous degree d content the action is

    rho_d(z^3 V) = z^(-3d) rho_d(V).

`covering_block_action` and `circle_weight` derive this formula from pullback.
The integer weights in the table are for this convention. They are not named
electric charges, and changing to the dual-frame/product convention must also
transport the representation; signs must not be silently copied across it.

The carrier SU(3) component does not enter the existing content pullback.
`covering_color_trivial` proves that its action is the identity on every content
entry. Thus the dimension-three degree-two block is a frame representation,
not a color triplet for that SU(3) action. The full orbit still has a faithful
comparison-group action on its complete geometric data; its content readout
has a larger kernel. There is no contradiction between those two statements.

The central weights satisfy the existing Z6 descent test with triality zero
and frame parity d: n - 2*0 + 3*d = 0. `covering_kernel_trivial` also proves
triviality on the actual covering kernel directly, without first assigning
central labels to arbitrary states.

## Relation to the radial calculation and physical claims

`existing_degree_filter` identifies these exact projections with the previously
used `NativeRadialSymbol.degreeFilter`. The radial eigenchannels are linear
combinations of their scalar coherent symbols. Those operator observables are
not the four matter-content blocks themselves, and the three positive radial
channels do not change the block multiplicities.

The derived content representation has dimension ten per entry, not the
15-component list counted in the original paper or its 16-component extension.
This specific carrier supplies no nontrivial color sector. A physical matter
interpretation, a different readout constructed from the remaining mode data,
and spacetime spin remain separate proof targets. No claim that all possible
representations derived from the full mode must be color trivial is made.

## Modules and verification

- `MatterRepresentation`: actual carrier, actions, mode-content surjectivity.
- `MatterDecomposition`: exhaustive homogeneous decomposition and dimensions.
- `MatterIrreducibility`: explicit irreducibility certificates.
- `MatterWeights`: actual covering-circle weights and trivial carrier action.
- `MatterClassification`: mode and successor connections, inequivalence and
  multiplicities, determinant-one irreducibility, and radial-projector bridge.

All five modules are imported by `Particles.lean`. The existing package checker
builds them and audits every imported local declaration against the standard
axioms `propext`, `Classical.choice`, and `Quot.sound`. See
`verification/last-run.json` for the current checked source digest and counts.
The 32 vendored upstream modules and dependency pins remain unchanged.


## Extension retaining carrier placement

[FULL_MODE_REPRESENTATION.md](FULL_MODE_REPRESENTATION.md) now constructs a
faithful linear coordinate envelope of the whole compact orbit. The section-only
results above remain unchanged. Retaining placement introduces three fundamental
color copies; the frame and content supply 4+10N color singlets. The same guide
records the separately calculated four-cycle multiplicities and the proved
bridge to actual state returns.
