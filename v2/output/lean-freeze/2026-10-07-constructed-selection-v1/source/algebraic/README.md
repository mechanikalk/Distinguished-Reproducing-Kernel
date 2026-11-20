# Universal Hermitian Projective Calculus for CH2

Working project brief, started 2026-05-26.

## Aim

Develop a CH2-native algebraic calculus for the complex hyperbolic plane

```text
CH^2 = P(V_-),    partial CH^2 = P(V_0),    V ~= C^(2,1),
```

using Hermitian projective/null geometry as the base language.  The calculus is
motivated by Wildberger-style algebraic hyperbolic geometry and by questions
that arose in DRK/FPL, but its mathematical content is to be presented as
standard complex hyperbolic geometry:

```text
Hermitian pair invariants
triple-product phase classes
cross-ratio identities
CR/contact boundary structure
normalized-ball kernel formulas
finite Hermitian/involution analogues
```

The intended object is not a copy of Wildberger's universal hyperbolic
trigonometry.  It is the Hermitian replacement appropriate to `CH^2`.

## Guiding Rule

If FPL or DRK contains an interesting construction, it should first be
translated into an independent CH2 object here.  Examples:

```text
boundary/contact residue -> CR contact density and boundary-chain data
selected boundary chart  -> projectivized null lift and Heisenberg compactification
selected kernel package  -> normalized ball kernel K_gamma(z,w)
phase/contrast overlap   -> left-normalized kernel factorization
response channel         -> optional invariant readout functor
```

Only after this translation should the external theory be cited as an
application or interpretation.

The dependence should never run the other way.  FPL/DRK may identify which
CH2 invariant is worth developing, but the resulting definition and proof must
stand on Hermitian projective geometry, the CR boundary, or the normalized
ball model alone.

Operationally, this means no external concept is copied into the core under
its application name.  If a DRK/FPL paper suggests a useful pattern, first
extract the invariant CH2 problem, give it a Hermitian/projective/contact or
kernel definition here, prove its basic identities in this project, and only
then point back to the external source as motivation or interpretation.

The manuscript now carries this as an explicit extraction protocol.  Useful
external pieces are translated into CH2-native objects such as null lifts,
CR contact densities, normalized-ball kernels, left-normalized Hermitian
factorizations, one-way invariant readouts, finite Hermitian row charts, and
scalar-line uniqueness targets before any application bridge can use them.

## Motivating Corpus

Local DRK/FPL source tree:

```text
/Users/socrates/projects/physics/fpl
```

The attached Wildberger reference was:

```text
/Users/socrates/projects/physics/0909.1377.pdf
N. J. Wildberger, Universal Hyperbolic Geometry I: Trigonometry, 2009.
```

Relevant Wildberger features:

- projective points and lines over algebraic fields;
- null objects treated as first-class;
- quadrance and spread as rational projective invariants;
- cross-ratio interpretation;
- polynomial identity style;
- finite-field compatibility.

For `CH^2`, the symmetric bilinear form is replaced by a Hermitian form:

```text
h(z,w) = z1*conj(w1) + z2*conj(w2) - z3*conj(w3).
```

That replacement forces the calculus to split into pair modulus, phase, cross
ratio, contact, and kernel data rather than a single real quadrance/spread
pair.

## Core Invariants

For non-null projective points `[z]`, `[w]`:

```text
eta_H([z],[w]) = |h(z,w)|^2 / (h(z,z) h(w,w))
q_H([z],[w])   = 1 - eta_H([z],[w])
```

For triples:

```text
T_H(z1,z2,z3) = -h(z1,z2) h(z2,z3) h(z3,z1)
```

For quadruples:

```text
X(a,b;c,d) = h(c,a) h(d,b) / (h(d,a) h(c,b))
```

For the boundary:

```text
partial CH^2 = P(V_0)
```

with its Heisenberg/CR contact structure.

For the normalized ball:

```text
K_gamma(z,w) = (1 - <z,w>)^(-gamma)
```

together with left-normalized phase/radial factorization.

## Main Documents

- `tex/main.tex` - geometry-first manuscript draft.
- `tex/main.pdf` - compiled manuscript.
- `claims.md` - CH2-native claim table plus separate application claims.
- `lean.md` - Lean-facing intake map.
- `docs/ch2-independent-development-plan.md` - replacement rule for FPL/DRK
  cues.
- `docs/independent-extraction-ledger.md` - ledger translating external cues
  into intrinsic CH2 objects and Lean targets.
- `docs/parker-comparison.md` - boundary between Parker's standard CH2
  background and this project's algebraic-calculus contribution.
- `docs/drk-fpl-extraction-map.md` - motivation-to-intrinsic-object map for
  useful DRK/FPL cues.
- `docs/general-ch2-calculus-core.md` - core/application split.
- `docs/universal-hermitian-closure-geometry-ch2.md` - early CH2-invariant
  definition spine; "closure" here means projective/null/contact closure, not
  an application-specific axiom.
- `docs/calculus-foundations.md` - first algebraic calculus layer.
- `docs/field-uniform-api.md` - scalar hierarchy from starred fields to
  analytic and finite Hermitian specializations.
- `docs/strata-interaction-table.md` - legal invariants for
  negative/null/positive pair domains.
- `docs/covariance-package.md` - projective-unitary covariance targets.
- `docs/triangle-chain-trigonometry.md` - triangle and chain trigonometry
  targets.
- `docs/bisector-spinal-cr-atlas.md` - bisector, spinal sphere, and CR atlas
  targets.
- `docs/kernel-finite-polynomial-targets.md` - kernel, finite theorem,
  polynomial catalogue, and manuscript targets.
- `docs/wildberger-to-hermitian-dictionary.md` - Wildberger-to-Hermitian
  translation table.
- `docs/theorem-ladder.md` - CH2-first theorem ladder.
- `docs/heisenberg-contact-source-formulas.md` - boundary formula notes.
- `docs/selected-kernel-split-formulas.md` - normalized-ball split notes.
- `docs/finite-hermitian-involution-roadmap.md` - finite-field/involution plan.
- `docs/ch2-calculus-completion-roadmap.md` - outstanding CH2 calculus items
  beyond the first milestone.
- `docs/development-audit.md` and `docs/completion-gate-audit.md` - status
  audits.

## Formalization Files

Core geometry path:

- `formalization/Stage1RawHermitianAlgebra.lean`
- `formalization/Stage2ProjectiveQuotient.lean`
- `formalization/Stage3InvolutivePhaseQuotient.lean`
- `formalization/Stage4CH2BoundaryKernelCore.lean`
- `formalization/Stage5CH2AlgebraicAPITarget.lean`
- `formalization/Stage6CH2CovarianceTarget.lean`
- `formalization/Stage7CH2TriangleChainTarget.lean`
- `formalization/Stage8CH2BisectorCRTarget.lean`
- `formalization/Stage9CH2KernelFinitePolynomialTarget.lean`

Application bridge path:

- `formalization/Stage4FPLBoundaryBridge.lean`
- `formalization/Stage5SourceTheoremTarget.lean`
- `formalization/Stage6SourceCertificatePacket.lean`

The Stage 4 core includes compactified Heisenberg boundary readouts,
finite contact-form wedge-density calculation, abstract and standard null-join
distinctness criteria, normalized-ball kernel readouts, Cartan triple products,
finite boundary-pair-kernel covariance under affine Heisenberg similarities,
the left-normalized phase/contrast factorization interface, concrete `C^2`
open-ball instantiations, full Hilbert-ball pair-base nonvanishing by
Cauchy-Schwarz, the natural Hilbert-ball unit-phase/contrast split, and a
CH2-native invariant readout core for downstream labels, plus a
compactified finite-similarity composition law with multiplicative contact
weights, plus a partial pointwise contact-conformal overlap interface for inversion-style
second charts on the compactified boundary, including an explicit standard
Heisenberg inversion package on the punctured finite chart and the checked
projective equivalence between that inversion formula and the Siegel coordinate
swap, together with finite and compactified involution laws and finite and
first-infinity cross-ratio/triple-product covariance for that inversion
at the compactified boundary-map level.  It now also packages the normalized
ball kernel core, the left-normalized phase/contrast factorization, and the
standard boundary/contact readout into a single CH2-native calculus core, with
a concrete Hilbert-space two-ball instantiation.
The application bridge is useful, but it should not be cited as a
hypothesis for the core CH2 manuscript.

The Stage 3 finite-Hermitian-facing layer now also includes scale-stable
intrinsic null and anisotropic strata, plus chosen algebraic polarity strata
for negative/positive replacements over scalar fields where order is not
available.  It also includes a checked finite Hermitian unital incidence
scaffold tying the null boundary `P(V_0)` to finite chains, standard unital
cardinalities, `q+1` points per chain, `q^2` chains through a point, and
unique chains through distinct boundary pairs.  A concrete `F_4/F_2`
starred-scalar model is also checked: `F_4` is represented as
`GaloisField(2,2)`, the involution is Frobenius `x |-> x^2`, and the standard
Hermitian form on `F_4^3` has checked scalar and vector-space cardinalities.
The finite projective null stratum uses nonzero isotropic representatives, so
the zero vector is excluded before quotienting, and the concrete null-boundary
and chosen-positive-pole quotient types have finite instances.  The nonzero
scalar group has checked cardinality `3`; the Hermitian scalar norm is checked
to be `0` exactly at `0` and `1` on every nonzero scalar; the standard diagonal
form is checked to vanish on the three two-coordinate nonzero support patterns
and to equal `1` on one or three nonzero coordinates.  The support-pattern
classification is now checked in both directions: nonzero isotropic vectors are
exactly the two-coordinate support patterns, and anisotropic vectors are
exactly the odd-support patterns.  Scalar rescaling is checked to act freely on
nonzero null representatives and chosen-positive/anisotropic representatives.
A general finite projective orbit-counting lemma is checked: if every
projective fiber is a scalar torsor, then representative count equals
projective-point count times scalar count.  The concrete `F_4` representative
counts are checked as `27` nonzero isotropic representatives and `36`
chosen-positive/anisotropic representatives; the quotient fibers are now
identified with the three-element nonzero scalar group, giving checked
order-two quotient counts of `9` null-boundary points and `12`
chosen-positive polarity points.  These are also checked in the standard
order-two unital parameter forms `2^3 + 1` and `2^2(2^2 - 2 + 1)`, with the
corresponding parameter double-count identity.  The order-two finite unital
scaffold is now concretely instantiated by transporting the affine plane of
order three onto the checked `F_4` null-boundary quotient and chosen-positive
quotient.  The quotient-level Hermitian orthogonality relation is now also
defined and checked to be independent of representative rescaling; identifying
the positive-pole transported incidence with that Hermitian orthogonality
relation is reduced to supplying a compatible
affine-line-to-positive-pole labelling, now packaged as a named Lean
certificate target.
At representative level, the order-two orthogonality normal forms are checked
for both coordinate poles and full-support poles.  A positive representative
supported in one coordinate is orthogonal exactly to the opposite
two-coordinate null support class, with `9` raw null representatives before
quotienting.  A full-support positive representative meets each
two-coordinate null support class in a three-element scalar torsor, hence also
has `9` raw orthogonal null representatives in total.
Those support classes have now been made quotient-safe: null projective
points carry intrinsic two-coordinate support labels, positive poles carry
coordinate/full-support labels, and both labels are proved invariant under
nonzero scalar rescaling.
Each null support label now has its own quotient ratio chart, equivalent to
the three-element nonzero scalar group; consequently each of the three
support classes contains exactly `3` null projective points, and the three
cases exhaust the null boundary.
For coordinate positive poles, the quotient-level incidence normal form is
now checked: coordinate `0`, `1`, and `2` poles are Hermitian-orthogonal
exactly to null support labels `12`, `02`, and `01`, respectively.
Combining those normal forms with the support-cardinality charts, each
coordinate positive-pole chain has exactly `3` null projective points.
For full-support positive poles, the quotient-level support-slice normal forms
are now exact: each such pole is Hermitian-orthogonal to exactly one null
projective point in each of the three two-coordinate support labels, and the
three corresponding support-filtered incidence sets each have cardinality
`1`; hence every full-support positive-pole chain also has exactly `3`
null projective points.  Combining these four positive-pole support cases,
Stage 3 now checks the intrinsic Hermitian statement that every
chosen-positive projective pole has exactly `3` null projective points on its
orthogonality chain.  The dual row count is checked as well: a fixed null
projective point has `12` raw orthogonal chosen-positive representatives, and
the three-element nonzero scalar fibers quotient this to exactly `4`
chosen-positive projective poles.  It also checks the direct unique-chain law:
two distinct null projective points lie on exactly one intrinsic
positive-pole chain, proved from the quotient support normal forms rather than
from the transported affine-plane labelling.  These intrinsic counts and
unique-chain proofs are now packaged as
`finiteGF4HermitianOrthogonalityPositivePoleUnitalModel`, whose chains are the
chosen-positive projective poles themselves and whose incidence is `h(z,p)=0`.
Separately, the transported labelling certificate remains a CH2-native
comparison target: it asks for an explicit identification between transported
positive-pole incidence and the intrinsic Hermitian equation `h(z,p)=0`,
without using any application bridge record as a premise.
There is now also a sharper fixed-chart Lean target:
`finiteGF4TransportedPositivePoleHermitianCompatible`.  It asks directly that
the transported positive-pole incidence predicate agree with Hermitian
orthogonality on each null-point/positive-pole pair, and converts to the
affine-line labelling certificate and affine-line-labelled comparison model.

## Guardrails

- Do not claim a finished Wildberger-style universal trigonometry for `CH^2`
  already exists.
- Do not identify `SU(3)` with the holomorphic isometry group of `CH^2`; use
  `PU(2,1)` for projective holomorphic isometries.
- Treat `arg` as an analytic readout; the algebraic primitive is the complex
  triple product and its phase class modulo norm scalars.
- Keep boundary/contact geometry CR-native, not real-spherical.
- Keep DRK/FPL language in motivation, application notes, or separate bridge
  files.
- Convert any interesting DRK/FPL cue into a CH2-native definition or theorem
  before using it in the paper.

## Immediate Next Step

Continue developing the core paper and formalization:

1. Instantiate the unital-incidence interface in concrete finite Hermitian
   models over `F_{q^2}`, extending the checked `F_4/F_2` scalar/projective
   model, its scalar-norm/diagonal support classifications, its concrete
   quotient-fiber torsors, its checked order-two quotient counts, and its
   direct order-two Hermitian positive-pole unital model.  The representative
   coordinate-pole and full-support normal forms, quotient support-ratio
   charts, coordinate-pole chain counts, full-support chain counts,
   all-positive-pole Hermitian chain count, intrinsic null-row count, and
   unique-chain law for distinct null pairs are checked in order two; the
   transported compatible-labelling target is now only a comparison problem.
   The general support-count spine has also been separated out: over
   `F_{q^2}` the three two-coordinate null strata contribute `3(q+1)` and
   the full-support null stratum contributes `(q-2)(q+1)^2`, adding to
   `q^3+1`; the corresponding anisotropic positive-pole profile adds to
   `q^2(q^2-q+1)`.  The norm-fiber representative quotient identities are
   also checked arithmetically.  A `FiniteHermitianNormMapSupportWitness`
   now names the arithmetic finite-field norm-map source obligation, while
   `FiniteHermitianNormMapEquationWitness` sharpens it to actual subtypes of a
   scalar norm map and signed norm-value equation predicates.
   `FiniteHermitianSignedNormEquationWitness` sharpens the target again by
   requiring those predicates to be the actual signed diagonal equations
   `a + b = 0`, `a + b = c`, and `a + b - c != 0` in a norm-value carrier.
   The signed target has now been split into two reusable proof packets:
   a scalar norm-fiber packet and a base norm-value equation packet, with a
   checked assembler that produces the full signed witness from those two
   independent ingredients.
   These semantic layers project to the arithmetic witness and recover the
   same support totals and double count.  The witness interface already has a checked
   order-two sanity instance matching the `F_4/F_2` support collapse, a
   concrete `F_4` support witness using `finiteGF4Scalarˣ` for the norm and
   projective scalar fibers, a concrete semantic `F_4/F_2` witness using
   actual norm-map and signed-equation subtypes, and a concrete signed
   `F_4/F_2` witness over the base norm-value carrier `ZMod 2`, assembled
   from the two proof packets.  The concrete
   witness totals are checked against the actual null-boundary and
   chosen-positive projective quotient cardinalities.  A
   cardinality-only generic witness fills the arithmetic interface for every
   `q >= 2`.  The actual finite-field norm route is now wrapped through
   `Algebra.norm`, mathlib finite-field norm surjectivity, the kernel
   equivalence for `{x // N(x)=1}`, and a rank-two constructor.  The
   finite-field source route is now assembled as the intrinsic
   `RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityCertificate` path:
   the rank-two extension's quotient cardinalities, row normal forms giving
   the `q+1`/`q^2` incidence counts, and null-orthogonal rigidity theorem
   feed the support-profile realization and general unital package through
   checked source-object adapters.
   The determinant-pole Lagrange identity now packages determinant-pole
   anisotropy as a `NullPairNonorthogonalityCertificate`, which then gives the
   unique positive pole through two distinct null boundary points.  The
   standard Fin3 coordinate layer also proves the reverse direction: for null
   rows, nonzero determinant-pole self-pairing is equivalent to nonzero
   Hermitian cross-pairing.  It now includes the generic same-support
   normal-form calculations as well: distinct normalized support-`01`,
   support-`02`, or support-`12` rows in the same `-1` norm fiber are not
   Hermitian-orthogonal, both in self-norm and finite-field norm-map form.
   The ordered mixed pairings among those three two-coordinate support charts
   are also checked generically from their shared-coordinate formulas.  The
   normalized full-support chart `fin3Support012` is now present as well:
   Lean records its ordered pair formulas against the two-coordinate charts
   and proves all ordered full-support versus two-coordinate support
   nonorthogonality cases from the null norm equations.  It also proves the
   full-support/full-support normal-form case:
   `fin3HermitianDot_support012_support012_ne_zero_of_ne` shows that two
   normalized full-support null rows with distinct affine coordinates cannot
   be Hermitian-orthogonal, while
   `fin3HermitianDot_support012_support012_eq_zero_iff_eq` records the
   equivalent orthogonality-if-and-only-if-coordinate-equality form for later
   quotient-chart gluing.  The wrapper
   `Fin3NormalizedNullSupportChart.hermitianDot_ne_zero_of_vec_ne` now glues
   all normalized support-chart cases into one theorem: distinct normalized
   chart representatives are not Hermitian-orthogonal.  The quotient-level
   cover has now been constructed for standard Fin3 Hermitian forms:
   `fin3NormalizedNullSupportChartCoverCertificate` normalizes every nonzero
   null representative into one of the support charts, and
   `fin3NullPairNonorthogonalityCertificate` and
   `fin3NullOrthogonalRigidityCertificate` package the resulting null-pair
   nonorthogonality and rigidity certificates.
   The geometric `NullOrthogonalRigidityCertificate` form and the
   nonorthogonality-certificate form have checked adapters in both directions,
   and the main determinant-pole route surfaces now accept either formulation,
   so the finite-field route can assemble against whichever statement is
   cleaner.  The canonical row-point bijectivity and representative-level
   row-normal-form criteria are now bundled by the support-chart dispatcher.
   The compact
   `RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartRigidityRoute`
   now packages the row-chart plus null-rigidity endpoint, and the sharper
   `RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartRigidityRoute`
   packages the norm-fiber row-chart plus null-rigidity endpoint.  Both now
   have `ofStandardFin3` constructors that fill the null-rigidity field from
   the checked support-chart cover, so a standard Fin3 proof only needs the
   row charts, quotient-cardinality profile, and coordinate laws.  The
   ordinary and quotient-form diagonal scalar-multiple routes have matching
   `ofStandardFin3` constructors, so the sharpest quotient-form route also
   treats null-pair nonorthogonality as supplied by the support-chart cover.
   The generic standard form itself is now named as
   `fin3ProjectiveHermitianForm`, with `h = fin3HermitianDot` and `zero = 0`
   checked from the same star-law interface.  The ordinary and sharp
   quotient-form diagonal routes also have `ofStandardFin3Form` constructors,
   which fix this standard form internally; the caller inputs are
   the polarity strata, quotient finiteness and cardinality profiles, and
   canonical per-positive-pole row-point bijectivity.  The standard
   anisotropic finite
   polarity split is now named as `fin3AnisotropicPolarityStrata`, and the
   sharp quotient-form route has `ofStandardFin3AnisotropicPolarity`, so the
   most concrete route fixes both the ambient form and the
   nonisotropic positive-pole stratum.
   The generic quotient-count bridge
   `stableProjectivePoint_card_eq_of_rep_card_mul_units` and its object-form
   wrapper `StableProjectiveQuotientCardinalityData` now turn representative
   counts plus scalar-freeness into stable projective quotient cardinalities.
   The standard route packages this as
   `StandardFin3AnisotropicPolarityQuotientCardinalityData`, which supplies
   the boundary and positive-pole cardinality profiles from separate
   representative orbit counts.  Generic Fin3 scalar-action freeness is now
   checked as `fin3_smul_eq_smul_of_ne_zero`, with standard null and
   anisotropic representative specializations; consequently
   `StandardFin3AnisotropicPolarityRepresentativeCountData` is now the named
   cardinality-side target, and
   `StandardFin3AnisotropicPolarityQuotientCardinalityData.ofRepresentativeCounts`
   builds the quotient-cardinality packet directly from representative and
   quotient fintypes plus the two representative count equations.
   The quotient-form diagonal row data now also expose a direct `rowEquiv`
   between the relevant norm fiber and the intrinsic orthogonal boundary row,
   and `ofRowEquiv` constructs the row data from exactly such an equivalence,
   making the row-parametrization obligation a single equivalence target.
   The sharp standard-anisotropic route also has
   `ofStandardFin3AnisotropicPolarityRowEquiv`, which consumes these per-pole
   formula/equivalence packages directly.  The route namespace now also has
   `StandardFin3AnisotropicPolarityRowEquivData`, a single checklist object
   bundling the quotient finiteness/cardinality data and all per-pole
   formula/equivalence inputs before converting them to the sharp route; its
   `ofQuotientCardinalityData` constructor fills the quotient-cardinality
   fields from the separate cardinality packet, and
   `ofRepresentativeCountData` fills them directly from the named
   representative-count target.  The route namespace now also exposes
   `StandardFin3AnisotropicPolaritySourceData`, which bundles the
   representative-count packet, decidable orthogonality, and all per-pole
   row formula/equivalence inputs into one source object with direct
   `toRowEquivData` and `toRoute` adapters.
   The row side also has
   `HermitianOrthogonalRowFiniteFieldNormFiberDiagonalQuotientParametrizationData.ofRowPointBijective`,
   reducing a per-positive-pole row equivalence to bijectivity of the
   canonical `formula.toRowPoint` map.  The quotient-form row formula
   namespace now also supplies
   `projectivelyEquivalent_of_toRowPoint_eq`,
   `toRowPoint_eq_of_projectivelyEquivalent`,
   `toRowPoint_injective_of_projective_rowVec_injective`,
   `toRowPoint_surjective_of_projective_rowVec_surjective`, and
   `toRowPoint_bijective_of_projective_rowVec`, reducing that bijectivity
   target to representative-level injectivity and coverage of the diagonal
   row normal form.  The wrapper
   `HermitianOrthogonalRowDiagonalQuotientRepresentativeNormalFormData`
   bundles those representative-level obligations and converts them to the
   quotient-form diagonal parametrization data consumed by the route stack.
   For the three coordinate-axis positive-pole cases, the row normal form is
   now concrete.  `fin3Coordinate0RowDiagonalQuotientFormulaCertificate`,
   `fin3Coordinate1RowDiagonalQuotientFormulaCertificate`, and
   `fin3Coordinate2RowDiagonalQuotientFormulaCertificate` prove that the
   opposite coordinate row planes `e_i + r e_j` are nonzero, orthogonal to the
   pole, and null exactly through the norm-fiber equation
   `Algebra.norm Base r = -1`.  The corresponding
   `fin3Coordinate0RowVec_projective_injective`,
   `fin3Coordinate1RowVec_projective_injective`, and
   `fin3Coordinate2RowVec_projective_injective` lemmas now check the
   representative-level injectivity half.  The
   `fin3Coordinate*Axis_anisotropic_coord_ne_zero` and
   `fin3Coordinate*Axis_orthogonal_row_coord_zero` lemmas also provide the
   support-forcing facts needed for coverage.  Finally,
   `fin3Coordinate0RowDiagonalQuotientRepresentativeNormalFormData`,
   `fin3Coordinate1RowDiagonalQuotientRepresentativeNormalFormData`, and
   `fin3Coordinate2RowDiagonalQuotientRepresentativeNormalFormData` assemble
   formula, injectivity, and coverage into the representative normal-form
   packets consumed by the row route.
   The next non-coordinate row layer is now checked for all two-coordinate
   positive-pole supports:
   `fin3Support01RowDiagonalQuotientFormulaCertificate`,
   `fin3Support02RowDiagonalQuotientFormulaCertificate`, and
   `fin3Support12RowDiagonalQuotientFormulaCertificate` diagonalize the row
   planes orthogonal to normalized two-coordinate positive poles
   `(1,a,0)`, `(1,0,b)`, and `(0,1,b)`.  Their frames
   `fin3Support01PositivePoleRowFrame`,
   `fin3Support02PositivePoleRowFrame`, and
   `fin3Support12PositivePoleRowFrame` give the row equations
   `(-star a,1,r)`, `(-star b,r,1)`, and `(r,-star b,1)`, with norm-fiber
   right side `-(1+N(a))` or `-(1+N(b))`.  The corresponding
   `fin3Support*PositivePoleRowVec_projective_injective` lemmas check the
   representative-level injectivity half for these two-coordinate charts, and
   `fin3Support01RowDiagonalQuotientRepresentativeNormalFormData`,
   `fin3Support02RowDiagonalQuotientRepresentativeNormalFormData`, and
   `fin3Support12RowDiagonalQuotientRepresentativeNormalFormData` prove
   coverage by normalizing arbitrary orthogonal null rows into those families.
   The first full-support row-formula branch is now checked as well:
   `fin3Support012_scaled_orthogonal_row_relation` and
   `fin3Support012PositivePole_orthogonal_row_relation` extract the affine
   row relation for a normalized full-support pole.  The pivot-`A` and
   pivot-`B` frames have checked orthogonality, nonzero-row, projective
   injectivity, and self-pairing lemmas, and
   `fin3Support012PivotARowDiagonalQuotientFormulaCertificate` plus
   `fin3Support012PivotBRowDiagonalQuotientFormulaCertificate` package the
   corresponding quotient-form formula certificates.  Both nonzero-pivot
   branches now also have raw projective coverage:
   `fin3Support012PivotAPositivePoleRowVec_projective_surjective_raw` and
   `fin3Support012PivotBPositivePoleRowVec_projective_surjective_raw`
   normalize arbitrary nonzero null rows satisfying the full-support row
   relation whenever the selected pivot and `1+N(a)+N(b)` are nonzero.  The
   raw row-null-to-norm bridge is checked as
   `fin3Support012PivotAPositivePoleRowVec_norm_eq_rhs_of_self_pairing_zero`
   and
   `fin3Support012PivotBPositivePoleRowVec_norm_eq_rhs_of_self_pairing_zero`.
   These pieces now assemble into the nonzero-pivot representative normal
   forms `fin3Support012PivotARowDiagonalQuotientRepresentativeNormalFormData`
   and `fin3Support012PivotBRowDiagonalQuotientRepresentativeNormalFormData`.
   Lean now also reduces the both-pivot-zero obligation to
   `Fin3Support012MixedPivotTraceParameterSource`, whose adapter fills
   `Fin3Support012MixedPivotRepresentativeNormalFormSource`, and checks
   `fin3AnisotropicSupportChartRowDiagonalQuotientRepresentativeNormalFormData`,
   a support-chart dispatcher that supplies the coordinate-axis,
   two-coordinate, and nonzero-pivot full-support row normal forms
   automatically once the trace source is provided.  The both-pivot-zero
   branch also has checked guard lemmas:
   `fin3Support012_diagonal_expr_eq_neg_one_of_pivots_zero`,
   `fin3Support012_diagonal_expr_ne_zero_of_pivots_zero`,
   `fin3Support012_self_pairing_ne_zero_of_pivots_zero`, and the two
   nonzero mixed-pairing lemmas.  The mixed branch now also has the checked
   frame definitions `fin3Support012MixedPivotTrace`,
   `fin3Support012MixedPivotSecondParam`, and
   `fin3Support012MixedPivotPositivePoleRowFrame`; Lean proves that every row
   in this frame is orthogonal to the normalized full-support pole, that the
   mixed second parameter cancels the right and left mixed pairings, that the
   two mixed basis vectors are Hermitian-orthogonal, and that their
   self-pairings are the trace and negative trace under the both-pivot-zero
   hypotheses.  The full mixed row family now has the checked diagonal
   self-pairing formula, and a null row in this family lies in the unit norm
   fiber via
   `fin3Support012MixedPivotPositivePoleRowVec_norm_eq_one_of_self_pairing_zero`.
   Nonzero trace also forces the two mixed parameters to be distinct and makes
   every mixed-frame row nonzero via
   `fin3Support012MixedPivotPositivePoleRowFrame_rowVec_ne_zero`.  The mixed
   row family is now projectively injective under the same nonzero-trace
   hypothesis through
   `fin3Support012MixedPivotPositivePoleRowVec_projective_injective`.  It also
   proves that this visible denominator cannot vanish on a nonzero null row,
   via `fin3Support012MixedPivotPositivePoleRowVec_denom_ne_of_null`, and has
   raw coordinate coverage through
   `fin3Support012MixedPivotPositivePoleRowVec_projective_surjective_raw_of_denom_ne_zero`.
   The mixed fixed-parameter formula and representative normal form are now
   packaged as `fin3Support012MixedPivotRowDiagonalQuotientFormulaCertificate`
   and `fin3Support012MixedPivotRowDiagonalQuotientRepresentativeNormalFormData`;
   `Fin3Support012MixedPivotTraceParameterSource` reduces the remaining mixed
   source obligation to choosing a trace-nonzero parameter, and
   `Fin3Support012MixedPivotTraceParameterSource.ofTracePairingNondegenerate`
   reduces that again to the scalar Hermitian trace-pairing source
   `StarHermitianTracePairingNondegenerate`.
   `finiteFieldQuadraticFrobeniusStar_tracePairingNondegenerate` supplies that
   source for the quadratic finite-field Frobenius involution, and
   `StandardFin3AnisotropicPolaritySourceData.ofFiniteFieldFrobeniusSupportChartDispatch`
   feeds the completed support-chart dispatcher into the final scalar-plane
   source route.
   Matching
   `ofNormalizedChartCardDataAndRepresentativeNormalForms` constructors on
   the row-equivalence and source-data objects combine the normalized
   cardinality packet with one such representative normal form per positive
   pole.  The source layer also has
   `ofNormStarAndRepresentativeNormalForms`, which builds the normalized
   cardinality packet from a norm-star identity and then consumes the
   per-pole representative normal forms.  For actual quadratic finite fields,
   `ofFiniteFieldFrobeniusRepresentativeNormalForms` specializes this source
   constructor to the Frobenius star, using the checked Frobenius star laws
   and norm-star identity internally.
   Matching source-level constructors
   `StandardFin3AnisotropicPolarityRowEquivData.ofNormalizedChartCardDataAndRowPointBijective`
   and
   `StandardFin3AnisotropicPolaritySourceData.ofNormalizedChartCardDataAndRowPointBijective`
   now combine the normalized component-cardinality packet directly with
   these per-pole bijectivity proofs.
   The cardinality arithmetic now also has aggregate null-boundary and
   anisotropic representative-total identities, and
   `finiteHermitianScalarUnits_card_eq_projectiveScalarFiberTotal` rewrites
   the rank-two scalar unit group to the projective scalar-fiber total used in
   those identities.  The constructor
   `StandardFin3AnisotropicPolarityRepresentativeCountData.ofAggregateRepresentativeTotals`
   converts actual aggregate representative counts into the named
   representative-count packet.  The source-level constructor
   `StandardFin3AnisotropicPolaritySourceData.ofAggregateRepresentativeTotals`
   combines those aggregate counts with the per-pole row equivalences in one
   step.  `StandardFin3AnisotropicPolarityAggregateRepresentativeEquivData`
   is the equivalence-based cardinality source: it identifies the actual null
   and anisotropic representative strata with finite aggregate model carriers
   of the expected sizes, then converts to the representative-count packet.
   Its `ofChartRepresentativeModelCards` constructor fixes those aggregate
   carriers to the normalized null and anisotropic chart-plus-unit models and
   supplies the checked representative equivalences automatically, while
   `ofNormalizedChartCards` reduces the cardinality side further to
   the two normalized support-chart carrier counts.
   `FiniteHermitianNormalizedSupportChartCardData` lowers this again to the
   component support-fiber counts and `ofNormalizedChartCardData` feeds that
   packet into the aggregate route.
   Below that packet, Lean now proves the finite-field base and scalar
   norm-fiber slices for the normalized support charts; `ofNormStar` builds
   the starred-equation bridge from the identity
   `x * star x = algebraMap (Algebra.norm x)`, and `cardDataOfNormStar`
   produces the component-cardinality packet directly.  The standard
   quadratic finite-field Frobenius star is now named as
   `finiteFieldQuadraticFrobeniusStar`; `finiteFieldQuadraticNormExponent`
   proves the exponent reduction to `q+1`,
   `finiteFieldQuadraticFrobeniusStar_starstar`,
   `finiteFieldQuadraticFrobeniusStar_zero`,
   `finiteFieldQuadraticFrobeniusStar_mul`, and
   `finiteFieldQuadraticFrobeniusStar_sub` provide the basic star laws,
   `finiteFieldQuadraticFrobeniusStar_norm` proves the norm-star identity,
   and `finiteFieldQuadraticFrobeniusCardDataOfNormStar` instantiates the
   normalized support-chart component-cardinality packet for that star.
   Matching `ofAggregateRepresentativeEquivData` and direct
   `ofNormalizedChartCardData` constructors on the row-equivalence and
   source-data layers combine those cardinality inputs with the per-pole row
   equivalences directly.
   The normalized null chart machinery now also has a concrete representative
   model: `Fin3NormalizedNullRepresentativeModel` packages a normalized chart
   and scalar unit, its `toRepresentative` map lands in the standard Fin3
   null representative stratum, `toRepresentative_surjective` proves that
   this model covers all standard Fin3 null representatives,
   `toRepresentative_injective` proves uniqueness of the chart-plus-unit
   data, and `representativeEquiv` packages the resulting equivalence.  The
   normalized null chart and chart-plus-unit model now have explicit finite
   carrier equivalences and `Fintype` instances.
   The positive side now has the parallel
   `Fin3AnisotropicRepresentativeModel`, whose chart-plus-unit map is now
   also packaged by `representativeEquiv` as an equivalence with the standard
   Fin3 anisotropic representative stratum; its chart and representative-model
   carriers are finite over a finite scalar field as well.
   The same source object now exposes `toCertificate`,
   `toRealization`, `toScalarPlaneCertificate`,
   `toBoundaryChainUnitalPackage`, `toPositivePoleUnitalPackage`, both
   double-count identities, the `q+1` row count, the `q^2` column count, the
   unique-pole law, and the common-pole cardinality-one law directly.
   The norm-fiber route maps to
   the projective-row endpoint, and both compact
   routes convert directly to the scalar-plane certificate and positive-pole
   unital package.  Both compact routes also expose the boundary-chain
   package, double-count identity, row count, column count, unique-pole law,
   and common-pole cardinality-one readouts directly.
   The
   order-two `F_4/F_2` Hermitian
   orthogonality model now both realizes its signed support profile and
   inhabits this sharper
   scalar-plane certificate.
2. Complete the next-phase items listed in
   `docs/ch2-calculus-completion-roadmap.md`: triangle/chain trigonometry,
   bisectors and spinal spheres, global CR/contact atlas covariance,
   `PU(2,1)` invariance, kernel covariance, field-uniform APIs, and a
   theorem-polished finite-field presentation.
3. Keep turning DRK/FPL cues into independent CH2 theorem statements before
   using them in any application bridge.
