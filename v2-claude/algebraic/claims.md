# Claim Dashboard: Universal Hermitian Projective Calculus for CH2

This project builds a CH2-native algebraic invariant calculus.  DRK/FPL and
Wildberger motivate some questions, but the core claims below are consequences
of Hermitian projective/null geometry.

## Citation Firewall

```text
external cue -> independent CH2 definition/proposition -> optional citation/application
```

Outside material may motivate a claim.  It may not serve as a definition,
hypothesis, or proof step until the relevant object has been rebuilt here as
CH2 geometry.

## Core Dependency Order

```text
Hermitian projective/null model
-> pair invariant and determinant quadrance
-> polar spread and boundary-chain incidence
-> triple product and phase class
-> cross-ratio identities
-> CR/contact boundary calculus
-> normalized ball kernel calculus
-> finite Hermitian/involution incidence
-> optional application interpretation
```

## Core Claims

| ID | Claim | Status | Lean/prose target |
| --- | --- | --- | --- |
| UHC.0 | The calculus is CH2-native; all external cues must pass through an independent CH2 definition or proposition before citation. | active guardrail | `docs/ch2-independent-development-plan.md`, `docs/independent-extraction-ledger.md` |
| UHC.1 | `CH^2` is modeled by negative projective lines and its boundary by null projective lines for a Hermitian form of signature `(2,1)`. | checked quotient strata/prose | Stage 2, Stage 3 |
| UHC.2 | The non-null pair invariant `eta_H` descends to projective pairs. | checked | Stage 1, Stage 2 |
| UHC.3 | Hermitian quadrance `q_H = 1 - eta_H` equals the normalized two-point Gram determinant and descends projectively. | checked | Stage 1, Stage 2 |
| UHC.4 | Orthogonality gives quadrance value `1` on the non-null domain. | checked | Stage 1 |
| UHC.5 | Zero quadrance is equivalent to pair Gram degeneracy; the null-join witness gives the boundary point of the degenerate join under the stated distinctness hypotheses. | checked | Stage 2, Stage 4 |
| UHC.6 | Positive polar vectors define complex geodesic and boundary-chain representatives; chain incidence `h(x,p)=0` is projectively well-defined. | checked | Stage 3 |
| UHC.7 | Hermitian polar spread is the projective quadrance of the corresponding positive-pole pair, and the pole-pair determinant classifies interior intersection, boundary tangency, and disjointness of the corresponding complex geodesics. | manuscript theorem plus checked pair-spread core | Stage 2, Stage 7, `tex/main.tex` |
| UHC.8 | The Hermitian triple product has a projectively invariant norm-scalar phase class. | checked | Stage 1, Stage 2, Stage 3 |
| UHC.9 | Triple cycle and reversal operations satisfy the expected order, involution, and dihedral laws. | checked | Stage 2 |
| UHC.10 | The three-point Gram determinant expands in diagonal, pair, and triple-product terms. | checked | Stage 1 |
| UHC.11 | The Hermitian cross ratio descends to denominator-nonzero projective quadruples. | checked | Stage 1, Stage 2, Stage 3 |
| UHC.12 | Cross ratios satisfy endpoint-swap inverse laws, double-swap symmetry, ordered-pair conjugation, involutions, and commutation laws on the appropriate domains. | checked | Stage 1, Stage 2 |
| UHC.13 | Boundary pair calculus is separate from non-null quadrance and is expressed by CR/contact primitives. | checked/prose | Stage 4 |
| UHC.14 | The standard Heisenberg lift and infinity lift are null for the Siegel Hermitian form. | checked | Stage 4 |
| UHC.15 | The finite Heisenberg pair kernel is the Hermitian pairing of finite null lifts and has affine-similarity covariance. | checked | Stage 4 |
| UHC.16 | Boundary cross-ratio and triple-product readouts are defined on the compactified Heisenberg boundary, including infinity reductions. | checked | Stage 4 |
| UHC.17 | The Heisenberg contact form has density `theta wedge dtheta = 4 dt wedge dx wedge dy`, with translation/rotation invariance and dilation conformal scaling. | checked | Stage 4 |
| UHC.18 | Compactified affine contact maps, second-chart transitions, and standard inversion are expressed CH2-natively. | checked | Stage 4 |
| UHC.19 | The normalized ball kernel has pair base, diagonal base, power-law kernel, left-normalized ratio, symmetry, self/center normalization, and unit phase/contrast factorization. | checked | Stage 4 |
| UHC.20 | The boundary/contact readouts and normalized-kernel factorization assemble into an integrated CH2 calculus package. | checked | Stage 4 |
| UHC.21a | The concrete `F_4/F_2` Hermitian model realizes the null-boundary and positive-pole projective quotients, support labels, quotient cardinalities, and signed norm-count witnesses. | checked order-two prototype | Stage 3 |
| UHC.21b | In the concrete `F_4/F_2` model, intrinsic Hermitian orthogonality `h(P,C)=0` gives the row and column incidence counts and the unique common positive pole through two distinct null points. | checked order-two prototype | Stage 3 |
| UHC.21c | The standard Fin3 route packages null-rigidity, determinant-pole uniqueness, normalized null/positive representative equivalences, finite norm-fiber/cardinality constructors, Frobenius norm-star data, and row-normal-form source constructors.  Coordinate-axis and two-coordinate positive-pole representative normal forms are checked.  For full-support poles, the affine orthogonal row relation, pivot-`A`/pivot-`B` frames, formula certificates, projective injectivity, raw coverage, row-null-to-norm bridges, and nonzero-pivot representative normal-form packets are checked.  The both-pivot-zero guard lemmas prove that the full-support diagonal expression is `-1` and that both mixed pairings are nonzero.  The mixed branch now has checked trace/second-parameter/frame definitions, row-frame orthogonality, right/left mixed-pairing cancellation, basis-vector orthogonality, trace/negative-trace basis self-pairings, the full mixed row self-pairing formula, the unit-norm bridge for null mixed rows, nonzero-row control under nonzero trace, projective injectivity under nonzero trace, denominator nonvanishing for nonzero null rows, raw coordinate coverage, and a fixed-trace-parameter representative normal-form packet.  `Fin3Support012MixedPivotTraceParameterSource` reduces the both-pivot-zero obligation to choosing a trace-nonzero mixed parameter, `StarHermitianTracePairingNondegenerate` packages scalar Hermitian trace-pairing nondegeneracy, and the adapters fill `Fin3Support012MixedPivotRepresentativeNormalFormSource`; `finiteFieldQuadraticFrobeniusStar_tracePairingNondegenerate` proves the scalar source for the quadratic finite-field Frobenius star, and `fin3AnisotropicSupportChartRowDiagonalQuotientRepresentativeNormalFormData` dispatches all positive-pole support charts. | checked order-two prototype plus generic support-chart cover, null-rigidity/source-data algebra, nonzero-pivot full-support normal forms, mixed-branch guard/frame lemmas, denominator-nonzero mixed raw coverage, fixed-parameter mixed normal form, scalar Frobenius trace-pairing source, and full support-chart row dispatch | Stage 3 |
| UHC.22 | The general rank-two finite-field scalar-plane Hermitian orthogonality route realizes the finite unital package over `F_{q^2}/F_q` from standard quotient fintypes and decidable orthogonality via `StandardFin3AnisotropicPolaritySourceData.ofFiniteFieldFrobeniusSupportChartDispatch`, with certificate/package/readout accessors on the source object. | checked source route | Stage 3 |
| UHC.23 | The calculus has a developed field-uniform API separating starred-field projective algebra, polarity-stratified algebra, analytic complex `CH^2`, and finite Hermitian specialization, with primitive scale-weight laws for pair data, Gram determinants, triple products, and cross-ratios. | manuscript theorem layer plus checked Stage 5 API tags | Stage 5, `docs/field-uniform-api.md`, `tex/main.tex` |
| UHC.24 | The null/internal/external pair domains have reusable domain predicates and a primitive-routing theorem specifying exactly when pair quadrance is legal and when boundary/contact, kernel, chain, or pole primitives must be used. | manuscript theorem layer plus checked Stage 5 API structure | Stage 5, `docs/strata-interaction-table.md`, `tex/main.tex` |
| UHC.25 | Projective-unitary covariance is developed for projective action, strata, pair invariants, quadrance, Gram determinant, polar spread, triple phase, cross ratio, chain incidence/geodesics/chains, chain cross-ratios, boundary contact class, and ball-kernel automorphy factors; the raw Hermitian-isometry layer checks preservation of pair numerator, pair denominator, Gram determinant, triple product, and cross-ratio. | manuscript theorem layer plus checked Lean algebraic lemmas | Stage 6, `docs/covariance-package.md`, `tex/main.tex` |
| UHC.26 | Triangle and complex-geodesic calculus are developed for point, ideal, chain/pole, and mixed triangles, plus chain incidence: normalized Gram constraint, phase-modulus constraint, vertex cofactor formula, cyclic spread law, Pythagoras, ideal chain test, chain triangle identities, geodesic position discriminator, unique chain through two boundary points, chain tangency discriminator, chain cross-ratio laws, intrinsic chain-plane form, and mixed projective descent. | manuscript theorem layer plus checked Lean target tags | Stage 7, `docs/triangle-chain-trigonometry.md`, `tex/main.tex` |
| UHC.27 | Bisectors, spinal spheres, and the full CR/contact atlas are developed: denominator-cleared bisector polynomial, projective descent, focus symmetry, kernel-equidistance form, projective-unitary covariance, null-boundary trace, finite Heisenberg spinal-sphere equation, infinity condition, omitted-pole boundary charts, contact-conformal chart overlaps, boundary kernel/cross-ratio/Cartan-phase atlas covariance, affine/inversion transitions, and chains as atlas CR circles. | manuscript theorem layer plus checked Lean target tags | Stage 8, `docs/bisector-spinal-cr-atlas.md`, `tex/main.tex` |
| UHC.28 | The kernel analytic extension, finite Hermitian theorem presentation, polynomial identity catalogue, and formalization expansion ledger are developed: kernel covariance and boundary limits, finite unital counts, denominator-cleared Gram/triangle/chain/bisector/spinal/kernel/finite identities, and Stage 5--9 Lean-facing theorem-family tags; manuscript restructuring remains the final Stage 9 target. | manuscript theorem layer plus checked Lean target tags | Stage 9, `docs/kernel-finite-polynomial-targets.md`, `tex/main.tex` |

Stage 3 update: the full-support nonzero-pivot branch now also has the
row-null-to-norm bridge lemmas
`fin3Support012PivotAPositivePoleRowVec_norm_eq_rhs_of_self_pairing_zero` and
`fin3Support012PivotBPositivePoleRowVec_norm_eq_rhs_of_self_pairing_zero`.
These now feed `fin3Support012PivotARowDiagonalQuotientRepresentativeNormalFormData`
and `fin3Support012PivotBRowDiagonalQuotientRepresentativeNormalFormData`.
The mixed/both-pivot-zero case is now reduced to a trace-parameter source
obligation via `Fin3Support012MixedPivotTraceParameterSource`; its checked
adapter fills `Fin3Support012MixedPivotRepresentativeNormalFormSource`, and the
support-chart dispatcher reduces the UHC.21c mixed row branch to supplying
that trace source.  The mixed-frame diagonal algebra is checked through
`fin3Support012MixedPivotPositivePoleRowFrame_rowVec_orthogonal`,
`fin3Support012MixedPivotPositivePoleRowFrame_basis0_basis1_pairing_eq_zero`,
`fin3Support012MixedPivotPositivePoleRowFrame_basis0_self_pairing_eq`, and
`fin3Support012MixedPivotPositivePoleRowFrame_basis1_self_pairing_eq`.  The
full row-family formula and null-row norm bridge are checked as
`fin3Support012MixedPivotPositivePoleRowFrame_self_pairing_eq` and
`fin3Support012MixedPivotPositivePoleRowVec_norm_eq_one_of_self_pairing_zero`;
nonzero trace gives `fin3Support012MixedPivotSecondParam_ne_t_of_trace_ne` and
`fin3Support012MixedPivotPositivePoleRowFrame_rowVec_ne_zero`, the mixed row
family is projectively injective via
`fin3Support012MixedPivotPositivePoleRowVec_projective_injective`,
`fin3Support012MixedPivotPositivePoleRowVec_denom_ne_of_null` makes the visible
denominator automatic for nonzero null rows,
`fin3Support012MixedPivotPositivePoleRowVec_projective_surjective_raw_of_denom_ne_zero`
gives raw projective coverage, and
`fin3Support012MixedPivotRowDiagonalQuotientRepresentativeNormalFormData`
packages the fixed-parameter representative normal form.  The final parameter
choice is isolated by `Fin3Support012MixedPivotTraceParameterSource`,
`Fin3Support012MixedPivotTraceParameterSource.ofTracePairingNondegenerate`
reduces it further to `StarHermitianTracePairingNondegenerate`, and
`finiteFieldQuadraticFrobeniusStar_tracePairingNondegenerate` supplies that
source for the quadratic finite-field Frobenius star.  The assembled route
`StandardFin3AnisotropicPolaritySourceData.ofFiniteFieldFrobeniusSupportChartDispatch`
feeds the resulting support-chart dispatcher into the standard scalar-plane
source object.

## Application Claims

These are downstream only.

| ID | Claim | Status |
| --- | --- | --- |
| APP.1 | A selected DRK/FPL branch may instantiate the CH2-native package by choosing compatible normalizations. | application bridge, not core input |
| APP.2 | Source-packet, response-sector, and physical labels are interpretations of CH2 invariants, not definitions of them. | application framing |

## Open Problems

The next-phase CH2 calculus backlog is recorded in
`docs/ch2-calculus-completion-roadmap.md`.  The headline items are:

1. restructure the manuscript into final theorem narrative, proof appendix,
   Lean/formalization appendix, finite-field appendix, and motivation appendix.
