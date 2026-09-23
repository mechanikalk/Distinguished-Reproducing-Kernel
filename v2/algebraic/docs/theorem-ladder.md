# Theorem Ladder

This is the working theorem ladder for the CH2 algebraic calculus.  The ladder
is internal to Hermitian projective/null geometry; application material comes
after the core theorems.

## Guardrail

```text
external cue -> CH2-native definition/proposition -> optional application
```

No DRK/FPL selected branch, source packet, response sector, or physical label
is a hypothesis in the core ladder.

## Stage 0: Model

| ID | Statement | Status |
| --- | --- | --- |
| TL.0.1 | Let `(V,h)` be a Hermitian vector space of signature `(2,1)` or a starred-field analogue with a chosen polarity package. | prose/interface |
| TL.0.2 | `CH^2 = P(V_-)` and `partial CH^2 = P(V_0)`; positive lines parametrize polar chains/geodesics. | checked strata |
| TL.0.3 | Symmetry is projective unitary geometry, not compact `SU(3)` geometry. | guardrail |
| TL.0.4 | The field-uniform API separates starred-field projective algebra, polarity-stratified algebra, analytic complex `CH^2`, and finite Hermitian specialization, with primitive scale-weight laws. | manuscript theorem layer plus checked Stage 5 API tags |
| TL.0.5 | The negative/null/positive interaction table specifies reusable domain predicates, primitive routing, denominator legality, and orthogonality readouts. | manuscript theorem layer plus checked Stage 5 API structure |

## Stage 1: Raw Hermitian Algebra

File: `formalization/Stage1RawHermitianAlgebra.lean`

| ID | Statement | Status |
| --- | --- | --- |
| TL.1.1 | Define raw Hermitian pair numerator, pair denominator, `eta_H`, quadrance, Gram determinant, triple product, and cross-ratio. | checked |
| TL.1.2 | Pair numerator/denominator and Gram determinant have the expected scale weights. | checked |
| TL.1.3 | `eta_H` and `q_H` are invariant under nonzero representative rescaling. | checked |
| TL.1.4 | `q_H` equals the normalized two-point Gram determinant and orthogonality gives `q_H = 1`. | checked |
| TL.1.5 | Triple product has the expected scaling, cyclic/reversal behavior, and Gram-three expansion. | checked |
| TL.1.6 | Cross-ratio numerator/denominator have matching scale weights and endpoint-swap/conjugation laws. | checked |

## Stage 2: Projective Descent

File: `formalization/Stage2ProjectiveQuotient.lean`

| ID | Statement | Status |
| --- | --- | --- |
| TL.2.1 | Projective equivalence is a setoid under nonzero scalar rescaling. | checked |
| TL.2.2 | Negative, null, and positive strata are stable under projective rescaling. | checked |
| TL.2.3 | Pair invariants descend to non-null projective pairs. | checked |
| TL.2.4 | Zero projective quadrance is equivalent to projective pair Gram degeneracy. | checked |
| TL.2.5 | Pair swap is an involution preserving the pair calculus. | checked |
| TL.2.6 | Triple phase and norm-phase descend and satisfy cycle/reversal/dihedral laws. | checked |
| TL.2.7 | Cross ratio descends and supports quotient-level endpoint swap operations. | checked |
| TL.2.8 | Polar spread is projective quadrance for positive-pole pairs. | checked |

## Stage 3: Involutive Phase And Finite Incidence

File: `formalization/Stage3InvolutivePhaseQuotient.lean`

| ID | Statement | Status |
| --- | --- | --- |
| TL.3.1 | The projective quotient and phase calculus extend to starred scalar fields. | checked |
| TL.3.2 | Nonzero null, anisotropic, and chosen-polarity projective strata are intrinsic scale-stable predicates. | checked |
| TL.3.3 | Positive-pole geodesic and boundary-chain representatives are projectively stable. | checked |
| TL.3.4 | Boundary-chain incidence `h(x,p)=0` descends to null and positive-pole projective classes. | checked |
| TL.3.5 | Finite Hermitian unital interfaces express points, positive-pole chains, row/column counts, unique chain through two boundary points, and incidence double-counting. | checked interface |
| TL.3.6 | The concrete `F_4/F_2` Hermitian model realizes quotient counts, support labels, intrinsic positive-pole incidence, row-size counts, column-size counts, and unique common positive poles through distinct null pairs. | checked order-two model |
| TL.3.7 | Norm-fiber and signed base norm-value witnesses organize finite support-count arithmetic. | checked |
| TL.3.7a | The generic standard form `fin3ProjectiveHermitianForm` packages the three-coordinate Hermitian dot product as a projective Hermitian form under the explicit star laws.  The Fin3 Hermitian Lagrange identity identifies the starred determinant-pole self-pairing with the two-row Gram determinant; for null rows, determinant-pole anisotropy is equivalent to nonzero Hermitian cross-pairing, and hence to null-pair nonorthogonality on distinct representatives.  The formal layer packages the Witt-index-one statement both as `NullOrthogonalRigidityCertificate` and as `NullPairNonorthogonalityCertificate`, with checked adapters in both directions and a nonempty-equivalence theorem.  It now also includes generic normalized two-coordinate support calculations: distinct same-support rows in the same `-1` norm fiber are not Hermitian-orthogonal, and all ordered mixed pairs among support-`01`, support-`02`, and support-`12` have nonzero Hermitian pairing under the stated star laws.  The normalized full-support chart `support-012` is checked at the formula level; all ordered full-support versus two-coordinate support nonorthogonality cases are proved from the null norm equations, and the full-support/full-support case is proved by the determinant split and sharpened to an orthogonality iff affine-coordinate equality statement.  These cases are glued into `Fin3NormalizedNullSupportChart.hermitianDot_ne_zero_of_vec_ne`; `fin3NormalizedNullSupportChartCoverCertificate` constructs the quotient-level support-chart cover for standard Fin3 Hermitian forms, and `fin3NullPairNonorthogonalityCertificate` / `fin3NullOrthogonalRigidityCertificate` expose the resulting null-pair certificates. | checked |
| TL.3.8 | The Lean-facing route stack now reduces the general finite theorem to the row side plus scalar-plane quotient data.  Standard Fin3 constructors fix the ambient Hermitian form, the standard anisotropic polarity split, and the null-rigidity certificate from the normalized support-chart cover.  The normalized null and anisotropic charts now give chart-plus-scalar representative models, with `toRepresentative_surjective`, `toRepresentative_injective`, and `representativeEquiv` identifying them with all standard Fin3 null and positive representatives.  Both model carriers now have explicit finite carrier equivalences and `Fintype` instances over finite scalar fields.  Quotient cardinality is split into representative-count packets, aggregate representative-total identities, scalar-fiber freeness, the rank-two scalar-unit bridge, and equivalence-based aggregate representative-count source data; `ofChartRepresentativeModelCards` fixes the aggregate carriers to the normalized chart-plus-unit models, `ofNormalizedChartCards` leaves only the two normalized support-chart cardinalities as inputs, and `FiniteHermitianNormalizedSupportChartCardData`/`ofNormalizedChartCardData` reduce those totals to component support-fiber counts.  The component side is now split once more into checked base/scalar norm-fiber slice counts, while `FiniteHermitianNormalizedSupportChartNormEquivData.ofNormStar` and `cardDataOfNormStar` build the component-cardinality packet from a norm-star identity.  The standard quadratic finite-field Frobenius star now has named Lean support: `finiteFieldQuadraticFrobeniusStar`, `finiteFieldQuadraticNormExponent`, the basic `finiteFieldQuadraticFrobeniusStar_*` law lemmas, `finiteFieldQuadraticFrobeniusStar_norm`, and `finiteFieldQuadraticFrobeniusCardDataOfNormStar`.  Row data are split into per-positive-pole norm-fiber equivalences with the intrinsic Hermitian orthogonality rows, with `ofRowPointBijective` available when the canonical row-point map is proved bijective.  The quotient-form row formula namespace now also relates equality of row points to projective equivalence of diagonal row representatives and supplies injective, surjective, and bijective row-point criteria from representative-level row-normal-form obligations; `HermitianOrthogonalRowDiagonalQuotientRepresentativeNormalFormData` bundles that proof shape and forgets to quotient-form diagonal parametrization data.  For coordinate-axis positive poles, `fin3Coordinate0RowDiagonalQuotientRepresentativeNormalFormData`, `fin3Coordinate1RowDiagonalQuotientRepresentativeNormalFormData`, and `fin3Coordinate2RowDiagonalQuotientRepresentativeNormalFormData` assemble the explicit opposite-coordinate formulas, projective injectivity, and coverage into full representative normal-form packets.  For two-coordinate positive poles, `fin3Support01RowDiagonalQuotientRepresentativeNormalFormData`, `fin3Support02RowDiagonalQuotientRepresentativeNormalFormData`, and `fin3Support12RowDiagonalQuotientRepresentativeNormalFormData` now assemble the formulas, projective injectivity, and coverage for the row equations `(-star a,1,r)`, `(-star b,r,1)`, and `(r,-star b,1)`, with norm-fiber right side `-(1+N(a))` or `-(1+N(b))`.  `StandardFin3AnisotropicPolarityRowEquivData` and `StandardFin3AnisotropicPolaritySourceData` now have direct component-packet `ofNormalizedChartCardData` constructors, matching `ofNormalizedChartCardDataAndRowPointBijective` constructors, and `ofNormalizedChartCardDataAndRepresentativeNormalForms` constructors, so the final source layer can be built from the normalized card packet plus either canonical row-point bijectivity or one representative normal form per positive pole.  `StandardFin3AnisotropicPolaritySourceData.ofNormStarAndRepresentativeNormalForms` further replaces the normalized card packet with a norm-star identity, and `ofFiniteFieldFrobeniusRepresentativeNormalForms` specializes this to the quadratic finite-field Frobenius star.  `StandardFin3AnisotropicPolaritySourceData` exposes `toRowEquivData`, `toRoute`, `toCertificate`, `toRealization`, `toScalarPlaneCertificate`, `toBoundaryChainUnitalPackage`, `toPositivePoleUnitalPackage`, double-count identities, row count, column count, unique-pole, and common-pole cardinality-one readouts. | checked interface |
| TL.3.9 | General rank-two scalar-plane Hermitian orthogonality is now assembled as a checked source route over `F_{q^2}/F_q`.  The null-pair rigidity side, both representative equivalences, finite norm-fiber slice counts, Frobenius norm-star-to-component-cardinality bridge, coordinate-axis representative normal forms, two-coordinate representative normal forms, the full-support orthogonal row-relation extraction helper, pivot-`A` and pivot-`B` full-support row frames with orthogonality/nonzero-row/projective-injectivity/self-pairing checks, both pivot quotient-form formula certificates, raw projective coverage and row-null-to-norm bridge lemmas for both nonzero-pivot branches, the two nonzero-pivot representative normal-form packets, the mixed trace/second-parameter/frame layer with checked row orthogonality, scalar mixed-pairing cancellation, basis-vector orthogonality, trace/negative-trace basis self-pairings, full row-family self-pairing formula, unit-norm bridge for null mixed rows, nonzero-row control, projective injectivity under nonzero trace, denominator nonvanishing for nonzero null rows, raw projective coverage, the fixed-parameter mixed formula/representative-normal-form packet, `Fin3Support012MixedPivotTraceParameterSource`, `StarHermitianTracePairingNondegenerate`, their adapters to `Fin3Support012MixedPivotRepresentativeNormalFormSource`, the Frobenius scalar source `finiteFieldQuadraticFrobeniusStar_tracePairingNondegenerate`, the full support-chart dispatcher `fin3AnisotropicSupportChartRowDiagonalQuotientRepresentativeNormalFormData`, and the source assembler `StandardFin3AnisotropicPolaritySourceData.ofFiniteFieldFrobeniusSupportChartDispatch` are supplied.  The resulting source object exposes certificate, realization, scalar-plane certificate, boundary-chain package, positive-pole package, double-count, row-count, column-count, unique-pole, and common-pole readouts. | checked source route |

## Stage 4: Boundary And Kernel Calculus

File: `formalization/Stage4CH2BoundaryKernelCore.lean`

| ID | Statement | Status |
| --- | --- | --- |
| TL.4.1 | The standard Siegel Hermitian form is conjugate symmetric and supports null finite/infinity Heisenberg lifts. | checked |
| TL.4.2 | The finite Heisenberg pair kernel is the Hermitian pairing of finite lifts and has affine-similarity covariance. | checked |
| TL.4.3 | Boundary cross-ratio and triple-product readouts are defined on the compactified Heisenberg boundary with infinity reductions. | checked |
| TL.4.4 | The finite contact form gives density `theta wedge dtheta = 4 dt wedge dx wedge dy` and has translation/rotation/dilation conformal laws. | checked |
| TL.4.5 | Compactified affine maps, second-chart transitions, and standard Heisenberg inversion are CH2-native and preserve the expected readouts. | checked |
| TL.4.6 | The normalized ball kernel has pair base, diagonal base, power-law kernel, left-normalized ratio, symmetry, and self/center normalization. | checked |
| TL.4.7 | The normalized power ratio factors into a unit phase and positive contrast in the concrete Hilbert-ball model. | checked |
| TL.4.8 | Boundary/contact readouts and normalized-kernel factorization assemble into `UniversalHermitianProjectiveCalculusCore`. | checked |

## Stage 5: Field-Uniform API And Domain Table

File: `formalization/Stage5CH2AlgebraicAPITarget.lean`

| ID | Statement | Status |
| --- | --- | --- |
| TL.5.1 | The four scalar/geometric layers are named as starred-projective, polarity-stratified, analytic-complex, and finite-Hermitian. | checked API tag |
| TL.5.2 | Algebraic primitive families and field-uniform API laws are named. | checked API tag |
| TL.5.3 | The three projective strata are named as internal points, boundary points, and external poles. | checked API tag |
| TL.5.4 | Pair quadrance is legal exactly when neither entry is a boundary/null point. | checked domain law |
| TL.5.5 | Boundary primitives are required exactly when at least one entry is a boundary/null point. | checked domain law |
| TL.5.6 | Legal pair primitives are enumerated for the six stratum-pair domains. | checked primitive route |
| TL.5.7 | The standard `CH2StrataInteractionAPI` packages reusable domain predicates and primitive routing. | checked API structure |
| TL.5.8 | Orthogonality readouts are named by projective pair domain. | checked API tag |

## Stage 6: Projective-Unitary Covariance

File: `formalization/Stage6CH2CovarianceTarget.lean`

| ID | Statement | Status |
| --- | --- | --- |
| TL.6.1 | Raw Hermitian isometries preserve pairings, incidence zeroes, pair numerator, pair denominator, two-point Gram determinant, triple product, and cross-ratio. | checked |
| TL.6.2 | Projective action, strata, pair, quadrance, polar-spread, triple-phase, cross-ratio, chain-incidence, and chain-cross-ratio covariance are algebraic. | checked target plus manuscript theorem |
| TL.6.3 | Contact-class covariance is recorded as CR/contact covariance. | checked target plus manuscript theorem |
| TL.6.4 | Normalized-kernel covariance is recorded by the ball automorphy-factor law. | checked target plus manuscript theorem |

## Stage 7: Triangle And Chain Targets

File: `formalization/Stage7CH2TriangleChainTarget.lean`

| ID | Statement | Status |
| --- | --- | --- |
| TL.7.1 | Point, ideal, chain, and mixed triangle kinds are named. | checked target |
| TL.7.2 | Pair moduli, polar spreads, vertex spreads, chain cross-ratio, triple phase, Gram determinant, and boundary/contact data are named as triangle and chain invariants. | checked target |
| TL.7.3 | Point, ideal, chain, and mixed triangles expose the expected invariant slots. | checked target |
| TL.7.4 | Cyclic spread, Pythagoras, ideal chain test, geodesic position, unique boundary-pair chain, chain triangle, chain tangency, chain cross-ratio, intrinsic chain-plane, geodesic covariance, and mixed descent laws are named. | checked target |

## Stage 8: Bisector And CR Atlas Targets

File: `formalization/Stage8CH2BisectorCRTarget.lean`

| ID | Statement | Status |
| --- | --- | --- |
| TL.8.1 | Bisectors, spinal spheres, Heisenberg chart overlaps, and chain CR circles are named. | checked target |
| TL.8.2 | Bisectors use denominator-cleared equations. | checked target |
| TL.8.3 | Bisector projective scaling, focus swap, unitary covariance, spinal boundary trace, Heisenberg finite formula, and infinity condition are named as Stage 8 laws. | checked target |
| TL.8.4 | Omitted-pole charts, atlas coverage, contact-conformal overlaps, boundary kernel/cross-ratio/Cartan-phase atlas covariance, affine/inversion transitions, and chains as CR circles are named as Stage 8 laws. | checked target |

## Stage 9: Kernel, Finite, Polynomial, And Manuscript Targets

File: `formalization/Stage9CH2KernelFinitePolynomialTarget.lean`

| ID | Statement | Status |
| --- | --- | --- |
| TL.9.1 | Kernel automorphy, left-normalized cancellation, phase/contrast covariance, and Heisenberg boundary-limit compatibility are named as Stage 9 analytic-kernel laws. | checked target |
| TL.9.2 | The finite Hermitian standalone theorem exposes boundary count, chain count, row count, column count, unique-chain law, and unital parameters as Stage 9 finite-incidence laws. | checked target |
| TL.9.3 | The polynomial identity catalogue names Gram, triangle, chain, bisector, spinal, kernel, finite norm-fiber, and incidence double-count identity families. | checked catalogue tags |
| TL.9.4 | Formalization expansion names Stage 5--9 proof-family expansion markers and separates remaining low-level proof completion. | checked formalization tags |
| TL.9.5 | Manuscript restructuring is classified as an exposition target. | checked target |

## Stage 10: Manuscript Assembly

Current status:

```text
geometry-first working manuscript with CH2 projective/null geometry,
pair/triple/cross-ratio/contact/kernel calculus, finite Hermitian outlook, and
DRK/FPL confined to motivation/application notes.
```

Next tasks:

1. Promote the dashboard claims into final theorem/proposition numbering.
2. Replace Stage 6--9 target tags by actual preservation, triangle, chain,
   bisector, atlas, kernel, finite-incidence, and polynomial-identity proofs.
3. Remove application-heavy vocabulary from core theorem statements and
   proofs.

## Application Ladder

Application bridge files:

```text
formalization/Stage4FPLBoundaryBridge.lean
formalization/Stage5SourceTheoremTarget.lean
formalization/Stage6SourceCertificatePacket.lean
```

Their direction is:

```text
CH2-native calculus -> chosen application normalizations -> application certificates
```

They are useful downstream examples, not core proof inputs.
