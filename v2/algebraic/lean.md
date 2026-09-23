# Lean Dashboard

The Lean development is split into a CH2-native core and downstream
application bridges.

## Core Rule

Core files may use only Hermitian/projective/contact/kernel/finite-incidence
language.  Any Wildberger, DRK, or FPL cue must first become an independent
CH2 definition or proposition before it is cited.

## Core Stages

| Stage | File | Contents | Status |
| --- | --- | --- | --- |
| 1 | `formalization/Stage1RawHermitianAlgebra.lean` | Raw Hermitian form interface; pair numerator/denominator scaling; `eta_H`; quadrance; two-point Gram determinant; orthogonality value; triple product; three-point Gram expansion; cross-ratio scaling and swap laws. | checked |
| 2 | `formalization/Stage2ProjectiveQuotient.lean` | Projective setoid; projective points; non-null pair quotient; projective pair invariants; triple phase quotient; cross-ratio quotient; endpoint swaps; positive-pole spread. | checked |
| 3 | `formalization/Stage3InvolutivePhaseQuotient.lean` | Starred scalar-field version; null/anisotropic/chosen-polarity strata; boundary-chain incidence; finite Hermitian unital interfaces; concrete `F_4/F_2` projective model; support labels; quotient counts; row charts; determinant-pole route; quotient-form diagonal row cancellation, derived nonzero right-hand side constructor, row-point/nullity accessors, direct norm-fiber route adapters, rank-two support-profile readouts, realization/certificate adapters, stable-projective quotient-cardinality bridge/data packets, generic Fin3 scalar-freeness, aggregate representative-count arithmetic and equivalence-based aggregate representative-count source data, standard Fin3 form/aniso-polarity route constructors, bundled standard-anisotropic quotient-cardinality, row-equivalence, and source checklist data, line-route and norm-fiber/raw-formula/diagonal/pair-formula route incidence readouts, norm-fiber and signed equation witnesses, and order-two scalar-plane certificate. | checked |
| 4 | `formalization/Stage4CH2BoundaryKernelCore.lean` | Standard Siegel/Heisenberg boundary; null lifts; boundary pair kernel; cross-ratio and triple-product readouts; contact density and conformal laws; compactified maps and inversion; normalized ball kernel; phase/contrast factorization; CH2 readout core; universal calculus package; concrete `C^2` ball instance. | checked |
| 5 | `formalization/Stage5CH2AlgebraicAPITarget.lean` | Field-uniform API tags and laws, algebraic primitive families, projective stratum tags, reusable domain predicates, standard strata-interaction API structure, primitive routing, quadrance-domain and boundary-primitive laws, and orthogonality readout tags for C2.8/C2.9. | checked |
| 6 | `formalization/Stage6CH2CovarianceTarget.lean` | Raw Hermitian-isometry preservation of pairings, incidence zeroes, pair numerator, pair denominator, two-point Gram determinant, triple product, and cross-ratio; covariant primitive tags for projective action, strata, chain cross-ratio, contact, and kernel covariance status split for C2.5. | checked |
| 7 | `formalization/Stage7CH2TriangleChainTarget.lean` | Triangle-kind, invariant, and law tags for point, ideal, chain, and mixed triangles: cyclic spread law, Pythagoras, ideal chain test, geodesic position, unique chain through a boundary pair, chain triangle identities, chain tangency, chain cross-ratio laws, intrinsic chain-plane cross-ratio, geodesic/chain covariance, and mixed projective descent for C2.1/C2.2. | checked |
| 8 | `formalization/Stage8CH2BisectorCRTarget.lean` | Bisector, spinal-sphere, and CR/contact-atlas law tags: projective scaling, focus swap, unitary covariance, boundary trace, Heisenberg finite formula, infinity condition, omitted-pole charts, contact-conformal overlaps, kernel/cross-ratio/Cartan-phase atlas covariance, affine/inversion transitions, and chains as CR circles. | checked |
| 9 | `formalization/Stage9CH2KernelFinitePolynomialTarget.lean` | Kernel-extension, finite-Hermitian theorem, polynomial-catalogue, and formalization-expansion law tags: automorphy factors, boundary limits, finite counts, Gram/triangle/chain/bisector/spinal/kernel/finite identities, and Stage 5--9 proof-family expansion markers, plus manuscript narrative target for C2.12. | checked |

## Bridge Stages

| Stage | File | Role |
| --- | --- | --- |
| Bridge 4 | `formalization/Stage4FPLBoundaryBridge.lean` | Application bridge from selected FPL data to CH2 boundary/contact normalization. |
| Bridge 5 | `formalization/Stage5SourceTheoremTarget.lean` | Source-certificate target for selected application data. |
| Bridge 6 | `formalization/Stage6SourceCertificatePacket.lean` | Review-facing source-packet wrapper. |

Bridge stages may consume the CH2 core.  They are not proof inputs for the
core paper.

## Current Core Verification

These commands are run from the FPL Lake workspace only to reuse its pinned
Lean/mathlib environment.  The checked targets are the CH2 core files in this
repository, and the application bridge files are not proof inputs for the core.

```sh
cd /Users/socrates/projects/physics/fpl
/Users/socrates/.elan/bin/lake env lean \
  /Users/socrates/projects/physics/algebraic/formalization/Stage1RawHermitianAlgebra.lean
/Users/socrates/.elan/bin/lake env lean \
  /Users/socrates/projects/physics/algebraic/formalization/Stage2ProjectiveQuotient.lean
/Users/socrates/.elan/bin/lake env lean \
  /Users/socrates/projects/physics/algebraic/formalization/Stage3InvolutivePhaseQuotient.lean
/Users/socrates/.elan/bin/lake env lean \
  /Users/socrates/projects/physics/algebraic/formalization/Stage4CH2BoundaryKernelCore.lean
/Users/socrates/.elan/bin/lake env lean \
  /Users/socrates/projects/physics/algebraic/formalization/Stage5CH2AlgebraicAPITarget.lean
/Users/socrates/.elan/bin/lake env lean \
  /Users/socrates/projects/physics/algebraic/formalization/Stage6CH2CovarianceTarget.lean
/Users/socrates/.elan/bin/lake env lean \
  /Users/socrates/projects/physics/algebraic/formalization/Stage7CH2TriangleChainTarget.lean
/Users/socrates/.elan/bin/lake env lean \
  /Users/socrates/projects/physics/algebraic/formalization/Stage8CH2BisectorCRTarget.lean
/Users/socrates/.elan/bin/lake env lean \
  /Users/socrates/projects/physics/algebraic/formalization/Stage9CH2KernelFinitePolynomialTarget.lean
```

Recorded result: Stages 1--9 succeed.

## Next Core Targets

The former finite rank-two route is now checked at the source-object level by
`StandardFin3AnisotropicPolaritySourceData.ofFiniteFieldFrobeniusSupportChartDispatch`.
The next Lean-facing CH2 core work is not an application bridge; it is the
Stage 5 algebraic API layer requested in the completion roadmap.

Initial target file:

```text
formalization/Stage5CH2AlgebraicAPITarget.lean
```

Initial targets:

```text
CH2FieldUniformLayer
CH2StrataInteractionAPI
nonNullPairDomain
boundaryPairDomain
interiorBoundaryDomain
interiorPoleDomain
boundaryPoleDomain
polePairDomain
pairInvariantDomainLaw
boundaryPrimitiveLaw
orthogonalityReadoutLaw
```

The first checked version names these targets as `CH2AlgebraicLayer`,
`CH2ProjectiveStratum`, `CH2PairPrimitive`, `pairQuadranceLegal`,
`boundaryPrimitiveRequired`, and `LegalPairPrimitive`, with basic lemmas
relating quadrance legality to the absence of boundary inputs.

The corresponding prose specifications are:

```text
docs/field-uniform-api.md
docs/strata-interaction-table.md
```

After this API layer is stable, the next core stages should add projective
unitary covariance, triangle/chain trigonometry, bisectors/spinal spheres, and
kernel covariance without using the downstream application bridge files as
proof inputs.
