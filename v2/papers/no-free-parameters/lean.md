# FPL Lean map

<!-- candidate-tests:start -->
## Global acceptance and elimination tests

The [candidate ledger](verification/candidate-tests.json) records the same kernel,
action, state and response in every test. Acceptance requires an actual recursive
analytic witness. One contradictory subset of necessary requirements eliminates
a candidate in the stated scope; other successful component tests cannot undo it.
Alternative exclusion routes are alternatives, not cumulative obligations.

`Closed` means closed for the named constructor and parameter range. `Conditional`
means the obstruction is proved but its listed application conditions must be supplied.
`Supporting` entries are reusable lemmas or component checks, not candidate acceptance.
The ledger is a catalogue of the current constructions, not a theorem that they exhaust
all geometries. Full specifications and geometric families remain distinct scopes.

| Candidate / route | Result | Application | Decisive test |
| --- | --- | --- | --- |
| [CH2 implemented noncompact branch](../../Drk/Papers/NoFreeParameters/ConstructedSelection.lean) | Acceptance | Closed | Constructed recursive analytic witness. |
| [CP2 independent compact cubic branch](../../Drk/Papers/NoFreeParameters/CompactReproductiveClosure.lean) | Acceptance | Closed | Independent recursive closure; full cubic unitary and homogeneous return. |
| [CH2 / CP2 full-specification uniqueness](../../Drk/Papers/NoFreeParameters/ConstructedUniqueness.lean) | Uniqueness | Closed | Unique rule and history within that specification. |
| [CHm / CPm, m > 2, vector-pair constructor](../../Drk/Papers/NoFreeParameters/ConstructedSelection.lean) | Exclusion | Closed | Exact event forces m <= 2. |
| [Complex finite-jet coverage of actual outputs](../../Drk/Papers/NoFreeParameters/ActualReturnJetCoverage.lean) | Exclusion | Conditional | Finite basis jets suffice; no full return formula needed. |
| [Complex dimension zero with a unit anchor](../../Drk/Papers/NoFreeParameters/QuadraticCommutatorSelection.lean) | Exclusion | Closed | A unit anchor cannot exist in dimension zero. |
| [CH1 / CP1 with the same-return trace certificate](../../Drk/Papers/NoFreeParameters/ConstructedSelection.lean) | Exclusion | Closed | Same-generator trace zero contradicts its nonzero square. |
| [Real radial-marker primitive carrier](../../Drk/Papers/NoFreeParameters/RealBoundaryResponse.lean) | Exclusion | Conditional | Calculated radial jet gives zero carrier; same-carrier nonzero response still needs a supplier. |
| [Real compact/noncompact marker calculation](../../Drk/Papers/NoFreeParameters/RealMarkerJet.lean) | Component | Supporting | Exact real jets, radial nullspace, and real-metric covariance. |
| [Complex algebra generated on a real Hilbert carrier](../../Drk/Papers/NoFreeParameters/MetricReturn.lean) | Component | Supporting | Generated scalar algebra; no base-family verdict. |
| [H compact affine convolution](../../Drk/Papers/NoFreeParameters/ConstructedCandidateExclusion.lean) | Exclusion | Closed | Finite probes force inconsistent reproduction. |
| [H compact homogeneous convolution](../../Drk/Papers/NoFreeParameters/ConstructedCandidateExclusion.lean) | Exclusion | Closed | Compact face alone gives empty admission. |
| [H inverse convolution, dimension >= 2](../../Drk/Papers/NoFreeParameters/ConstructedCandidateExclusion.lean) | Exclusion | Closed | Coordinate moments contradict the total radius. |
| [H actual evaluation-adjoint convolution](../../Drk/Papers/NoFreeParameters/QuaternionicEvaluationConvolution.lean) | Exclusion | Closed | Calculated evaluation contraction inherits the defect. |
| [H represented evaluation family](../../Drk/Papers/NoFreeParameters/QuaternionicGeneratedEvaluationExclusion.lean) | Exclusion | Closed | Represented evaluations have empty admission. |
| [H evaluation frames injective at nine probes](../../Drk/Papers/NoFreeParameters/QuaternionicFiniteProbeExclusion.lean) | Exclusion | Closed | Nine probe identifications suffice. |
| [H same native pair on both dual faces](../../Drk/Papers/NoFreeParameters/QuaternionicRelativeConstruction.lean) | Exclusion | Closed | Actual inverse phase event fails compact return. |
| [O compact norm-cubic convolution](../../Drk/Papers/NoFreeParameters/ConstructedCandidateExclusion.lean) | Exclusion | Closed | Three probes give empty admission. |
| [O inverse strict-interior convolution](../../Drk/Papers/NoFreeParameters/ConstructedCandidateExclusion.lean) | Exclusion | Closed | Negative finite-packet energy gives empty admission. |
| [O pure-left generated direct return](../../Drk/Papers/NoFreeParameters/OctonionicLeftReturnConstruction.lean) | Exclusion | Closed | Unit norm and zero multiplier conflict. |
| [O literal full-value operator kernel](../../Drk/Papers/NoFreeParameters/OctonionicOperatorKernelObstruction.lean) | Exclusion | Closed | Finite Gram negativity prohibits an RKHS. |
| [O literal kernel as an evaluated presentation limit](../../Drk/Papers/NoFreeParameters/OctonionicEvaluationPresentationExclusion.lean) | Exclusion | Closed | Finite-stage positivity survives the limit. |
| [O arbitrary label maps with nonzero actual variation](../../Drk/Papers/NoFreeParameters/OctonionicQuadraticReturnRigidity.lean) | Exclusion | Conditional | Only two global signs; actual variation must vanish. |
| [2x2 matrix ball with transplanted vector-pair return](../../Drk/Papers/NoFreeParameters/MatrixBallVectorPairObstruction.lean) | Exclusion | Closed | Exact determinant kernel rejects the flattened pair. |
| [2x2 matrix ball native pair / output symmetry](../../Drk/Papers/NoFreeParameters/MatrixBallProducedAnchor.lean) | Exclusion | Conditional | Output symmetry forces an interior kernel defect. |
| [2x2 matrix ball native trace / quadratic](../../Drk/Papers/NoFreeParameters/MatrixBallAnchorTrace.lean) | Exclusion | Conditional | Covariance and trace create a forbidden null direction. |
| [2x2 matrix ball native trace / nonzero response](../../Drk/Papers/NoFreeParameters/MatrixBallAnchorTrace.lean) | Exclusion | Conditional | Covariance and trace forbid any nonzero response at E11. |
| [2x2 matrix-ball native component calculation](../../Drk/Papers/NoFreeParameters/MatrixBallPairReturnAudit.lean) | Component | Supporting | Component checks; never an acceptance override. |
| [CP1 x CP1 / bidisk native pair construction](../../Drk/Papers/NoFreeParameters/ProductReturnAdmission.lean) | Exclusion | Conditional | A reproductive branch cannot contain an axis packet. |
| [Native product constructor with all anchors axial](../../Drk/Papers/NoFreeParameters/ProductReturnAdmission.lean) | Exclusion | Closed | Predecessor requirement gives empty admission. |
| [Native products with a nonzero whole-carrier square](../../Drk/Papers/NoFreeParameters/ProductPairReturn.lean) | Exclusion | Conditional | Inactive second factor contradicts full scalar square. |
| [Product inheritance of a kernel-return defect](../../Drk/Papers/DistinguishedReproducingKernel/ProductKernelRestriction.lean) | Inheritance | Supporting | A preserved slice retains the same defect. |
| [Product inheritance of a convolution defect](../../Drk/Papers/DistinguishedReproducingKernel/ProductConvolutionRestriction.lean) | Inheritance | Supporting | Same-measure restriction; no Fubini or new pairing. |
| [Linear / quadratic Taylor return trials](../../Drk/Papers/NoFreeParameters/PolynomialReturnAudit.lean) | Exclusion | Closed | Nonzero Taylor step has a Gram defect. |
| [Three-term sector return](../../Drk/Papers/NoFreeParameters/PolynomialReturnAudit.lean) | Component | Supporting | Coefficient conditions certify component return. |
| [Pair Cayley return](../../Drk/Papers/NoFreeParameters/CayleyPairReturn.lean) | Component | Supporting | Kernel, regeneration and covariance identities. |
| [Whole-carrier two-term Euler with a spectator](../../Drk/Papers/NoFreeParameters/DeterminantEulerReturn.lean) | Exclusion | Closed | Two-term quarter event has zero volume. |
| Finite signed-ball / alternative-return diagnostics | Component | Supporting | Exact finite diagnostics; no classification inference. |
| Untested geometries and arbitrary couplings | Open | Unassessed | Requires an explicit candidate or coverage theorem. |
| [Real signed-cubic scalar point-convolution constructions](../../Drk/Papers/NoFreeParameters/RealScalarConvolutionObstruction.lean) | Exclusion | Closed | Same H/O admission argument excludes both signed real cubic constructors. |
| [Real homogeneous cubic point-convolution construction](../../Drk/Papers/NoFreeParameters/RealHomogeneousCubicObstruction.lean) | Exclusion | Closed | Real homogeneous cubic joins the same compiled H/O comparison. |
| [Real signed cubic with native evaluation energy](../../Drk/Papers/NoFreeParameters/RealEvaluationReproduction.lean) | Exclusion | Closed | Native section energy supplies the convolution law and hence the defect. |
| [Real homogeneous cubic as a linear evaluation limit](../../Drk/Papers/NoFreeParameters/RealHomogeneousCubicObstruction.lean) | Exclusion | Closed | Regularized linear presentations retain the zero-versus-12 contradiction. |
| [Real homogeneous powers of every natural degree at least two](../../Drk/Papers/NoFreeParameters/RealHomogeneousPowerObstruction.lean) | Exclusion | Closed | All natural degrees p>=2 are excluded; includes degree n+1 without fixing n=2. |

Run `make candidate-tests` to recheck Lean evidence, axiom reports and ledger provenance.
`make check` includes this target. `python3 scripts/check_candidate_tests.py --write-summary`
refreshes this table from the reviewed ledger. Source changes require an explicit
ledger review; successful arithmetic diagnostics alone cannot promote a candidate.
<!-- candidate-tests:end -->

## Connected exclusion routes

`ConstructedCandidateExclusion.compact_four_family_certificate` now combines
the existing R/H/O empty-admission theorems, the actual CH²/CP² recursive
evaluation witnesses, and `ConstructedSelection.unit_trace_admission_iff_dimension_two`
in one conclusion. Its real family now ranges over every natural degree
`p >= 2`, independently of coordinate dimension. The specialization
`p = n + 1` on `Fin (n + 1)` covers every positive projective dimension.
The H/O and complex clauses are unchanged. Integrability and exact
reproduction in the compact exclusions are supplied by the same admitted
predecessor transition, not independent analytic assumptions.

The survivor clause now includes its complete output specification, canonical
returned kernel, and unique specified history from each admitted input through
`complex_identification_certificate`. These are conclusions about the selected
semantic witness; no new specification premise is added to the certificate.

`SelectedGeneratorIdentification.selected_admitted_identification` also connects
the dimension-variable selection to the actual shared-return formula. Starting
with one admitted state for the same unit-anchor, trace-balanced return, it derives
`m = 2`, recovers the companion as `-Q u` and its phase as `det[u, -Q u]`, and
proves that this unique unit phase gives `Q = sharedReturn δ u`. Its required predecessor
supplies the canonical carried and returned kernel and the shared-return
pullback for every finite section expansion. This conclusion is included in
`compact_four_family_certificate`. Arbitrary auxiliary `next` fields in the
dimension-variable constructor are retained; whole-state history uniqueness
comes from the selected semantic witness's complete specification.

The 2026-10-17 dependency trace removed the redundant forward-branch premise
from both complex necessity clauses. The previous branch theorem remains as
a specialization. The converse still constructs the actual recursive CH²/CP²
survivor. No unit-anchor or trace premise was silently removed.

The R/H/O exclusion chains were already connected: `AdmittedDomain.prior`
supplies a predecessor transition, and
`CarriedKernelConvolution.reproduction_of_transition` derives both integrability
and exact reproduction of the same carried kernel. The existing finite
contradictions consume those conclusions directly. Their proofs are unchanged;
none requires the unresolved premises of alternative evaluator or invariant-line
routes. The trace is recorded in
[`datum-selection-dependency-trace.json`](../../checks/datum-selection-dependency-trace.json).

`GeneratedConstructionIdentification` now builds that selected action from the
finite evaluated presentations, using the field-neutral `EvaluatedConstruction`
layer. Its construction record has no independent action field: the common limit
defines the whole output. The concrete evaluator uses the input's carried kernel
in both output kernel fields, and `proposal_eq_actual` identifies the resulting
proposal with `gluedProposal`. Any proposal realizing those same evaluations
therefore has the calculated action and recursively satisfies the full output
specification, without a separate action or specification agreement hypothesis.
This is a connection from prescribed evaluations to their action; identifying
every possible intrinsic evaluation rule with this rule is a distinct claim.

The separate `direct_return_candidate_exclusion_certificate` already connects
two other closed paths. For H, `inverse_event_compact_failure` derives phase
admission internally and produces an actual inverse event whose same generator
fails compact return. For O, `OctonionicLeftReturnConstruction.admitted_empty`
derives both unit norm and a zero coefficient from the same exact return.
Neither certificate depends on the open compact/noncompact evaluator
identifications in `QuaternionicCubicSupplierConnection`. Those alternative
supplier obligations do not reopen these exclusions. The quantified
kernel/action constructors remain visible in the theorem statements.

## Necessary requirements without full evaluator identification

The 2026-10-17 audit traces weaker requirements that suffice for exclusion.
A complete formula for the evaluator is not necessary if two independently
derived requirements contradict for the same candidate.

| Family | Requirement collision already proved | Remaining supplier for an unrestricted family claim |
| --- | --- | --- |
| R | `RealPrimitiveReturn.no_native_return_of_kernel_metric`: a metric-producing kernel is nonconstant, while the native real primitive bracket and its return vanish. | The actual return must be induced by that native bracket. The endpoint does not require a canonical kernel profile. |
| H | `EvaluationRadialObstruction.no_convolution_of_radial_section`: nonnegative proportional evaluations of two orthogonal sections conflict with exact mixed and norm reproduction. | The two sections and their proportional evaluation relation must belong to the candidate. The native H evaluation construction calculates them; generic admission does not supply them. |
| O | Adjoint evaluation and admitted prior production imply nonnegative maintained packet energy; the literal O endpoint has energy `-11177728/975375`. | The negative finite packet, or an equivalent incompatible finite requirement, must follow for the candidate. No complete kernel or evaluator formula is needed. |
| C | The same pair-generated return has a nonzero scalar square, forcing its pair span to exhaust the carrier; unit anchor and trace balance exclude dimensions zero and one. | The existing dimension-variable branch supplies these conclusions within its constructed return class. |

The O admission connection is now explicit in
`OctonionicEvaluationPresentationExclusion.admitted_packetEnergy_nonneg`.
It uses the predecessor required by `AdmittedDomain`, identifies its returned
kernel with the maintained kernel, and applies the positivity already derived
from the evaluated adjoint sections. `admitted_kernel_ne_literal` now composes
this necessary inequality with the calculated negative packet.
`evaluation_candidate_exclusion_certificate` also exports the inequality for
every admitted maintained kernel, using exactly its existing inputs.

No selection premise or axiom was added. The theorem still uses realization
of the evaluation-generated presentations. This connection does not derive
the opposing negative packet for every octonionic candidate, nor the missing
R/H structural suppliers. The present target is those weaker necessary
requirements, not uniqueness of the entire evaluator. See
[`requirement-conflict-connections.json`](../../checks/requirement-conflict-connections.json)
for the current source and verification record.

## Independent CP² closure

`CompactReproductiveClosure.compact_recursive_closure` instantiates the shared
CH²/CP² proof at `compact = true`, with its own nonempty admitted domain,
generated-presentation realization and unique full specified history. Every
event returns the same compact kernel and has the calculated trace-zero,
determinant-one, negative-square generator and nonzero phase derivative.
`compact_recursive_response` supplies the same calculated horizontal C7 and
primitive response as the noncompact construction. The compact response carrier
is on the tangent-direction sphere, not a topological boundary of CP².

The missing full-section connection is now proved in
`CompactReproductiveHilbert`: the original kernel-derived multinomial metric
reproduces evaluation on the entire ten-dimensional cubic section carrier,
and the existing `sectionTransport` becomes a surjective linear isometry there.
This is the action on every indexed section of the actual successor, with no
new metric, operator-identification or surjectivity premise.

`CompactHomogeneousReturn` identifies that same return with the existing full
homogeneous carrier and proves exact cubic kernel return for all homogeneous
coordinates, including the hyperplane omitted from the first affine chart.
All three charts retain the appropriate cubic section multipliers. The
homogeneous kernel is a section representative, not an unweighted scalar on
projective equivalence classes. `compact_recursive_section_return` joins the
Hilbert and homogeneous identities at every event of the actual compact history.

`compact_dimension_selection` tests the dimension-variable compact constructor
over every natural dimension and proves existence exactly at dimension two,
with the unit-anchor and same-generator trace conditions explicit. No
noncompact state or projection is needed for this compact acceptance result.
The remaining global geometric constructions are a projective quotient
topology, a line bundle on that quotient and its integration theorem; they are
not silently assumed by the algebraic section certificate.

## Real marker and primitive carrier

`RealMarkerJet` calculates the literal real half-marker section on both signs:
its derivative is `(75/64) * inner q v` for the compact cubic and
`(64/27) * inner q v` for the inverse cubic. Its nullspace is exactly `q`'s
real orthogonal complement, and real metric transport preserves the calculation.

`RealPrimitiveCarrier` uses the same two geometric tests as the complex
primitive-carrier definition: tangency at the direction and metric orthogonality
to the marker jet's nullspace. `RealBoundaryResponse.evaluated_carrier_eq_bot`
combines those tests with the actual real jet and proves the carrier is zero.
The stronger `radial_carrier_eq_bot` applies to every real radial profile,
without an exponent, differentiability, or nonzero coefficient assumption.

`realized_carrier_eq_bot` transfers calculated pointwise marker limits to the
same realized output before spatial differentiation. It requires continuity
only of the scalar point evaluations. It does not differentiate an unspecified
limit sequence or assume continuity of the spatial decoder.

The remaining real-family application is a nonzero **primitive** response in
this same carrier. A nonzero whole-state variation does not identify that
response. In the complex construction, the primitive contraction is generated
by phase-relative horizontal velocity; it is not the one-step `sharedReturn`.
`RealPrimitiveReturn` records the separate algebraic fact that the zero real
alternating bracket's operator cannot itself return a kernel that determines
a nontrivial metric. `KernelGeometryCover.kernel_nonconstant_of_metric` supplies
nonconstancy without a cubic profile or a separate primitive-response premise.
Using that alternative for a proposal requires identifying its actual
event operator with the bracket operator; that identity has not been inferred
from bare kernel preservation. No new datum clause is added here.

`RealSliceResponseAudit` tests the missing supplier on the implemented
successor itself. On `rotatingState compact t`, the actual produced anchor is
`(sin t, -cos t)`, and the actual indexed marker restricts exactly to the
native real marker above. Its real primitive carrier is zero, although the
ordinary produced-anchor derivative at zero is `(1,0)` and every later actual
event returns the kernel. The known primitive phase derivative is `(0,-i)`;
it leaves the real label slice. This is a diagnostic on the actual complex
construction, not a claim that its real slice satisfies the full real datum.

`RealScalarPhase` supplies the corresponding real section-fiber calculation:
preserving the norm of a fixed nonzero real section forces a scalar multiplier
to satisfy `delta^2 = 1`, so a differentiable scalar orbit has zero derivative.
It does not prohibit operator rotations that move the section outside that
fixed real line.

The field-neutral metric supplier `RealReproductiveScalar.admitted_scalar_witness`
does prove a positive scalar response from a nonzero admitted velocity and
preservation of the actual chart metric. To place its output velocity `r` in
this primitive carrier still requires tangency and the evaluated identity
`jet w = 0 -> inner r w = 0`. No generic supplier of that identity was found.
For the radial real marker, tangency gives `jet r = 0`; the identity would
then force `inner r r = 0`. This is the precise remaining collision to derive,
rather than an additional nonzero-response assumption.

`RealProducedMarkerResponse` now differentiates the literal produced section
along that same actual input curve, keeping the spatial probe fixed. At
`x=(1/2,0)`, the compact section is `(1+sin(t)/4)^3` and the noncompact section
is `(1-sin(t)/4)^(-3)`. Both have derivative `3/4` at zero. Thus nonzero real
section response is calculated directly from actual output content. The same
ordinary velocity `r=(1,0)` is tangent and satisfies `jet r=0`, while
`inner r r=1`. Consequently this particular actual response explicitly fails
the jet-nullspace annihilation condition; it cannot provide the primitive
witness. Varying a section's label and taking the spatial jet of one fixed
marker are different operations. The real-family primitive-response
necessity remains a separate derivation, not a missing application of metric
nonvanishing.

The same section calculation now tests the reverse joint-balance argument.
For `movingProbe(t)=(cos(t),sin(t))/2`, simultaneous evaluation gives
`restrictedMarker compact t (movingProbe t)=1`. The produced-marker partial
at the fixed probe is `3/4`, while the spatial-probe partial at the fixed
marker is `-3/4`, for both kernel signs. Thus the two nonzero contributions
cancel with zero native primitive carrier. Applying
`balanced_contributions_nonzero_iff` cannot identify either contribution as
primitive phase response; that identification must come from the construction.

`RealRelativeReturn` calculates the actual state-generated matrix on the real
slice, rather than substituting the primitive bracket for the finite return.
For any real unit direction `u` and real carried phase `delta`,
`sharedReturn delta u = delta * J`, where `J=[[0,1],[-1,0]]`. Direction
dependence cancels. Along any locally admitted family with real direction and
phase, continuity of the phase makes its unit sign locally constant. The
relative matrix read from the actual produced states is then locally the
identity and has zero derivative, even if the direction and indexed content
vary. This is a calculation on the real restriction of the existing complex
constructor, not an independent real realization or a universal exclusion.

The actual complex phase curve has a nonzero relative derivative because it
leaves that real slice. The remaining necessity question is why an arbitrary
real candidate must admit a nontrivial primitive-generating variation of this
kind. The current abstract admission and pointwise realization clauses do not
supply phase saturation; the implemented complex domain supplies it through
its explicit unit-complex-phase field. No such condition has been added to the
datum in these calculations.

The original-source audit confirms that this implication is not supplied by
a missed derivative calculation. Published FPL Theorems 3.2--3.3 infer a
boundary contribution from proper carriage and then assert a first-order
primitive line; the exact-closure floor invokes that C5 line. The original
DRK clauses separately require proper carriage before and after the event,
not strict growth from one state to the next. None of these statements
calculates the missing first variation. This is a limitation of that proposed
derivation, not a proof that no stronger consequence of the full rule exists.

### Direct real scalar-convolution obstruction

`RealScalarConvolutionObstruction` instead tests the literal kernels
`(1+inner x y)^3` and `(1-inner x y)^(-3)` by their own scalar point
convolution on a real unit ball. Origin return forces the integrals of both
opposite-probe sections to equal one. Their even defect is `6*t^2` in the
compact case and
`2*t^2*(t^4-3*t^2+6)/(1-t^2)^3` in the noncompact case. Each is nonnegative
and vanishes only at zero. Consequently the probe coordinate is zero almost
everywhere, contradicting the nonconstant diagonal return. Every positive
sampling measure and every nontrivial real inner-product carrier are covered;
no density, differentiation, primitive response or complex field is used.

`RealHomogeneousCubicObstruction` gives an independent algebraic test for
`K(x,y)=(sum x_i*y_i)^3` on any real carrier with two coordinates. Four
evaluation probes give a nine-term combination of section products that
vanishes pointwise, but exact reproduction makes the same combination equal
to `12`. Equivalently, one repeated degree-six monomial receives incompatible
moment values. Only integral linearity and the relevant product integrability
are used, with unrestricted sampling labels.

Both modules contain actual `no_transition` and `no_branch` endpoints.
`CarriedKernelConvolution.reproduction_of_transition` supplies integrability
and exact return from the same calculated action; those are not additional
premises of the endpoints. This closes these real cubic point-convolution
constructions. It does not identify every abstract real realization with that
evaluation rule or derive its cubic exponent. In particular, it does not
deny the cubic kernel's abstract finite-feature RKHS or its orthogonal
pullback symmetries. The requested field-neutral necessity of nonzero
primitive phase response remains separate.

### Native real evaluation and regularized presentations

`RealEvaluationReproduction` now derives point convolution from the native
real section metric. If evaluation is `E_x`, its representing section is
`k_x = E_x.adjoint 1`. Three energy identities, for `k_a`, `k_b` and
`k_a + k_b`, give by real polarization

`integral (E_x k_a * E_x k_b) = inner k_a k_b = K(a,b)`.

Thus the scalar product integrand is calculated from adjoint evaluation and
the same native metric; the whole-state action need not be assumed equal to
a separately defined convolution. An actual real L² isometry supplies these
energies when its represented functions agree almost everywhere with these
point evaluations. `no_signed_kernel_of_parseval` applies the signed-kernel
contradiction directly to this realization. No complex field or primitive
response premise occurs.

The original datum also permits normalized limits, so absolute convergence
of the uncut point integral cannot be imposed on every candidate.
`RealHomogeneousCubicObstruction.no_ambient_linear_reproduction_limits`
handles the homogeneous cubic without that requirement. Each finite stage
applies one real-linear functional to all section products, with arbitrary
sampling labels. Its nine-term relation remains zero through signed weights,
cutoffs, common scalar normalizations and nontrivial-filter limits. The
required returned kernel still gives `12`. The generated
`evaluationPresentations` and `admitted_kernel_ne_literal` connect this
calculation directly to `Analytic.Realizes` and an actual admitted predecessor.
No separate evaluated-stage identity or limiting measure is assumed.
`no_regularized_integral_reproduction_limits` also handles actual cutoff
integrals directly, with stage-varying measures and arbitrary real common
normalizations. It verifies integrability for the tested products at each
stage, avoiding any claim that the totalized Bochner integral is linear on
all functions.

The comprehensive review leaves the exact necessity boundary visible. The
literal cubic exponent is defined in `RealMarkerJet`; it has not been derived
for all real geometries from the field-neutral datum. Likewise,
`KernelRepresentation.generated_counting_representation` integrates over
Hilbert-basis modes, which are not identified with geometric point sections.
`KernelGeometryMeasure` transports a supplied fixed metric measure; it does
not show that this measure is a native evaluation Parseval measure.
Consequently these new results remove the convolution-action premise and
the uncut-integral premise in their respective routes, but do not yet prove
that every real realization enters either excluded class.

### Reuse of the H/O admission argument for R

`ConstructedCandidateExclusion` now includes R in the same constructor
comparison already used for H and O. Admission supplies an exact predecessor;
`CarriedKernelConvolution.reproduction_of_transition` supplies the actual
integrability and kernel return; the calculated finite defect gives a
contradiction. This is the existing H/O proof chain, without a new real-only
primitive-response, Parseval, or kernel-identification premise.

`real_signed_admitted_empty` excludes both signed real cubic ball
constructors on every nontrivial real inner-product carrier.
`real_homogeneous_admitted_empty` excludes the real homogeneous cubic
constructor with two distinct coordinates and unrestricted sampling labels.
Both conclusions are stronger than absence of a forward branch: no admitted
state, and hence no history of any length, exists for those constructors.

`compact_four_family_certificate` combines the R/H/O compact exclusions with
the actual CH² and CP² recursive evaluation witnesses. The existing
`ConstructedSelection.unit_trace_branch_iff_dimension_two` continues to give
the dimension selection for the same complex pair-constructor class. No
new analytic condition was added to that comparison. Exhaustiveness over
arbitrary kernel/action laws is a separate question for all families; it is
not an additional requirement imposed only on R.

## Primitive obstruction and product inheritance

The product question is tested on the same kernel and generated action. A
single inherited contradiction suffices; there is no requirement that every
factor fail every clause.

- `ProductKernelRestriction` calculates the exact return defect on a
  preserved factor slice. For `K = K1 * K2`, the defect is the first-factor
  defect multiplied by `K2(b,b)`. A nonzero spectator value cannot cancel it.
  This only needs preservation of the tested slice, not factorization of the
  action everywhere.
- `ProductConvolutionRestriction` uses the stronger normalized-vacuum
  identities `K2(b,y) = K2(y,b) = 1`. The composite convolution then restricts
  to the first-factor convolution under the SAME sampling measure, with
  projected labels. No independent product measure, support restriction,
  replacement normalization, or Fubini argument is required. Actual composite
  admission supplies integrability and exact reproduction via
  `CarriedKernelConvolution.reproduction_of_transition`.
- `ProductPairReturn` calculates the native product of the existing tangent
  double commutators, separately from the CHn generator on a joined vector
  carrier. At an entering displacement `(u,0)`, every second-factor vector
  `(0,y)` is annihilated for every companion. Thus a nonzero scalar square
  on the whole carrier is impossible. The calculation includes products of
  arbitrary complex factor dimensions and any common normalization/sign.
  In particular, it applies to the native CP1/CH1 pair in each factor.
  For the degree-two product kernel, the strict bidisc probe `(0,1/2)`
  gives compact diagonal value `25/16` or noncompact value `16/9`; returning
  this probe by any common multiple of the axis-generated pair action gives
  zero and hence diagonal kernel value `1`. This is a direct exact-return
  contradiction with no trace, quadratic or symmetry premise.

The existing standalone complex-dimension-one exclusion uses trace zero on
that same one-dimensional generator. Total product trace zero does not imply
trace zero separately on each factor, so that particular premise cannot be
silently inherited. The native product null-direction calculation avoids it.
Applying the native-pair exclusion to a proposed full reproductive rule still
requires that this is its generated action and that the factor-supported
test input belongs to its prescribed domain. These are not consequences of
the product notation alone. An exponential or Cayley function of a generator
can act as the identity on its nullspace; the whole-generator quadratic and
exact return by the generator itself are distinct tests.

`ProductReturnAdmission` makes this application precise as an actual
state-dependent `CarriedKernelReturn.proposal`. Its maintained kernel and
native return are definitions; the companion, common scale, extra content and
successor remain arbitrary. `no_transition_at_axis` derives exact kernel
return from an assumed transition and contradicts the calculated probe.
`no_reproductive_branch_containing_axis` therefore requires exactly one
admitted state whose second anchor coordinate is zero. A reproductive branch
supplies its outgoing transition. The weaker `AdmittedDomain` interface only
supplies predecessors; it does not alone exclude one isolated axis state.
When the constructor has axial anchors at every state,
`admitted_empty_of_all_axis` uses that predecessor clause to rule out all
admission. None of these endpoints assumes trace, covariance or the quadratic.

## Complex matrix-ball joint exclusion calculation

The October 13 calculation tests the rank-two `2 × 2` complex matrix carrier
against `det(I + ZWᴴ)^4` and `det(I - ZWᴴ)^(-4)`. Its native bracket is
`Q(X) = (UVᴴ - VUᴴ)X - X(UᴴV - VᴴU)`. The contradiction concerns the
intersection of requirements on this same action. Passing some requirements
does not rescue a candidate that fails one necessary joint test.

- `MatrixBallAnchorSymmetry`: the symmetry
  `S(Z) = diag(1,-1) Z diag(1,-1)` preserves both kernels, `E11`, every
  indexed axial section, and the tangent determinant phase. For arbitrary
  `V`, `Q(E22)` is off-diagonal, so `QS = SQ` forces `Q(E22) = 0`.
  At the strict interior probe `E22/2`, the compact and noncompact diagonal
  kernels are `625/256` and `256/81`, whereas the returned value is `1`.
  Thus exact kernel return and this symmetry are jointly incompatible.
- `MatrixBallProducedAnchor` weakens the needed symmetry: fixedness of the
  single produced anchor `Q(E11)` already forces `Q(E22) = 0`. Its adapters
  reuse `SpecificationSymmetry.relation_output_fixed`; preservation,
  uniqueness and identification of the actual anchor remain visible.
  Whole-generator covariance and fixedness of `V` are unnecessary.
- `MatrixBallAnchorTrace` represents the same action on all four tangent
  coordinates. At `E11`, covariance and trace zero force the entire
  generator to vanish, contradicting nonzero response without choosing
  between a quarter event, exponential or Cayley return. For every real
  diagonal anchor, including full-rank `I`, covariance and trace zero force
  `Q(E12) = 0`, contradicting any nonzero scalar quadratic. This does not
  claim a formalized SVD coverage theorem.
- `MatrixBallVectorPairObstruction` independently excludes the transplanted
  CHn vector-pair formula. It derives `4 * trace(ZWᴴ)` from the determinant
  kernel's first jet and obtains the full Hilbert–Schmidt Gram identity.
  This distinguishes that formula from the native block action above.

`MatrixBallPairReturnAudit` supplies the native double-bracket calculation.
Its test pair `U = E11`, `V = E21` verifies exact kernel/Gram return,
pair regeneration, skew-adjointness, square `-I`, trace zero and determinant
one. It fails the fixed-anchor symmetry required in the joint test. These
component checks guard the identities and scope of the contradiction; they
are not an alternative full-datum verdict or a DRK counterexample.

The exclusion endpoints keep their actual symmetry inputs explicit. Fixed
axial data do not prove that every full state is fixed, nor does limit
uniqueness supply evaluated presentation transport. The native test pair
includes the second displacement. The comparison proves a joint contradiction
for a covariant native pair event on the symmetric input; applying it to an
arbitrary proposed realization requires identifying that actual input and
return with this calculation. The existing CHn dimension theorem is unchanged.

## Closed admission routes: use the compact-face contradictions first

The direct convolution routes already discharge their analytic requirements
from an actual admitted transition. They should be used before the optional
boost, boundary-line, phase-character, derivative or rank routes. None of
those optional premises is a prerequisite of these exclusions.

The common chain is
`AdmittedDomain.prior` -> `CarriedKernelConvolution.reproduction_of_transition`
-> integrability and exact reproduction for the same kernel and measure
-> the calculated finite-probe contradiction -> empty admission.

| Closed endpoint | Family quantified over | Inputs supplied by admission |
| --- | --- | --- |
| `ConstructedCandidateExclusion.quaternionic_compact_admitted_empty` | Norm-weighted compact affine H kernel in every positive dimension; arbitrary measure, samples, state, content and successor | Integrability and exact convolution reproduction |
| `ConstructedCandidateExclusion.quaternionic_homogeneous_admitted_empty` | The corresponding homogeneous H kernel in at least two coordinates, retaining samples off the probe plane and at infinity | The same identities for the original measure; the proof supplies the weighted coordinate restriction |
| `ConstructedCandidateExclusion.octonionic_compact_admitted_empty` | Norm-weighted compact O kernel with arbitrary samples in the full eight-dimensional carrier; arbitrary measure, state, content and successor | Integrability and exact convolution reproduction |
| `ConstructedCandidateExclusion.octonionic_admitted_empty` | Literal ordered inverse O kernel with strictly interior sources and samples | Integrability and exact reproduction contradicted by the finite packet energy |

The new compact O connection uses the existing
`OctonionicWeightedCubicMeasure.no_positive_reproducing_measure` calculation.
The origin and the two half-axis probes force measure mass one and the
sample label to vanish almost everywhere. The marker diagonal would then
reproduce as one, whereas the maintained kernel has diagonal `125/64`.
The source probes are interior; samples remain arbitrary octonions. No
support restriction, normalization, phase response or covariance premise is
added. `OctonionicConvolutionReturn.no_compact_transition` supplies its
analytic inputs directly from the same actual transition.

`ConstructedCandidateExclusion.compact_candidate_exclusion_certificate`
joins the homogeneous H and compact O empty-admission results with the
existing positive CH2/CP2 recursive realization. A failed required compact
face suffices to reject a joint candidate. These theorems quantify over the
entire displayed kernel/action families, not isolated choices of measure or
successor. Their kernel/action definitions specify that scope; classifying
all other possible kernel laws on the same base is a separate question,
not an outstanding analytic hypothesis inside these endpoints.

## Eleventh review: exclusions use the intersection of requirements

The exclusion target is a contradiction among requirements on one candidate.
It is not necessary to make each requirement fail separately. A return that
preserves a metric, or a positive evaluation kernel, is not a counterexample
to the full datum unless it also satisfies the other requirements on that
same kernel, return, evaluator and admitted state. Once a jointly necessary
subset is inconsistent, adding further requirements cannot rescue it.

In particular, if two conflicting identities have already been derived from
the full datum for every member of a scalar family, their contradiction
excludes that entire family. No further classification of its kernels or
construction formulas is then required. A coordinate calculation can be a
uniform proof; its use of an explicit formula does not by itself restrict its
scope. The scope audit must instead inspect the actual hypotheses of the
derivations, including whether a geometric identity is proved or supplied.

The current proof graph already has the following independent paths. Their
premises must not be accumulated into one larger checklist:

| Path | Joint requirements on the same candidate | Established contradiction |
| --- | --- | --- |
| H actual pair return | Admission of the constructed inverse phase family and compact reproduction by its same generated returns | An admitted phase event has a nonzero compact-kernel defect |
| H cubic evaluator | Compact cubic generator covariance, noncompact boost covariance, and the inverse-cubic evaluation diagonal | The boost and diagonal force value degree one; compact covariance forces the origin evaluator to vanish, while its diagonal is the identity |
| H scalar convolution | The calculated quaternionic recentering law, origin-row identification, and exact reproduction by the same positive measure | The forced norm-cubic kernel cannot reproduce under that measure |
| O actual left return | Exact return by the constructed left generator on the literal ordered kernel | Exactness itself supplies the norm and bracket conditions that contradict the calculated Fano defect |
| O evaluation output | Positive evaluation-adjoint stages and the literal ordered endpoint as the same actual output | Its finite packet energy must be both nonnegative and strictly negative |

The H endpoints are
`QuaternionicRelativeConstruction.no_joint_phase_return`,
`QuaternionicCubicSupplierConnection.no_cubic_evaluation_of_diagonal`, and
`QuaternionicCubicSupplierConnection.admitted_empty_of_origin_energy`.
The first is already connected through
`ConstructedCandidateExclusion.direct_return_candidate_exclusion_certificate`;
the second needs neither a reproducing measure nor an origin-row classifier;
the third derives normalization and the conjugate origin column internally.
None needs the optional shared-slice differentiability argument below.

The direct O endpoint is
`OctonionicLeftReturnConstruction.no_exact_left_generator_return_on_interior`.
The evaluation endpoint is
`OctonionicEvaluationPresentationExclusion.no_literal_output`.
Neither requires primitive-line descent, a determinant character or C7.
The arbitrary-function sign classification offers another route: exact
return of the same literal kernel permits only the two global signs, so a
nonzero local variation of that same return is incompatible with exactness.

The new
`OctonionicQuadraticReturnRigidity.response_zero_of_transition_family`
derives exactness from actual admitted transitions and proves this last
incompatibility. For any state curve `source(t)` with transitions near zero,
if the actual label response `Q(source(t))(x)` has derivative `v`, then
`v = 0`. The derivative supplies the continuity needed to choose locally
between the two signs. There is no identity initial value, independent
continuity premise, quadratic identity, exponential formula, or group law.
The parameter need not represent time. Both stationary signs remain valid
for exactness alone; either is excluded when the same response is required
to be nonzero. The check file applies the result directly to `v != 0`.

These are proper exclusions of their stated candidate classes. The narrower
coverage question for a family-wide claim is whether every admitted H/O
realization of this datum must satisfy at least one of these inconsistent
subsets. This is not a demand to classify unrelated opaque proposals, nor a
demand to disprove every isolated constraint. The source's enumeration of
rank-one base geometries does not itself identify their kernel value laws or
evaluation representations. The current formal family comparison specializes
to the named constructions; it does not yet supply that remaining implication
for every realization on an H/O base. The constructed CHn-to-CH2 selection is
unaffected.

## Generator binding and the origin-section audit

`KernelJetTransport.evaluated_real_curve_hasDerivAt` and
`paired_real_curve_hasDerivAt` retain both the section carrier and the
evaluation marker. For a real-parameter curve of RKHS vectors with
Hilbert-space derivative `chi`, continuous evaluation gives derivative
`chi(y)`. In a real vector-valued RKHS its pairing with a value vector `v` is
`inner (kerFun y v) chi`. This formulation allows a real value carrier; it
does not first select the complex scalar field. For complex scalar kernels,
the two slots have different inner-product order. With a differentiable
section curve `k_(p(t))`, the second-slot derivative at fixed `y` is
`inner k_y chi`, and the first-slot derivative is `inner chi k_y`.
`kernel_curve_first_slot_hasDerivAt` establishes that slot-sensitive
identity. These statements require the actual section-vector derivative. Pointwise
`Realizes` convergence alone is not used to differentiate a limit.

The nonzero shared-slice probe fixes `y=1/2`. Substituting the origin section
changes that probe: the new
`QuaternionicCompactRecentring.origin_column_derivative_of_recentring`
proves that `K(path(t),0)` has derivative zero for every path, from the same
whole-origin-row and recentering hypotheses. The chart identity first gives
`K(q,0)=1`; no regularity of the path is needed for this constant readout.
Consequently substituting `K_0` for the fixed marker cannot produce `3/2`
or `i/2` for these unweighted label variations. This is not a vanishing
result for all weighted section flows: the origin readout of
`a(t) * K(path(t),0)` equals `a(t)` and can have derivative `a'(t)`.
That multiplier and its derivative must be calculated for the actual
transport; they are not determined by origin normalization.

The coefficient ratio also has a precise source. The new
`QuaternionicCompactRecentring.rho3_derivative_at_one` proves
`D rho3(1)[h] = h + 2 Re(h)`. The extra term is the derivative of the
squared-norm factor in `rho3(d)=normSq(d)*d`. It gives coefficient three on
real directions and one on every imaginary direction, including on a single
complex slice. It does not count the three quaternionic imaginary axes.

Origin normalization has two different strengths. For scalar kernels, bare
reproduction gives `K(0,0)=norm(k_0)^2`; it does not fix this norm to one or determine the whole
row. `QuaternionicCubicSupplierConnection.origin_of_diagonal` obtains
`K(0,0)=1` from the stated cubic diagonal.
`QuaternionicCubicOriginClassification.constant_origin_of_energy_three`
already obtains the whole row from isotropy, a degree-at-most-three real-axis
polynomial, the cubic diagonal and conjugate column, and the same
section-difference energy tending to three. It does not supply those inputs
for every unknown kernel. In particular the recentering value law and a
holomorphic shared-slice requirement remain construction identifications to
derive from the same full datum; the differentiated evaluation identity
alone sets neither numerical weight.

For O, actual evaluation-adjoint composition still gives a nonnegative Gram
kernel. The existing associator calculation measures the difference between
operator composition and multiplication of octonionic coefficients. It
cannot be substituted for the negative Gram certificate of the separate
literal cubic kernel without identifying those same finite values.
No new datum condition or universal H/O exclusion is asserted here.

## Shared-slice response forced by quaternionic recentering

The probe mismatch can exclude a candidate if both values are independently
necessary for the **same** kernel. The new local calculation derives one side
for an initially unspecified `K`: its normalized origin row and the existing
full `rho3` recentering identity force

```
d_s d_t K(su,tv)|_(0,0) = u * star v + 2 Re(u * star v).
```

`QuaternionicCompactRecentring.first_label_derivative_of_recentring` and
`mixed_jet_of_recentring` need no continuity or derivative premise for `K`.
The explicit chart denominator is nonzero near the origin, so the chart
identity first identifies the functions locally and only then differentiates.
The real mixed coefficient is three; the imaginary mixed coefficient is one.
The same two premises force the value `17/16 + (17/64)i` at `(i/2,1/2)`.

There is a sharper local incompatibility. At the fixed second label `1/2`,
the shared-slice readout of the norm-cubic is
`F(z) = |1+z/2|^2 (1+z/2)`. Its real-axis derivative is `3/2`, while its
imaginary-axis derivative is `i/2`. A complex derivative would require the
latter to be `3i/2`.
`QuaternionicWeightedCubicAudit.not_differentiableAt_complexSlice` proves
that this readout is not complex differentiable at zero.
`QuaternionicCompactRecentring.not_differentiableAt_complexSlice_of_recentring`
transfers this conclusion to the same unknown `K` by local chart equality.
No global classification or continuity of `K` is used in that transfer.

This proves incompatibility of the specified quaternionic value transport
with a holomorphic shared slice. It does not derive either requirement for
every DRK realization. In particular, the `rho3` cocycle remains a calculated
candidate value law, and the existing cubic holomorphic-section theorems
apply to the implemented complex branch. The original DRK source's
holomorphic representation discussion is conditional on that representation;
it does not supply a field-neutral holomorphic-slice requirement for an
unknown H kernel. The full-datum necessity of the conflicting conditions
remains the unresolved connection. No new datum clause has been added.

## Direct audit of the proposed phase and associator connections

The complex compact-phase defect and the quaternionic norm-cubic return are
different kernel calculations. At the SAME interior probes `(i/2,0)` and
`(1/2,0)`, the complex cubic has value `13/16 + (47/64)i`, whereas
`QuaternionicCoordinateRestriction.compactKernel` has value
`17/16 + (17/64)i`. The compiled
`QuaternionicCompactPhaseAudit.norm_cubic_probe_ne_complex_cubic` proves that
the latter constructor cannot supply the former theorem's restriction.
This does not undo either constructor exclusion. It rejects this particular
identification between their kernel values.

There is also an existing actual full-rule transport supplier:
`ActualReproductiveConjugation.canonical_kernel_fixed`. Its kernel action
conjugates the scalar fiber together with the labels. Its identity is
`star (K (conj z) (conj w)) = K z w`, not the bare label invariance required
by `QuaternionicCompactPhaseAudit.no_invariant_kernel_extension`.

For O, `OctonionicEvaluationPresentationExclusion.no_literal_output` already
connects calculated evaluation-adjoint stages through `Realizes` to the
negative literal endpoint. The certificate uses seventeen labels and 289
scalar pairings, with energy `-11177728/975375`. It does not use a three-point
associator Gram calculation. The actual stage kernel is `E_x E_y*`, and
operator composition cannot be replaced by multiplication of octonion
coefficients: in the active Fano convention, `L_e1 L_e2 e3 = e6` while
`L_(e1 e2) e3 = -e6`. The new operator-composition diagnostic checks this
difference on the full value fiber. Identifying a different candidate's
evaluations with the literal cubic coefficients remains a construction
calculation; nonassociativity alone does not supply it.

## Tenth review: constraints that actually give operator rigidity

Exact kernel return constrains a geometric return only after the actual
returned kernel is related to that same return. The field-neutral
`CarriedKernelReturn.exact_return_of_transition` supplies
`K (R s x) (R s y) = K x y` from an admitted event of its calculated action.
Its return `R` may be an arbitrary state-dependent function. This connection
does not prescribe a matrix or require an invariant primitive line.

For the literal full octonion-valued endpoint kernel,
`OctonionicQuadraticReturnRigidity.exact_return_iff_id_or_neg_id` classifies
**all functions** satisfying that identity: they are globally `id` or `-id`.
No linearity, square, trace, adjointness, or pure-left formula is assumed.
The calculation first reconstructs `R = r I + L_z` from `R(1) = (r,z)`.
Full ordered-product preservation supplies the bracket identity, which forces
`z = 0`; the unit norm then gives `r = 1` or `r = -1`.
`transition_return_eq_id_or_neg_id` applies this classification directly to
the same proposal's admitted transition.

Classification alone does not exclude its two survivors. Both signs really
preserve this kernel. The existing negative-square-at-one theorem rules them
out when the same return satisfies `R(R(1)) = -1`. Alternatively, a nonzero
continuous flow starting at identity cannot take values only in these two
signs. Merely requiring `R != id` is insufficient because `-id` survives.
The complex RKHS scalar conclusion is not automatically a square or response
on this full real octonionic label carrier.

For H, the tested restrictions are weaker: the real coordinate quarter turn
`quarter 1`, namely `(x0,x1) -> (-x1,x0)`, preserves **both** existing ordered
kernels, is skew, and squares to `-id`. These are verified component
properties, not a claim of satisfying the entire datum. They show that dual
kernel return, skewness, and a negative square alone cannot exclude H. The
existing H joint-face contradiction additionally uses the calculated
state-dependent phase family of the pair constructor. Its formula is not
yet an arbitrary-operator exhaustion theorem.

A narrower H exhaustion target identified in this review is a real orthogonal
coordinate action `A` on `H^m`. Mathematically, preservation of both full
ordered overlaps yields left and right quaternionic linearity; their common
matrix entries must then be real. This argument has been independently
reviewed but is not yet a compiled Lean theorem. It would classify the
operators without selecting a single-pair formula, and would still require
the generated-response calculation to exclude the surviving rotations.

The original DRK source leaves the analytic action to the realization and
requires it to be generated jointly with the carried kernel. The original
FPL source places its Euler conclusion after field selection. Consequently,
an Euler property on every possible H/O full label carrier cannot be cited
as a universal preselection premise from that argument.

## Simpler direct return connections

The evaluator, cubic-representation, and finite-packet conditions below are
inputs to alternative proofs. They are not prerequisites for the direct
return exclusions. Treating them as the mandatory remaining premise list
was incorrect.

`ConstructedCandidateExclusion.direct_return_candidate_exclusion_certificate`
now joins the existing positive complex construction to two simpler paths:

- **H:** `QuaternionicRelativeConstruction.inverse_event_compact_failure`
  starts with only an admitted state of the implemented inverse constructor.
  Its own domain admits the calculated phase family. One of those actual
  events, with the internal kernel and every indexed content item retained,
  has a generator that fails the compact kernel return. The phase-admission
  premise of the older compact-only obstruction is therefore unnecessary
  for this joint-face test. The proof does not transfer admission between
  the inverse and compact domains.
- **O:** `OctonionicLeftReturnConstruction.admitted_empty` connects the
  already-calculated failure of the actual left return to the predecessor
  clause. An admitted state would have a predecessor transition, which the
  existing kernel calculation forbids. No primitive-line, evaluation-family,
  or separate nonzero-response premise is needed.

These are same-construction calculations. Their scope is the displayed
quaternionic pair return and octonionic left return with their literal
kernels. The earlier `candidate_exclusion_certificate` independently excludes
the displayed convolution constructors. The separate arbitrary-function
octonionic theorem `OctonionicQuadraticReturnRigidity.no_exact_return_square_at_one`
also rules out a negative-square return without assuming a left-return
formula; its square condition must concern that same operator.

The CHn-to-CH2 dimension selection and the implemented complex history/carrier
identifications remain closed. None is reopened by choosing among these H/O
proofs, and no datum clause has been added.

## Eighth review: redundant premises removed and alternate suppliers connected

`ConstructedCandidateExclusion.evaluation_candidate_exclusion_certificate`
now joins the positive CH2/CP2 recursive construction to broader H/O evaluation
exclusions. It uses the already calculated objects; it does not add a datum
clause or require the discarded invariant-line route to be completed first.

| Former input | Current supplier or reason it is unnecessary |
| --- | --- |
| H origin normalization `h0` and kernel nonvanishing `hK` | `QuaternionicCubicSupplierConnection.origin_of_diagonal` and `nonzero_of_diagonal` derive both from the same cubic diagonal. |
| H conjugate origin column `hstar` | `origin_star_of_recentring` derives it from the calculated radial origin row and ordered recentering. The reduced `admitted_empty_of_origin_energy` no longer accepts any of these three premises. |
| H bundle degree one and nonzero origin evaluation | `degree_one_of_evaluation` connects the existing boost diagonal supplier; `no_cubic_evaluation` connects it to the compact cubic Casimir obstruction. Origin coisometry supplies nonvanishing. This alternative does not use the origin-energy classification. |
| H globally invertible value frames or equality of every evaluation nullspace | `QuaternionicFiniteProbeExclusion.framed_admitted_empty` uses arbitrary real value maps, injective only at the origin and eight half-axis probes. Forward nullspace transport is computed; reverse inclusion is needed only to generate the two finite test sections. |
| O separate finite-stage Gram formula `hstage` | `OctonionicEvaluationPresentationExclusion.unitReadout_evaluation` derives it by adjointness from the actual stage evaluations. |
| O separate literal target values `hvalues` | `literal_packetEnergy` computes the target's negative value. `no_literal_output` excludes that target directly, for any action realizing the evaluation-generated stages. |
| Implemented complex trace, quadratic, carrier equality, horizontal C7 and primitive single-channel premises | `RecursiveBoundaryCarrierConnection.realized_admitted_history` joins the existing suppliers on the same `P`, `D`, initial state and history. Prior production identifies `P.kernel`; `actual_admitted_history` supplies the constructor's realization and branch internally. |

The H finite-probe check includes the smooth value map
`B(q) = (normSq(q) - 1) id`. It is zero on the unit sphere but injective at
all nine probes, so the new exclusion strictly weakens the earlier global
invertibility requirement. The maintained feature metric and integration
measure are unchanged.

For O, only the real unit-column scalar pairings of the seventeen probes
(289 pairings) must converge.
`no_literal_rkhs_limits` even allows a different Hilbert carrier at each stage.
The positive radial control has packet energy zero, whereas the literal
endpoint has energy `-11177728/975375`. Thus that control is not a supplier
of the literal endpoint's values, and no such substitution is made.

The old `hsingle`, `hdetect`, boundary-descent, and whole-state symmetry-lift
hypotheses belong to optional alternative theorems, not to these final
exclusion paths. Those general lemmas remain available with valid signatures;
the closed constructor exclusions do not inherit their premises.

For this optional evaluation certificate, the inputs name the families tested: the H evaluator and
its nine noncollapsed probes (or the displayed compact/boost representation),
and the O literal kernel target with evaluation-generated stages. No theorem
here replaces these by an assertion about every possible kernel on an H/O
manifold. These evaluator-identification inputs do not belong to the separate
direct-return or convolution certificates.

## Existing suppliers connected to the same recursive construction

The follow-up audit found genuine missing callers. The implemented complex
family already supplies its evaluated identities, and the quaternionic origin
classifier already supplies an origin row previously requested separately.
The following connections now consume those results directly; they do not
add datum clauses.

- `RecursiveComplexCoverage.maintained_kernel_of_realized_prior` uses the
  existing generated-presentation realization and the same admitted domain's
  predecessor to identify `P.kernel` with the carried kernel.
  `realized_admitted_recursive_certificate` then supplies the actual output,
  finite first jets, unit anchor, trace zero, and scalar quadratic for the
  same proposal and generator throughout its recursive history. These
  identities are conclusions, not repeated hypotheses.
- `SpecifiedPrimitiveResponse` applies `ConstructedUniqueness.rule_eq_actual`
  before decoding or differentiating. It identifies the literal enriched
  output marker and its spatial jet, and derives the nonzero phase derivative
  for every rule satisfying the implemented full specification. The real
  primitive response is single-channel and equals the calculated Levi layer.
- `ActualHorizontalResponse` connects the existing marker-nullspace and
  carried-pair calculations: the independently defined horizontal carrier at
  the produced anchor is exactly the complex span of the entering anchor.
  `boundaryResponse_c7` therefore supplies C7 for this actual kernel-horizontal
  response without a carrier-equality or channel-containment premise. The
  actual relative phase comparison acts as `exp(-it)` on this entire carrier;
  its derivative, preservation, and evaluated-image equality are calculated.
- `ActualPrimitiveCarrierIdentification` defines the primitive boundary
  carrier from boundary tangency and metric orthogonality to the literal
  marker's jet nullspace. Existing normal-plane and radial-orthogonality
  theorems prove that it equals `responseLine` and the Levi-generated layer.
  Real rank one and `SingleChannel` follow. The same carrier is identified
  with the primitive readout of the actual presentation limit.
- `RecursiveBoundaryCarrierConnection` propagates both identifications
  through every event of any history realizing the implemented presentations
  or satisfying the implemented complete specification. The literal recursive
  output marker supplies the primitive line; no independent line-identification
  or future-detection premise is added.
- `RecursiveComplexCoverage.actual_generator_is_balanced` identifies every
  admitted actual generator with the balanced `H1-H2` generator in its
  calculated carried frame. `actual_flow_is_balanced` and
  `realized_recursive_balanced_certificate` identify the exponential using
  that same frame throughout the recursive history.
- `QuaternionicGeneratedEvaluationExclusion` derives evaluation nullspaces
  from actual adjoint-section transport. Its represented constructor allows
  a common isometric change of feature carrier and arbitrary invertible real
  value frames; `represented_admitted_empty` calculates all evaluator,
  nullspace, kernel, and nonzero-kernel inputs internally.
  `admitted_empty_of_origin_energy` connects the existing origin-energy
  classification directly to the same convolution's predecessor clause,
  without separately assuming the derived origin row or whole kernel formula.

The fresh supplier search corrected the earlier blanket claim that the
boundary-response identification was still missing. The existing results
already supplied its geometric ingredients; the modules above connect them.
The horizontal response and real primitive response each have their own
calculated exhaustion statement.

Their carriers must still be kept distinct.
`actualPlane` is a real two-plane, whereas `responseLine` is a real line;
`actualPlane_ne_responseLine` proves they cannot be identified. The complex
normal line restricts to `actualPlane`, and is single-channel over C. Its
tangential part, computed from the actual jet and metric, is the independently
defined primitive boundary carrier identified above.
For the implemented `gluedProposal` itself, the admitted input curve
`u(t)=(cos t,sin t)`, with phase one, has produced anchor
`q(t)=(sin t,-cos t)`. Its output velocity at zero is `(1,0)`, outside the
normal phase plane at `q(0)`, while every later event returns the exact kernel.
The new `rotatingState_*` lemmas verify this on both faces. This is horizontal
anchor variation, not primitive-layer variation: it rules out treating all
off-plane whole-state variation as a future kernel defect, and does not refute
a correctly identified primitive response exhaustion claim.

The two actual transports also have to be distinguished:
`Qu=q` and `Qq=-u` exchange the orthogonal complex lines `C u` and `C q`.
The one-step return transports the horizontal space at `q` to that at `-u`.
The **relative phase comparison**, calculated from the same actual successor
states, preserves the horizontal carrier at `q` and acts there by `exp(-it)`.
It acts on the normal plane by `exp(it)`. The new connection uses this existing
relative comparison to supply the stable carrier and absorber image. It does
not identify this comparison with the frozen one-step matrix `Q`.

H/O also have existing geometric identifications within their tested
constructions. `QuaternionicRelativeConstruction.actual_horizontal_at_seed`
identifies the actual horizontal carrier; `actual_primitive_zero` calculates
the contraction of the actual relative generators on its full real basis.
`OctonionicLeftReturnConstruction.ordered_pair_of_local_kernel_return` derives
the full ordered bracket from the same literal kernel return, and
`no_transition` consumes this without a separate bracket-transport premise.
These are candidate-specific suppliers, not missing complex-to-H/O lifts.

`JointResponse.Requirements` stores seven predicates, not proofs that the
datum implies them. The concrete output/jet/response certificates above
resolve implemented-family identification, including the boundary carriers;
they do not certify an entire
C1--C7 instance. In particular, generated constant presentation convergence
is not itself a same-measure reproducing-integral proof, and cannot stand in
for C4. Neither replacing the admitted response by its desired absorber nor
using primitive rank one as ambient exhaustion is done here.

The arbitrary-dimension transversality theorem has an explicit `2 ≤ m`
premise, so it cannot by itself exclude dimension one. The existing
unit-anchor plus same-generator trace endpoint supplies the noncircular
dimension selection. The new
`RecursiveComplexCoverage.actual_decoded_noncollinear_of_unit_trace_branch`
first derives `m = 2`, then supplies that lower bound internally to the actual
decoded-marker transversality theorem. The marker readout's identification
with an allowed presentation remains explicit for an arbitrary presentation
family; no separate output-kernel, jet, Gram or quadratic identity is added.
A checked raw one-dimensional branch with unit anchor
and nonzero trace guards this distinction; it is not asserted to satisfy the
complete carried-frame specification or the full datum.

## Coverage reductions after the candidate exclusion

The seventh comprehensive review broadens the checked comparison without
changing the datum. Full-datum selection remains open: the following are
weaker, concrete identification targets, not automatically supplied
consequences of `Analytic.Realizes`.

- `ActualReturnJetCoverage` replaces equality with the complete constructed
  action by only `m²` first derivatives of the actual returned kernel at
  half-radius coordinate probes. Exact return gives the unitary Gram identity
  for the same intrinsic pair generator, hence its scalar quadratic and
  `m ≤ 2`. The existing unit-anchor and same-generator trace certificates
  give `m = 2`. Higher-order corrections invisible to these probes are
  explicitly allowed. The module calculates the probe law for the current
  constructor; calculating it for another realization remains an obligation.
- `QuaternionicEvaluationRadialObstruction` removes the scalar-diagonal and
  orthogonal-value-frame requirements from the compact H evaluation
  exclusion. Equal evaluation nullspaces on the same feature Hilbert space
  suffice. Nine evaluated sections calculate a nonzero radial section
  orthogonal to the constant section, with a nonnegative evaluation ratio.
  Actual convolution under the same measure would force contradictory mixed
  Gram and norm identities. An anisotropic value-map regression is excluded
  even though its origin diagonal is not any scalar multiple of the identity.
  Identification of those nullspaces and the feature metric is still explicit.
- `FiniteKernelPresentationCoverage` permits an arbitrary proposal/action
  in the O obstruction. It needs only the seventeen-point packet's scalar
  pairings and an allowed presentation whose corresponding finite readouts
  are Gram matrices. Positivity passes through scalar pointwise limits and
  contradicts the calculated negative energy. There is no convolution-action
  identification or spatial-derivative continuity premise in this endpoint.
  The finite values and Gram-stage identification remain construction inputs.

The eighth-review connections above discharge these identifications for the
displayed generated evaluation families, or remove stronger intermediate
identities entirely. The fresh source review found no theorem extending that
coverage to arbitrary full-datum realizations; this is distinct from the
implemented-family supplier obligations now connected.
The DRK source (`distinguished-reproducing-kernel/tex/main.tex`, lines
108–123 and 314–360) requires joint kernel generation while leaving concrete
analytic forms and presentation choices to realizations. The published FPL
rank-one Cartan comparison (`no-free-parameters-hybrid.tex`, lines 461–502)
is conditional on the rank-one noncompact symmetric case. Therefore that
candidate class's exhaustiveness is also a separate obligation for an
unrestricted selection statement. This source finding is not a counterexample
to the intended full datum and does not add an admission or response axiom.

## Completed exclusion for the specified H/O reproductive constructions

`ConstructedCandidateExclusion.candidate_exclusion_certificate` now combines
the actual CH2/CP2 recursive branches and their `Analytic.Realizes` certificates
with **empty admitted domains** for the displayed quaternionic compact and
octonionic interior convolution constructors. The complex certificates use
`ActualStateTopology`, which observes all carried fields. These are positive
and negative results under the common recursive admission requirements;
the complex pullback and noncomplex convolution actions remain explicit.

The negative conclusion uses the datum's existing predecessor clause. If
`D.admitted s`, then `D.prior` supplies an admitted predecessor `p` whose
actual output is `(K,s)`. Together these form `D.Transition p s`. The
calculated reproducing-integral obstructions forbid that transition, so
`D.admitted s` is impossible. No forward-branch assumption, primitive-line
condition, covariance premise, or additional datum clause is needed.

For H, the compact affine endpoint covers every positive quaternionic
dimension. `QuaternionicCandidateRuleExclusion` additionally excludes the
homogeneous norm-cubic constructor in every homogeneous dimension at least
two, retaining all ambient samples, including those off the tested plane
and at infinity. The actual guarded convolution supplies integrability and
exact reproduction; the four-probe restriction supplies the contradiction.
A joint compact/noncompact candidate requiring this compact face therefore
fails already on that face. The inverse constructor is separately excluded
in quaternionic dimension at least two; no standalone inverse-dimension-one
exclusion is claimed. Its label type records closed-ball sampling.

For O, `OctonionicConvolutionReturn` connects the existing seventeen-point
negative-energy calculation directly to the actual ordered octonionic
convolution. The interior version evaluates both source and sampling labels
strictly inside the ball, on the full eight-dimensional value carrier. Its
transition supplies both analytic premises of the obstruction under the
same measure and multiplication order. Neither an assumed Gram identity
nor an independently supplied flow is needed.

This completes the comparison of these reproductive constructions. The
theorems keep their kernel and action constructors visible; they do not
classify every possible kernel on an H/O geometry. The broader identification
and primitive-response questions documented below remain distinct from this
completed candidate exclusion. Regression checks include the sharp
one-coordinate homogeneous positive control, empty admission even for a
length-zero history, both complex signs, and the strict-interior O endpoint.

## Eliminating value-frame dependence in the H exclusion

`QuaternionicEvaluationFrameReturn` now permits an arbitrary real orthogonal
value frame `A(q)` on the full quaternionic fiber at each label. Evaluation
and its actual adjoint calculate

```
K_A(p,q) = A(p) K(p,q) A(q)^(-1).
```

In the ordered reproducing integral the two frames at the sampled label
cancel. Applying the fixed endpoint identifications commutes with the
Bochner integral and recovers the original quaternionic convolution, under
the same measure and labels. Consequently the existing guarded transition
and branch are impossible in every such frame. This removes both a chosen
value frame and a literal origin-row/cocycle normalization in that frame
from this exclusion. Concrete checks include real quaternionic conjugation,
which converts left multiplication into right multiplication, and a
continuous moving frame that changes the origin row and the literal `rho3`
law while retaining every evaluation nullspace and diagonal.

The additional `EvaluationNullspaceTransport.unique_value_frame` theorem
derives the frame itself. For real Hilbert evaluations with the same
nullspace and `E E* = F F* = d I`, `d != 0`, the unique orthogonal factor is
`A = d^(-1) F E*`, and `F = A E`. Applying it label by label gives
`QuaternionicEvaluationFrameReturn.no_branch_of_nullspaces`. This endpoint
excludes any evaluator on the same feature carrier with those nullspaces
and the same cubic diagonal; neither a frame nor a full kernel formula is
supplied. Identifying a hypothetical candidate with this evaluation class
is still explicit and is not inferred from its scalar field alone.

`OctonionicRadialEvaluationAudit` tests the other identification route. Its
explicit real feature evaluation has the full eight-dimensional value fiber,
the same inverse-cubic diagonal, the whole identity origin row, real
adjointness, and reference isotropy covariance. Its seventeen-point Gram
energy is zero, whereas the literal octonionic endpoint's energy is
`-11177728/975375`. Thus these common identities do not determine the
off-diagonal values needed by that endpoint's exclusion. This diagnostic is
not asserted to satisfy the full DRK boundary or recursive specification.
Its operator kernel also has an explicit reproducing measure: mass `9/13`
at the origin and mass `1/52` at each of sixteen signed axes of squared
radius `2/3`. Integrability and the full operator-valued Bochner identity
are calculated under this same fixed measure for every pair of labels.
That freely specified atomic measure is not identified with the maintained
geometric measure; neither the full mixed-jet metric nor the primitive
boundary geometry is identified by the equal diagonal weight.

The original manuscript's primitive-line route remains a distinct possible
route to field exclusion. Its passage from a single uniquely produced state
to a rank-one first response is not supplied by output uniqueness. The
existing `RealReproductiveScalar.readout_invariant_iff_variation_fixed`
identifies the actual choice dependence, and
`ScalarReadoutNaturality.output_line_of_specified_scalar_curve` records the
precise sufficient construction: a scalar readout of the actual primitive
output, with a nonzero first derivative and the calculated affine transport
law. Neither the returned kernel's zero derivative nor a pairing against a
freely selected variation supplies that intrinsic scalar readout. These are
remaining construction questions, not new clauses added to the datum.

## Connecting existing H/O evaluation and return suppliers

The sixth five-turn review checks the complete active import/check graph and
the source-to-exclusion premises. Three new modules connect existing results
without changing the datum or adding a primitive-line condition.

`QuaternionicEvaluationConvolution` starts with the actual real feature
evaluation already constructed in `QuaternionicWeightedCubicEvaluation`.
Its adjoint supplies the full operator kernel `E_p E_q*`, including every
quaternionic value coefficient. Applying the ordered operator convolution
to the quaternionic unit, using a continuous real-linear evaluation map,
gives exactly the existing quaternion-valued convolution under the same
measure and sampling labels. A genuine `CarriedKernelConvolution` transition
supplies both integrability and reproduction. The existing three-probe
obstruction then excludes the transition and the reproductive branch; no
separate `hkernel`, `hInt`, or `hrep` premise is supplied at these endpoints.
Finite Gram positivity remains valid and is tested as a positive control.

The same module also starts with an **unspecified maintained quaternionic
kernel**. `no_branch_of_recentring` combines the existing kernel classifier
with that kernel's actual guarded convolution. Exactly three geometric
proof inputs remain: continuity of each row, `K(0,r)=1` for the whole origin
row, and the prescribed `rho3` recentering law. These derive the kernel
formula and nonvanishing; the actual transition derives its analytic return
identities. This is a class exclusion, not an assumption of the final formula.

`OctonionicOperatorKernelObstruction` represents the literal endpoint kernel
by real left-multiplication operators on its full eight-dimensional Euclidean
value fiber. If this kernel were positive semidefinite, `RKHS.OfKernel` would
supply its own sections and their exact Gram identity. The calculated
seventeen-point negative Gram contradicts that identity. Consequently
`operatorKernel_not_posSemidef` has no independently supplied evaluation map,
Gram identity, measure, flow, or primitive-line hypothesis. In particular,
`no_rkhs_kernel` excludes any real RKHS having this specified operator kernel.
Testing its unit column does not restrict its value fiber to a scalar line.

`OctonionicEulerReturnObstruction` connects the existing real Euler formula
to the general quarter-return obstruction. For the same real label generator
`Q` with `Q^2 = -w^2 I` and `w>0`, it calculates

```
exp((pi/(2*w)) Q) = Q/w.
```

That event cannot preserve the literal endpoint kernel, even if exactness is
tested only on strictly interior source labels. The transition endpoint
extracts kernel exactness from its own calculated exponential action.
The square and quarter time remain explicit on that same real label carrier;
the complex section-space `ScalarConclusions` is not substituted for them.

The comprehensive audit separates these completed connections from remaining
candidate identification. For H, the exact compact value cocycle and origin
row still need sourcing for a candidate outside the specified constructor.
For O, identifying the candidate's tested kernel values with the literal
endpoint is sufficient; a global kernel classification is stronger than
necessary. No theorem deriving these remaining identities for every H/O
realization was found. The review records their precise types rather than
counting already-derived analytic identities as additional assumptions.

## Transferring the next CHn steps to actual H/O events

The next steps in the CHn construction are now tested separately: regenerate
the same return from the transported pair, derive admission of its phase
family, extract exact return from the actual first output, and test the
reproducing integral with the same measure and kernel. These steps do not
require introducing a primitive-line axiom.

`QuaternionicRelativeConstruction` proves that the full quaternionic pair
generator is unchanged when its defining pair `(u,v)` becomes `(-v,u)`.
An explicit state retains its internal kernel, unit phase, four-stage frame,
and arbitrary indexed vector content. The calculated common return transports
the pair and every content vector, regenerates at the next event, and supplies
renewed carriage and predecessors. In the inverse-kernel branch, varying the
stored phase along the unit quaternion curve is proved admitted, just as
`IntrinsicPhaseSuccessor.phase_curve_admitted` does for the complex branch.
The relative derivative is now identified with the actual state generators.
At the seed stage its full horizontal primitive contraction is still zero
although its produced-anchor velocity is nonzero; the horizontal space at
that actual produced anchor is identified explicitly.

For the compact kernel, a genuine transition forces the same pair phase to
be `+1` or `-1`. Consequently a branch containing the specified imaginary
phase family is impossible. The selected real-phase recursive sectors are
explicit positive controls for the weaker closure API; their admission
predicate is not asserted to be the full symmetry-defined DRK domain.
Recursive regeneration alone therefore cannot be substituted for the next
analytic test.

That analytic test is connected by `QuaternionicInverseConvolutionReturn`.
The action integrates the full ordered product of the internally carried
inverse kernel against the same fixed positive measure. Closed-ball-valued
sampling labels supply the geometric radius bound. A genuine transition
supplies integrability and reproduction, whose already calculated coordinate
moments give

```
integral 1 = 1,
integral (sum_i normSq(label_i)) = m,
sum_i normSq(label_i) <= 1 almost everywhere.
```

Thus `m >= 2` excludes even one transition of this convolution construction,
including the H² carrier left by the pair-rank calculation. This rules out
the specified analytic realization of the surviving inverse pair history;
it does not turn its separate pullback branch into a full DRK solution.

`OctonionicLeftReturnConstruction` removes the earlier independent boundary
bracket-transport premise. Exact return of the literal full-valued endpoint
kernel on strictly interior source labels decodes its full ordered product.
For a real-linear return, scaling recovers this product identity on all
inputs. For the same `L_z`, diagonal return gives `gram(z,z)=1`, while bracket
return and its calculated square give

```
beta(L_z x,y) + beta(x,L_z y) = 0.
```

The existing Fano-coordinate calculation forces `z=0`, contradicting the
diagonal. The state-dependent carried-kernel proposal consequently has no
admitted transition or reproductive branch, with no additional nonzero,
primitive-line, metric, quadratic or bracket-covariance premise.

`OctonionicQuadraticReturnRigidity` then removes the left-generator ansatz.
For an arbitrary function `Q` returning this same kernel, assume only
`Q(Q(1))=-1` and put `a=Q(1)`. Decoding the kernel at `(x,a)` gives
`-Q(x)=conj(a)*x`; at `x=1` this gives `conj(a)=-a`. Hence `Q(x)=a*x` with
pure a, reducing to the proved contradiction. Therefore every exact return
of this kernel fails the negative square already at the real unit. The
strictly interior version assumes real linearity solely to extend the
ordered-product identity by scaling. The actual-transition endpoint extracts
kernel exactness itself; a branch exclusion retains its quarter-square
supplier explicitly.

These are exclusions for the displayed kernels and reproductive operations.
Identifying another proposed H/O realization with those same kernels,
integrals, or return identities remains a construction obligation. The
abstract datum and analytic interfaces have not been strengthened.

## Calculating the H/O relatives of the complex primitive response

`QuaternionicRelativePrimitive` starts with the existing full tangent pair
`u=(1,0)`, `v=(0,-a)`. Its right correction is calculated to vanish, and its
return is `Q_a(x0,x1)=(-star(a)x1,a x0)`. For unit a the comparison with a
second return is

```
Q_b Q_a^{-1}(x0,x1) = (star(b) a x0, b star(a) x1).
```

Along `b(t)=(cos(t)+sin(t) z)a`, with z a pure unit quaternion, the derivative
on the horizontal coordinate at the produced anchor `(0,a)` is LEFT
multiplication by `-star(a) z a`. Contracting the same ordered boundary
bracket over all four real horizontal basis vectors gives **zero**. At
`a=1,z=i`, the complex-slice contributions sum to `-2i`, while the j,k
contributions sum to `+2i`. The produced-anchor derivative `(0,z a)` is
nonzero, and varying z retains three independent primitive velocity
directions at that same base anchor. Thus the nonzero output derivative is
not recovered by this trace contraction. The earlier right-generator result
`C(R_z)=4z` cannot be substituted for this actual relative generator.
These reference brackets use `beta(x,y)=Im(star(x)y)`. On the complex slice,
the existing geometric Levi convention contributes an additional factor
`-2`, taking the slice value `-2i` to the implemented `+4iq`; the full
quaternionic zero is independent of that convention.

Every unit member of this same Q_a family preserves the full existing
inverse kernel, with its original ordered overlap.
`QuaternionicRelativeCompactRigidity` classifies exact return of the same
pair on the opposite-order compact kernel: it holds **if and only if
a=1 or a=-1**, without requiring a unit-norm premise. The proof recovers
the ordered overlap from the norm-cubic value, then uses quaternionic
conjugation on all probes. The i-return sends a tested value `2+2j` to
`2-2j`. Every pure-direction phase family fails compact return already at
one of the two times 0 and pi/2. These are exact quaternion-valued
calculations, not diagonal, norm, or projective-return tests. The family is
still a specified pair-return construction. Its whole-state recursive
regeneration is supplied separately by `QuaternionicRelativeConstruction`
above.

`OctonionicRelativePrimitive` calculates the explicit real operator family
`Phi_z(t)x=(cos(t)+sin(t) z)x` on all eight Fano coordinates. For unit z its
parenthesized relative comparison has derivative `L_z`; its primitive
contraction is `-4z`, whereas the earlier right-generator contraction was
`8z`. The calculated primitive is nonzero and covariant when the selected z
is also transported. Its line varies across axes even at the common actual
initial point at base angle zero. No octonionic associativity or group
structure on the unit sphere is used.

`OctonionicLeftBoundaryDefect` then tests the stronger, full bracket law for
that SAME derivative. On the pairs `(1,v)`, the infinitesimal bracket defect
is zero, forcing any compatible vertical generator B to vanish. Seven
coordinate probes force z itself to vanish. A unit z is therefore impossible
under full infinitesimal bracket transport. The endpoint consumes the
derivatives of the explicit relative family, not a separately supplied
generator identification. A diagnostic also tests its left quarter phase
against the literal endpoint kernel and finds an interior defect.

These calculations distinguish three requirements: nonzero output motion,
nonzero primitive contraction, and exact kernel/boundary transport. They
establish concrete failures of the attempted H/O parallels; they do not
identify every H/O reproductive construction with these operators. In
particular, no new invariant-line, exhaustion, or datum clause is introduced.

## Connecting the CHn return calculation to the H/O constructions

`CarriedKernelReturn` extracts the existing CHn action without selecting a
scalar field. It computes

```
action(s) = ( (x,y) ↦ kernelIn(s)(R_s x, R_s y), next(s) ).
```

Proper carriage identifies `kernelIn(s)` with the maintained K. The actual
first output of an admitted transition must equal K, so
`exact_return_of_transition` derives `K(R_s x,R_s y)=K(x,y)` at that event.
The return may depend on the entire state; `next` and additional content are
arbitrary. `ConstructedKernelReturnConnections.chn_is_carried_return` proves
that the existing CHn proposal is definitionally this construction. No new
clause is added to `ClosureProposal` or its admitted-domain interface.

For H, `QuaternionicPairKernelReturn` now derives the full tangent quadratic
from either existing compact/inverse kernel. Their diagonal identities force
preservation of `radius(x)=sum normSq(x_i)`. Real skewness of the **same**
calculated pair action `Qx=Ax-xd` is proved from both pair blocks; polarization
then gives `Q(Qx)=-x`. The earlier pair-rank theorem consequently yields
quaternionic dimension at most two. The constructed branch endpoints supply
the kernel identity from the actual action, so no independent quadratic,
metric preservation, trace balance, primitive line or kernel-return hypothesis
is requested. The H^2 coordinate pair still preserves both complete kernels;
this is a dimension bound, not an exclusion of that surviving pair.

The separate reproduction requirement is now connected through
`CarriedKernelConvolution`. Its action integrates the actual internal kernel's
ordered products under the fixed sampling measure and is undefined when those
products are not integrable. An admitted transition therefore supplies both
integrability and exact reproduction of the maintained K.
`QuaternionicConvolutionReturn.no_branch` applies this to the existing compact
norm-cubic kernel on any nonempty finite quaternionic coordinate carrier.
The earlier common-measure calculation then excludes a branch, including the
H^2 carrier left open by pair rank, without independent `hInt` or `hrep`
premises. Sampling labels keep all their ambient coordinates. The measure and
normalization are not changed. Controls preserve a valid zero-coordinate
branch and a generic constant-kernel branch with changing whole-state content.

For O, `octonionic_no_transition` and `octonionic_no_branch` connect the
literal full-valued endpoint to its state-dependent right-pure return. They
derive the impossible interior kernel identity directly from actual carriage
and output equality, with no separate `hreturn` or nonzero-response premise.

`OctonionicEvaluationReproduction` gives an independent connection to actual
RKHS evaluation adjoints on the full real eight-dimensional value fiber.
The sections are `E_a.adjoint(1)`, and adjointness derives their Gram from
`E_a ∘ E_b.adjoint`. The previously negative seventeen-point energy therefore
excludes the literal endpoint as an evaluation-adjoint kernel on the open
ball. Only its tested unit columns are needed; there is no invariant unit
line, supplied Gram matrix, measure or convolution assumption.

These connections remove previously independent supplier premises **for the
specified constructions**. They do not show that every H/O solution of the
full reproductive datum must have these kernel formulas or actions. The
source audit still distinguishes that family-identification obligation from
the now derived return, adjoint and convolution consequences. In particular,
the positive quaternionic norm-cubic evaluation kernel is excluded here by
its point-evaluation reproduction requirement, not by Gram positivity.

## Further CHn transfer: quaternionic pair rank and octonionic Gram failure

The fifth review follows the CHn construction calculations directly, retaining
the full scalar carrier and the same ordered kernel. It does not add an
invariant-line requirement to the datum.

The quaternionic analogue of the calculated pair tangent is

```
A = u v* - v u*,    d = sum_i (conj(u_i) v_i - conj(v_i) u_i),
Q x = A x - x d.
```

`QuaternionicPairReturn.double_commutator_tangent` obtains this expression
from the noncompact displacement matrices. The right correction is retained
as a quaternion; it is not replaced by a complex trace. The same module proves
that a real scalar square `Q^2 = c I` forces `d = 0`. If `c != 0`, the
calculated pair image then spans the carrier, so its **quaternionic** dimension
is at most two. The proof uses coordinatewise conjugation to express that
image in an ordinary left-quaternionic span. A checked real-coordinate pair
in H^2 has `Q^2 = -I`, showing that this result is a dimension bound and does
not exclude H^2. The quadratic still has to concern this full tangent action;
it cannot be supplied solely on a boundary contact line or on the whole RKHS.

The CHn finite Gram method also gives a stronger obstruction for the specified
octonionic noncompact cubic endpoint. In
`OctonionicCubicEndpointFiniteObstruction`, take the origin and the sixteen
signed half-axis labels of the full eight-real-dimensional carrier, with
coefficients `[-16,1,...,1]`. Their exact real Gram energy is

```
16*(64/27 + 64/125) + 224*(256/289) - 256
  = -11177728/975375 < 0.
```

All seventeen labels are strictly interior. No real Hilbert section family can
have these pairings. More strongly, exact ordered reproduction at these
17-by-17 pairs is impossible under **any positive sampling measure**, with
arbitrary sampling labels and no support condition. The integral proof keeps
the full eight-component sections: conjugate symmetry converts the real part
of each actual binary product into a Euclidean Gram pairing. Its finite sum
would integrate a squared norm. No octonionic triple product is reassociated.
This strengthens the earlier closed-ball measure obstruction for this kernel.

Separately, `OctonionicCubicEndpoint.ordered_pair_eq_of_kernel_eq` reconstructs
the full ordered product from equality of this kernel. Applying it to three
half-radius labels proves
`OctonionicScalarJetTransport.no_exact_right_generator_return`: no pure
right-multiplication map `x -> x z` preserves this literal kernel even on the
open ball. This concerns strict coefficient equality; a compensating
value-frame transformation or cocycle is not silently identified with it.

These are transfers of existing CHn mechanisms, with distinct conclusions:

| Mechanism | H/O consequence | Remaining identification |
| --- | --- | --- |
| Same-return nonconstancy and bracket energy | Nonzero primitive contraction for the identified real bracket return | That bracket operator must be the same generated return |
| Calculated pair tangent and scalar square | Quaternionic dimension at most two | The full tangent quadratic must come from this event |
| Exact section Gram and common-measure reproduction | The named compact H/O kernels fail existing tests; the literal O noncompact endpoint now fails without a measure-support premise | The candidate's maintained kernel or its tested pairings must be identified |

The new O Gram theorem does not classify every possible O-valued or
operator-valued kernel. The remaining family-wide question is why the full
reproductive construction forces the tested kernel/readouts. Likewise,
quaternionic pair rank alone does not eliminate the surviving H^2 case.
`ClosureProposal`, admission, and the published manuscripts are unchanged.

## CHn exact-return argument translated to real primitive carriers

The reusable nonvanishing argument now applies without choosing the complex
field. If the **same** return `J` satisfies `K(Jx,Jy) = K(x,y)` and some
`K(x,y)` differs from `K(0,0)`, then `J` cannot vanish. In
`PrimitiveGeneratorContraction.contraction_nonzero_of_kernel_return`, `J` is
the real metric bracket operator of the scalar readout. The existing positive
bracket-energy identity then makes its primitive contraction nonzero.

The concrete reference calculations use the same right-multiplication return
in both the kernel arguments and the contraction:

- `QuaternionicPrimitiveEnergyTransport.contraction_nonzero_of_kernel_return`
  uses the already calculated `C(Q_z) = 4 z`.
- `OctonionicScalarJetTransport.primitiveContraction_eq` calculates
  `C(Q_z) = 8 z` on all eight real Fano directions. Its
  `contraction_nonzero_of_kernel_return` uses exact return to discharge
  nonvanishing, without assuming `z ≠ 0`.

Thus these identified returns need no additional primitive-nonzero axiom.
The checks connect both results to the existing invariant-line obstructions.
They also distinguish a nonconstant kernel from a merely nonzero constant
kernel, which does not rule out a zero return. The octonionic literal cubic
kernel supplies a nonconstancy witness at a half-radius marker.

This translates the exact-return step; it does not identify every proposed
H/O action with the tested bracket return. The one-step return and relative
phase generator must not be silently exchanged. Nor does covariance make a
moving primitive line invariant. Actual return identification and dependence
of the selected line on symmetry-preserved boundary data remain the precise
construction obligations for universal H/O exclusion. No field has been
selected, no response-space confinement imposed, and `ClosureProposal` is
unchanged.

Separately, `ProducedResponse.readout_nonzero_of_recursive_response` derives
readout nonvanishing when a zero-preserving recovery map identifies it with
the same nonzero recursively transported variation. Its differentiability,
local metric preservation, and recovery identity remain explicit; it does not
identify the primitive boundary readout by itself.


## Premise audit: what remains after removing redundant requirements

The fourth continuation after cycle 4 adds no Lean assumptions, interfaces,
or proofs. Two independent source/dependency reviews confirm the shortest
H/O route has **five property slots grouped into three construction tasks**:

| Task | Endpoint slots | How to discharge them without a new restriction |
| --- | --- | --- |
| Actual primitive response | `hrank` | Calculate a nonzero primitive vector from the same field-neutral reproductive event; its real span then has rank one. This does not assert that the whole response is one-dimensional. |
| Actual transport | `hpreserves`, `hreadout` | Transport the existing full defining equations and the calculated readout. Existing specification and limit lemmas then transfer those identities. |
| Preserved-data dependence | `hbase`, `hdescent` | Identify the boundary data used by that readout and prove its line unchanged on the tested symmetry orbit. Complete-input fixedness is an alternative if actually established. |

The critical distinction is between
`L(g s) = g L(s)` (covariance) and `L(g s) = L(s)` (the additional equality
needed for this invariant-line contradiction). The datum permits carried
content to transform; presentation independence concerns equivalent
presentations of one whole input. Neither alone supplies the second equality.

Requirements removed from this route include C7, whole-state confinement to
`actualPlane`, a global phase character, descent of the entire generator, and
global descent across unrelated states. Basis independence, covariance of the
primitive contraction, and rank of a nonzero singleton span are downstream
results already available. The Hamiltonian's self-adjointness is not an
independent selection condition once it is defined from the same
skew-adjoint generator and complex structure, with the required domains.

The original source's necessity argument still needs to justify why proper
produced content gives a nonzero first-order primitive response, why a single
produced state requires the relevant response line, and why that line depends
only on the preserved boundary data. These are conclusions to derive, not new
admission clauses. The existing compact cubic obstructions prove exclusions
for identified candidates; they do not establish that identification for all
H/O realizations.

There is also a formal specification boundary: `ClosureProposal` does not
encode complete kernel-generated co-determination, and its generic admitted
predicate does not encode the intended symmetry-defined membership
equivalence. Proving a universal statement over that partial interface would
change the intended claim. The remaining source question is the existing
equation or necessity argument that distinguishes a required invariant scalar
response from intrinsically generated vector-valued content. The exact-return
nonvanishing translation above addresses the identified primitive returns.
No scalar-line condition is being added. Universal H/O exclusion remains open.

See the [premise inventory](../../checks/ho-premise-map-cycle4.json) and
[source necessity audit](../../checks/ho-source-necessity-audit.json).

## Actual generator identification: the phase velocity is not the return

The third continuation after cycle 4 keeps the same five-slot/three-task
premise map. It adds three concrete facts to `ActualRelativeReturn`, with no
new interface or datum restriction. For the actual axis packet, let
`R_delta = sharedReturn delta [1,0]` and let `A = velocity` be the derivative
of the calculated phase-relative comparison. Lean now proves
`R_delta A = -A R_delta`, and, when the carried phase is nonzero,
`not Commute R_delta A` and `A notin Algebra.adjoin R {R_delta}`.
Admission already supplies the nonzero phase. Thus the actual primitive
phase generator cannot be supplied merely by the real Euler algebra of the
one-step return.

The source trace distinguishes four objects:

| Object | Actual meaning | Role in the contraction |
| --- | --- | --- |
| `WholeStateResponse.response P s` | Real derivative of the whole successor map | Does not itself identify a horizontal carrier or primitive bracket |
| `stateGenerator s` | One-step label return `R`, sending `u` to produced `q` | Does not preserve the horizontal space at `q`: it sends `u` to radial `q` |
| `ActualRelativePhaseGenerator.comparison` derivative | Relative velocity `A`, acting by `-i` on `u` and `+i` on `q` | Its horizontal restriction is used by `ActualPrimitiveContraction` |
| Section transport | Induced action on the entire RKHS | Its operator and carrier must remain distinct from the label matrices |

For an actual differentiable orthogonal return curve `R_t`, the relative
velocity is determined as `dot(R)_0 R_0*`. No separately chosen exponential
flow or generator is needed. With fixed entering `u`, it satisfies
`A q_0 = dot(q)_0`; if `u` varies, the derivative additionally contains
`R_0 dot(u)_0`. Horizontal restriction must then be calculated from that same
event. The existing complex construction does calculate it, giving the
primitive contraction `4 i q`. Its admitted variation explicitly uses the
stored complex determinant phase.

The field-neutral trace reaches `fderiv_R P.successor`, but currently has no
construction identifying it with this relative horizontal generator and its
boundary bracket before complex specialization. Consequently P1 still needs
that actual response calculation; P2 must transport the same response; P3
still concerns its line. An equality of the one-step return and relative
velocity must not be added as a supplier premise: it is false in the verified
construction. H/O exclusion remains open. See the
[actual-generator audit](../../checks/ho-actual-generator-audit.json).

## Evaluated trace: a smaller nonzero-response target

The second continuation after cycle 4 still adds no Lean interface or
restriction. The shortest H/O endpoint retains **five property slots grouped
into three construction tasks** below. Two critical mathematical questions
remain: nonzero response from the actual return, and preservation of that
response's line under the required boundary symmetries. Identifying the
actual presentation transport connects these two questions.

The new calculation keeps the evaluation operator and its real adjoint.
Write `Omega(x,y) = J_x J_y* - J_y J_x*`. On a finite-dimensional real value
fiber its ordinary trace is zero; pairing it with a self-adjoint weight also
gives zero. This trace is
different from `pairing_contraction_trace`, which first scalarizes the
primitive bracket and takes a trace on the horizontal carrier.

For the existing degree-one quaternionic evaluator, the calculated coordinate
identification `d(x) = -star(x)` gives
`S(Q) = sum_i Omega(d(e_i),d(Q e_i)) = 2 L_(C_beta(Q))`.
Consequently `trace(S(Q)* S(Q)) = 16 ||C_beta(Q)||^2`, using the same real
adjoint. This tests the full primitive contraction without selecting an
imaginary axis. Pairing the bracket with `C_beta(Q)` itself gives a scalar
contraction equal to `||C_beta(Q)||^2`; an independently selected covector is
unnecessary for this test once the actual generator is identified.

This reduces a supplier obligation; it does not discharge nonvanishing.
In the aligned calculation, left multiplication by `i` gives `S = 0`, while
right multiplication gives `S = 8 L_i`. Both generators square to `-I`.
These are diagnostics of the existing evaluator, not solutions of the full
recursive datum. They also show why label, horizontal, value and section
generators must not be identified merely by using the same symbol `Q`.

The remaining calculation is the nonzero contraction of the **actual**
evaluated return and its line on the required symmetry orbit. The whole
generator need not descend; neither a chosen scalar axis nor response
exhaustion needs to be added. H/O exclusion remains open. The aligned formulas
are exact algebraic calculations from existing Lean identities, checked by
integer arithmetic, not new Lean theorems. Eight existing Lean checks
revalidated 83 theorem reports. See the
[evaluated-trace audit](../../checks/ho-evaluated-trace-audit.json).

## Supplier trace after the premise review

The first continuation after cycle 4 keeps the construction freeze. No Lean
source, admission predicate, interface, or registered check was added. The
five endpoint slots still group into P1--P3, but their upstream dependencies
are now located more precisely.

The field-neutral readout already available is the contraction
`C_beta(Q) = sum_i beta(e_i, Q e_i)` in `PrimitiveGeneratorContraction`.
Its primitive membership, orthonormal-basis independence, transport, and
scalar trace formula are existing theorems. Thus basis choice, contraction
covariance, and rank one of a nonzero vector's span are not additional
construction assumptions. They follow after identifying the actual bracket,
generator, and their required transports on the same event.

Two source claims remain upstream of the missing identification:

1. A nonzero first-order primitive response must come from the full closure
   calculation. The FPL source's Boundary Response and Primitive Absorber Line
   arguments (companion TeX lines 268--302; published PDF page 4) do not
   calculate that response. A single produced whole state is not itself a
   one-dimensional differential response. The current complex supplier
   calculates `primitiveVector = 4 i q` using the actual complex phase curve;
   its transfer to a field-neutral candidate has not been derived.
2. The resulting line must depend only on boundary data preserved by the
   required isotropy. The FPL Exact-Closure Ceiling argument (companion TeX
   lines 521--538; published PDF page 6) uses this invariance. DRK presentation
   independence (working-source TeX lines 320--349) compares equivalent
   presentations of one whole input; it does not identify readouts of
   different whole inputs sharing a boundary point.

The selected-covector calculation makes the dependence explicit. With
`g(Q_ell x,y) = ell(beta(x,y))`, the quaternionic bracket gives
`C_beta(Q_ell) = 4 ell^sharp` on one quaternionic horizontal coordinate and
`4m ell^sharp` on `H^m`. The first identity and its nonzero energy are existing
Lean results; the multi-coordinate formula is a block-additivity deduction.
The literal octonionic Fano bracket gives `8 ell^sharp`, verified independently
by exact integer coefficient arithmetic, not added as a Lean theorem.
Consequently the contraction retains the entire selected covector up to
scale. Its covariance follows from the covector pullback law; its line cannot
forget that covector without a separate *derived* descent calculation.

A stronger target can be removed: **the whole generator need not descend to
boundary data**. The existing `pairing_contraction_trace` identity says
`ell(C_beta(Q)) = trace(scalarMatrix beta ell * Q)`. For a fixed identified
bracket, equality of contractions is equivalent to equality of these traces
for every real covector (coordinate projections suffice). Equality of their
nonzero real lines only needs a common nonzero proportionality factor for
those traces. Parts of the generator invisible to this contraction need not
be identified. If the bracket varies too, compare the traces using each
event's bracket in the same identified vertical carrier; neither the bracket
nor generator needs to descend separately. The exclusion tests only the
required symmetry orbit, so global descent across unrelated inputs is stronger
than necessary. This is an algebraic consequence of the existing identity,
not a new datum clause or a newly registered theorem.

The next calculation should therefore source the **nonzero primitive trace
and its boundary dependence from the same evaluated reproductive event**.
The existing tools then supply nonvanishing, transport, line rank and the
H/O contradiction. A metric scalar indexed by an arbitrary variation does
not substitute for this: `RealReproductiveScalar` already proves that its
invariance depends on fixing the selected variation.

H/O exclusion remains open. Eight relevant existing checks revalidated 83
theorem reports using only standard axioms. The source trace, exact-arithmetic
calculation and evidence distinctions are recorded in
[the supplier audit](../../checks/ho-premise-supplier-trace.json).

## Five-turn review: premise inventory and construction freeze

The fourth comprehensive review leaves universal H/O exclusion **open**.
The user requested a premise map before further construction. New experiments
are therefore preserved outside the active import/check graph in
`tmp/ho-cycle4-frozen-drafts`; no new restriction or admission clause was added.

The shortest existing endpoint covering both H and O is
`NoncomplexBoundarySelection`. Each endpoint has **five substantive property
slots**, grouped into **three unresolved construction tasks**:

| Slot | What must be supplied by the same candidate | Task |
| --- | --- | --- |
| `hrank` | A nonzero primitive readout whose real span is the specified line | P1: actual primitive readout |
| `hpreserves` | Required symmetries transport the full reproductive specification | P2: actual transport |
| `hreadout` | The decoded primitive transforms by the candidate's vertical action | P2: actual transport |
| `hbase` | Those symmetries preserve the boundary data used by the decoder | P3: boundary descent |
| `hdescent` | Equal such data determine the same line, even when full inputs move | P3: boundary descent |

This counts supplier roles, not independent axioms or all Lean binders. P1--P3
must be derived from the full datum. The existing complex construction supplies
its own versions; it does not identify the corresponding H/O objects. The
quaternionic and octonionic no-line contradictions are already proved.

Several apparent extra premises are downstream: full operator-kernel covariance
supplies Gram preservation, onto section transport and zero-fiber transport;
section separation supplies density; the Hamiltonian's self-adjointness follows
from the same generator's skew-adjointness. Trace zero requires the identified
determinant-one differentiable flow. The scalar quadratic requires its actual
return supplier. Neither should be independently postulated.

The C7 route adds two tasks: identifying the complete response carrier and
proving exhaustion on it. `hC7`, `hchannel`, `hdetect` and single-channel
conditions represent versions of that exhaustion obligation, not four separate
restrictions. This route is unnecessary for the H/O no-line endpoint.
`actualPlane` is the radial/phase normal plane, perpendicular to the horizontal
distribution; its intersection with the sphere tangent is the primitive line.
Restricting all admitted variations to it does not prove response-domain equality.

The alternative compact-dual route has eight construction groups, primarily
the actual evaluator, common value action and representation identification.
They are not extra premises to stack onto P1--P3. Further formula-specific
exclusions are deferred until their candidate coverage is established.

Next work is premise tracing: identify the actual primitive readout and exactly
which boundary data determine it, then calculate transport of those same data.
A moving family of lines is not an invariant line. No new descent, scalar-line,
or exhaustion requirement is being added to the datum.

Validation: the final active build revalidated all **327 checks and 3,106
theorem reports**, covering all 336 local modules. The 663-file proof scan is
clean; only standard axioms occur. The checker itself passed 19 unit tests and
8 integration tests, and all required diagnostics and source provenance checks
passed. The three frozen experiments are excluded from these active counts;
their separate validation and incomplete controls are recorded in the manifest.

See the [premise inventory](../../checks/ho-premise-map-cycle4.json) and
[comprehensive review](../../checks/ho-comprehensive-review-2026-10-11-cycle4.json).

## Full kernel transport and the compact/noncompact origin comparison

The fourth goal turn after the third comprehensive review adds three calculated
connections. `RealOperatorKernelTransport` constructs the real carrier action
from full operator-valued kernel covariance and bijective label/orthogonal value
transport. Exact section-image coverage, the all-content evaluation law, all
zero fibers and the fixed-origin quotient are derived. The actual quaternionic
degree-one evaluator supplies both isotropy factors and the tangent-reversal
sign as controls. The full candidate kernel and its value maps still need an
actual construction calculation.

`CompactCubicEventPhaseAudit` tests the two-event phase in the existing
ten-complex-dimensional compact section metric. A real hyperplane reflection
fixes the complete origin insertion and preserves all real Gram pairings.
Two literal admitted event pairs both have phase one, but their reflected
phases are minus one and one. Thus origin and Gram preservation alone do not
give phase-fiber descent. This reflection is not claimed to preserve the
coherent-section family or the full reproductive rule.

`QuaternionicCubicOriginCasimir` derives all six origin generators by literal
polynomial substitution on homogeneous cubics in two complex coordinate pairs.
The complete twenty-complex-dimensional carrier has Casimir values 15 on its
pure sectors and 11 on its mixed sectors. The specified noncompact bundle
multiplier, at the same cubic diagonal, forces degree one; that value action
has Casimir 3. Every real-linear intertwiner of these full origin actions is
therefore zero, including maps that are neither injective nor complex-linear.
This rules out a nonzero origin evaluation for these identified actions.
It does not establish that every candidate uses this compact carrier or
noncompact bundle, and it does not impose the tangent quadratic on the entire
section representation. The twenty-dimensional cubic here differs from the
original ten-dimensional complex cubic.

Universal H/O exclusion remains open. The best next calculation identifies the
actual compact/noncompact value quotient under the same maintained evaluation,
adjoint, kernel and measure. Full Cayley coverage needs its own origin-isotropy
calculation or all-sample kernel restriction; a quaternionic subgroup or an
eight-dimensional octonionic slice is insufficient by itself.

Validation: all 327 registered checks and 3,106 theorem reports pass. The three
new modules add 22 reports and 21 examples, with independent review. All 336
local modules are covered; the 663-file proof scan is clean and only standard
axioms occur. The comprehensive review is due on the next completed goal turn.

Verification: [turn4 report](../../checks/ho-event-transport-casimir-verification.json)
and [independent review](../../checks/ho-event-transport-casimir-independent-review.json).

## Real section transport and the actual value-phase generator

The third goal turn after the third comprehensive review constructs
`RealGeneratedTransport` from the full real Gram identities of all evaluated
adjoint sections. Source separation and dense target coverage yield the
unique onto real isometry; actual origin-section range equality then derives
zero-fiber preservation and the quotient action `v ↦ E_o ψ(o,v)`. No unknown
carrier action or complex value representation is supplied. The calculated
section images, their Gram identity, coverage, and origin range equality
remain candidate-specific obligations.

`EvaluationJetCommutator` calculates the full antisymmetric mixed jet as
`(EA)(EB)* - (EB)(EA)* = -E[A,B]E*` for the SAME skew-adjoint carrier generators
and evaluation. It identifies evaluated derivatives before applying this
identity. The horizontal form retains explicit vertical-zero hypotheses;
there is no discarded connection correction. The literal quaternionic
linear evaluator supplies operator derivatives, contractions, and the exact
horizontal-matrix sign convention as concrete controls.

`QuaternionicCubicValuePhase` derives the complete cubic action on the
quaternion unit circle. Its continuous value generator has weights
`3i,i,-i,-3i` and square `diag(-9,-1,-1,-9)`. Its actual quarter action still
is unitary, has determinant one, and squares to minus identity. Thus a finite
quarter return cannot substitute for identifying the continuous generator
that occurs in the required scalar quadratic. The real radial derivative
of the SAME action is separately three. These are full-value representation
calculations, not a universal identification with the primitive response.

The independent source audit also separates bare origin evaluation from
produced event phase: actual bare pullback fixes `f(0)`, while the two-event
phase changes by `det U`. Their identification requires the correct
weighted bundle or event observation, even in the implemented complex branch.
The next construction calculation is the actual primitive event/phase
readout under the SAME real section transport and horizontal jet action.
H/O exclusion remains open. No extra C7 exhaustion, scalar value fiber,
or phase-character premise has been inserted.

Validation: full `make check` passed with 324 registered checks and 3,084
theorem reports. The new modules add 21 reports and 20 examples, all
independently reviewed. All 333 local modules are covered; the 657-file proof
scan found no forbidden proof tokens. Only standard axioms occur.

Verification for this turn is recorded in
[the transport and jet report](../../checks/ho-origin-value-action-verification.json)
and [its independent review](../../checks/ho-origin-value-action-independent-review.json).

## Literal kernel convolution supplies compact Parseval

The second goal turn after the third comprehensive review removes Parseval
as a separate premise of the compact rank argument. Four modules extend the
same-evaluation calculation:

- `EvaluationKernelReproduction` starts with the actual real operator kernel
  `K(a,b)=E_a E_b*`. Its ordered convolution under the maintained measure
  yields integrable Gram identities on adjoint sections, then Parseval on
  their finite real span. Neither an all-vector Gram law nor complex values
  are assumed.
- `GeneratedEvaluationParseval` extends those identities to the norm closure
  by scalar dominated convergence. It retains the original evaluation and
  measure; it does not interchange a spatial derivative with a limit.
- `CompactKernelParseval` derives density from pointwise separation, finite
  measure from integrable detecting adjoint sections, and a uniform bound
  from compact section-energy continuity. Its actual RKHS corollary uses
  the existing full-valued `RKHS.kernel` and native section extensionality.
  For a finite nonzero value fiber and positive scalar diagonal, literal
  convolution now gives finite section rank and
  `dim_R(H)=dim_R(V) * integral(D)` without a separate Parseval, finite-measure,
  finite-section-rank, or all-section integrability premise.
- `QuaternionicCompactRankObstruction` tests the specified real Spin(5)/HP¹
  half-spin sectors. Every finite sum with arbitrary natural multiplicities
  has rank divisible by eight. Value dimension four and diagonal integral
  five would force rank twenty, a contradiction. This removes the previous
  multiplicity-one and energy-average-three requirements for this identified
  representation family. A direct endpoint consumes the literal convolution
  bridge rather than assuming Parseval again.

The full datum must still identify the actual evaluator, value action,
maintained metric and admitted sampling measure. The compact argument uses
global fiber-norm energies, not unbounded raw affine coefficients. The
half-spin rank test additionally requires identification of the complete
real representation and the actual value dimension and diagonal integral;
it does not classify all HPⁿ bundles or the Cayley plane.

The next calculation is the actual origin-value isotropy and affine section
law of this same finite carrier, including its maintained section metric
and phase. An independently reviewed spherical component model has value
dimension four, rank twenty, cubic raw diagonal and the same diagonal mass,
but trivial origin-value action, zero spatial phase, section metric four
rather than three, and nonpolynomial raw sections. It is not a full DRK
counterexample. It shows why rank and diagonal data alone cannot select the
half-spin representation. `EvaluationQuotientIsotropy` supplies the existing
quotient-action calculation; its actual input transport must now be sourced.

Validation: full `make check` passed with 321 registered checks and 3,063
theorem reports, using only standard axioms. All 330 local modules are
covered; the 651-file proof scan found no `sorry`, `admit`, custom axioms or
opaque declarations. The four modules add 18 reports and 22 examples, all
independently reviewed. See [verification](../../checks/ho-kernel-parseval-verification.json)
and [independent review](../../checks/ho-kernel-parseval-independent-review.json).
The review counter is two of five. Universal H/O exclusion remains open.

## Compact section rank from the same evaluation return

The first goal turn after the third comprehensive review removes several
finite-carrier assumptions from the compact calculation. Five modules use
real Hilbert spaces and the **same** evaluator, adjoint and sampling measure:

- `CompactReproductionMeasure` derives finite measure from continuous,
  integrable section energies that together detect every compact base point.
  No one section must be nonzero everywhere.
- `CompactEvaluationUniformBound` uses Banach--Steinhaus to derive a uniform
  evaluation bound from continuity of each section's energy. It does not
  require a continuous choice of value frame or finite-dimensional spaces.
- `EvaluationTraceEnvelope` derives the full trace bound by Bessel's
  inequality on every coordinate of a finite real value fiber. The dimension
  factor is essential; the operator norm alone is not a trace bound.
- `CompactEvaluationRank` bounds every finite orthonormal family by the
  integral of a common envelope, then derives finite section dimension.
  With an independently supplied envelope, its origin-coisometry endpoint
  also derives finite value dimension.
- `CompactEvaluationFiniteness` combines these calculations for a finite
  nonzero value fiber and a positive scalar diagonal `E_x E_x*=D(x)I`.
  Finite measure, an integrable trace envelope and finite section rank are
  conclusions. It obtains the exact balance
  `dim_R(H)=dim_R(V) * integral(D)` and derives continuity of `D` from the
  resulting finite source energies, rather than requiring it upstream.

The two finite-value routes must not be used circularly. The combined
endpoint explicitly assumes the value fiber is finite. The more general
rank theorem can derive value finiteness only from an envelope established
without that assumption. All conclusions concern the compact generated
section carrier, not the whole state or the infinite-dimensional noncompact
RKHS. On a bundle, use actual global fiber-norm energies and their matching
measure; raw affine coefficient energies need not extend continuously
across infinity.

Universal H/O exclusion remains open. The existing complex RKHS interface
and its counting measure do not establish the field-neutral evaluator or
the admitted-state measure used here. The next construction step derives
SAME-measure Parseval from literal
operator-valued kernel reproduction on the generated evaluation-adjoint
sections. Compact energy bounds and dominated convergence then extend it
to their closed carrier. This must precede the actual value action, sector
multiplicity and same-metric response calculations. An alternative concrete
target is an affine constant section
with the actual unit norm: origin coisometry would then identify that
section with the origin adjoint, deriving the constant origin kernel row.
Its normalization cannot be imported from the selected complex line.

Validation: full `make check` passed with 317 registered targets and 3,045
theorem reports, standard axioms only. All 326 local modules are covered,
and the 643-file proof scan found no `sorry`, `admit`, or custom axioms. The
five modules add 28 reports and 27 examples; independent review passed.
See [verification](../../checks/ho-compact-rank-verification.json) and
[independent review](../../checks/ho-compact-rank-independent-review.json).
The review counter is now one of five; universal H/O exclusion remains open.

## Third comprehensive H/O review: kernel identification and dimensional coverage

The scheduled fifth-turn review re-read the datum, the adjoint/covariance and
phase chains, actual presentations and carrier exhaustion, and both the H
and O obstruction routes. Automated coverage includes the entire active
`Drk` root and all registered checks; the manual review follows their
selection suppliers rather than claiming a new audit of mathlib itself.

No hidden same-operator substitution was found. Universal H/O exclusion is
still open. Two distinct coverage obligations were made explicit: the
candidate's actual value representation and the dimension of its base.
The existing complex pair-carrier theorem does not reduce arbitrary
quaternionic or Cayley geometry to a one-coordinate test. Nor does restricting
a kernel automatically restrict its reproducing measure.

The ensuing calculations address concrete parts of these obligations:

- `QuaternionicCubicOriginClassification` derives the entire origin row
  `1+c normSq(q)` from full quaternionic value isotropy and a real-axis
  polynomial of degree at most three. The same kernel's actual finite
  section-difference energy has limit `3-2c`; energy three therefore gives
  `c=0`. The previously calculated recentering law then identifies the full
  affine kernel. The value law, polynomial degree, and energy still need to
  come from the actual candidate. The log-diagonal Hessian cannot replace
  this section energy.
- `QuaternionicCoordinateRestriction` evaluates coordinate probes against
  **all** ambient samples under the original measure. The literal compact
  cubic fails in every nonempty affine quaternionic dimension. For the
  literal inverse cubic, each coordinate's squared-norm moment is one, so
  the total unit-ball bound excludes dimensions at least two, even with
  boundary mass.
- `QuaternionicCompactFrameRestriction` carries the same argument through
  arbitrary homogeneous samples. The selected two-frame factors into an
  affine or infinity frame and a quaternion multiplier; its product gives
  a nonnegative sampling weight. Zero projected pairs contribute zero.
  This extends the specified norm-cubic obstruction beyond a projective
  line without imposing a slice-supported measure. Arbitrary real frame gauges
  nonzero at the probes preserve this same-measure obstruction.

These are stronger construction tests, not an unconditional field exclusion.
The O inverse-kernel theorem still tests its explicit eight-real-coordinate
model; it does not identify the full sixteen-real-dimensional Cayley-plane
evaluator. A different compact ten-slot quaternionic evaluator remains an
analytical control with exact reproduction and section energy five, despite
the same cubic diagonal. Thus neither diagonal degree nor carrier counts can
supply the missing identities.

The best general next supplier is finite rank of the **compact generated
section carrier**, derived from its own same-measure Parseval evaluation.
An integrable bound on the sum of squared evaluations of every finite
orthonormal family bounds their cardinalities. A mere operator-norm bound
does not suffice when the value space is infinite-dimensional. Compactness
and actual section detection can first supply finite measure, but detection
alone is not a Parseval identity. This argument must not be transferred to
the whole state or the noncompact RKHS: the constructed noncompact Bergman
space is infinite-dimensional. The actual compact value isotropy and metric
must then be calculated before applying spectral-sector selection. In
parallel, the new origin-row theorem makes the finite-degree route more precise.

Validation: full `make check` passed with 312 registered checks and 3,017
theorem reports using only standard axioms. All 321 local modules are covered;
the 633-file proof scan found no `sorry`, `admit`, or custom axiom declarations.
The new modules add 27 reports and 23 examples. The checker regression suite
passed 19 unit tests and eight integration tests.

The [third comprehensive review](../../checks/ho-comprehensive-review-2026-10-11-cycle3.json)
and [independent reviews](../../checks/ho-comprehensive-review-cycle3-independent-reviews.json)
record the scope, source hashes and unresolved suppliers. The five-turn counter
is reset to zero; the goal remains active.

## Same-measure projection and the complete compact chart

Fourth goal turn after the second five-turn review. Three new modules
strengthen the construction test:

- `QuaternionicCompactNormCubic` extends the actual norm-cubic quaternionic
  kernel to both affine labels and the missing compact point at infinity.
  Four probes exclude any positive scalar reproducing measure, even with
  arbitrary nonnegative sampling weights. The result also covers nonzero
  real frame gauges and the actual unit-normalized homogeneous frames.
  Thus boundary mass cannot repair this specified compact kernel.
- `SameMeasureProjectionCoefficients` calculates full real matrix-valued
  convolution under ONE measure. Mutual sector reproduction and exact
  reproduction of a finite combination force its coefficients to be zero
  or one. The spectral-gap endpoint now consumes these derived coefficients;
  their idempotence is not an extra assumption.
- `EvaluationIsotropyParity` differentiates the actual reflected evaluation
  covariance. Opposite evaluation/derivative parities under the same real
  orthogonal transport force `J E*=0`, so the jet is already horizontal in
  that equivariant frame. The quaternionic two-factor evaluator supplies
  the required scalar-sign action on its entire value space.

The new compact theorem concerns the norm-cubic kernel, not every possible
quaternionic compact realization. A fresh source audit exhibits distinct
higher-mode kernels with the same raw cubic diagonal, local metric, and
phase. The global section bundle, complete spectral decomposition, and
identification of the maintained metric with its evaluation metric remain
construction obligations. Equal twenty-dimensional carrier counts do not
identify the irreducible symmetric cube with the reducible half-spin sum.
Universal H/O exclusion remains open.

Validation: full `make check` passed; 309 registered checks and 2,990 theorem
reports, using only standard axioms. All 318 local modules are covered by
the root and registered checks. The three new modules add 25 reports and
21 examples; independent review found no mathematical or scope defects.
The 627-file proof scan found no `sorry`, `admit`, or custom axiom declarations.

See [the derivation and remaining supplier](primitive-boundary-identification.md#same-measure-projection-and-complete-compact-frame-reproduction),
[verification](../../checks/ho-compact-projection-verification.json), and
[independent review](../../checks/ho-compact-projection-independent-reviews.json).
A separate [analytical control](../../checks/ho-compact-ten-point-next-audit.json)
constructs a different cubic kernel from ten quaternionic coefficient slots.
Its square ten-point sampling matrix gives exact reproduction, while its
actual metric coefficient is five rather than three. The calculation has
592 exact rational controls but is not yet formalized in Lean, and does not
claim a full reproductive realization.

This completes review-cycle turn four; the next completed goal turn requires
a fresh comprehensive review of the Lean and the best path forward.

## Compact/noncompact jets: local control and global projection target

Third goal turn after the second five-turn review. Five new modules calculate
actual evaluation jets and test the next global obstruction:

- `QuaternionicHardyMixedJet` differentiates the literal quaternionic cubic
  endpoint: `M(u,v)=3 Re(conj(u)v)-Im(conj(u)v)`.
- `QuaternionicEndpointOverlap` proves its normalized origin overlap is
  `(1-N(q))^3`; the gauged compact tautological evaluator gives
  `(1+N(q))^(-1)`. Their radial second derivatives have coefficients six and two.
- `QuaternionicDualJetObstruction` proves no nonzero common normalization
  and tangent relabeling can identify BOTH the metric and phase magnitude
  of those two specified kernels. Their imaginary terms already have the
  opposite signs required by the proposed Cartan-dual comparison.
- `QuaternionicDualJetPositiveControl` constructs another real evaluation
  and its actual adjoint, with positive full-quaternionic Gram form
  `3 Re(conj(u)v)+Im(conj(u)v)`. It matches the endpoint metric and reverses
  its phase exactly. Thus the preceding particular-pair obstruction cannot
  be promoted to a general local exclusion.
- `QuaternionicCompactSpectralGap` proves that a nonempty finite DISTINCT
  collection with weights `d_k=4 choose(k+3,3)` and energies
  `e_k=1+k(k+4)` cannot have weighted mean three. Controls show that arbitrary
  weights or repeated ground sectors CAN have mean three.

The last theorem is finite arithmetic. Identifying these sectors and their
multiplicity with the actual compact value bundle, deriving their weights
from the SAME reproducing measure, and identifying the resulting horizontal
metric are separate obligations. Compact duality does not identify the two
positive section Hilbert spaces. The next target is the actual compact
section-L2 reproducing projection; positivity alone allows free mixtures.
Universal H/O exclusion remains open.

See [the calculation and supplier boundary](primitive-boundary-identification.md#compactnoncompact-jets-and-the-same-measure-projection-target),
[verification](../../checks/ho-dual-jets-verification.json), and
[independent reviews](../../checks/ho-dual-jets-independent-reviews.json).
Validation: `make check` passed with 306 registered checks and 2,965
standard-axiom reports; all 315 active local modules are covered. The five
modules add 40 reports and 33 examples. The review counter is three of five; the next comprehensive review is due after two more
completed goal turns.

## Octonionic cubic endpoint: even closed-ball reproduction fails

Second goal turn after the second five-turn review. The full octonionic
version of the literal cubic inverse kernel is now tested with all eight
sample coordinates and its actual parenthesized multiplication:

- `OctonionicCubicEndpoint` calculates its finite section differences,
  pointwise limits, summed norm `16 R`, and a uniform bound on the closed ball.
- `OctonionicCubicEndpointReproduction` derives mass one and each finite norm
  integral from those SAME full-valued reproducing products.
- `OctonionicCubicEndpointMeasure` passes to the limit by dominated
  convergence. Eight norm integrals equal three, forcing `integral R=3/2`.
  Closed-ball support and mass one instead require `integral R<=1`.

Thus this specified kernel has no positive point-pairing reproducing measure
supported even on the closed octonionic unit ball. No quaternionic-slice
sampling, radial density, assumed jet norms, or derivative-integral
interchange is used. The scope is this kernel; universal H/O exclusion
remains open because its necessity has not been derived for every candidate.

The parallel source audit identifies the next useful calculation: compare
the metric and phase of the SAME compact/noncompact evaluation maps. A
separate gauged compact quaternionic evaluator has cubic raw diagonal,
rank-two complex value fiber, and an analytically calculated positive
reproducing measure, but its normalized overlap has exponent one. This
component calculation has not yet been formalized as a measure theorem and
is not a full recursive DRK counterexample. It shows why raw diagonal
matching and value rank do not identify the required kernel.

See [the proof and remaining identification](primitive-boundary-identification.md#octonionic-cubic-endpoint-closed-ball-reproduction-is-impossible),
[verification](../../checks/ho-octonionic-endpoint-verification.json), and
[independent review](../../checks/ho-octonionic-endpoint-independent-reviews.json).
Validation: 301 registered checks and 2,925 standard-axiom reports; all 310
active local modules are covered. The three modules add 29 reports and 18
examples. The review counter is two of five; the next comprehensive review
is due after three more completed goal turns.

## Quaternionic endpoint: exact reproduction forces boundary support

First goal turn after the second five-turn review. Three new modules now
connect the literal cubic quaternionic endpoint kernel to its sampling
measure without assuming spatial-jet norms:

- `QuaternionicHardyEndpoint` calculates its full quaternion-valued
  products, actual two-section differences, pointwise limits and a uniform
  bound on the closed ball.
- `QuaternionicHardyEndpointReproduction` derives integrability, mass one
  and the finite-difference norm integral from the same reproducing
  products at the origin and axis probes.
- `QuaternionicHardyEndpointMeasure` applies dominated convergence to
  those finite sections and proves integral(|q|²)=1. Positivity then forces
  |q|²=1 almost everywhere. No positive interior-supported measure can
  reproduce this kernel.

No invariant density, separate probability assumption, label measurability,
or interchange of spatial differentiation and integration is imposed.
The source audit also confirms that the full datum does not itself require
interior sampling: evaluation labels and sampling space can differ.
Consequently this result constrains the specified endpoint realization;
it does not exclude boundary reproduction or establish universal H/O
exclusion.

The next calculation is the octonionic version of the same full-valued
kernel. Its calculated first-section energies predict mean squared radius
3/2, contradicting even closed-ball support; that complete argument is
not yet formalized. Separately, the frozen compact cubic fibers have
complex ranks 4,6,6,4 whereas the quaternionic Hardy endpoint has rank 2.
Their identification as one evaluation bundle is impossible, but the full
datum has not yet made this compact family exhaustive.

See the [endpoint proof and source boundaries](primitive-boundary-identification.md#exact-endpoint-reproduction-and-boundary-concentration)
and [verification record](../../checks/ho-hardy-endpoint-verification.json).
Full validation passed: 298 registered checks, 2,896 standard-axiom
reports and all 307 local modules covered. The three modules add 24
reports and 18 examples. Independent mathematical review passed. The
review counter is one of five; universal H/O exclusion remains open.

## Second five-turn review: the actual noncompact section multiplier

October 11, scheduled comprehensive review, cycle two. Fresh import/check
coverage, source-to-exclusion tracing, operator-identity review, full
`make check`, and the incremental checker's regression tests were run.
The audited chains have no identified proof or coverage defect. Their
remaining candidate-identification premises remain explicit; universal
H/O exclusion is still open.

The review redirects the next calculation to an actual noncompact section
action. Gimperlein--Goffeng, arXiv:2512.10018v2, section 7.2, displays the
quaternionic multiplier |J|^-2 tau_l(J^-1). The extra norm factor matters.
`QuaternionicDiscreteSeriesDiagonal` calculates the real radial boost,
its inverse and its cocycle, then uses adjointness of the same evaluation
maps and the same unitary section action to derive the normalized diagonal
(1-t²)^(-(l+2)). Matching a cubic diagonal forces l=1, whereas the cited
interior family requires l>=2 in quaternionic dimension one. Degree three
in this noncompact action has diagonal exponent five.

`QuaternionicEndpointMeasure` proves that the corresponding degree-one
radial density (1-x)/x is not integrable on (0,1), even after nonzero
constant scaling. Degree two is an integrable control. The module proves
the one-dimensional integral statement: identifying the full polar
measure and the required retained section remains separate. A joint check
connects cubic diagonal matching directly to this divergence.

The best next step is stronger than this specified-density test. An exact
finite-difference calculation for the literal degree-one endpoint kernel
suggests that any positive reproducing measure on the closed ball must be
supported on its boundary. Its finite algebra is checked, but the full
dominated-convergence and same-kernel reproduction argument is not yet in
Lean. Identifying this kernel with a hypothetical candidate also remains
necessary. Neither this calculation nor the cited discrete-series range
classifies every mixed value bundle or octonionic realization.

The detailed review, final validation counts, source conflict and next
proof obligations are recorded in
[cycle two](../../checks/ho-comprehensive-review-2026-10-11-cycle2.json)
and the [boundary-identification notes](primitive-boundary-identification.md#second-five-turn-review-and-the-actual-noncompact-multiplier).
Final validation passed: 295 registered checks, 2,872 standard-axiom
reports, all 304 local modules covered, and 27 checker regression tests.
Four checks compiled and 291 cached checks were revalidated. The fresh
599-file scan found no `sorry`, `admit`, `axiom` or `opaque` declarations.
The five-turn review counter is reset to zero.

## Horizontal evaluation jets and the constant-section test

October 11, fourth goal turn after the five-turn review:
`EvaluationHorizontalJet` derives the positive operator
J(I-E*E)J* from the same normalized real evaluation E and its actual
first derivative J. Differentiating E E*=I supplies the vertical skew
relation, and differentiating E*E identifies this operator with the
energy of the evaluation projector's first response. An arbitrary moving
orthogonal value frame contributes a term C E that cancels from the
horizontal jet. No scalar Gram condition or complex value line is used.

The actual four compact quaternionic cubic evaluators give different
operator-valued metrics: pure sectors have value Gram 3I; mixed sectors
have eigenvalues 1,1,7,7,7,7. Their normalized traced base metrics along
q=t are respectively 3/(1+t²)² I and 5/(1+t²)² I. The exact coefficient
certificate verifies all four real directions and projector identities;
it uses no beta-integral moments. These finite arithmetic results are
separate from the general Lean horizontal-jet theorem.

A second exact certificate computes the constant-section spaces of the
same evaluators. Their dimensions are 4,0,0,4. Both mixed sectors have
injective first-and-second coefficient maps, witnessed by twenty equations
with twenty-six nonzero entries each. `CompactMixedCoefficientJets`
formalizes this injectivity for the mixed (1,2) sector by calculating
coefficients of the literal six cubic substitutions. Its six checks
distinguish a source direction invisible at first order from its nonzero
second-order coefficient. This is a formal coefficient theorem; converting
raw real-chart function constancy to those coefficient equations remains
a separate bridge.

Neither finding is an unconditional field exclusion. The source's metric
identity is for scalar holomorphic kernels; it does not prescribe the
normalized trace of an operator-valued jet. Its compact measure convention
normalizes a constant coefficient section. The mixed sectors lack that
section, so this convention cannot simply be transferred to them. A global
metric scale also cancels when its volume is normalized to probability.
The next source obligation is therefore the construction's required
retained section or its actual compatible noncompact action, not an
assumed scalar metric or universal normalization. See the
[calculation and source audit](primitive-boundary-identification.md#horizontal-evaluation-jets-and-constant-sections).

Validation: full `make check` passed with 293 registered checks and 2,859
standard-axiom dependency reports. All 302 local modules are covered. The
two new modules add 13 reports and 12 examples; the separate arithmetic
certificates add 4,448 and 3,926 exact checks. Final coefficient-source
compilation took 39 seconds in Lake after replacing repeated polynomial
expansion with the proved finite coefficient algorithm. The final audit
revalidated 292 cached checks and compiled the corrected coefficient checks.
See the [verification record](../../checks/ho-evaluation-jets-verification.json).
The review counter is four of five; the next goal turn begins with the
scheduled comprehensive review. Universal H/O exclusion remains open.

## Evaluation quotient isotropy and fixed-measure reproduction

October 11, third goal turn after the five-turn review:
`EvaluationQuotientIsotropy` derives the real value action E_o U E_o*
from the same normalized evaluation and a carrier isometry preserving its
zero fiber. It proves the insertion identity, norm, surjectivity,
composition, adjoint and inverse laws, and constructs the induced group
action. No complex scalar category, finite value rank or faithful quotient
action is assumed.

`QuaternionicCompactIsotropy` calculates both compact diagonal factors
from the actual horizontal commutators and evaluates their action on the
existing real quaternionic section carrier. The origin compression is
left multiplication by the first quaternion; the second factor is invisible
there but acts on the carrier and nearby labels. Origin compression alone
therefore does not justify dropping that factor from the full construction.

`CompactEvaluationTraceBalance` obtains the necessary finite trace law
N = d integral(D) from exact adjoint reproduction and the same scalar
kernel diagonal D. In the current twenty-dimensional compact cubic carrier,
integral(D)=5 forces d=4. The two mixed six-dimensional sectors instead
have frame bound 3/2. A new exact certificate checks all four sectors,
including 1,600 integrated Gram entries and both isotropy circle actions.
Its beta-integral moments remain explicit analytic inputs, separate from
the Lean trace theorem.

Changing the measure by 2/3 repairs mixed-sector reproduction; that change
is outside this fixed-measure comparison. The full reproductive evaluator,
its maintained measure and its compatible noncompact action must still be
identified before this becomes universal H/O exclusion. See the
[calculation and scope](primitive-boundary-identification.md#evaluation-quotient-isotropy-and-the-fixed-measure-mixed-sector-test).

Validation: full `make check` passed with 291 registered checks and 2,846
standard-axiom dependency reports; four checks compiled and 287 were
revalidated from cache. All 300 local modules are covered. The three new
modules add 32 reports and 22 examples. Independent reviews checked the
evaluation quotient, both quaternionic factors and the finite trace law.
See the [verification record](../../checks/ho-evaluation-isotropy-verification.json).
The review counter is now three of five; the goal remains active.

Next: calculate the horizontal evaluation-jet metric of these same sectors
and identify its relation to the maintained measure. Preliminary exact
coefficient calculations distinguish the pure and mixed local metrics even
after the mixed measure is rescaled. This is a next calculation, not a
verified universal metric supplier.

## Radial symmetric powers and the remaining isotropy supplier

October 11, second goal turn after the five-turn review:
`CompactRadialCubicObstruction` proves that the literal scalar norm cubic
has six-point Gram energy -1400. Its genuine octonionic norm counterpart
fails on the same embedded real probes. Nonzero real endpoint gauges do
not repair this obstruction. The signed polynomial cubic on that packet
instead has positive energy 6700, so the distinction is tested explicitly.

`RadialSymmetricPowerEnergy` calculates the second-order coefficient of
the general inverse-kernel Gram test by differentiation and L'Hopital.
`QuaternionicSymmetricPowerDual` derives that test from the actual
quaternionic inverse and homogeneous degree-m coefficient, including an
arbitrary pairwise radial factor. For the correction preserving the cubic
diagonal, every m>1 has negative Gram energy at some strictly interior
radius. No invariant scalar line or radius uniform over all degrees is
assumed. The degree-one norm-weighted compact case remains covered by the
previous full-valued measure obstruction.

The source audit does not justify treating this family as all H/O
candidates. `CompactMixedIsotropyAudit` calculates a mixed-sector
coefficient of the same normalized cubic substitution: its gauged origin
value is 1-2t², whereas the pure highest coefficient is 1. This preserves
the distinction between K(0,0)=I and the whole row K(0,x)=I. The module
proves the actual two-mode substitution and normalized column, not a full
twenty-dimensional mixed-fiber reproducing kernel.

The next supplier is the full two-factor compact isotropy action on the
same real evaluation quotient, followed by its compact/noncompact
identification. Universal H/O exclusion remains open. See the
[calculation and scope](primitive-boundary-identification.md#radial-symmetric-power-family-and-mixed-isotropy-coverage).

Validation: full `make check` passed with 288 registered checks and 2,814
standard-axiom dependency reports; six checks compiled and 282 were
revalidated from cache. All 297 local modules are covered. The four new
modules add 39 reports and 31 examples, with independent review of the
kernel calculation, calculus limit and mixed-sector scope. See the
[verification record](../../checks/ho-symmetric-power-family-verification.json).
The review counter is now two of five; the goal remains active.

## Compact transport and the enlarged value-space dual test

October 11, first completed goal turn after the five-turn review:
`QuaternionicCompactRecentring` calculates the actual compact quaternionic
recentring action, retaining the multiplication order of the pairing
1+q conjugate(r). With the explicit degree-three value multiplier
rho3(d)=|d|²d and the whole origin row K(0,r)=1, continuity and transport
determine the full kernel K(q,r)=|1+q conjugate(r)|²(1+q conjugate(r)).
The previously proved reproducing-measure contradiction therefore applies
to an initially unspecified kernel with those properties. Neither the
value multiplier nor the whole origin row is silently inferred from a
cubic diagonal or K(0,0)=1.

`QuaternionicWeightedCubicEvaluation` constructs real evaluations and their
actual adjoints for this kernel. It is positive definite and has a
four-real-dimensional evaluation quotient. Its failure is exact positive
point-evaluation reproduction, despite positivity and compact covariance.
`OctonionicWeightedCubicMeasure` proves the analogous measure obstruction
with full octonionic products and sampling over all eight coordinates.

A larger value representation gives a sharper compact/noncompact test.
For F_q=Sym³([I₂ M(q)]), the four-complex-dimensional value space and
20-complex-dimensional section space pass the compact reproducing identity:
an analytic beta-integral calculation and 438 exact rational Python checks
verify all 400 entries of the integrated feature Gram matrix. This is
explicitly separate from Lean verification.
`QuaternionicSymmetricCubeDualAudit` then proves in Lean that substituting
the full quaternionic inverse (1-q conjugate(r))⁻¹ into the same symmetric
cube has a negative nine-probe Gram energy, -56778688/16581375. Thus that
noncompact partner cannot be a positive reproducing kernel. One fixed
value vector suffices for this test; no invariant scalar line is assumed.

Universal H/O exclusion remains open: the full datum must still determine
the allowed value representations, radial factors and compact/noncompact
identification. See the [calculation and scope](primitive-boundary-identification.md#compact-recentring-full-valued-positivity-and-the-enlarged-dual-test).

Validation: full `make check` passed with 284 registered checks and 2,775
standard-axiom dependency reports; six checks compiled and 278 were
revalidated from cache. All 293 local modules are covered. The four new
modules add 32 reports and 27 examples. See the
[verification record](../../checks/ho-compact-dual-kernel-verification.json).
The review counter is now one of five; the goal remains active.

## H/O goal review cadence

At the user's request, perform a fresh comprehensive Lean review after every
five completed work turns on the H/O exclusion goal. The baseline review is
October 11. Track the count in
[`ho-goal-review-state.json`](../../checks/ho-goal-review-state.json), including
automatic goal continuations; steering messages within a turn do not count
again. Rebuild the dependency/check coverage map, audit the complete supplier
chain and its hypotheses, run the registered checks, reassess the best route,
and continue. Reset the counter only after completing the review. This is a
turn-based checkpoint, not a scheduled reminder.

The baseline covers all 272 active local `Drk` modules through the root build
and registered checks. It found two alternative-route check files missing
from the default registry; both are now included without changing the main
import graph. The full check passed: 263 registered checks and 2,614
standard-axiom dependency reports. The manual review found no proof defect
in the inspected datum, return, presentation, and exclusion chains; it does
not constitute a line-by-line reproof of every dependency.

October 11, first five-turn comprehensive review:
the fresh coverage map contains 289 active local `Drk` modules, all reached
by the root build or registered checks. The review re-read the source datum,
actual return/adjoint/volume chain, generated presentations, scalar and
primitive identification, and compact cubic/H/O endpoints. No proof defect
was found in those inspected chains. Their construction-identification
premises remain explicit; neither limit uniqueness nor the Euler algebra
supplies field selection by itself.

`RealEvaluationLoopAlgebra` recovers the full value-operator kernel from
the same real evaluation and adjoint energy operators under explicit
cross-origin normalization. It also derives the common-commutant action on
values. Actual quaternionic evaluations give two noncommuting interior
loops, so this calculation retains all four value directions rather than
presupposing a complex scalar plane.

`QuaternionicWeightedCubicAudit` tests the stronger alternative
K(q,r) = |1+q conjugate(r)|² (1+q conjugate(r)). Its diagonal and normalized
overlap magnitude exactly match the cubic. Its real mixed coefficient is
three, but its imaginary coefficient is one. Despite these stronger metric
agreements and an algebraic weighted covariance law, it admits no positive
point-evaluation reproducing measure: reproduction of its origin and even
section forces the sampled labels to zero, contradicting the marker
diagonal. The integral retains full quaternionic multiplication.

The next route is to derive the allowable kernel/section class from the
same full compact transport and reproduction construction, then apply these
finite measure obstructions. No classification of all H/O candidates is
claimed. See the [review record](../../checks/ho-comprehensive-review-2026-10-11-cycle1.json)
and [calculation details](primitive-boundary-identification.md#evaluation-adjoint-loops-and-the-weighted-cubic-reproduction-test).

Validation: full `make check` passed with 280 registered checks and 2,743
standard-axiom dependency reports; four checks compiled and 276 were
revalidated from cache. The two new modules add 20 reports and 16 examples.
All 19 checker unit tests and eight incremental integration tests passed.
The completed fifth-turn review resets the review counter to zero; the
H/O exclusion goal remains active.

October 11, mixed kernel phase and the spatial complex structure:
`ActualGeneratorComplexStructureAudit` calculates that the actual return Q
does not descend through the produced marker jet to any real-linear scalar
action. Q²=-I still holds; the relative phase comparison, which acts by i
on the produced plane, is a different operator. This rules out substituting
the generated Euler algebra for the evaluator's spatial complex structure.

`KernelMixedJetGauge` calculates the mixed logarithmic jet of both actual
signed kernels as p times the complete Hermitian overlap. Arbitrary
nonvanishing endpoint amplitude and phase gauges cancel. Real-linear
transport preserving this jet respects the spatial complex structure;
scalar conjugation reverses the imaginary part. The generic real-base jet
and pullback definitions do not assume a complex structure on their labels.

`QuaternionicRadialGaugeAudit` proves that the radial reweighting of the
quaternionic tautological kernel has a cubic diagonal but retains a
degree-one normalized overlap and mixed coefficient one, compared with
three for the maintained cubic on its complex slice. The preceding
analytical reproducing-measure calculation is not formalized by this module.

`MixedPhaseIsotropyObstruction` uses the existing genuine H/O roots on one
mixed pair. Their squares fix one direction and negate the other, forcing
a scalar mixed response with ordinary-or-conjugating transport to vanish.
This reduces the remaining target to the same nonzero mixed phase and its
transport, without demanding a whole cubic restriction or a primitive line.
Those construction identifications remain explicit. Universal H/O exclusion
is still open. See the [calculation and scope](primitive-boundary-identification.md#mixed-kernel-phase-endpoint-gauges-and-the-two-complex-structures).

Validation: full `make check` passed with 278 registered checks and 2,723
standard-axiom dependency reports; six checks compiled and 272 were reused.
The four modules add 32 reports and 25 examples, with independent review.
See the [verification record](../../checks/ho-mixed-phase-verification.json).
This was completed goal turn four since baseline, immediately before the
comprehensive review recorded above.

October 11, compact transport and maintained reproducing measure:
`QuaternionicCompactTransportAudit` tests the positive comparison kernel
with a genuine quaternionic-unitary homogeneous rotation. Its affine action
q ↦ (1+2q)/(2−q) changes the normalized evaluation overlap from 64/125 to
30976/53125. No single real Hilbert isometry transports the two evaluation
fibers, even with arbitrary nonzero real value gauges.

`QuaternionicCubicMeasureObstruction` excludes any positive point-evaluation
reproducing measure for that same real kernel. Exact reproduction at
0 and ±1/2 forces the measure onto the zero label, contradicting the
125/64 marker diagonal. `not_fixed_measure_reproduces` connects this
directly to the existing `FixedMeasure.ReproducesWith` interface for the
complex coercion of this real kernel. It does not take real parts of an
arbitrary quaternion-valued reproduction identity.

`QuaternionicValuedMeasureObstruction` separately proves the corresponding
failure for the full quaternion-valued alternative. Its integral retains
quaternionic multiplication; real parts are taken only after simplifying
the actual origin row. The contradiction returns to the quaternionic
marker diagonal. Thus this extension is tested without an invalid
replacement of its reproduction law by scalar convolution.

`QuaternionicHarmonicMomentObstruction` supplies a broader finite algebra
certificate with explicit scalar harmonic/moment premises. Even allowing
radial mixing, positivity and the cubic diagonal conflict with those
reproduction equations: the surviving block has return defect −3/16.
The decomposition and measure moments still require their own suppliers.

These results exclude the tested alternative using more of the same joint
structure. Universal H/O exclusion remains open. The next identification
is the maintained evaluator's compact-line law or equivalent phase/contrast
compatibility; the source currently derives it after selecting a positive
holomorphic representation.

Validation: full `make check` passed with 274 registered check files and
2,691 standard-axiom dependency reports. The four modules add 20 reports
and 24 examples; all source/check pairs received independent review. See
the [verification record](../../checks/ho-compact-measure-verification.json).
The review cadence now stands at three completed goal turns since baseline.

October 11, local coefficient and compact-line transport:
`QuaternionicKernelJetPositivity` derives a2 ≤ 0 from the seven actual real
Gram readouts with quadratic pairing coefficient a2 and o(t⁴) errors. This
is fourth order along the shrinking spatial probes. The same obstruction
can now consume pointwise scalar limits of finite section Gram evaluations;
no spatial derivative or Hilbert-vector limit is required.

`QuaternionicLineRestriction` propagates the commuting-line comparison,
or just its local quadratic coefficient, through calculated quaternionic
right-unit transports. Thus positivity, that actual pairing invariance,
and a positive compact-line coefficient cannot coexist. The line comparison
and same-kernel transport remain construction obligations.

Two calculated controls isolate those obligations. The positive ordered
cubic in `QuaternionicOrderedCubic` fails transport of even two complete
evaluation fibers in the same real Hilbert metric. Its normalized overlaps
are 4913/15625 and 8177/15625. Conversely,
`QuaternionicCubicMetricAudit` has positivity, the cubic diagonal, real
first-jet agreement, and right-unit covariance, but differs from the
compact-line cubic by 3/8. It is a component diagnostic, not a full datum
countermodel. Diagonal normalization is not the complete geometric metric.

The best next supplier is the maintained compact-line mixed fourth-order
response from the joint reproductive rule, before a global complex kernel
is selected. Universal H/O exclusion remains open. See the
[calculation and scope](primitive-boundary-identification.md#local-coefficient-compact-line-comparison-and-full-transport).
Validation: full `make check` passed with 270 registered files and 2,671
standard-axiom dependency reports. The four modules add 34 reports and
29 examples, with independent review. See the
[verification record](../../checks/ho-line-jet-transport-verification.json).

October 11, full-coefficient evaluation and cubic positivity:
`QuaternionicEvaluationPair` calculates the real adjoint of
E_q(a,b)=a+qb. Its contraction is left multiplication by 1+q conjugate(r),
its value quotient has real dimension four, and the genuine inverter root
transports the complete evaluation naturally. The finite Gram identity is
a squared norm for arbitrary quaternionic coefficients. This is a valid
degree-one contraction, not a full reproductive candidate.

`QuaternionicCubicPositivity` then tests the literal full-quaternionic
pointwise cubic extension of the existing compact formula. Seven interior
labels give Gram energy -9/4, excluding a positive Hilbert-space realization
of those pairings. `OctonionicCubicPositivity` transfers the same obstruction
through the verified Fano quaternion subalgebra. Checks also give a negative
inverse-cubic quaternionic energy, while the existing complex cubic gives
+3/4 on the same real labels. The failure is in the full-coefficient power,
not in the degree-one adjoint or its real metric.

This closes these literal extensions. Universal H/O exclusion still requires
deriving the necessary coefficient law from the joint reproductive datum.
The source supplies the explicit signed cubic after selecting its complex
representation; it does not yet derive a field-neutral rank-two evaluation
quotient. The next target is to derive the local nonlinear coefficient law
with the same metric, measure, determinant and return, rather than imposing
the whole cubic as an identification hypothesis.

See the [calculation and scope](primitive-boundary-identification.md#full-coefficient-cubic-positivity-test)
and [verification record](../../checks/ho-cubic-positivity-verification.json).
Validation: the full check passed with 266 registered files and 2,637
standard-axiom dependency reports; the three modules add 23 public reports
and 18 examples, with independent review.

October 11, finite cancellation and off-diagonal evaluation metrics:
`EvaluationFiberFiniteContent` derives full zero-fiber transport from two
finite residual cancellations per generating label. `TwoEvaluationFiberMetric`
needs only two transported evaluation fibers to preserve their normalized
kernel overlap. `CanonicalKernelPairMetric` calculates unequal readings for
the genuine H/O root probes on both canonical signed branches, at every
positive degree. `EvaluationFiberPhaseVariation` supplies the alternative
local derivative obstruction. These four modules add 16 public theorem
reports and 23 examples, with independent review.

The fresh review also checked the full quaternionic pairing at those probes:
both squared norms equal 17/16. The complex chart has a different second
reading. Thus real metric agreement alone does not identify the maintained
kernel. The best next calculation is the candidate's own finite evaluation
and adjoint at these probes, retaining every scalar coefficient and the
same determinant/return constraints. Derive the two readings or the
preserved real two-dimensional evaluation quotient; do not assume either.
Universal H/O exclusion remains open.

See the [calculation and scope](primitive-boundary-identification.md#finite-cancellation-and-off-diagonal-evaluation-metrics),
[baseline review](../../checks/ho-comprehensive-review-2026-10-11.json), and
[verification record](../../checks/finite-evaluation-metric-verification.json).

October 11, exact scalar transport from evaluation fibers:
`EvaluationNullspaceTransport` derives local evaluation-energy covariance
from the same real metric and evaluation nullspaces. `KernelFiberExactTransport`
calculates coherent weights and cancels them at a fixed normalized origin,
giving literal kernel return. `ConnectedEvaluationFiberTransport` transfers
this to continuous real transport on the whole RKHS, without an invariant
finite section space.

`NormalizedEvaluationFiberTransport` strengthens the fixed-origin route:
one real O(2) scalar action is derived for every evaluation, even when the
kernel has no nonreal values. `EvaluationFiberInverterObstruction` then
needs only one real isometry: applying it twice restores complex orientation,
whereas the genuine H/O root squares conjugate the actual compact reference
kernel. This excludes those extensions without a phase multiplier, a lift
group law, a continuous lift, or an invariant ten-dimensional carrier.
The same scalar RKHS, its literal compact restriction and the transport of
its complete evaluation fibers remain explicit identification obligations.
Universal H/O exclusion remains open.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 257 registered
checks and 2,588 standard-axiom dependency reports. The five modules add
25 public theorem reports and 19 examples; independent review passed.
See the [calculation and scope](primitive-boundary-identification.md#exact-kernel-transport-from-evaluation-fibers)
and [verification record](../../checks/evaluation-fiber-transport-verification.json).

October 11, scalar rigidity and the same-return adjoint certificate:
`KernelEvaluationCommutant` derives the real commutant of the complete local
evaluation-adjoint family on a normalized scalar complex RKHS. The compact
cubic instance uses its actual ten coefficients and kernel-derived metric.
Normalizing that family forces a uniform complex or conjugate category;
connected transport from the identity forces complex linearity, without an
invariant finite slice. `CompactCubicWeightedQuarter` calculates the
prescribed determinant-normalized input multiplier and excludes every
constant nonzero twist under complex inverse conjugacy. The quaternionic
connection and an explicit product-preserving octonionic inverter path
supply concrete connected symmetry tests.

`ActualEvaluationEnergyTransport` ties the same actual shared return to
its full RKHS local energy covariance, with multiplier exactly one, forward
and backward. Its joint certificate retains skew adjointness, unitarity,
the tangent quadratic, determinant one, and literal kernel return. The
ball label bijection is derived. These are results for the constructed
action; identifying the same scalar evaluation family and its transport
for required H/O symmetries remains open. The Hamiltonian is distinct from
local evaluation energy, and the full section representation is not assigned
the tangent quadratic.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 252 registered
checks and 2,563 standard-axiom dependency reports. The eleven modules add
71 public theorem reports and 63 examples; independent review passed.
See the [calculation and scope](primitive-boundary-identification.md#scalar-rigidity-from-the-same-evaluation-adjoint-family)
and [verification record](../../checks/evaluation-scalar-transport-verification.json).

October 11, evaluation quotients and real adjoint covariance:
`CompactCubicEvaluationFiber` derives rank-two real value quotients from the
full ten-dimensional compact section carrier, constructs the actual cubic
overlap through equal evaluation nullspaces, and proves uniqueness even
among real-linear transitions. `ReproductiveAdjointCovariance` derives
quotient transport from local evaluation-Gram covariance over real Hilbert
spaces. Differentiating fixed-evaluation covariance gives stationarity;
skew-adjointness then gives commutation and nullspace preservation. This
self-adjoint local Gram operator is distinct from the associated Hamiltonian.
Determinant return, adjoint cancellation and exact unweighted kernel return
remain requirements of the same joint construction. The H/O compact-base
identification and universal exclusion are still open.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 241 registered
checks and 2,492 standard-axiom dependency reports. The additions have
20 reports and 14 examples, with independent review. See
[calculation and scope](primitive-boundary-identification.md#evaluation-quotients-and-adjoint-compatibility)
and [verification record](../../checks/evaluation-adjoint-verification.json).

October 11, compact-overlap obstruction from one actual section:
`QuaternionicCircleContraction` calculates the contraction of the existing
complex circle in the actual unit quaternions. `CubicTransitionNoExtension`
uses exponential-covering homotopy lifting to rule out every nonzero integer
scalar weight on that circle. `OctonionicCircleContraction` transports the
same obstruction through the existing nonzero Fano slice.
`CompactCubicOverlapObstruction` identifies the actual origin kernel section
with the homogeneous cubic Z0^3 and excludes a continuous invertible real
rank-two overlap transition carrying its coefficients. It requires no
character, unitary, or complex-linearity premise. Deriving this same
compact-base transition from the full reproductive datum remains open;
the result does not exclude larger fibers or frame-space bundles.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 239 registered
checks and 2,472 standard-axiom dependency reports. These four modules add
25 reports and 23 examples. See the
[one-section obstruction and scope](primitive-boundary-identification.md#elementary-compact-overlap-obstruction-from-one-actual-section)
and [verification record](../../checks/compact-cubic-overlap-verification.json).

October 11, kernel-derived connection and relative scalar identification:
`KernelPhaseConnection` derives the local phase coefficient from real
directional derivatives of the actual kernel, then identifies its actual
marker value with the nonzero normalized-triple phase derivative.
`ActualRelativeScalarReadout` proves that the same actual phase-relative
comparison acts as exp(it) on the entire produced radial/phase plane and on
its raw jet readout. Its relative quarter is scalar i through the existing
jet bijection. This is distinguished from the one-step return.
`KernelTripleTransportReconstruction` recovers exact or conjugating scalar
kernel transport from the full anchored triple observable in the normalized
origin gauge. Preservation of that observable by required H/O transports,
and compact-base descent of the same kernel bundle, remain open suppliers.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 235 registered
checks and 2,447 standard-axiom dependency reports; the three additions have
21 theorem reports and 20 examples. No new axioms or `sorry`. See the
[calculation and scope](primitive-boundary-identification.md#kernel-derived-connection-and-the-actual-relative-scalar-action)
and [verification record](../../checks/kernel-connection-descent-verification.json).

October 11, full-group phase tests and the compact-dual document review:
the calculated H/O inverter roots now test a normalized three-section
observable, for which endpoint line weights cancel. The actual renewed
construction supplies nonzero imaginary derivatives on both signed branches.
`PrimitivePhaseExtensionObstruction` reduces the remaining scalar comparison
to one identified phase curve. `GeneratedScalarTransportSquare` proves that
transport on the same real Euler-generated scalar algebra squares to the
identity, while keeping preservation of that same algebra explicit.
`CompactCubicQuaternionicObstruction` separately treats the full unweighted
ten-dimensional quarter input, including conjugate-linear j transport.

The supplied compact-dual frame-metric document suggests a global obstruction:
its O(3) kernel line has an odd-degree restriction to a projective line,
which cannot extend as a real rank-two bundle over either H/O compact base.
`CompactKernelChartTransition` now calculates the cubic overlap multiplier
for every section of the actual full compact carrier.
`ActualKernelChernJet` identifies the explicit local connection coefficient
with the actual normalized-triple phase derivative. These do not formalize
characteristic classes or derive compact-base descent for every candidate.
The ten-dimensional SU(2) return is distinct from the phase-changing input;
the full kernel-line lift also carries scalar factors that must be retained.
See the [document review and remaining supplier](primitive-boundary-identification.md#review-of-the-compact-dual-frame-metric-document).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 232 registered
checks and 2,426 standard-axiom dependency reports. The document-driven
additions contribute 14 public theorem reports and 12 examples, following
69 reports and 50 examples for the full-group phase tests. Source checksum
verification, independent review and existing diagnostics passed. See the
[verification record](../../checks/compact-kernel-bundle-review-verification.json).

October 11, the full-datum scalar transport audit:
`CompactKernelTransportNormalization` derives exact scalar transport from a
prescribed complex-line multiplier law at a fixed normalized base. All pair
multipliers must be one, so arbitrary complex weights cannot compensate the
compact conjugation defect. `CompactCubicSemilinearTransport` separately
calculates a conjugate-linear inverter on the entire ten-dimensional cubic
carrier. `ActualReproductiveConjugation` verifies its coordinate/fiber
conjugation convention throughout the actual two-sign whole-state action,
admitted domain, recursive history, finite presentations, and decoded phase.

The manuscript requires exactness after prescribed identifications and does
not yet derive the compact cubic restriction for every candidate. The new
results distinguish ordinary complex multipliers from scalar conjugation;
they do not establish universal H/O exclusion. See the
[full-datum audit](primitive-boundary-identification.md#deriving-scalar-transport-from-the-full-datum-normalization-and-conjugation).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 222 registered
checks and 2,343 standard-axiom dependency reports (5 compiled, 217 cached).
The additions contain 31 public theorems and 21 examples; no new axioms or
`sorry` were introduced. Publication checksums and all existing diagnostics
passed, as did independent review of the claims and transport categories.
See the [verification record](../../checks/full-datum-kernel-transport-verification.json)
and [audit log](../../checks/full-datum-kernel-transport-make-check.log).

October 10, compact presentation identification and direct H/O extension tests:
`CompactCubicKernelLift` constructs the full ten-dimensional section action
from exact symmetries of the same compact scalar kernel. Ten interior probe
destinations identify the quarter action; no finite matrix or RKHS lift is
supplied separately. `CompactCubicPhaseIdentification` derives full spanning
for one actual packet and its produced content, identifies the outputs of
the same realized presentation family, and reduces operator identification
to ten explicit action comparisons. A quaternionic group representation
passing those tests contradicts its own inversion relation.

`QuaternionicCompactPhaseAudit` and `OctonionicCompactPhaseAudit` calculate
real metric/bracket symmetries that invert the actual quarter on explicit
complex slices. They conjugate the literal compact scalar kernel, yielding
the exact interior defect 47i/32. Thus no scalar kernel extending this
compact restriction can be exactly invariant under those symmetries.
This is a direct nonexistence theorem for the specified extensions. To turn
it into universal H/O exclusion, the same compact restriction and exact
scalar transport still need to be derived for every candidate from the
full datum. See the [identification calculation](primitive-boundary-identification.md#identifying-the-compact-phase-action-from-presentations)
and [extension tests](primitive-boundary-identification.md#direct-compact-kernel-extension-tests-for-h-and-o).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 219 registered
checks and 2,312 standard-axiom dependency reports. The additions contain
46 public theorems and 25 examples, without new axioms or `sorry`.
All 442 previously frozen files outside the two registration edits remained
unchanged. Publication checksums and existing diagnostics passed; independent
reviews checked the transport identification and extension scope. See the
[verification record](../../checks/compact-phase-identification-verification.json)
and [audit log](../../checks/compact-phase-identification-make-check.log).

October 10, the full compact cubic section obstruction:
`CompactCubicSections` derives the complete ten-dimensional compact
section carrier from the literal cubic kernel. An exact rational
interpolation certificate shows that ten interior kernel sections already
span every cubic monomial. The span of all compact sections, including
the existing `GlobalReturnSuccessor.sectionSpan true`, is this same space.

`CompactCubicTransport` identifies the full-carrier operator and its
inverse with the existing actual quarter-input `sectionTransport`.
Their intrinsic traces are 2-2i and 2+2i. Consequently no complex-linear
automorphism of the full compact section carrier can conjugate that input
to its inverse. `no_actual_sectionTransport_inverter` exposes the result
directly on the existing constructor's section carrier and action.
Its dimension and invariance are calculated, not supplied as premises.

This establishes the previously algebraic compact alternative without
selecting a first-jet subspace or assuming a two-dimensional RKHS. It
concerns the actual unweighted quarter-phase input; identification with a
candidate's required phase symmetry remains a separate construction task.
See the [full compact obstruction](primitive-boundary-identification.md#full-compact-cubic-section-obstruction).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 215 registered
check files and 2,266 standard-axiom dependency reports (4 compiled, 211
cached). The additions contain 24 theorems and 13 examples. All 446 frozen
source/check/config files remained unchanged; independent review,
publication checksums and existing diagnostics passed. See the
[verification record](../../checks/compact-cubic-verification.json)
and [audit log](../../checks/compact-cubic-make-check.log).

October 10, actual phase input limits and the section carrier:
`ActualPhaseInputContinuity` proves joint continuity of the whole-state
`phaseCurve`, convergence for varying states and phase parameters, and
uniqueness for that same input sequence. Identifying an independently
specified candidate symmetry with these inputs remains an explicit task.

`KernelSectionCarrierAudit` proves that three actual degree-three sections
with labels 0, e0/2, e1/2 are linearly independent even on the unit ball.
Their exact Gram determinants are 3721/4096 (compact) and 1369/729
(noncompact). Thus the two-coordinate label space cannot be used to declare
the full section span two-dimensional. Restricting a candidate RKHS lift
requires a genuinely invariant finite carrier, such as a proved first-jet
sector. See the [carrier calculation and compact alternative](primitive-boundary-identification.md#phase-input-limits-and-the-section-carrier).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 213 registered
check files and 2,242 standard-axiom dependency reports (4 compiled, 209
cached). The additions contain 9 theorems and 7 examples. All 442 frozen
source/check/config files remained unchanged; independent review,
publication checksums and existing diagnostics passed. See the
[verification record](../../checks/phase-input-carrier-verification.json)
and [audit log](../../checks/phase-input-carrier-make-check.log).

October 10, rigidity of the actual phase input:
`ActualPhaseInputRigidity` proves that the full-state orbit map of the actual
U(2) transport group is injective at every valid carried frame. Fixing the
coordinate anchor and multiplying its phase by zeta uniquely determines
`axisEmbedding zeta`. Equivalently, mapping the complete axial packet to its
specified phase-advanced packet is exactly that matrix identity.

The quarter-input specialization excludes an actual finite unitary inverting
pair once its action on that whole packet is identified. This formally
connects phase tracking and transport uniqueness to the existing determinant
obstruction. It does not infer the candidate input action from `Realizes`,
nor identify an arbitrary RKHS unitary with an element of this finite group.
See the [input-rigidity boundary](primitive-boundary-identification.md#actual-phase-input-rigidity).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 211
registered check files and 2,233 standard-axiom dependency reports
(3 compiled, 208 cached). The additions contain 4 theorems and 4 examples.
All 438 frozen source/check/config files remained unchanged; independent
review, publication checksums and existing diagnostics passed. See the
[verification record](../../checks/actual-phase-input-rigidity-verification.json)
and [audit log](../../checks/actual-phase-input-rigidity-make-check.log).

October 10, transported presentation limits and the four-marker comparison:
`KernelAutomorphismPresentationLimits` calculates that coefficient-preserving
reindexing by the SAME kernel automorphism is exactly its canonical RKHS
lift on each finite expansion. Norm convergence therefore passes to that
lift, including composed transports and pairs of markers.

`PresentationMultiplierIdentification` wires `StableAt` and `Realizes`
directly into the four scalar limits. Its actual-marker specialization
supplies the finite product equation from `finite_readout_ratio`; only the
four evaluated comparisons with the candidate stages remain explicit.
Varying finite transports also have the required scalar limit when their
evaluated values agree with the fixed candidate transport on the same
approximating sequences.

Status: same-label section transport is now identified directly. The
remaining H/O calculation is the scalar readout of the SAME transported
event pairs. The actual finite ratio concerns the constructed full-state
transport; it is not yet a law for every kernel automorphism. Continuity
on decoded label pairs does not assert continuity of spatial differentiation
on pointwise-convergent raw sections. See the
[transported-limit boundary](primitive-boundary-identification.md#transported-presentation-limits-and-the-four-marker-comparison).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 210
registered check files and 2,229 standard-axiom dependency reports
(1 compiled, 209 cached in the final frozen run). The additions contain
10 theorems and 10 examples. All 436 frozen source/check/config files
remained unchanged; independent review, publication checksums and existing
diagnostics passed. See the
[verification record](../../checks/presentation-multiplier-identification-verification.json)
and [audit log](../../checks/presentation-multiplier-identification-make-check.log).

October 10, phase-connection identification and a finite conjugator test:
`PhaseConnectionIdentification` transfers the calculated quarter response to
two candidate output limits using the same scalar decoder. For the actual
generated presentation family, `realized_quarter_phase` supplies this weight
and nonvanishing without additional comparison hypotheses. For a different
family, the two evaluated phase comparisons and identification of the same
candidate output transport remain explicit.

`FinitePhaseOrbitObstruction` needs only four scalar observations. Quarter
weights at x and Uj Ui x, inversion conjugacy, nonzero readouts at x and Uj x,
and equality of the j-ratio at x and Ui x give the contradiction. The actual
construction supplies this local ratio for all finite generated expansions.
A separate lemma passes the cross-product comparison through scalar limits.
No global character or determinant of an RKHS operator is required.

`ScalarQuarterWeightAudit` proves why quarter transfer alone is insufficient:
D(z)=z0 has global weight i under diag(i,-i), whose determinant is one. The
quaternionic j-action does not descend through D. On an entire eight-point
orbit all scalar observations have modulus one, while the two j-ratios are
+1 and -1. This audits a proposed implication, not the full reproductive datum.

Status: the remaining H/O identification is the SAME candidate j-transport
on the two observed marker pairs. See the
[finite target](primitive-boundary-identification.md#phase-connection-identification-and-a-finite-conjugator-test).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 208
registered check files and 2,219 standard-axiom dependency reports
(5 compiled, 203 cached). The additions contain 18 theorems,
1 definition and 12 examples. All 432 frozen source/check/config files
remained unchanged; independent reviews, publication checksums and existing
diagnostics passed. See the
[verification record](../../checks/phase-connection-identification-verification.json)
and [audit log](../../checks/phase-connection-identification-make-check.log).

October 10, canonical RKHS lifts and cross-type scalar identification:
`KernelAutomorphismLift` constructs the unique complex unitary from a bijective
symmetry of the SAME scalar kernel, with no finite-dimensional chart. Its
finite-expansion, composition, inverse, and quaternionic-conjugacy laws are
proved on the full RKHS.

`PresentationScalarIdentification` identifies the actual produced phase with
a candidate scalar readout on a different output type from a calculated
finite-stage comparison. The actual finite phase is evaluated before taking
limits; only candidate scalar continuity is needed. `CandidateEventPhase`
now proves that continuity for its constructed determinant on decoded event
pairs, deriving finite dimension from the real chart equivalence.

`QuaternionicKernelLiftAudit` verifies that genuine balanced quaternionic
matrices preserve the literal signed kernels and the actual decoded phase,
with determinant one. This distinguishes a kernel lift from the actual
weight-i input phase. Checks include fixed-anchor 3-by-3 transports and a
quaternionic eight-label RKHS representation.

Status: these constructions do not yet identify H/O full transports with the
SAME carried phase character. `Realizes` transfers calculated scalar stage
identities; it does not supply them or a finite determinant for an RKHS
unitary. See the [proof boundary](primitive-boundary-identification.md#rkhs-automorphism-lifts-and-candidate-scalar-limits).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 205 registered
check files and 2,201 standard-axiom dependency reports (6 compiled,
199 cached). The additions comprise 24 theorems, 3 definitions and 14
examples, including one continuity theorem in the existing candidate module.
All 426 frozen source/check/config files remained unchanged through the full
audit. Publication checksums and existing diagnostics passed. See the
[verification record](../../checks/kernel-lift-phase-identification-verification.json)
and [audit log](../../checks/kernel-lift-phase-identification-make-check.log).

October 10, constructed phase factorization and kernel-derived real lifts:
`ProducedPhaseFactorization` constructs the observation from the retained
half-anchor section and its literal produced section. Its decoder reads both
spatial labels and their signed cross determinant; no phase coordinate is
copied. The actual, finite-stage and same-generated-family Realizes identities
prove D = d composed with observation. The same unitary transports BOTH
sections. Two actual admitted states with the same produced marker and
opposite phases prove that an output-marker-only decoder cannot suffice.

`RealKernelTransportLift` starts with a REAL-linear equivalence on any finite
complex chart. Local preservation of the same complex scalar kernel recovers
the full Hermitian pairing, forces complex linearity, and constructs the
unique complex-unitary matrix from coordinate probes. For a candidate carrier,
a supplied real chart equivalence identifying its scalar kernel constructs
the real lift by conjugation; no complex-unitary lift is assumed.

`CandidateEventPhase` connects these constructions using the SAME candidate
chart for both decoded event labels, their inverse-chart determinant readout,
and the unique kernel-derived matrix. The theorem supplies their simultaneous
covariance and calculated determinant multiplier. The actual event decoder
remains a nonlinear readout of whole states.

`ScalarRelationPullback` proves target inversion conjugacy transfers to a
factored scalar readout without injectivity of the identification. Together
with global multipliers and a nonzero readout, it yields a squared multiplier
of one and excludes the quarter weight i. The diagnostic three-cycle quotient
shows why source matrix equality cannot be inferred from image equality.

Status: actual phase factorization is proved; candidate lifts are constructed
conditional on the real chart and literal kernel identification. Those chart
hypotheses are NOT proved for arbitrary H/O realizations. Neither output
uniqueness nor the absence of an abstract-interface supplier proves them or
their impossibility. See the [construction and source audit](primitive-boundary-identification.md#constructed-phase-factorization-and-kernel-derived-real-lifts).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 202 registered
check files and 2,177 standard-axiom dependency reports (6 compiled,
196 cached). These four modules add 26 theorems, 7 definitions,
1 abbreviation and 18 examples. All 420 frozen source/check/config hashes
remained unchanged. Independent review, publication checksums, and existing
diagnostics passed. See the [verification record](../../checks/candidate-lift-factorization-verification.json)
and [audit log](../../checks/candidate-lift-factorization-make-check.log).

October 10, actual phase fibers and the quaternionic extension obstruction:
`ProducedPhaseFiberTransport` discharges scalar-fiber preservation for the
ACTUAL complex-unitary input transports. Equal decoded phases remain equal,
and unequal phases remain unequal, because the evaluated determinant
multiplier is nonzero. The law holds for every allowed exact finite
expansion, at arbitrary recursive event depths, and for any proposal
realizing the SAME generated presentations. Thus the source construction's
scalar-fiber calculation is no longer an outstanding hypothesis.

`QuaternionicDeterminantExtension` proves a stronger finite obstruction:
only two actual input transports Ui and Uj are needed. If
Uj Ui Uj^{-1} = Ui^{-1}, their determinant character gives det(Ui)^2 = 1.
If Ui agrees with the actual quarter-phase decoded response on just one
admitted state, the nonzero readout instead gives det(Ui) = i. This is a
contradiction. Global quaternionic lifts into the actual complex input group
are consequently excluded even under agreement of just that one scalar
orbit value; equality of entire states or matrices is unnecessary.

The outstanding candidate identification is that the full datum requires
these SAME input transports and scalar weight for H, or the corresponding
readout descent for the genuine O boundary symmetries. The determinant law
on U(2) does not construct those candidate lifts. Also, decodedPhase is a
function on nonlinear states, not automatically the real-linear D in
ScalarDecoderDescent; the direct determinant proof avoids that type mismatch.
Phase-fiber preservation does not assert primitive-covector fixedness.
See the [calculation](primitive-boundary-identification.md#actual-phase-fibers-and-the-quaternionic-extension-obstruction).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 198 registered
check files and 2,151 standard-axiom dependency reports (4 compiled,
194 cached). These two modules add 15 theorems, 1 definition and 8
examples. All 412 frozen source/check/config hashes remained unchanged.
Independent review, publication checksums, and existing diagnostics passed.
See the [verification record](../../checks/phase-fiber-transport-verification.json)
and [audit log](../../checks/phase-fiber-transport-make-check.log).

October 10, full spatial decoder and scalar-fiber descent:
`DecodedPresentationTransport` calculates that the decoded limit family's
range is exactly range(F). A unitary F gives coverage of the same complex
chart for a supplied all-label family. Finite nonzero-radius coordinate
probes span that complex chart; axial probes yield only the line C(Fu).
The Realizes wrapper identifies entire limit sections before decoding.
Neither derivative continuity nor all-chart RKHS admission is inferred.

`ScalarDecoderDescent` derives a UNIQUE scalar representation from a full
real-linear transport representation and preservation of the scalar decoder's
fibers. One nonzero quarter-phase orbit supplies scalar surjectivity, so no
additional scalar coverage or character premise is needed. The actual-source
wrapper computes the orbit weight from decodedPhase, while a presentation
wrapper transfers calculated equalities of transported scalar readouts to
the required fiber preservation. These equalities are a construction
obligation, stronger than full-vector covariance.

`QuaternionicDecodedCarrier` checks the domain distinction: on C2 the existing
phase-one companion J anticommutes with uniform iI and squares to -I. It
preserves the real metric and its label is fully decodable, but conjugates
the same scalar kernel. This differs from exact scalar preservation on
explicit interior probes. Its uniform iI is not the anchor-fixing input
circle diag(1,i), and this J moves the anchor. It is a carrier diagnostic,
not a full DRK realization or a lift of that same anchor stabilizer.

The full spatial decoder is vector-valued; ratio_on_actual_circle concerns
the scalar decodedPhase. The missing link is descent of this same scalar
readout under every required candidate transport. Reindexing finite
presentations and unique limits do not alone establish that descent. The
quaternionic result does not automatically extend to octonions, whose genuine
boundary automorphisms still require their own same-readout identification.
See the [calculation](primitive-boundary-identification.md#full-spatial-decoding-and-scalar-fiber-descent).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 196 registered
check files and 2,136 standard-axiom dependency reports (5 compiled,
191 cached). These three modules add 21 theorems, 1 definition and 11
examples. All 408 frozen source/check/config hashes remained unchanged.
Independent review, publication checksums, and existing diagnostics passed.
See the [verification record](../../checks/scalar-decoder-descent-verification.json)
and [audit log](../../checks/scalar-decoder-descent-make-check.log).

October 10, contact identification from evaluated presentations:
`PresentationContactTransport` transfers an eventual evaluated readout identity
through `Analytic.Realizes` to obtain A(Phi x) = Phi(U x). It uses the same
proposal, presentations, filter, source family, and continuous readout. Actual
inverse transports preserve the represented range, but do not enlarge it.
`PresentationContactCoverage` derives coverage from calculated actual readouts
of finitely many probes giving the candidate coordinate basis. Its
`no_contact_model_of_realized_stages` supplies coverage and intertwining to
`ContactScalarPullback` without separate hcover or hlift premises. The
readout's identification with a real-linear Phi, the scalar bracket pullback,
source energy invariance, nonzero energy, and those evaluated-stage identities
remain explicit construction obligations.

`ActualJetHorizontalAudit` evaluates the suggested Phi supplier: the literal
marker's scalar directional jet is ZERO on the entire horizontal distribution,
including every z times the entering anchor. Every real-linear postcomposition
is likewise zero there and cannot cover a nontrivial candidate horizontal
carrier. The complete coordinate-derivative decoder still recovers the
nonzero produced marker label. These are different readouts; the latter does
not turn the former into a horizontal covering map.

This adds a presentation-based sufficient route to the H/O obstruction, not
an unconditional H/O exclusion. Existing complex-unitary presentation
reindexing does not supply lifts of all candidate real boundary symmetries.
See the [calculation](primitive-boundary-identification.md#evaluated-presentations-coverage-and-the-directional-jet).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 193 registered
check files and 2,115 standard-axiom dependency reports (5 compiled,
188 cached). The three modules add 14 theorems and 9 examples. All 402
frozen source/check/config hashes remained unchanged. Independent review,
publication checksums, and existing diagnostics passed. See the
[verification record](../../checks/presentation-contact-verification.json)
and [audit log](../../checks/presentation-contact-make-check.log).

October 10, contact pullback and full symmetry lifting:
`ActualLeviPhaseEnergy` evaluates the actual scalar covector on its horizontal
Levi bracket: scalarReadout_s(Levi_q(X,Y)) = -8 Im(overlap Y X). The entering
pair has value -8. In real-linear horizontal coordinates z mapped to
z times s.direction, the SAME readout is the bilinear form
omega(z,w) = -8 Im(conj(z) w). The corresponding marker logarithmic phase
energies are -2 on CH2 and -6/5 on CP2. Whole-state unitary transport preserves
this source energy with its produced boundary point and horizontal vectors.

`ContactScalarPullback` proves that an energy pullback and lifted
readout-preserving source symmetries transfer scalar invariance to the image
of Phi. Surjectivity upgrades this to all candidate horizontal pairs and
derives contraction fixedness. A nonzero source value already supplies
candidate nonzero contraction without coverage. The final no-line obstruction
uses a covered pullback and lifts of every required candidate symmetry, not
an assumed vertical J-intertwining equation.

`QuaternionicContactPullback` calculates a nonzero contact-energy pullback
that matches the actual source's exact factor -8 and preserves its real
horizontal metric. This standard complex slice is not surjective. A genuine
quaternionic boundary rotation sends i to -k outside the slice, so it has no
lift through that Phi even as an arbitrary source function. The fixed scalar
energy changes from 1 to 0 under this rotation. This local diagnostic shows
why contact pullback alone cannot supply the required coverage and lifts;
it is not a full DRK counterexample or a universal H/O exclusion.

The goal remains to exclude H/O directly from the full datum. A covered
contact model of the already constructed complex boundary is a sufficient
route only if its modeling and full-symmetry lifting requirements follow
from that same datum. Their necessity has not been supplied merely by calling
the candidate a boundary limit. See the
[calculation](primitive-boundary-identification.md#contact-pullback-horizontal-coverage-and-symmetry-lifting).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 190 registered
check files and 2,101 standard-axiom dependency reports (5 compiled,
185 cached). These three modules add 22 theorems, 3 definitions, and
11 examples. All 396 audited source/check/config hashes remained unchanged.
Independent review, publication checksums, and existing diagnostics passed.
See the [verification record](../../checks/contact-pullback-verification.json).

October 10, kernel-phase pinning and the candidate scalar bracket:
`ActualKernelPhaseCovector` calculates the phase differential of the literal
produced marker at the regular half-radius probe. Its probe differential is
Im(actualJet/baseValue) = -scalarVelocity/(4 baseValue) times scalarReadout.
The actual response has phase weight 1 on CH2 and 3/5 on CP2. Varying the
conjugate-linear label slot reverses both signs. The logarithmic derivative
is proved for every differentiable label curve through the produced anchor;
the local log branch is justified by the positive interior base value.
The input phase is identified with the existing weight-one character.

Exact preservation of the SAME bare scalar kernel and the produced anchor
pins this scalar covector even for real-linear transports, without a separate
metric premise. This supplies actual-domain pinning, not an identification of
H/O transports with that complex kernel's transports. `KernelPhaseGauge`
calculates the extra Im(multiplier'/multiplier) term for weighted section
transport; a real multiplier contributes zero, whereas a unit phase can
contribute despite unchanged modulus. Diagonal preservation alone does not
provide the required off-diagonal phase identity.

`ScalarBracketPinning` replaces assumed carrier-map intertwining by an
evaluated scalar identity on the candidate bracket: ell(beta(Ax,Ay)) =
ell(beta(x,y)). Together with the same real metric and vector bracket
transport, this derives generator commutation and B C = C. Candidate
nonzero contraction energy then contradicts no-invariant-line isotropy.
No bracket coverage premise is needed for that contradiction. Identification
of the candidate scalar bracket with the pinned kernel-phase readout remains
the construction obligation; it is not inferred from a U(1) fiber alone.
See the [calculation](primitive-boundary-identification.md#kernel-phase-pinning-and-the-candidate-scalar-bracket).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 187 registered
check files and 2,079 standard-axiom dependency reports (5 compiled,
182 cached). These three modules add 21 theorems, 3 definitions, and
9 examples. All 390 audited source/check/config hashes remained unchanged.
Independent review, publication checksums, and existing diagnostics passed.
See the [verification record](../../checks/kernel-phase-pinning-verification.json).

October 10, the bracket-based primitive identification:
`PrimitiveBracketIdentification` constructs the proposed real-linear map
J(v) = scalarReadout_s(v) C / 16. The actual primitive vector r has
scalarReadout_s(r) = 16, so J(r) = C. For C obtained by contracting a
candidate real bracket with its scalar bracket operator, that operator's
nonvanishing proves J(r) is nonzero. The literal actual presentation limit
identifies the source readout before applying J. This supplies a map and
target nonvanishing, but not their geometric intertwining.

`BracketCovectorTransport` derives generator intertwining and contraction
covariance from metric/bracket transport and covector pullback. The covector
is transported too: ell' composed with B equals ell. Fixedness of the same
covector remains an explicit stronger condition. The exact single-vector
test is U r = a r implies (B J(r) = J(U r) iff B C = a C).

`QuaternionicPrimitiveEnergyTransport` calculates positive candidate energy
4 sum(z_i^2) for nonzero z and the same scalar-covector transport. A genuine
unit-quaternion conjugation fixes the radial point and preserves the real
metric/bracket but moves the selected contraction out of its unoriented
line, changing the selected scalar nullspace. `OctonionicScalarJetTransport`
calculates the analogous distinction using genuine Fano automorphisms:
the vector-valued bracket nullspace is invariant, while the chosen scalar
component's nullspace need not be. No group structure on S^7 is used.

These are local construction calculations, not counterexamples to the full
recursive DRK datum and not unconditional H/O exclusions. The remaining
supplier must identify the SAME primitive scalar readout with preserved
boundary data; nonzero energy alone cannot do this. See the
[calculation](primitive-boundary-identification.md#bracket-identification-energy-and-the-same-scalar-nullspace).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 184 registered
check files and 2,058 standard-axiom dependency reports (6 compiled,
178 cached). These four modules add 31 theorems, 5 definitions, and
16 examples. All 384 audited source/check/config hashes remained unchanged.
Independent review, publication checksums, and existing diagnostics passed.
See the [verification record](../../checks/primitive-bracket-transport-verification.json).

October 10, identification through the full specification:
`SpecifiedPresentationPrimitive` identifies the literal marker, its decoded
probe center, its spatial jet, and its primitive contraction for every output
satisfying the same complete reproductive specification. This no longer
requires using the exact `GeneratedSectionPresentations` family. For an
arbitrary family, one allowed presentation eventually satisfying those exact
equations identifies any common limit, and `Realizes` connects that result to
the actual action. Exact eventual specification is stronger than residuals
merely tending to zero; it is an explicit construction hypothesis.

The identified jet and primitive response inherit real-linear covariance
under the maintained metric and the same complex-valued kernel.
`PrimitiveLineFromBoundaryJet` further identifies the primitive line as the
actual normal plane intersected with the radial orthogonal complement.
Preserving the real metric, jet nullspace, and decoded radial point therefore
preserves the line, allowing a sign reversal. This weaker route requires no
complex-kernel equality. Its literal-output version reads both the jet and
radial point from the produced section. The specification still contains the
complex companion and two-column determinant; its satisfaction is not derived
from `Realizes` alone.

`ProducedPrimitiveIsotropyObstruction` connects this readout to the H/O
no-invariant-line calculations through a proposed real-linear carrier map J.
Only nonzeroness and intertwining on the single produced primitive vector
are needed; whole-carrier injectivity is unnecessary. The contradiction
excludes such an identification under the displayed transport conditions.
The map J, its nonzero response, and identification of the candidate's
required isotropy with transports preserving this same produced boundary datum
remain unproved construction obligations. The normal plane's actual real
rank two is not inferred for a field-neutral H/O candidate.
See the [identification audit](primitive-boundary-identification.md#same-specification-identification-and-the-ho-carrier-map).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 180 registered
check files and 2,027 standard-axiom dependency reports (5 compiled,
175 cached). These three modules add 21 theorems, 1 definition, and
12 examples. All 376 audited source/check/config hashes remained unchanged
during validation. Independent review, publication checksums, and existing
diagnostics passed. See the
[verification record](../../checks/specified-primitive-identification-verification.json)
and [audit log](../../checks/specified-primitive-identification-make-check.log).

October 10, evaluated presentation and primitive transport identification:
`ProducedPrimitivePresentationTransport` decodes the literal produced
half-radius marker after identifying its presentation output. Every allowed
finite expansion yields the actual primitive contraction 4iq; any common
limit of the same family inherits it, its rank-one line, boundary descent,
and its transport throughout the recursive history. The decoder reads the
section itself, not the stored anchor or phase. No continuity of the spatial
decoder or derivative/limit interchange is assumed.

`ActualPrimitiveRealTransport` derives transport of the actual jet, primitive
vector, line, and scalar readout from real-linear metric transport preserving
the same bare kernel and transporting the produced boundary point. It does
not assume complex linearity or fixedness of the complete input.

`PairPresentationTransportObstruction` calculates the arbitrary-dimensional
fixed-pair marker condition: reindexing allowed expansions has evaluated
covariance exactly when U fixes Qu. For a noncollinear Qu in dimension above
two, a determinant-one symmetry fixes the whole axial packet while violating
this condition, independently of the chosen expansions. This is a test of
an evaluator with an additional displacement parameter, not an admitted
higher-dimensional reproductive branch. Transporting that displacement with
the input remains essential.

These identify the actual complex family's readout and transport. They do
not identify unspecified DRK presentations or H/O primitive isotropy with
that family. See the [calculation](primitive-boundary-identification.md#evaluated-presentation-and-primitive-transport-identification).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 177 registered
check files and 2,006 standard-axiom dependency reports (5 compiled,
172 cached). The three modules add 25 theorems, 3 definitions, and
10 examples. All 370 audited source/check/config hashes remained unchanged
during validation. Independent reviews, publication checksums, and existing
diagnostics passed. See the
[verification record](../../checks/primitive-presentation-identification-verification.json)
and [audit log](../../checks/primitive-presentation-identification-make-check.log).

October 10, scalar transport derived from the actual boundary plane:
`QuaternionicInvariantPlaneObstruction` restricts an ambient real representation
to a preserved plane and conjugates it through the plane decoder. The scalar
representation is thereby calculated and unique. The same nonzero weight-one
circle orbit is incompatible with extending this plane action to all unit
quaternions.

`ActualBoundaryPlaneExtension` supplies that decoder as the real-linear
equivalence given by the literal produced-marker jet, retaining its scale.
Preservation of the jet nullspace and the maintained metric supplies plane
invariance, so the quaternionic extension test needs no separately supplied
scalar representation, plane-invariance axiom, or global character. The actual
ambient action, same-nullspace preservation, and same-circle identification
remain explicit hypotheses. Exact bare-kernel symmetries fixing the produced
anchor also fix its whole radial/phase plane pointwise.

This does not establish universal H/O exclusion. The primitive-line descent
endpoints have different carriers and still require their construction-level
identification. The raw consecutive-frame Gram theorem is a C2 calculation;
the independent arbitrary-m dimension bound remains the shared-Q-event result
in `ActualGeneratedCarrier`. `ConstructedUniqueness` requires the full concrete
generating specification, not just a field and dimension conclusion. See the
[connection audit](primitive-boundary-identification.md#derived-scalar-transport-and-the-exclusion-boundary).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed: 174 registered
checks and 1,981 standard-axiom dependency reports (4 compiled, 170 cached).
The two modules add 7 theorems, 4 definitions, and 6 examples. All 364 audited
source/check/config hashes remained unchanged during validation. Independent
review, publication checksums, and existing diagnostics passed. See the
[verification record](../../checks/phase-plane-extension-verification.json).

October 9, actual phase-plane descent to boundary data:
`ActualBoundaryPhasePlane` calculates the actual radial/phase plane as the
real metric normal of the horizontal distribution. The same entering anchor
determines the same plane for every admitted determinant phase and all extra
content. The actual anchor-fixing unitary transports preserve it even when
the full input moves. The real-metric transport theorem assumes neither
complex linearity nor the desired plane invariance.

`ActualBoundaryJetDescent` reads the spatial derivative of the literal
indexed successor marker. Its zero directions recover the horizontal data;
their real metric normal reconstructs the plane. The jet is bijective on that
plane and explicitly linked, by calculated nonzero factors, to the existing
signed determinant-phase decoder. Reconstruction holds at every recursive
event. Exact bare-kernel transport supplies covariance of the nullspace.

`BoundaryPhasePlaneObstruction` separates that descent from a rank claim:
a radial-plus-single-primitive plane is invariant exactly when its primitive
line is invariant. The H/O reference isotropies exclude that reduction while
preserving their full normal carriers. Universal field-neutral rank-two
necessity and general weighted projective transport remain open. See the
[boundary-jet calculation](primitive-boundary-identification.md#phase-plane-descent-from-the-actual-boundary-jet).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 172 registered
check files and 1,974 standard-axiom dependency reports (5 compiled, 167
cached). The three modules add 38 theorems and 13 examples. All 360 audited
source/check/config files remained unchanged during validation. Independent
reviews, publication checksums and existing diagnostics passed. See the
[verification record](../../checks/boundary-phase-descent-verification.json)
and [audit log](../../checks/boundary-phase-descent-make-check.log).

October 9, recursive scalar planes and minimal symmetry closure:
`RecursiveScalarPlane` proves that the actual discrete return algebra R[Q_s]
and its identity/generator real plane are unchanged along every admitted
history. Transporting the complete input conjugates the generator. The
admitted phase seeds 1 and i of the same glued proposal have different
embedded return algebras, and that difference persists under recursion.
These algebras are distinct from the determinant decoder's scalar target
and the primitive or relative phase response.

`QuaternionicGeneratedCarrier` proves that the smallest real carrier of any
nonzero quaternionic readout stable under left i and j is all H. Its orbit
construction proves minimality as well as invariance, and the result applies
to the same actual produced marker's nonzero decoded phase. Thus, if this
quaternionic transport is required, its larger carrier is generated by the
symmetry orbit itself; it is not arbitrary padding. No quaternionic
reproductive candidate or universal field exclusion is claimed.

The full-rule audit distinguishes evaluated response exhaustion from
exhaustion by one phase orbit. Deriving closure of the same scalar phase
plane from the primitive response, or proving that plane's descent to
preserved boundary data, remains open. The primitive real line is not
silently identified with the scalar real two-plane. See the
[calculation and source audit](primitive-boundary-identification.md#recursive-preservation-versus-symmetry-closure).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 169 registered
check files and 1,936 standard-axiom dependency reports (4 compiled, 165
cached). The two modules add 22 theorems and 6 examples; all 354 audited
source/check/config files remained unchanged during validation. Independent
review, publication checksums and existing diagnostics passed. See the
[verification record](../../checks/recursive-scalar-carrier-verification.json)
and [audit log](../../checks/recursive-scalar-carrier-make-check.log).

October 9, quaternionic transport of the same produced scalar line:
`QuaternionicProducedLineTransport` identifies the actual section decoder at
the entering coordinate anchor with the quaternion-valued readout -v_1.
Under diag(1,q) it transforms by left multiplication q. For a nonzero actual
decoded phase, the value remains in the chosen complex line exactly when q
belongs to that complex slice. The j-transport of the same literal produced
marker leaves the line; projecting back to its real/i coordinates discards
the entire value. This tests extension of the actual decoder, not a complete
quaternionic reproductive successor.

`InvariantPhaseLineCharacter` derives a unique character from a genuinely
preserved complex line and a complex-linear group action, without a separate
state-independent-ratio premise. Its specification bridge derives invariance
from full-input fixedness, output uniqueness and covariant line readout.
Fixing a nonzero representative instead makes the character trivial.

`QuaternionicSemilinearObstruction` removes the need for complex linearity or
a character altogether: a real-linear quaternionic action on the same complex
phase plane cannot have the actual weight-one circle. Quaternionic j would
act as z -> a conjugate(z), whose square cannot be -I. The actual decoded
circle orbit supplies the needed weight from one nonzero phase; input/readout
compatibility and real-linear transport on that same plane remain explicit.
See the [line transport calculation](primitive-boundary-identification.md#transport-of-the-same-produced-scalar-line).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 167 registered
check files and 1,914 standard-axiom dependency reports (5 compiled, 162
cached). These three modules add 30 theorems and 10 examples; all 350 audited
source/check files stayed fixed during validation. Independent review,
publication checksums and existing diagnostics passed. See the
[verification record](../../checks/quaternionic-line-preservation-verification.json)
and [audit log](../../checks/quaternionic-line-preservation-make-check.log).

October 9, same-weight quaternionic restriction:
`QuaternionicPhaseEmbedding` embeds the actual input circle diag(1,zeta)
into the quaternionic action diag(1,q), preserving the full quaternionic
Hermitian Gram form and fixing the coordinate anchor. Quaternionic j
inverts the quarter phase and moves the chosen complex slice. This is a
carrier calculation, not identification of complete reproductive candidates.

`QuaternionicProducedPhaseConnection` derives the same weight from
full-input circle intertwining and agreement with the literal produced
scalar decoder. Any global character describing that readout must have
chi(i)=i, which is impossible. `ProducedScalarCocycle` separates the
state-dependent cocycle supplied by ratios from a character, which additionally
requires state independence. These compatibility and scalar-line obligations
remain explicit; the full reproductive rule has not yet supplied them for a
quaternionic candidate. The source paper's primitive response line is not
silently identified with the constructed determinant decoder. See the
[same-weight calculation and source audit](primitive-boundary-identification.md#quaternionic-restriction-of-the-same-produced-weight).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 164 registered
check files and 1,884 standard-axiom dependency reports (5 compiled, 159
cached). The three modules add 29 theorems and 11 examples. All 344 audited
source/check files remained unchanged during validation. Independent review,
publication checksums and existing diagnostics passed. See the
[verification record](../../checks/quaternionic-weight-connection-verification.json)
and [audit log](../../checks/quaternionic-weight-connection-make-check.log).

October 9, extension of the actual phase character:
`ActualPhaseCharacter` constructs the determinant character on the full U(2)
input-transport group. Its restriction to diag(1,zeta) is zeta; this transport
is exactly the existing phase variation on arbitrary indexed axial packets.
`ProducedPhaseCharacter` reconstructs the phase from an actual produced
half-anchor section and its entering anchor, with all prior content retained.
The ratio of transported and original decoded phases is det U, and this
uniquely determines the character. Its nonzero derivative and transport law
hold throughout the actual recursive history and for any proposal realizing
these same generated presentations.

The relative return has opposite weights on entering and produced anchors
and determinant one. Its eigenline phase is not its determinant character.
The determinant-one circle diag(conj(zeta),zeta) has trivial determinant
weight, whereas the input circle diag(1,zeta) has weight one. Consequently
this extension to the implemented complex group does not supply a nontrivial
character on the quaternionic unit group. See the
[actual extension calculation](primitive-boundary-identification.md#actual-phase-extension-from-produced-content).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 161 registered
check files and 1,855 standard-axiom dependency reports (4 compiled, 157
cached). The two modules add 27 theorems, 9 examples and 27 reports. All
338 audited source/check files remained unchanged during validation;
publication checksums and existing diagnostics passed. See the
[verification record](../../checks/actual-phase-extension-verification.json)
and [audit log](../../checks/actual-phase-extension-make-check.log).

October 9, quaternionic phase and scalar-algebra audit:
`QuaternionicPhaseCharacter` proves that a character from the unit quaternions
to a commutative multiplicative target satisfies chi(i)^2=1. It therefore
cannot extend the standard complex phase weight chi(i)=I. More generally,
an identity-based curve conjugated to its inverse has zero differentiable
character velocity. The trivial character still exists: the construction
must supply the nontrivial circle restriction, not merely a line character.

`QuaternionicScalarCentralizer` proves the exact scalar equality
C_H(i)=R[i]. It also distinguishes this equality from commutation on a
carrier: every left quaternionic scalar commutes with right multiplication
by i, although this metric-preserving quadratic generator is not a left
scalar and its generated orbit through 1 misses j. These are reduced
operator diagnostics, not full reproductive counterexamples. The existing
`GeneratedScalarDivision` endpoint already removes a separate commutation
premise when Q belongs to the same scalar division algebra and R[Q]u
exhausts the real response. Neither obligation follows from the existing
two-vector complex carrier span. See the
[phase and scalar audit](primitive-boundary-identification.md#quaternionic-phase-extension-and-scalar-centralizer).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 159 registered
check files and 1,828 standard-axiom dependency reports (4 compiled, 155
cached). The two modules add 18 theorems, 7 examples and 18 reports. All
334 audited source/check files remained unchanged during validation;
publication checksums and existing diagnostics passed. See the
[verification record](../../checks/quaternionic-scalar-routes-verification.json)
and [audit log](../../checks/quaternionic-scalar-routes-make-check.log).

October 9, primitive contraction and boundary descent:
`ActualRelativePhaseGenerator` reads the comparison of two returns from the
actual phase-varied successors of an arbitrary admitted state. It derives
Gu=-iu and Gq=iq for entering and produced anchors. `ActualPrimitiveContraction`
contracts those actual horizontal velocities with the calculated Levi bracket,
obtaining z=4iq, a nonzero primitive vector. Its real metric readout is four
times the contact covector and is the differential of the same section probe
up to its calculated coefficient. The vector and readout descend to the
produced boundary point q; complex unitaries fixing q preserve the primitive
line even when they move the complete input.

`PrimitiveGeneratorContraction` separately proves a field-neutral contraction's
basis independence, transport and trace/positive-energy tests. It uses the
existing primitive bracket span. `QuaternionicGeneratorContraction` identifies
the corresponding actual quaternionic coordinate contraction: left action has
zero contraction, while right action by b gives 4 Im(b), with exact metric and
bracket transport. This tests primitive observability of a generator; it is
not a full DRK counterexample. Field-neutral identification and nonvanishing
of the generator supplied by the full reproductive rule, together with its
required fixedness or boundary descent, remain open. See the
[primitive contraction calculation](primitive-boundary-identification.md#primitive-contraction-and-boundary-descent).


Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 157 registered
check files and 1,810 standard-axiom dependency reports (5 compiled, 152
cached). The four modules add 63 theorems, 21 examples and 63 reports. All
330 audited source/check files remained unchanged during validation;
publication checksums and existing diagnostics passed. See the
[verification record](../../checks/primitive-contraction-verification.json)
and [audit log](../../checks/primitive-contraction-make-check.log).

October 9, real metric scalar reconstruction:
`RealGeneratedScalarReadout` constructs the scalar from the real pairing with
an actual velocity, without selecting the complex field. Its derivative is
the squared norm of that velocity; metric transport is calculated, and fixed
scalar invariance is equivalent to fixing the velocity. `RealReproductiveScalar`
applies this to the derivative of the same nonlinear `P.successor`. A nonzero
admitted input variation and actual local metric preservation supply the
nonzero scalar response at every recursive event. The differentiable metric
chart and primitive-layer identification remain construction obligations.

`ActualGeneratorSector` proves that the existing shared-return Q is not a
substitute for the primitive phase generator: Qu=q is radial at q, while
Qq=-u is horizontal, and both associated real metric readouts annihilate the
actual vertical phase response. The field-neutral scalar construction is
proved; full-rule primitive descent and H/O exclusion are still open. See
the [real reconstruction audit](primitive-boundary-identification.md#real-metric-reconstruction-before-scalar-field-selection).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 153 check files and
1,747 standard-axiom dependency reports (4 compiled, 149 cached). The three
modules add 33 theorems, 12 examples, and 33 reports. All 322 audited source
and check files remained unchanged during validation; publication checksums
and existing diagnostics passed. See the
[verification record](../../checks/real-scalar-structure-verification.json)
and [audit log](../../checks/real-scalar-structure-make-check.log).

October 9, actual scalar response supplier:
`ActualBoundaryMarker` retains all indexed content and adds the canonical
half-anchor section. This enrichment commutes with the same successor, its
full history and complete-state transport. `ActualBoundaryScalarReadout`
differentiates this literal produced section along the actual admitted phase
curve at the fixed base-event interior probe. Its real imaginary-part response
is -64/27 for CH2 and -75/64 for CP2; nonvanishing is calculated from admission,
not supplied. For arbitrary differentiable label curves through the produced
unit anchor, the same scalar derivative is that constant times the contact
covector. The exact scalar transport multiplier is one, and the witness recurs
at every admitted event. The co-moving diagonal probe instead has zero
imaginary part.

This supplies the concrete complex candidate's readout, transport and nonzero
response. The imaginary-part readout and phase curve already use its complex
structure; neither a field-neutral scalar supplier nor H/O exclusion has been
derived. See the [actual calculation and remaining field-selection boundary](primitive-boundary-identification.md#actual-produced-section-scalar-calculation).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 150 check files and
1,714 standard-axiom dependency reports (4 compiled, 146 cached). The two new
modules add 33 theorems, 11 examples, and 33 reports. All 316 audited source
and check files remained unchanged during validation; frozen-source checksums
and existing diagnostics passed. See the
[verification record](../../checks/actual-boundary-scalar-verification.json)
and [audit log](../../checks/actual-boundary-scalar-make-check.log).

October 9, primitive-line necessity attempt:
`ScalarReadoutNaturality` derives the scalar function identity from preservation
of a unique output specification, differentiates it, and constructs the real
Riesz line. A calculated nonzero scalar curve derivative supplies nonvanishing;
rank one and line invariance are conclusions. Affine scalar transport permits
orientation reversal. `PrimitiveLineFromPresentations` ties this calculation
to the same actual `P.action` through `Realizes` and reversible transport of
allowed presentations; no derivative is interchanged with a limit.

The produced-line endpoint uses the derivative T of the actual decoded output,
not an identification of input and output carriers. If r=ell composed with T
and n is its Riesz normal, ell(T n)=inner(n,n) proves T n is nonzero. Its span
is the invariant line in the produced carrier. The reproductive endpoint
derives its output as `(P.kernel, P.successor(chart z))` from admission in the
same branch. Metric-preserving input actions and the actual primitive decoder
remain explicit geometric obligations.

`BoundaryScalarObstruction` computes the corresponding obstruction on the
actual H/O reference boundary representations: scalar naturality implies zero
first derivative at the fixed origin. The finite coefficient calculation uses
Euclidean pairings without confusing them with the ordinary Pi-space norm.
Norm-square examples distinguish vanishing first order from no response.

The full-rule invariant-line necessity remains open. Exact recursive K return
supplies a zero derivative; produced-state response is retained without an
intrinsic rank bound. A boundary conormal is not the tangential primitive
line, and an equivariant chart at zero already fixes the complete input there.
The remaining calculation is a nonzero, intrinsic scalar first variation on
that same produced primitive carrier. See the
[proof attempt and exact boundary](primitive-boundary-identification.md#full-rule-necessity-attempt-the-scalar-first-variation).

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 148 check files and
1,681 standard-axiom dependency reports (5 compiled, 143 cached). These three
modules add 27 theorems, 11 examples, and 27 reports. Frozen-source checksums
and all existing diagnostics passed. See the
[verification record](../../checks/primitive-line-derivation-verification.json)
and [audit log](../../checks/primitive-line-derivation-make-check.log).

October 9, quaternionic/octonionic boundary calculations:
`QuaternionicBoundaryObstruction` uses actual quaternion multiplication to
calculate boundary bracket and metric preservation, full vertical bracket
range for nonzero horizontal dimension, and the zero-horizontal exception.
Unit quaternion conjugations give two quarter-turns with no invariant real
line. Simultaneous horizontal conjugation also fixes all real-coordinate
labels. `OctonionicBoundaryObstruction` uses an explicit Fano product; a cyclic
permutation and sign automorphism preserve product, bracket and Gram form,
fix the real axis, and exclude every invariant real line. Its bracket range
is the entire seven-dimensional vertical factor.

`BoundaryReadoutDescent` proves that a primitive line descending to preserved
boundary data is invariant even if the complete input moves.
`NoncomplexBoundarySelection` instantiates the resulting contradiction with
the calculated H/O symmetries. No successful return in either family is needed
for this contradiction. These are reference-geometric and conditional results:
the full reproductive rule's primitive rank-one identification, and complete
input stabilization or readout descent, remain to be supplied. No C7 premise
or new datum field was added. See the
[calculation and source conventions](quaternionic-octonionic-boundary-obstructions.md).

Validation: full `DRK_LEAN_CHECK_JOBS=4 make check` passed with 145 check files
and 1,654 standard-axiom dependency reports (6 compiled, 139 cached).
All frozen-source checksums and existing diagnostics passed. The four new
modules add 66 proved theorems, 25 examples and 51 dependency reports.
See the [verification record](../../checks/noncomplex-boundary-verification.json)
and [audit log](../../checks/noncomplex-boundary-make-check.log).

October 9, primitive boundary identification:
`ProducedBoundaryResponse` locates the actual phase velocity at the produced
anchor q: r=iq and its contact coordinate is one. `BoundaryLeviLayer`
differentiates the maintained-pairing horizontal fields; the entering unit
anchor supplies the bracket [X_u,X_iu](q)=-2r. Consequently the actual response
line equals the calculated Levi-generated layer at every recursive event of
the implemented CH2/CP2 successor. The same degree-three kernels detect this
response with an interior half-radius probe. `ActualInputIsotropy` calculates
the implemented full-input unitary stabilizer exactly: it is the identity.

`ResponseIsotropy` transports actual admitted-curve response sets and spans in
real charts. `PrimitiveBoundaryLayer` constructs the real bracket-generated
layer and restricts its calculated transport to the full-input stabilizer.
These are field-neutral transport interfaces, not a field-neutral derivation
of the geometric readout from the opaque datum. The concrete identification
already uses the complex C2 construction. Reference quaternionic/octonionic
rotation models are not substituted for its trivial full-input stabilizer.
See the [calculation and remaining supplier](primitive-boundary-identification.md).
Validation: full `make check` passed with 141 check files and 1,603 standard-axiom
dependency reports; seven affected checks compiled and 134 were reused.

October 8, original-paper boundary-line route:
`BoundaryInvariantLine` formalizes the real invariant-line obstruction from
the original paper's Theorem 3.3 and Section 5. A line is preserved as a
subspace; its vectors need not be fixed. Irreducibility in real dimension
greater than one excludes such a line, and the zero space has no nonzero line.
Intertwining real linear equivalences transport the obstruction to another
presentation of the same response space.

`VerticalRotationObstruction` avoids any quaternionic determinant or
octonionic matrix algebra. A coordinate-plane quarter-turn through a nonzero
coordinate moves its real line. The proof verifies the inverse and Euclidean
Gram preservation, then excludes invariant lines in the three- and
seven-dimensional real rotation models. More generally, the only dimension
supporting a line invariant under all these rotations is one. A geometric
symmetry family can use the theorem by exhibiting these rotations in its
action on the same identified boundary space.

The exclusion is the elementary real calculation
`Rv = c v => c v_i = -v_j` and `c v_j = v_i`, hence
`(c^2 + 1) v_i = 0`, contradicting `v_i != 0`. Choosing a nonzero coordinate
and any other coordinate proves the result for every proposed real line.
The real coefficient is essential; this is not an obstruction to complex
eigenlines of a rotation.

`BoundaryLineConnections` connects this obstruction to a unique output of a
symmetry-preserved reproductive specification, or to `Analytic.Realizes` with
reversible allowed-presentation transport and calculated stage covariance.
Only after output equality is proved is the covariant line readout applied.
No topology on submodules or differentiation through a limit is needed. The
existing real `ScalarResponse` Riesz construction also supplies the line and
its rank from a nonzero invariant scalar functional; rank one is a conclusion
on that route.

`ActualPhaseResponseLine` calculates a narrower actual supplier: for the
implemented CH2/CP2 successor, the admitted phase-curve direction derivative
is `-i companion(delta,u)`, is nonzero, and generates a real line. Complete-state
unitary transport gives its covariance. This is already a C2 direction-response
calculation, not an independent field-neutral identification with the primitive
vertical boundary response.
On this admitted C2 model the complete-input unitary stabilizer is already
trivial: the phase and anchor determine a full frame. Its line covariance
therefore does not independently supply a higher-dimensional isotropy test.

This implements the linear-algebra part of the original 0/1/3/7 field test.
For the geometric table, zero refers to the **second, commutator boundary
layer** in the real case: its boundary nilpotent algebra is abelian, so its
center is not zero. The low-dimensional coincidences require separate handling.
The remaining supplier is the field-neutral primitive boundary response from
the same full construction, with the relevant full-input isotropy action.
A symmetry of the background kernel need not fix every carried field.
Neither the abstract datum nor admission was strengthened, and the published
manuscript is unchanged. This does not yet assert universal exclusion of the
quaternionic or octonionic geometries.

Validation: full `DRK_LEAN_CHECK_JOBS=4 make check` passed with 3,652 build jobs,
136 check files and 1,551 declaration dependency reports. The new contribution
has 32 theorems, seven definitions and 23 examples, with 39 dependency reports
using only standard axioms. All 285 hashed Lean source, check and audit-script
files stayed unchanged during the run. Existing diagnostics and
all publication checksums passed. The refreshed source export includes 146
Lean files. See the [verification record](../../checks/boundary-line-selection-verification.json)
and [full audit log](../../checks/boundary-line-selection-make-check.log).

October 8, generated scalar commutant:
`GeneratedScalarCommutant` proves that a faithful action on a response exhausted
by the orbit `Algebra.adjoin ℝ {Q} • u` has centralizer exactly
`Algebra.adjoin ℝ {Q}`. If every ambient scalar commutes with Q, this generated
algebra equals the ambient algebra. The existing nonzero negative quadratic
then supplies an algebra equivalence with ℂ. The C7 wrapper uses the existing
`C7Euler.generatedResponse` exhaustion theorem; it does not substitute the
two-vector complex tangent span for this real generated orbit.

`GeneratedScalarFlow` transfers calculated same-input presentation identities
through `Analytic.Realizes` to the actual algebra-valued readout, then
differentiates the actual readout curve to obtain commutation. Its combined endpoint
connects these limits to the scalar-algebra equivalence, retaining faithful
action, generated-response C7, and all-scalar stage transport explicitly.
The implemented CH2/CP2 supplier establishes commutation for unitary transports
fixing the complete input. It does not establish that every hypothetical
ambient scalar is such a transport.

`GeneratedScalarDivision` gives a shorter specialization for associative
division algebras. If Q belongs to the same division algebra D acting on the
response, u is nonzero, and R[Q]u exhausts that response, scalar cancellation
already gives D = R[Q]. Neither commutation nor a separate faithful-action
premise is needed. The nonzero negative quadratic then gives D ≃ₐ[ℝ] ℂ and
real scalar dimension two. The C7 wrapper uses the same generated response;
identifying that response and Q with a candidate geometry remains necessary.
The checks include a complex instance and a conditional exclusion of real
scalar dimension four. Octonions do not satisfy the associative division-ring
interface and are not classified by this theorem.

The distinction is checked on the actual seed return
Q = [[0,1],[-1,0]] on ℂ²: the original scalar iI commutes with Q but is not
aI+bQ for real a,b. Thus full tangent carrier exhaustion does not identify
the original complex scalar image with the new return-generated complex image.
No universal exclusion of quaternionic or octonionic geometries is claimed,
and no abstract datum or admission field was changed.

Validation: full `make check` passed with 131 check files and 1,508 theorem
dependency reports. The division-algebra specialization was added during that
audit and separately passed its four reports, with no warnings. The final
integrated `lake build` passed with 3,648 jobs. Combined coverage is 132 check
files and 1,512 reports, including 19 new reports, all using standard axioms
only. Existing diagnostics and publication-source checks passed. See the
[verification record](../../checks/generated-scalar-verification.json) and
[full audit log](../../checks/generated-scalar-make-check.log).

October 8, direct ambient-dimension indexing:
`GlobalReturnSelection.Coordinate m` now means `Fin m → ℂ`, and the canonical
kernel has degree `m+1`. The CH2/CP2 constructor is the `m=2` instance.
`ActualGeneratedCarrier` derives the same carrier equality for arbitrary m,
and `dimension_le_two_of_admitted_state` gives `m ≤ 2` from one admitted
state. No positive-dimension condition is needed for this upper bound.

The lower cases are handled explicitly. A unit carried anchor excludes m=0.
For the same generated return, trace zero plus the derived nonzero quadratic
excludes m=1; `dimension_two_of_admitted_state_of_euler_determinant` obtains
that trace from the existing determinant-flow theorem. An independent
pair supplies the alternative lower bound through
`dimension_two_of_admitted_state_of_independent_pair`. These supplier
identities remain visible: bare exact kernel return is not asserted to
supply trace balance or pair independence. No admission axiom was changed.

`ConstructedSelection.unit_trace_branch_iff_dimension_two` packages existence
and necessity over every natural m with the unit-anchor and same-generator
trace certificates explicit; the reverse direction constructs those certificates.

Historical exact-dimension and transverse-response endpoints retain their
original scope through an explicit `2 ≤ m` argument. The general carrier,
quadratic, flow and upper-bound endpoints use m directly. Thus the earlier
`m+2` indexing below describes the pre-refactor API, not a hidden lower bound
in the current constructor. Publication sources are unchanged.

Validation: full `lake build` passed with 3,645 jobs. All seven affected
check files passed with warnings treated as errors: 63 theorem dependency
reports use only `propext`, `Classical.choice`, and `Quot.sound`. The full
axiom-check suite was not rerun. See the
[verification record](../../checks/direct-dimension-verification.json) and
[build log](../../checks/direct-dimension-build.log).

October 7, noncompact boost exploration:
[HyperbolicBoost.lean](../../Drk/Papers/NoFreeParameters/HyperbolicBoost.lean)
adds 16 checked public theorems for the explicit CH2 carrier boost. They prove
preservation of the indefinite pairing and determinant one, the group law and
inverse, safe projective denominators, exact weighted kernel covariance,
section-pullback composition, the raw scalar-kernel defect, and the vacuum
readout. The return retains the prescribed geometric line factors:

\[
 d_t(z)^{-3}\overline{d_t(w)^{-3}}
 K(\phi_tz,\phi_tw)=K(z,w),\qquad
 K(\phi_t0,\phi_t0)=\cosh^6t.
\]

English: the full section transport has exact kernel covariance; its bare
scalar chart representative changes under every nontrivial boost. This does
not identify the boost with the existing unweighted scalar-return constructor.

The same carried frame supplies a recursively regenerated candidate:
G(B) = B X B-inverse, B' = B g(t), and G(B') = G(B). Both its frame determinant
delta and the indefinite metric are preserved, while the transport determinant
is one. These arbitrary-frame statements are derived analytically and tested
exactly, not yet claimed as new Lean theorems. The tests use a nontrivial complex
frame phase and the actual indefinite-frame inverse, not its adjoint.

The [versioned working note](revisions/boost-exploration-v1.tex) derives the
maintained Bergman-space Hamiltonian in the convention U(t) = exp(i t H).
The vacuum coefficient sech(t)^3 yields the cyclic spectral measure

\[
 d\nu(\gamma)=\frac{1+\gamma^2}{4\cosh(\pi\gamma/2)}\,d\gamma.
\]

This spectral integral is an analytic calculation with numerical diagnostics,
not a Lean spectral theorem, total operator trace, or Riemann-zero measure.
The note also separates the CH2 Siegel-interior amplitude exp(3t) from the
boundary-Haar amplitude exp(2t); a naive boundary restriction is not an
intertwiner. No published source or datum requirement was changed.

The cyclic comparison uses the same three-dimensional carrier for quarter and
sixth events: diag(R(theta),1), with R(theta) = cos(theta) I + sin(theta) Q.
The common twelfth event S satisfies S squared = R6 and S cubed = Q. The
underlying positive-convention Hamiltonian is H0 = -i Q; assigning unit event
duration gives H4 = (pi/2) H0 and H6 = (pi/3) H0. Full frame phase is preserved
for both; the consecutive-anchor determinant equals -sin(theta) delta, so the
quarter-specific decoder is not reused unchanged. A scratch audit separately
checked 918 exact algebraic cases and four Lean wrappers for the existing
sixth-step dimension-selection endpoints; these are not included in the
production theorem count below.

Validation: full `make check` passed with 3,186 build jobs, 119 check files and
1,304 theorem dependency reports, using standard axioms only. The new diagnostic
suite passes 1,518 exact rational checks in dimensions 2, 3 and 4, plus 39
numerical checks of the derivative and spectral integral. All existing geometry
suites and publication checksums passed; all 266 checked source hashes remained
unchanged during verification. See the
[verification record](../../checks/hyperbolic-boost-verification.json),
[complete log](../../checks/hyperbolic-boost-make-check.log), and
[diagnostics](../../checks/hyperbolic-boost-diagnostics.json).

October 7, explicit backwards-return wiring:
`GlobalReturnSelection.quadratic_of_reproductive_branch` now invokes
`BackwardReturnSelection.quadratic_of_local_kernel_return` directly. In every
candidate dimension m+2, the constructed finite return is literally

\[
 R=Q=0I+1Q,\qquad
 K(Rz,Rw)=K(z,w),\qquad Q^\dagger=-Q.
\]

English: the actual kernel output and proper carriage supply exact return;
the calculated coefficient b=1 supplies nonzero mixing in this two-term
representation. The backwards theorem gives Q squared = -I and therefore
Q is nonzero. No phase-variation derivative or precomputed Fin 2 quadratic
is used in this dimension-variable necessity proof.

The implemented `realized_recursive_return_certificate` now obtains its
quarter-return square from that constructor endpoint through `ch2_branch`.
Its existing history identification, trace, covariance and indexed-section
action still concern the same `stateGenerator` at every event. Constructing
the surviving Fin 2 branch uses the existing companion geometry; this
integration does not claim a new independent existence proof.

The phase derivative in `IntrinsicPhaseSuccessor` is a vector-valued
variation of the produced anchor. It is not the coefficient b, and it is
not the matrix derivative of the relative comparison used by
`dimension_eq_two_of_actual_limits`. The discrete-quarter certificate
continues to use the direct `dimension_eq_two_of_covariance` integration
check. Those two readouts must not be identified without a proved equation.

Scope remains the specified dimension-variable intrinsic-pair constructor,
with n >= 2 and either kernel sign. `compact_jet_successor`, the companion
formula, and `ReproductiveSpecificationSymmetry.specification_transport`
are Fin 2 suppliers; they do not turn an arbitrary abstract `Realizes`
instance into that constructor. No new datum field or axiom was added.

Validation: full `make check` passed with 3,185 build jobs, 118 check files,
1,288 dependency reports using standard axioms only, and all four exact
calculation suites. The new coefficient / zero-return regression passed.
No checked source changed during verification. See the
[verification record](../../checks/backward-return-wiring-verification.json)
and [full log](../../checks/backward-return-wiring-make-check.log).

October 7, scope correction: dimension selection for the specified construction
is already complete **among its complex dimensions n >= 2**. The main theorem is
[ConstructedSelection.reproductive_branch_iff_dimension_two](../../Drk/Papers/NoFreeParameters/ConstructedSelection.lean):

\[
 \forall m\in\mathbb N,\qquad
 \bigl(\exists\text{ nonempty reproductive branch of the specified constructor
 in dimension }m+2\bigr)\ \Longleftrightarrow\ m+2=2.
\]

English: for either canonical kernel sign, some exact recursive realization
of this intrinsic-pair construction exists in dimension two, and none exists
in any higher dimension. The higher-dimensional exclusion permits arbitrary
whole-state types, extra content and successor maps. It does not say that every
dimension-two pair or update closes.

The dimension-variable definition is `GlobalReturnSelection.proposal`.
Its first output actually evaluates the carried kernel under the full
intrinsic matrix Q = A + trace(A) I, with A = u v-adjoint - v u-adjoint.
Proper carriage and one exact reproductive event give

\[
 K(Qz,Qw)=K(z,w)\ \Longrightarrow\ Q^\dagger Q=I,
 \qquad Q^\dagger=-Q\ \Longrightarrow\ Q^2=-I
 \ \Longrightarrow\ m+2=2.
\]

English: unitarity comes from exact return; the scalar quadratic follows
because this same calculated intrinsic matrix is already proved skew-Hermitian.
The quadratic selection theorem then excludes higher dimensions. No new jet
readout, stabilizer covariance, determinant flow, or independently supplied
quadratic is needed for this route. Limit uniqueness alone would not supply
covariance, and unitarity alone would not supply a scalar square for an
unidentified generator; the explicit construction avoids both shortcuts.

`GlobalReturnSelection.higher_dimension_no_branch` is the contradiction
endpoint. `GeneratedPresentationSelection.dimension_two_of_shared_constructor`
also checks the presentation-limit formulation, deriving its scalar evaluation
calculation from the actual constructed action. The surviving nonempty branch
is provided by `ch2_branch`, and
`ConstructedSelection.implemented_history_eq_selected_sector` identifies the
full self-regenerating CH2/CP2 history with the selected constructor's sector.

This is the active scoped result. Classification of unrelated abstract
proposals or other geometric families is not required for it. The parameter
range m+2 does not cover dimension one; any n=1 exclusion must retain its own
stated premises. The existing theorem reports and examples were included in
the successful full [verification](../../checks/unified-generator-verification.json).

October 7, one actual reproductive matrix throughout the history:
[ActualReproductiveSuppliers.realized_recursive_return_certificate](../../Drk/Papers/NoFreeParameters/ActualReproductiveSuppliers.lean)
now packages the four selection properties for the **discrete return itself**.
For any proposal realizing the implemented presentations, either kernel sign,
any carried unit phase, and every recursive event k, put

\[
 s_k=P.\mathrm{successor}^{\,k}(s_0),\qquad Q_k=\mathrm{stateGenerator}(s_k).
\]

The certificate derives Q_k = Q_0, Q_k squared = -I, trace(Q_k) = 0,
and conjugation invariance under every determinant-one unitary fixing the
initial coordinate anchor. The nonzero scalar in the quadratic is -1.
The same Q_k acts on every indexed section in the next actual whole state:
its content is exactly the section pullback by Q_k. These statements use
the existing recursive regeneration, presentation uniqueness, carried-frame
calculation, and complete input transport. No new datum requirement or
independent operator is introduced.

The relative comparison remains a distinct readout. The new
`matrixReadout_reconstructs_generator` proves the exact reversible relation

\[
 \mathrm{matrixReadout}_\delta(y)\,Q_\delta
       =\mathrm{stateGenerator}(y.\mathrm{state}).
\]

English: multiplying the comparison by its base return recovers the actual
produced state's return. Its comparison velocity diag(-i,i) is not the
quarter-return matrix. The direct selection check now consumes the discrete
Q_k certificate; the earlier relative-velocity integration remains intact.

**Scope:** this supplier theorem and its State type are the implemented Fin 2
CH2/CP2 construction, so its direct n=2 endpoint is an integration check.
The dimension-variable exclusion for the specified construction is proved
separately by the main theorem above. Extending the covariance route to
unrelated abstract proposals remains outside that scoped result.

Validation: full `make check` passed with 3,185 build jobs, 118 check files,
1,288 theorem dependency reports, and all four exact calculation suites.
Both new public theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
No checked source changed during the run. See the
[verification record](../../checks/unified-generator-verification.json) and
[full log](../../checks/unified-generator-make-check.log).

October 7, exclusion by actual-section degeneracy:
[StabilizerSectionDegeneracy](../../Drk/Papers/NoFreeParameters/StabilizerSectionDegeneracy.lean)
and [PresentationDegeneracy](../../Drk/Papers/NoFreeParameters/PresentationDegeneracy.lean)
implement the reversed argument in arbitrary dimension. For any raw produced
section `f`, without assuming `f = k_w`, the geometric calculation is

\[
\begin{gathered}
 n>2,\qquad
 \forall U\in SU(n),\ Ue_a=e_a\ \Longrightarrow\ T_U f=f,\\
 L_p(f)=L_p(f)_a e_a.
\end{gathered}
\]

English: for each transverse coordinate, choose a diagonal unitary reversing
that coordinate and one other transverse coordinate. The two reversals keep
the determinant equal to one and fix the anchor. Invariance makes the section
an even function along the chosen coordinate, so its spatial first derivative
at the origin vanishes. Every decoded label therefore lies on the anchor line.
No successor matrix F, commutator factorization, smoothness assumption, or
independently supplied decoder covariance is used. This uses Lean's existing
total derivative, which is zero at nondifferentiable points; it does not claim
that differentiability has been derived.

`actual_section_fixed` passes a calculated eventual section-stage identity
through `Realizes`. The complete section limit is identified **before** its
derivative is taken. Only the section readout is continuous; the derivative
decoder need not be. `actual_label_eq_anchor` then obtains collinearity of the
same actual readout. Applying it to the selected output sections gives

\[
 B_{ij}=\delta_{ia}\,L_p(f_j)_a,
 \qquad \det B=0 \quad(n>2).
\]

English: all decoded columns are on the same anchor line. The theorem
`actual_frame_det_zero` proves their determinant is zero. Consequently,
`dimension_le_two_of_actual_frame` gives n <= 2 if that **same** actual frame
is nondegenerate. Nondegeneracy alone does not exclude n = 1. This route
does not assume a nonzero transverse successor and then try to construct it
in higher dimension.

There is also a calculated stage supplier. `axial_stage_fixed` derives
symmetry of every recursive finite kernel contraction sampled at labels
`c(k,i) e_a`, with arbitrary weights and every indexed sample retained.
`actual_axial_label_eq_anchor` identifies the resulting actual decoded label
when one allowed presentation readout is calculated by those stages. Tests
include frames whose columns come from different recursive depths and
different schedules. This supplies evaluated symmetry for that recipe;
the identity between generic `A.value` and the recipe remains explicit.
The recipe is not substituted for the full CH2 successor.

For the actual whole-state history, the existing
`RecursivePhaseWitness.successor_iterate_covariance` propagates one admitted-
state covariance law through every iterate, using recursive admission.
`SpecificationSymmetry.action_transport` supplies that law once global
presentation transport and its evaluated-value identity are calculated.
Symmetry proved only at an initial input is not silently extended to every
later input.

**Correction to the proposed rank contradiction:**
`PresentationDecodedRank.evaluated_axial_frame_det_zero` applies already for
n >= 2, including CH2. It concerns an output-only family of transported axial
labels. The verified CH2 nondegenerate frame combines consecutive events.
Those frames cannot be identified merely because both have been called a
reconstructed frame. In arbitrary dimension, exact kernel return preserves
the rank of an already supplied spatial probe frame; it does not create
independent labels from an axial packet. A nondegenerate ambient metric or
a preserved alternating volume does not choose a stabilizer-fixed ordered
frame.

Status: the arbitrary-dimensional degeneracy and its actual-limit connection
are **proved-conditional**, with evaluated presentation symmetry and
nondegeneracy of the same selected frame exposed. The finite recursive
contraction supplier calculates symmetry without a matrix-intertwining
premise. No existing theorem was found deriving both outstanding facts for
an arbitrary generic realization. The identified single-pair construction
still has its separate branch-derived noncollinearity theorem in
`PairReturnTransversality`; it is not a supplier for an unidentified generic
action. No datum field, new axiom, published source, or frozen manuscript was
changed by this attempt.

Validation: full `make check` passed with 3,185 build jobs, 118 check files,
1,286 dependency reports, and all four exact calculation suites. The two new
modules add 11 reports, all using only standard Lean axioms. No checked source
changed during verification. See the
[verification record](../../checks/section-degeneracy-verification.json)
and [full log](../../checks/section-degeneracy-make-check.log).

October 7, master presentation-symmetry selection bridge:
[PresentationSymmetrySelection](../../Drk/Papers/NoFreeParameters/PresentationSymmetrySelection.lean)
connects the proposed chain for **one actual output of the same realized
presentation family**. Write `y` for that output, `r(y)` for its vector
readout, and `e_a` for the input anchor. The full-output theorem proves

\[
\begin{gathered}
 \operatorname{Realizes}(A,l,P),\quad P(s)=\operatorname{some}(y),\\
 \forall U\in SU(n),\ Ue_a=e_a\ \Longrightarrow\
 \left\{\begin{array}{l}
 g_U\text{ is continuous},\\
 \exists p,q\in A(s),\quad A(s,p,j)=g_U A(s,q,j)
       \quad\text{eventually},\\
 r(g_Uy)=U r(y),
 \end{array}\right.\\
 r(y)\notin\mathbb C e_a
 \quad\Longrightarrow\quad n=2.
\end{gathered}
\]

English: two allowed presentations of the same input have calculated
transported values. Their common limit fixes the actual output under that
transport. The readout therefore is fixed by every determinant-one unitary
fixing the anchor. Its transverse part
`w = r(y) - r(y)(a) e_a` is nonzero by noncollinearity and inherits that
fixedness. The existing stabilizer obstruction excludes n > 2; the same
nonzero transverse vector excludes n = 1. There is no separately supplied
companion, orthogonality hypothesis, quadratic, or lower dimension bound.

`dimension_two_of_actual_presentations` uses this full-output chain.
`dimension_two_of_actual_readout_presentations` is a weaker analytic interface:
it only requires a continuous vector readout and the calculated stage equation
`r(A(s,p,j)) = U r(A(s,q,j))`. It needs neither whole-output Hausdorffness nor
a separate output-transport map or readout-covariance input.

Status: **proved-conditional bridge**. The evaluated presentation identity
and noncollinearity are construction obligations concerning that same actual
output. `Realizes` does not manufacture either. The existing determinant-to-
noncollinearity results in `ProducedPhaseReconstruction` use `Fin 2` and
cannot serve as arbitrary-dimensional suppliers. No datum axiom has changed;
the frozen selection manuscript and source archive remain untouched.

Validation: full `make check` passed with 3,183 build jobs, 116 check files,
1,275 theorem dependency reports, and all four exact calculation suites.
The three new reports use only standard Lean axioms. The integration example
supplies the readout endpoint from the actual CH2/CP2 successor for both signs,
every unit frame phase, and arbitrary indexed axial content. Since that
constructor already uses `Fin 2`, this verifies the connections rather than
supplying an arbitrary-dimensional necessity argument. No checked source
changed during the run. See the
[verification record](../../checks/master-presentation-selection-verification.json)
and [full log](../../checks/master-presentation-selection-make-check.log).

October 7, reversible presentation transport connected to actual readouts:
[SectionPresentationTransport](../../Drk/Papers/NoFreeParameters/SectionPresentationTransport.lean)
now makes the coefficient-preserving reindexing explicit. For every unitary
matrix U, every allowed expansion e and every label w,

\[
 (U_*e)(Uw)=e(w),\qquad (U^\dagger)_*(U_*e)=e.
\]

English: transport changes the labels, retaining their complex coefficients.
Allowedness follows from the transported section equation; the adjoint gives
the inverse. No uniqueness of an expansion is required. The new
`fixedPresentationEquiv` identifies the transported allowed family with the
original family when the **whole packet** is fixed.
`testPacketPresentationEquiv` discharges that fixedness for the symmetric
packet using unitary, determinant-one, anchor-fixing transport. These results
hold in arbitrary dimension and retain every indexed content slot.

[IntrinsicPresentationTransport](../../Drk/Papers/NoFreeParameters/IntrinsicPresentationTransport.lean)
connects this same-input reindexing to the calculated evaluation law:

\[
 F=Q(u,v),\quad G=Q(Uu,Uv)=UFU^\dagger,\qquad
 \operatorname{Eval}_{G}(U_*e)=T_U\operatorname{Eval}_{F}(e).
\]

English: the moved matrix is recomputed from both moved displacements. Fixing
the packet alone does not identify G with F, because the arbitrary second
displacement v is not a field of that packet. This step does not replace that
calculation by an assumed matrix identity.

[ActualPresentationTransport](../../Drk/Papers/NoFreeParameters/ActualPresentationTransport.lean)
supplies the connection for the implemented CH2/CP2 rule: the companion is
calculated from the same carried anchor and frame phase. Its
`stateGenerator_intertwines` proves GU = UF, with both matrices read from their
respective carried states. `phaseAxisCandidate_reindexed_stage` constructs an
explicit reindexed presentation of the same symmetric input and derives its
evaluated matrix conjugacy.

Finally, `SymmetricGeneratorConnections.readout_transport_of_presentations`
passes a calculated eventual conjugacy between two allowed presentations
through `Realizes`, using continuity of the readout and uniqueness of its
matrix limit. The existing fixed-input theorem is its specialization.
`phaseAxisCandidate_realized_readout_fixed` supplies the calculated stages,
packet fixedness and readout continuity for the actual construction. Its
conclusion holds for any proposal realizing **that same presentation family**;
no covariance premise or freely chosen F/G pair is added.

Scope: reindexing, fixed-packet allowedness, intrinsic-pair transport, and the
limit bridge hold in arbitrary dimension. The state-derived companion and
actual endpoint use the implemented Fin 2 construction. This does not assert
that an opaque arbitrary-dimensional presentation family computes that return.
No datum fields or axioms have changed.

Validation: targeted checks and full `make check` passed: 3,182 build jobs,
115 check files, 1,272 theorem dependency reports, and all four exact
calculation suites. The four affected modules account for 41 reports (14
added); all use only standard Lean axioms. No checked source changed during
verification. See the [verification record](../../checks/fixed-input-presentation-transport-verification.json)
and [full log](../../checks/fixed-input-presentation-transport-make-check.log).

October 7, removing the prescribed-flow identification:
[SymmetricGeneratorConnections](../../Drk/Papers/NoFreeParameters/SymmetricGeneratorConnections.lean)
now has one canonical endpoint, `dimension_eq_two_of_actual_limits`. It uses
the actual matrix readout directly. The former represented-flow endpoint,
its `hmatrix` hypothesis, and the duplicate `dimension_eq_two_of_actual_readout`
name have been removed from the live API. Existing exponential results in
other modules remain available for constructions that need them.

Write y(t) for the actual output and M(t) for its continuous matrix readout.
The proof uses

\[
 M(0)=I,\qquad M'(0)=Q,\qquad Q^2=\kappa I,\quad\kappa\ne0.
\]

English: the base value, derivative and quadratic are calculated from the
actual output family. No equality between M(t) and a separately defined
exponential is needed. `generator_covariance_of_actual_limits` obtains
\(UQU^\dagger=Q\) by differentiating the actual readout identity already
established by common-limit uniqueness. Phase transport and return give
\(\det M(t)=1\); differentiation at the identity supplies
\(\operatorname{tr}Q=0\). The existing algebraic theorem then selects \(n=2\).

The end-to-end construction check now calls this canonical endpoint using
`actual_supplier_certificate`. Removing the stronger flow-identification
premise does not remove the genuine calculation obligations: derivative,
quadratic, stage covariance and phase transport still concern the same
actual readout. They are supplied for the implemented Fin 2 construction;
universal suppliers in arbitrary dimension are not claimed.

Validation: targeted compilation and full `make check` passed: 3,181 build
jobs, 114 check files, 1,258 theorem dependency reports, and all four exact
calculation suites. The three refactored module reports use only standard
Lean axioms; no checked source changed during verification. See the
[verification record](../../checks/hmatrix-elimination-verification.json)
and [full log](../../checks/hmatrix-elimination-make-check.log). Historical
verification records below are preserved unchanged.

October 7, actual-presentation and flow suppliers from the reproductive construction:
[ActualReproductiveSuppliers](../../Drk/Papers/NoFreeParameters/ActualReproductiveSuppliers.lean)
now connects the actual evaluated presentations, carried phase, recursive
regeneration, and a differentiable matrix comparison from the **same implemented
successor**. No datum fields, normalization, external label maps, or assumed
stage-covariance laws are added.

**The actual readout.** A one-step quarter return Q cannot itself be an
identity-base flow: Q squared is -I, whereas the flow at parameter zero is I.
Instead, vary the input frame phase by delta(t) = exp(it) delta, retain its
anchor and every indexed axial section, and compare its actual regenerated
return with the base return. Write y(t) for the actual kernel/state output.
[ActualRelativeReturn](../../Drk/Papers/NoFreeParameters/ActualRelativeReturn.lean)
calculates

\[
 F(t)=Q_{\delta(t)}Q_\delta^\dagger
     =\operatorname{diag}(e^{-it},e^{it}),\qquad
 F(0)=I,\qquad \det F(t)=1.
\]

English: F is obtained by reading the matrix reconstructed from y(t), then
comparing it with the fixed base return. It is not a replacement successor.
The phase parameter is not identified with discrete reproductive time. The
relative comparison is not asserted to transport every source-state field;
that role belongs to the original quarter return.

Its calculated velocity, denoted J here to distinguish it from Q, satisfies

\[
 J=F'(0)=\operatorname{diag}(-i,i),\qquad
 J^\dagger=-J,\qquad J^2=-I,\qquad J\ne0,\qquad \operatorname{tr}J=0.
\]

English: differentiate the explicit comparison of actual outputs. Trace zero
is also derived by differentiating its determinant-one identity. The actual
successor preserves the input frame phase delta(t); that phase is nonzero
and is distinct from the transport determinant 1. The comparison satisfies
this same phase-transport identity because its calculated determinant is 1.

**Actual presentation covariance.**
[ActualPresentationNaturality](../../Drk/Papers/NoFreeParameters/ActualPresentationNaturality.lean)
proves that every expansion of every indexed section yields the regenerated
input matrix. Transport of the complete specification supplies evaluated
naturality. For unitary W fixing the anchor with determinant one, the full
axial packet is fixed, including every indexed section. Both allowed
presentations therefore belong to the same input family, and the relative
readouts satisfy, at every stage j,

\[
 \mathcal R_\delta(A(s,p,j))
   =W\mathcal R_\delta(A(s,q,j))W^\dagger.
\]

English: both the output return and the base return transform together in
the comparison. The required stage identity is calculated; it is not inferred
from determinism alone. Generator regeneration and the same-family identities
remain valid at every recursive event. `relative_readout_at_future_event`
proves the same F(t) is read from any later successor, without freezing its
whole state or sections.

**Continuity and the final interface.**
[ActualStateTopology](../../Drk/Papers/NoFreeParameters/ActualStateTopology.lean)
uses the ordinary product topology on all existing state fields. It is
Hausdorff and makes the polynomial matrix readout continuous. Equal present
sections with different frame phases remain distinct. This is a concrete
topology calculation, not an assertion that pointwise presentation convergence
implies continuous parameter dependence or continuous spatial differentiation.

`actual_supplier_certificate` packages admission, actual outputs, Realizes,
continuous readout, derivative, quadratic, trace, phase return/transport, and
evaluated covariance. Its only construction inputs are the kernel sign, indexed
axial labels, and a unit carried phase. The new reusable endpoint
`SymmetricGeneratorConnections.dimension_eq_two_of_actual_limits` consumes
these matrix-level facts directly; it does not require an identification with
an abstract represented exponential or ScalarConclusions for a different Q.

Status: **proved suppliers for the implemented Fin 2 construction**. The
end-to-end regression instantiates the direct endpoint with those calculated
suppliers; its conclusion is the already fixed constructor dimension. It checks
that the interfaces connect, rather than proving arbitrary-dimensional
necessity anew. The existing dimension-variable constructed-selection theorem
remains the classification result for its intrinsic-pair family. Extending the
new suppliers to a different dimension-variable construction remains open.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
114 check files, 1,259 dependency reports, 3,183 build jobs, and all four
exact-arithmetic suites. All 36 new theorem reports use only standard axioms.
The end-to-end regression discharges every input of the direct matrix endpoint
with these calculated suppliers. No proof sources changed during verification.
See the [verification record](../../checks/actual-reproductive-suppliers-verification.json).

October 7, unique rule, unique history, and carried-frame equivalence:
[ConstructedUniqueness](../../Drk/Papers/NoFreeParameters/ConstructedUniqueness.lean)
and [CarriedFrameEquivalence](../../Drk/Papers/NoFreeParameters/CarriedFrameEquivalence.lean)
extend the constructed selection result in the three requested directions.
The full generating specification below remains the same; no datum fields or
new selection assumptions are introduced. Fix a kernel sign and indexed-content
type, write D for the admitted states, and C(s,y) for that specification.

**Unique rule.** `exists_unique_rule` proves

\[
 \exists! F:D\longrightarrow(\mathcal K\times\mathcal S),\qquad
 \forall s\in D,\ C(s,F(s)).
\]

English: there is exactly one complete output rule satisfying the defining
equations on the admitted domain. `rule_eq_actual` identifies every such rule
with the implemented output at each admitted input. This does not constrain
how an arbitrary function is defined on non-admitted inputs.

**Unique recursive history.** `history_eq_iterates`,
`history_kernel_and_admission`, and `exists_unique_history` prove

\[
 \Sigma_0=s\ \land\
 \forall r\in\mathbb N,\ C(\Sigma_r,(K_r,\Sigma_{r+1}))
 \ \Longrightarrow\
 \forall r,\quad K_r=K,\quad\Sigma_r\in D,\quad\Sigma_r=\operatorname{next}^{r}(s).
\]

For every admitted initial state, existence and uniqueness are packaged as

\[
 \forall s\in D,\quad \exists!\bigl((\Sigma_r)_{r\in\mathbb N},(K_r)_{r\in\mathbb N}\bigr),
 \quad\Sigma_0=s\ \land\ \forall r,\ C(\Sigma_r,(K_r,\Sigma_{r+1})).
\]

English: both the whole-state sequence and every returned kernel are uniquely
determined by the initial admitted state. The proposed sequence K_r is arbitrary
in the hypotheses; its exactness is derived. No equality between successive
whole states is imposed. Existence comes from the already proved reproductive
branch, and uniqueness follows by induction using complete output uniqueness.

**Unique coordinate change of the carried frames.** For unit anchors u_1,u_2
and unit carried phases delta_1,delta_2, let

\[
 B_j=[u_j,\mu_{\delta_j}(u_j)],\qquad U=B_2B_1^\dagger.
\]

`existsUnique_coordinateChange` and `sharedReturn_coordinateChange` establish

\[
 U^\dagger U=I,\qquad Uu_1=u_2,\qquad \det(U)\delta_1=\delta_2,
 \qquad Q_2=UQ_1U^\dagger.
\]

English: exactly one unitary matrix transports the anchor and its carried
determinant phase between these frames; the companion need not be supplied
independently. That same matrix conjugates the reproductive return. Its
determinant transports the frame phase and need not equal one when the two
frame phases differ. The reproductive return's determinant remains one.
Identity and composition laws hold exactly, without a projective multiplier.

`state_eq_frame_transport_iff` states the necessary whole-state comparison:
for this calculated U, two admitted states coincide under coordinate transport
if and only if every indexed section also matches under the same transport.
For two histories satisfying C at every event, `histories_frame_equivalent`
then proves

\[
 \Sigma^{(2)}_0=U\cdot\Sigma^{(1)}_0
 \ \Longrightarrow\
 \forall r,\quad\Sigma^{(2)}_r=U\cdot\Sigma^{(1)}_r.
\]

English: the same coordinate change identifies the complete histories, with
all content retained. Different content on an identical frame is not erased
by this theorem. Regression examples check both a genuinely changing state
with exact kernel return and two identical-frame states whose different
content prevents coordinate equivalence.

Status: **proved for the existing complete constructed specification**, separately
for each kernel sign. This strengthens uniqueness within that construction;
it does not classify arbitrary abstract DRK rules, identify distinct initial
contents, select one kernel sign, or add a dimension-one exclusion to the
existing n >= 2 selection theorem.

Validation: targeted compilation and `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4
make check` passed: 110 check files, 1,223 dependency reports, all four
exact-arithmetic suites, and 3,179 build jobs. All 19 new public theorems
are audited and use only standard axioms. No proof sources changed during
verification. See the
[verification record](../../checks/constructed-uniqueness-verification.json).

October 7, symmetry of the defining specification, then of its unique output:
[ReproductiveSpecificationSymmetry](../../Drk/Papers/NoFreeParameters/ReproductiveSpecificationSymmetry.lean)
proves this order directly for the full implemented CH2/CP2 reproductive
construction on its admitted domain. No covariance of the successor or of the
previous presentation values is used to prove preservation of the specification.

`Specification(s,y)` is stated independently of `P.action` and `P.successor`.
For an admitted state s, it quantifies a companion mu satisfying

\[
 \langle u,\mu\rangle=0,\qquad \det[u,\mu]=\delta,
 \qquad Q=u\mu^\dagger-\mu u^\dagger+
                \operatorname{tr}(u\mu^\dagger-\mu u^\dagger)I.
\]

The same Q computes the returned kernel, the successor's internal kernel,
the produced anchor and every indexed section. The successor phase equals
the entering phase. For **every** finite expansion of each input section,
the output section is the same coefficient sum at the Q-transported labels.
The relation therefore fixes the entire output pair, not just a kernel or
anchor readout. It is the generating specification of this particular
construction; its single-pair return is not asserted to follow from every
abstract `ClosureProposal`.

The checked proof chain is

\[
 C(s,y)\Longrightarrow C(Ws,\widehat W y),\qquad
 C(s,y_1)\land C(s,y_2)\Longrightarrow y_1=y_2,
\]
\[
 F(Ws)=\widehat W F(s),\qquad
 Ws=s\Longrightarrow\widehat W F(s)=F(s).
\]

English: transport the companion witness to W mu, prove preservation of
orthogonality and the frame determinant, calculate the conjugation of Q,
and transport every kernel and section equation. Uniqueness of the companion
and of all output fields then forces output covariance. The first implication
is `specification_transport`; the actual successor consequence is
`successor_covariant_of_specification`, obtained through the generic unique-output
lemma. The complete kernel/state pair is transported, including its first
component. Under a coordinate change W the frame phase becomes det(W) delta;
this is distinct from the determinant-one reproductive return Q.

`specification_iff_actual_output` proves exact agreement with the admitted
graph of our existing action. `recursive_specification` supplies a nonempty
domain, a unique output at every admitted input, exact kernel return, renewed
admission, and a predecessor. `history_covariant_of_specification` carries the
derived symmetry through every reproduction. The finite presentation values
and their common limits are connected to this same specification by
`presentation_values_transport` and `specification_iff_presentation_limit`.
The topology in the latter is only for identifying limits; the direct
specification and covariance proofs need no continuity premise.

[SpecificationSymmetry](../../Drk/Papers/DistinguishedReproducingKernel/SpecificationSymmetry.lean)
also provides a reusable abstract analytic bridge. Reversible transport of
all allowed presentations, a calculated transport law for their evaluated
values, and a homeomorphism of outputs imply preservation of `StableAt`.
`Realizes` then yields equivariance of the partial action, including its
undefined domain. These suppliers remain explicit for an arbitrary realization.
Calling an arbitrary function field parameter-free does not supply them.
The three generic relation/uniqueness lemmas themselves require no axioms.

Status: **proved for the complete constructed specification**; reusable
abstract presentation theorem **proved conditional on its transport suppliers**.
No core interface fields were added. The completed construction-family
selection below is unchanged; this adds a specification-first symmetry proof.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
108 check files, 1,204 dependency reports, and all four exact-arithmetic
suites. All 20 new reports use only standard axioms; the three pure
relation/uniqueness lemmas require none. No proof sources changed during
verification. See the
[verification record](../../checks/specification-symmetry-verification.json).

October 7, completed selection for the constructed reproductive rule:
[ConstructedSelection](../../Drk/Papers/NoFreeParameters/ConstructedSelection.lean)
is the main endpoint for the requested scope. In the dimension-variable
construction already implemented by `GlobalReturnSelection.proposal`, a
nonempty reproductive branch exists **if and only if the complex dimension
is two**. The theorem covers both canonical kernel signs.

Let \(\mathcal C_{\varepsilon,m}\) denote precisely this family of proposals,
with arbitrary carried state content and successor map, dimension
\(n=m+2\), and its calculated return
\(Q=uv^\dagger-vu^\dagger+\operatorname{tr}(uv^\dagger-vu^\dagger)I\).
Then `reproductive_branch_iff_dimension_two` proves

\[
 \forall\varepsilon\in\{-,+\}\;\forall m\in\mathbb N,\quad
 \bigl(\exists P\in\mathcal C_{\varepsilon,m}\;\exists D,
       \operatorname{ReproductiveBranch}(P,D)\bigr)
 \ \Longleftrightarrow\ m+2=2.
\]

English: among the dimension-at-least-two versions of this reproductive
construction, exactly dimension two supports an admitted recursive history.
Existence is witnessed by the actual whole-state successor, including its
carried kernel, frame and indexed sections. This is an existence theorem for
the family; it does not claim that arbitrary choices of the pair or successor
work in dimension two.

The minimal proof is:

1. **Same kernel and actual event.** Proper carriage identifies the internal
   kernel with the maintained \(K\). Exact output of the constructed action
   therefore gives \(K(Qz,Qw)=K(z,w)\).
2. **Calculated quadratic.** `KernelReturnRigidity.unitary_of_kernel_return`
   gives \(Q^\dagger Q=I\). The constructed generator is already proved
   skew-adjoint, hence \(Q^2=-I\).
3. **Dimension obstruction.** `QuadraticCommutatorSelection.dimension_two`
   applies to that same trace-corrected pair generator. Its nonzero scalar
   square forces dimension at most two; \(n=m+2\) yields \(n=2\).
4. **Surviving recursive construction.** `GlobalReturnSelection.ch2_branch`
   supplies a nonempty branch in dimension two with predecessors and exact
   repeated kernel return. The whole state need not be fixed.

`dimension_two_of_exact_event` proves that one exact event already suffices
for necessity. The biconditional obtains that event from the branch and uses
the actual CH2/CP2 construction for sufficiency. No separate quadratic,
trace-balance, covariance, noncollinearity, continuous-flow or C7 premise is
needed by this endpoint.

`implemented_history_eq_selected_sector` identifies every iterate of the
successor that recomputes its generator from the carried state with its
selected fixed sector. `implemented_recursive_evaluation_certificate`
packages exact recursive output, realization by the actual finite section
presentations, and evaluated presentation covariance at every event. The
Hausdorff output topology used for this analytic certificate is not an input
to the dimension-selection biconditional.

**Scope.** This completes selection within our constructed family, as
requested. The noncompact sign gives CH2 and the compact sign gives CP2.
Choosing between signs, excluding dimension one, and classifying other
possible reproductive constructions are separate statements. The generic
naturality and stabilizer routes below remain supporting work toward that
stronger classification; their open connections do not block this completed
main path. No core-datum field or new axiom was introduced.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
106 check files, 1,184 dependency reports, and all four exact-arithmetic
suites. All four new reports use only standard axioms. No proof sources
changed during verification. See the
[verification record](../../checks/constructed-selection-verification.json).

Supporting route toward classification beyond the constructed family:

October 7, evaluated naturality without a closed successor formula:
[KernelEvaluationNaturality](../../Drk/Papers/NoFreeParameters/KernelEvaluationNaturality.lean)
calculates transport of raw kernel evaluations in arbitrary dimension.
For a finite sampling packet, put

\[
 E_{x,c}(f)(z)=\sum_i c_i K(z,x_i)f(x_i),\qquad
 (T_Uf)(z)=f(U^\dagger z).
\]

Exact unitary invariance of the selected signed kernel gives

\[
 E_{Ux,c}(T_Uf)=T_U E_{x,c}(f).
\]

English: move every sampled point and the complete input section together.
Expanding the evaluated sum proves the equality, without an F/G formula or
an assumed matrix intertwining. If scalar weights are computed by any fixed
rule from the carried frame phase and all sampled kernel comparisons, their
invariance under determinant-one transport is also calculated. The frame
phase delta remains distinct from the transport determinant.

The proof extends by induction to feeding produced sections into subsequent
evaluations, with distinct sampling points and weights at each event. It
passes to actual pointwise limits without differentiating a limit or assuming
continuous dependence on phase. `Finite.actual_readout_covariant` uses the
same `Analytic.Realizes A l P` to identify those limits with actual section
readouts. `Finite.label_actions_intertwine_of_limits` then recovers
G U = U F from all coordinate-section probes, without prescribing either
matrix's formula or assuming this relation.

The integral proof calculates

\[
 \mathcal E_K(T_Uf)=T_U\mathcal E_K(f),\qquad
 \mathcal E_K(f)(z)=\int K(z,x)f(x)\,d\mu(x).
\]

Integrability is transported explicitly. For the existing fixed weighted
Hausdorff measure prescription, the same kernel metric readout supplies
measure preservation; no replacement measure or scalar normalization is used.

Scope: these are evaluated construction theorems. The finite contraction is
not silently substituted for the whole-state successor. The actual-readout
bridge retains the calculated formulas expressing the relevant A.value
readouts as these contractions. An arbitrary generic presentation family is
not yet proved to evaluate by this recipe, and the theorem supplies neither
nonzero response nor a scalar quadratic. Thus universal DRK selection remains
open while this formula-free evaluated-naturality mechanism is proved.

In particular, the existing transported integral inserts F inside K(z,Fx),
and the concrete finite successor inserts Q_s in each label k_{Q_s w}.
The raw reproducing integral fixes kernel sections; its covariance does not
generate either inserted transport. The new quadrature sum and the existing
transported input-expansion sum are different constructions. Their actual
identification, including every state-derived transport operation, cannot
be replaced by calling both of them kernel evaluation.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
105 check files, 1,180 dependency reports, and all four exact-arithmetic suites.
All 17 new reports use only standard axioms. No proof sources changed during
verification. See the
[verification record](../../checks/kernel-evaluation-naturality-verification.json).

October 7, dimension selection from the one-anchor stabilizer:
[SymmetricGeneratorSelection](../../Drk/Papers/NoFreeParameters/SymmetricGeneratorSelection.lean)
proves the algebraic endpoint without the single-pair commutator formula.
For a coordinate anchor u=e_a, define

\[
 G_u=\{W: W^\dagger W=I,\ \det W=1,\ Wu=u\}.
\]

The checked implication is

\[
 (\forall W\in G_u,\ WQW^\dagger=Q)
 \ \land\ \operatorname{tr}Q=0
 \ \land\ Q^2=\kappa I
 \ \land\ \kappa\ne0
 \quad\Longrightarrow\quad n=2.
\]

English: all matrices and constraints concern the same Q. If n>2,
determinant-one phase diagonals force its off-diagonal entries to vanish,
and signed coordinate swaps force a common eigenvalue c on u's complement.
Its remaining anchor eigenvalue lambda then obeys

\[
 \lambda+(n-1)c=0,\qquad \lambda^2=c^2=\kappa,
 \qquad n(n-2)\kappa=0.
\]

This contradicts n>2. The nonempty coordinate anchor excludes n=0, and
trace zero together with the nonzero square excludes n=1. Scalar complement
action is derived, not supplied. No skew-adjointness, noncollinearity,
frequency normalization, or intrinsic pair identification is used by this
algebraic endpoint. Its group is the full one-anchor stabilizer, not merely
the stabilizer of span{u,Qu}.

[SymmetricGeneratorConnections](../../Drk/Papers/NoFreeParameters/SymmetricGeneratorConnections.lean)
now connects the endpoint directly to the matrix readout of actual outputs.
Presentation covariance first passes to that readout through uniqueness of
limits; differentiating the resulting equality gives covariance of its
actual derivative. The nonzero frame phase is canceled from the same
readout's transport-and-return equations to obtain determinant one, whose
derivative supplies trace zero. The derivative's calculated nonzero scalar
quadratic supplies the remaining algebraic restriction.

The current canonical endpoint has no prescribed-flow identification,
representation map, abstract operator algebra, or separate exponential.
Its actual presentation-stage law, readout continuity, identity base value,
derivative, nonzero quadratic, and phase transport/return remain explicit
construction calculations. ActualReproductiveSuppliers supplies them for the
implemented branch. This is a conditional arbitrary-dimensional endpoint;
its concrete Fin 2 instance does not establish universal full-DRK necessity.
No core-datum field or custom axiom is added. The verification below records
the earlier version; the current refactor is recorded at the top of this map.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
104 check files, 1,163 dependency reports, and all four exact-arithmetic
suites. All 17 new reports use only standard axioms, and no proof sources
changed during verification. See
[the verification record](../../checks/symmetric-generator-selection-verification.json).


October 6, combining the existing return restrictions to derive noncollinearity:
[PairReturnTransversality](../../Drk/Papers/NoFreeParameters/PairReturnTransversality.lean)
connects the full intrinsic quadratic to the missing transverse witness.
Invertibility of an arbitrary F was insufficient; the already proved
single-pair structure and exact return give a stronger conclusion together.

For arbitrary candidate dimension n=m+2, put

\[
 A=uv^\dagger-vu^\dagger,\qquad Q=A+\operatorname{tr}(A)I.
\]

The new implication is

\[
 Q^2=cI\ \land\ c\ne0
 \quad\Longrightarrow\quad
 \neg\exists\lambda\in\mathbb C,\ Qu=\lambda u.
\]

English: the existing shifted-quadratic theorem forces A to be nonsingular.
If Qu were collinear with its own defining anchor u, the calculated pair
action would force v to be collinear with u. Then A would have rank at most
one and determinant zero, contradicting nonsingularity. This proof does
not first assume or establish n=2, and it does not add a transversality,
trace-balance, determinant-one, or frame-independence premise.

For the same finite return F=aI+bQ, its existing b≠0 condition transfers
this conclusion to Fu. `noncollinear_twoTerm_of_local_kernel_return`
derives the quadratic from local exact kernel reproduction, using the
existing nonzero Q and b. `noncollinear_of_reproductive_branch` instead
obtains Q²=-I directly from the dimension-variable `GlobalReturnSelection`
branch, with no independently supplied quadratic or nonzero Q.

The produced-section bridge then calculates

\[
 L_{m+3}(T_Q k_{ru})=rQu\notin\mathbb Cu\qquad(r\ne0).
\]

English: the noncollinear vector is read from the evaluated marker section.
The actual-output theorem uses the SAME proposal's realized presentations
and their calculated section values. It identifies the complete limit
section before decoding. It does not substitute a second action or equate
an arbitrary `next` field with Qu.

This closes the independence obligation within the identified intrinsic
return family. The universal construction still has to supply that same
return/presentation calculation and the actual output's stabilizer
covariance. The new result does not infer those from `Realizes` alone.
No datum field or axiom was added; earlier selection paths remain intact.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
102 check files, 1,146 dependency reports, and all four exact-arithmetic
suites. The 16 reports across this bridge and the decoding module below
use only standard axioms; no proof sources changed during verification.
The integration example feeds the actual decoded witness to the existing
stabilizer selector without a separate noncollinearity premise. See the
[verification record](../../checks/presentation-decoded-rank-verification.json).

October 6, spatial decoding of finite presentations and their actual limits:
[PresentationDecodedRank](../../Drk/Papers/NoFreeParameters/PresentationDecodedRank.lean)
calculates the proposed independence test. It corrects the inference that an
invertible generating matrix makes the decoded columns of an axial packet
independent. Invertibility preserves independence already present in the labels.

For either signed kernel, any dimension n, nonzero degree p, and every
allowed finite expansion e of k_w,

\[
 L_p(\operatorname{evaluate}_F(k_w,e))=Fw.
\]

English: the finite expansion evaluates to the same transported section
k_(Fw), independently of its coefficients' presentation. If these evaluated
sections converge pointwise to f, uniqueness first identifies f with k_(Fw).
The spatial decoder is then applied to that equality. No derivative is
interchanged with a limit, and no phase-family continuity is required.

`label_of_realized_output` connects this calculation to the actual output of
the same `Analytic.Realizes` action. Its premises explicitly identify the
finite section readout of the allowed presentation stages and require that
readout to be continuous. Those premises are not inferred from `Realizes`
alone. The regression check also computes the label of actual produced
content for any P realizing the existing generated presentations.

For the complete axial family, the calculated consequence is

\[
 \forall i,\quad L_p(T_\Sigma k_{c_i u})=c_i Fu.
\]

English: every produced label lies on the same output line, even if F is
invertible, unitary, or mixes coordinates. An output-only square decoded
frame therefore has zero determinant for n at least two. This includes the
CH2 constructor; its previously verified nondegenerate frame uses entering
AND produced sections rather than output sections alone.

Selecting both consecutive events instead gives

\[
 B_j=\alpha_j u+\beta_j Fu,
 \qquad B=[u\ \ Fu]
       \begin{bmatrix}\alpha_1&\cdots&\alpha_n\\
                       \beta_1&\cdots&\beta_n\end{bmatrix},
 \qquad \operatorname{rank}B\le2.
\]

English: the explicit two-factor matrix product proves the bound. The
theorem `evaluated_consecutive_frame_det_zero` calculates these labels from
the actual finite evaluations, allowing each selected column to come from
the source or next output. For n greater than two its determinant is zero.
This conclusion needs no assumptions about the rank of F.

This bounds the selected frame, not the ambient geometry. To conclude n at
most two, a separate result must establish that this selected frame is
nondegenerate as an ambient frame. Alternatively, the existing weaker
selector needs one noncollinear actual decoded vector with the required
anchor-stabilizer fixedness. The intrinsic-return conjunction above now
supplies noncollinearity before dimension selection, and the concrete CH2
constructor supplies it throughout its history. Invertibility of a generic
F alone does not supply it.

Further recursive events introduce the possible labels F^2u, F^3u, and so
on when F is retained. A two-event rank calculation is not exhaustion of
that complete history. Confinement of all later labels to the same plane
requires a proved recurrence identity for that same action. None of these
selected-frame calculations alone is a returned-kernel defect or a full DRK
counterexample. `ClosureProposal` remains unchanged, and no universal
`VolumeReconstruction` certificate is asserted from this rank calculation.

Validation: the module and its nine theorem reports passed the full check
recorded above, with warnings treated as errors and standard axioms only.

October 6, narrower nondegeneracy from consecutive produced sections:
[ProducedFrameNondegeneracy](../../Drk/Papers/NoFreeParameters/ProducedFrameNondegeneracy.lean)
calculates the Gram matrix of the actual decoded frame without using the
stronger determinant-equals-phase theorem. The existing datum and previous
selection paths are unchanged.

Let f_m be one retained indexed marker section at event m, initially
f_0 = k_(r u_0), with r nonzero. Let d_r decode its label by the existing
spatial first derivatives and undo the known marker coefficient r. Define

\[
 B_m=[d_r(f_m),-d_r(f_{m+1})].
\]

English: both ordered columns come from the contents of two consecutive
actual states. Neither column is a newly supplied companion; the readout
does not inspect the stored determinant phase. Dividing by r decodes the
marker label and does not rescale the maintained kernel or the sections.

For the implemented CH2/CP2 successor, the theorem is

\[
 \forall\Sigma_0,i,r,\quad
 \bigl[\operatorname{GluedAdmitted}(\Sigma_0)\land r\ne0
       \land f_0=k_{r u_0}\bigr]
 \ \Longrightarrow\quad
 \forall m\in\mathbb N,\quad B_m^\dagger B_m=I
       \land\det B_m\ne0.
\]

English: the same full successor propagates admission and the marker
relation. Its calculated action identifies the decoded columns with the
unit anchor and its orthogonal unit companion. Hence their Gram matrix is
the identity. Taking determinants gives
\(\overline{\det B_m}\det B_m=1\), which rules out degeneracy directly.
No equation \(\det B_m=\delta\) is used. The stored frame phase still affects
the actual successor; it has not been discarded from the construction.

The raw labels also give a nondegenerate frame without dividing by r:

\[
 C_m=[L(f_m),L(f_{m+1})],\qquad
 C_m^\dagger C_m=|r|^2 I,\qquad \det C_m\ne0.
\]

Here L is the existing first-jet label decoder. At half radius the Gram
matrix is exactly \(\tfrac14 I\); its determinant is \(\tfrac1{16}\).
This is a rank calculation on unchanged section labels, not a normalization
of the reproductive kernel.

`same_presentations_recursive_gram` transfers this result to the entire
history of any P realizing the SAME generated presentations. The existing
limit-uniqueness theorem identifies P's successor before the Gram calculation
is applied. This is not identification with an unspecified presentation family.

The arbitrary-dimensional calculation separates preservation from generation:

\[
 K(Rz,Rw)=K(z,w),\quad B'=RB
 \quad\Longrightarrow\quad
 B'^\dagger B'=B^\dagger B,\qquad
 \det B'\ne0\ \Longleftrightarrow\ \det B\ne0.
\]

English: the same kernel return derives unitarity, and section decoding
calculates the common transport of the columns. This preserves their
geometric rank. It does not prove that a generic consecutive-event readout
supplies an independent frame. RKHS independence of the section functions is
not substituted for independence of their decoded spatial labels.

The general selection endpoint can be weakened further:

\[
 v\notin\mathbb C e_a\quad\land\quad
 \forall U\in SU(n),\ (Ue_a=e_a\Rightarrow Uv=v)
 \quad\Longrightarrow\quad n=2.
\]

English: a single actual noncollinear vector fixed by the whole anchor
stabilizer suffices; a full n-column frame is unnecessary. The theorem also
excludes n=1. Its noncollinearity and fixedness must come from the same
generic produced-content construction. The concrete Gram calculation above
uses the existing `Fin 2` successor, so it does not yet supply that witness
in unspecified dimension. An invertible ambient coordinate-probe Jacobian
cannot replace it: the probe frame also moves, giving conjugation covariance
rather than the fixed-column equation UB=B.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed.
All nine new theorem reports use only standard foundational axioms. The
complete audit passed 100 check files, 1,130 proof-dependency reports, the
3,162-job build, all frozen-source checks, and all four exact-arithmetic
suites. The snapshotted proof/build sources did not change during validation.
See [the verification record](../../checks/produced-frame-nondegeneracy-verification.json)
and [complete log](../../checks/produced-frame-nondegeneracy-make-check.log).

October 6, operator reconstruction from calculated presentation limits:
[PresentationSectionExtension](../../Drk/Papers/DistinguishedReproducingKernel/PresentationSectionExtension.lean),
[SectionExtensionCovariance](../../Drk/Papers/DistinguishedReproducingKernel/SectionExtensionCovariance.lean),
and [ActualPresentationOperator](../../Drk/Papers/NoFreeParameters/ActualPresentationOperator.lean)
connect the finite presentation calculation to the completed RKHS and the
existing actual successor. No linearity axiom is added to `ClosureProposal`.

Fix the geometric data of a configuration, and let the calculated images of
all kernel sections converge: for each label w, psi_j(w) tends to psi(w).
The finite-content readout R initially has only function type. Then

\[
 \bigl[\forall w,\ \psi_j(w)\to\psi(w)\bigr]\land
 \bigl[\forall c\text{ finitely supported},\
       \sum_w c_w\psi_j(w)\to R(c)\bigr]
 \ \Longrightarrow\
 \forall c,\quad R(c)=\sum_w c_w\psi(w).
\]

English: finite sums commute with these pointwise limits. Uniqueness of the
limit identifies the actual readout, so additivity and complex homogeneity
are results. `actual_readout_eq_of_realizes` connects this calculation to an
actual output of the same realized action through a continuous content
readout. The readout's continuity is explicit; continuity of the whole-state
successor or a phase family is not assumed.

For the same produced images, exact Gram preservation gives

\[
 \bigl[\forall z,w,\
   \langle\psi(z),\psi(w)\rangle=\langle k_z,k_w\rangle\bigr]
 \ \Longrightarrow\
 \forall c,\quad
 \|R(c)\|=\left\|\sum_w c_w k_w\right\|.
\]

English: the calculated finite readout preserves norms and respects every
linear relation between input sections. It therefore defines an isometry on
the section span. The existing dense-span construction supplies its unique
continuous complex-linear extension to the RKHS. All evaluation labels are
used; the anchor-line slice is not substituted for a dense determining set.
The finite stages themselves need not preserve Gram: the regression test
allows a vanishing error at every stage.

For the actual generated presentations, the calculation is stronger than a
conditional operator comparison. For any P realizing this same presentation
family, and every indexed content component i,

\[
 \operatorname{Realizes}(A_{\mathrm{generated}},P)
 \ \Longrightarrow\
 (P.\operatorname{successor}\Sigma)_i
   =\sum_w c_{i,w}k_{Q_\Sigma w}
   =T_\Sigma(\Sigma_i).
\]

English: the actual output is first identified as a function, before any
continuous-linear operator is supplied for P. The same calculated return
supplies the Gram identity. Each input component represented in the RKHS
then has a unique output representative with the same norm. Keeping the
kernel, determinant phase and anchor fixed while varying indexed content
proves content additivity and complex homogeneity. The geometric dependence
of the whole-state successor remains nonlinear, on the existing state type.

Finally, calculated section covariance lifts to the entire completed space:

\[
 \forall w,\ \chi(e w)=U\psi(w),\quad Uk_w=k_{e w}
 \quad\Longrightarrow\quad T_\chi U=UT_\psi.
\]

English: e is onto and U is the corresponding isometric symmetry. The moved
images' Gram identity is derived from the original one, not assumed again.
The weighted variant retains the prescribed section-line factors and their
cocycle. The arbitrary-dimensional intrinsic-pair calculation from the
previous entry now yields this identity for three generated RKHS operators:

\[
 G=Q(Uu,Uv),\quad F=Q(u,v)
 \quad\Longrightarrow\quad T_G T_U=T_U T_F.
\]

Here the existing canonical-kernel realization, represented label actions,
and original return's kernel preservation remain explicit. The matrix
conjugacy is computed; no independent conjugacy or coordinate-injectivity
premise is needed for this completed-operator result.

| Obligation | Status after this connection |
| --- | --- |
| Finite linearity from a calculated stage formula | Proved by limit uniqueness; no linearity input for the readout. |
| Boundedness and well-definedness on finite content | Derived from the same produced images' Gram identity. |
| Unique extension on all kernel sections | Connected to the existing dense RKHS extension. |
| Covariance of the extension | Derived, including the moved Gram identity and prescribed weights. |
| Actual constructed successor | Connected to this extension and its norm-preserving output, without a supplied operator for P. |
| Generic DRK produced-image rule | Still requires its actual presentation calculation. `Realizes` identifies the limit of its supplied presentations; it does not choose those presentations or their images. |
| Full-rank decoded frame | Now calculated from consecutive sections for the implemented successor, as recorded above. The generic construction must still supply its nondegenerate readout; linearity and covariance alone do not supply rank. |

The generic Gram premise is the identity of the produced section images,
not merely equality of the abstract returned kernel field. It is calculated
for the implemented successor. No new axiom, independent displacement in the
one-anchor packet, scalar normalization, strict state-growth condition, or
identification of frame determinant delta with transport determinant one is
introduced. This proves the operator reconstruction chain; it does not yet
prove universal CH2 selection.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
99 check files and 1,121 proof-dependency reports. All
24 new theorem reports use only standard foundational axioms. The
3,161-job build, 76 frozen-file checks, three publication checksums,
and all four exact-arithmetic suites passed. All 215 snapshotted proof/build
sources remained unchanged during verification. See
[the operator-extension verification record](../../checks/presentation-operator-extension-verification.json)
and [complete log](../../checks/presentation-operator-extension-make-check.log).

October 6, allowed-presentation transport in arbitrary dimension:
[SectionPresentationTransport](../../Drk/Papers/NoFreeParameters/SectionPresentationTransport.lean),
[IntrinsicPresentationTransport](../../Drk/Papers/NoFreeParameters/IntrinsicPresentationTransport.lean),
and [SectionActionIdentification](../../Drk/Papers/NoFreeParameters/SectionActionIdentification.lean)
separate and connect input allowedness, evaluated output covariance, and
identification of the represented label action. The integral connection is in
`ActualSectionPresentation.intrinsic_integral_covariant`.

For an existing carried section f, an allowed finite expansion is a finitely
supported coefficient family e with

\[
 f=\sum_w e_w k_w.
\]

English: allowedness describes the input section alone; it does not prescribe
the successor or demand a desired output. Such expansions exist precisely
when f lies in the algebraic span of the selected kernel sections. Every
indexed component of the complete packet receives an expansion.

For both signed kernels, every degree p, and every finite dimension n,

\[
 \forall e\in\operatorname{Exp}(f),\quad
 U_*e\in\operatorname{Exp}(T_Uf),\qquad
 \sum_w e_w k_{Uw}=T_Uf.
\]

English: move each label by U while retaining its coefficient. The kernel
formula proves this is an expansion of the transported section. If U is
unitary, transport is a bijection of the complete allowed-presentation
families; the adjoint recovers the original coefficient family. The original
one-anchor test packet has such expansions in every dimension. This is finite
presentability, not a new theorem of DRK admission.

For the existing intrinsic-pair construction, let
F=Q(u,v) and G=Q(Uu,Uv), with the full trace-corrected Q. Then

\[
 U^\dagger U=I\quad\Longrightarrow\quad
 G=UFU^\dagger\quad\Longrightarrow\quad GU=UF,
 \qquad G(Uw)=U(Fw).
\]

English: recomputing the same intrinsic return on the transported pair gives
the transported action. The relation between F and G is proved, not supplied
as `hconj`. It yields covariance of each evaluated expansion, the returned
internal kernel, the anchor, the determinant coefficient, and all indexed
content of the same packet. The represented packet step is proved equal to
the existing actual C2 successor after the existing `asPacket` conversion.
The frame coefficient delta is transported by det F; it is never identified
with det F. In the actual C2 construction det F=1, so delta is preserved.

With the same fixed reproducing measure, the integral bridge now derives

\[
 E_F(z,w)=\int K(z,Fx)K(x,w)\,d\mu(x),\qquad
 E_G(Vz,Vw)=E_F(z,w),
\]

where V represents U on the supplied domain. English: injective coordinates
transfer the calculated matrix relation to G(Vw)=V(Fw). Only the original
action's exact kernel return is supplied; the transported action's return is
derived. No measure substitution, scalar normalization, or independent
conjugacy premise is used. The domain maps still represent this same computed
intrinsic-pair construction; the theorem does not manufacture those maps.

There is also a route that does not specify a commutator. For p nonzero and
any radius r nonzero,

\[
 GU=UF\quad\Longleftrightarrow\quad
 \forall j,\ T_G T_U k_{re_j}=T_U T_F k_{re_j}.
\]

English: finitely many produced-section comparisons determine the whole
matrix relationship. Radius one half keeps the probes inside the noncompact
ball. These are operator-identification probes, not extra content inserted
into the symmetric packet. Computed stage covariance passes to their
pointwise limits and then the section decoder recovers the matrix identity.
No spatial derivative is exchanged with a limit and no phase-family
continuity is assumed.

| Target | Current status |
| --- | --- |
| Allowed finite-presentation transport in arbitrary dimension | Proved, including reversible transport of every indexed expansion. |
| F/G relation for the represented intrinsic return | Derived from the existing full commutator calculation; no `hconj` input. |
| Finite evaluation and fixed-measure integral covariance for that return | Connected to the derived relation. |
| Identification with the existing actual successor | Proved in C2, with its companion derived from the same phase and anchor. |
| Generic one-anchor DRK successor | Still open: its actual evaluation must be connected to a naturally transported presentation rule. Generic `Analytic.Realizes` does not itself make its presentations finite expansions or supply the intrinsic-pair formula. |
| Nondegenerate decoded consecutive-event frame | Still a separate actual reconstruction calculation. Covariance alone supplies no rank. |

No independent second vector is added to the one-anchor packet. Doing that
would change its stabilizer and would not discharge the existing one-anchor
selection theorem. The computed-pair result is a supplier for realizations
already identified with that construction; it is not an unconditional
identification theorem. The section-comparison route leaves open other
intrinsic evaluation rules whose covariance can be calculated directly.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed with
96 check files and 1,097 proof-dependency reports. The 30 new audited
declarations (28 theorems and two presentation equivalences) use only standard
foundational axioms. The 3,158-job build, frozen-source checks, and all four
exact-arithmetic suites passed. All 209 proof/build sources remained unchanged
during verification. See
[the presentation transport verification record](../../checks/presentation-transport-verification.json).

October 6, the consecutive-section frame selection bridge:
[SectionFrameReconstruction](../../Drk/Papers/NoFreeParameters/SectionFrameReconstruction.lean)
and [ProducedSectionFrameSelection](../../Drk/Papers/NoFreeParameters/ProducedSectionFrameSelection.lean)
promote the checked scratch argument into the main development. The selection
endpoint is **proved-conditional**; its actual presentation-transport and
nondegenerate reconstruction suppliers remain explicit.

For either signed kernel of degree p, with p nonzero, the first spatial jets
give a dimension-independent label decoder:

\[
 L_p(f)_j=\frac1p\overline{\left.\frac{d}{dt}f(te_j)\right|_{t=0}},
 \qquad L_p(k_w)=w.
\]

English: recover the label of an explicit kernel section from its already
produced function. This is a local chart calculation; it asserts neither
global RKHS membership for arbitrary labels nor differentiation through a
presentation limit. At p=3 in complex dimension two it agrees with the existing
phase-reconstruction decoder.

For an ordered family of these sections, let B have the decoded labels as
columns. The section transport calculation proves

\[
 B(T_Uf_1,\ldots,T_Uf_n)=U B(f_1,\ldots,f_n),\qquad
 \det B(T_Uf)=\det U\,\det B(f).
\]

English: the decoded frame has the required left covariance. This identity is
proved for arbitrary complex matrices U; unitarity is needed only in the
subsequent symmetry argument. Marker coefficients may scale this decoded
determinant; the selection bridge needs it to be nonzero. This transport law
does not identify the transport determinant with the carried phase delta.

The selection theorem reads selected indexed sections from the same entering
packet and its actual next output. The proof reads both complete states;
choosing readout slots does not remove other content. With B the resulting decoded
frame, the connected implication is

\[
 \begin{gathered}
 \operatorname{Realizes}(A,l,P),\quad P(\Sigma)=y,\quad
 \text{calculated allowed-presentation transport},
 \\
 \text{continuous output transport},\quad
 \text{coherent selected sections},\quad \det B\ne0
 \\
 \Longrightarrow\quad
 \forall U\in\operatorname{Stab}_{SU(n)}(\Sigma),\quad
 U\mathbin{\cdot}y=y\ \land\ UB=B\ \Longrightarrow\ U=I
 \\
 \Longrightarrow\quad n\le2.
 \end{gathered}
\]

English: the same-input presentation limits fix the actual output. The
calculated decoder covariance then fixes every frame column. An invertible
frame cancels from UB=B, contradicting the existing nonidentity one-anchor
stabilizers above dimension two. No separate transverse-motion premise is
used. Dimension exactly two additionally needs the lower bound excluding
dimension one.

| Result or obligation | Status and supplier |
| --- | --- |
| Recover section labels and derive frame covariance | Proved in `SectionFrameReconstruction`; the final selection endpoint has no independent `hreadout` input. |
| Connect allowed presentation transport to the actual fixed frame | Proved in `actual_frame_fixed_of_allowed_presentation_symmetry`, using the existing `Realizes` and output-fixedness theorem. |
| Select dimension at most two from consecutive-event sections | `dimension_le_two_of_consecutive_sections`, proved-conditional for the original complete symmetric packet. |
| Actual output and realization | Explicit inputs `hout` and `hreal` for the same action and presentation system. |
| Transport of allowed presentations | Finite-expansion allowedness is now proved in every dimension, and evaluated covariance is calculated for the intrinsic-pair construction above. Connecting the actual generic construction to that evaluation, or deriving its own stage covariance, remains necessary for `hcalc`. |
| Identify the selected actual sections and reconstruct a nondegenerate frame | `hsections` and `hdet` remain explicit. The nonzero determinant is that of the recovered ordered labels, not merely a separately stored scalar phase. |
| Continuity | `hcontinuous` concerns the fixed output-transport map used to pass presentation limits. No phase-family continuity or frame-readout continuity is required. |

This bridge adds no datum axiom and preserves the existing selection paths.
It does not infer an ordered frame from a nondegenerate metric tensor, or infer
functional rank from the span of section labels. The frame may use entering
and produced sections together: axial labels at a single event still decode
to a singular frame when n is at least two. Universal selection remains open
until the actual full construction supplies the listed relationships.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
93 check files, 1,067 theorem dependency reports, and all 12 newly registered
theorems. Only standard foundational axioms occurred. The full build, frozen
source verification, and all four exact-arithmetic suites passed; proof and
build sources stayed unchanged during verification. New examples check exact
agreement with the existing C2 decoder, the actual phase-i consecutive marker
frame with determinant -i/4 on both kernel branches, and cancellation for a
carried frame with arbitrary unit determinant phase. See the
[verification record](../../checks/produced-section-frame-selection-verification.json).

October 6, transversality from reconstructed phase:
the algebraic implication is now connected to the actual successor and its
recursive history in the two phase-reconstruction modules below.

\[
 \forall u,v\in\mathbb C^2,\quad
 \det[u,v]\ne0\ \Longrightarrow\ \neg\exists a\in\mathbb C,\ v=au.
\]

English: a nonzero alternating determinant excludes a produced direction
lying on the entering anchor's complex line. Applying this to the decoded
phase gives

\[
 \delta_{\mathrm{read}}=-\det[u,u'_{\mathrm{read}}]=\delta\ne0
 \ \Longrightarrow\ u'_{\mathrm{read}}\notin\mathbb C u.
\]

English: successful reconstruction of a nonzero phase from the two event
anchors proves transversality; it does not assume transverse motion.
For the implemented admitted successor, the exact cross determinant is
\(\det[u,u']=-\delta\), and admission already makes delta nonzero.
Consequently, the actual motion theorem needs only admission. A marker section
and its nonzero coefficient are needed to read that direction from content,
not to prove the direction moves transversely.

| Result | Lean theorem | Inputs and scope |
| --- | --- | --- |
| Nonzero determinant excludes collinearity | `ProducedPhaseReconstruction.nonzero_determinant_forces_noncollinearity` | Two complex two-vectors and their nonzero determinant. |
| Phase reconstruction proves transverse decoded direction | `reconstructed_phase_forces_noncollinearity` | The decoded phase equals a nonzero delta; no separate unit, regularity, or mixing premise. |
| Actual consecutive anchors have nonzero cross determinant and are noncollinear | `actual_cross_determinant`, `actual_successor_transverse` | Admission in the constructed CH2/CP2 successor only; no marker premise. |
| The same produced section recovers that transverse direction | `actual_decoded_direction_transverse` | Admission plus the existing retained marker and its nonzero coefficient. |
| Transversality holds at every transition | `RecursivePhaseReconstruction.transverse_at_each_event`, `decoded_transverse_at_each_event` | Admission propagates recursively; the decoder additionally uses the propagated marker. |
| The same presentations determine the same transverse output | `same_presentations_transverse_at_each_event` | Realization of these generated presentations; output agreement is derived. |

This is transversality between consecutive anchors. It does not imply growth
of the output label span: a packet of labels \(r_i u\) becomes \(r_i u'\),
still on one complex line. It also permits the existing four-step return.
The result is scoped to the constructed dimension-two action and does not
derive a universal reconstruction rule in arbitrary dimension. Frame
determinant delta and transport determinant one remain distinct.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
91 check files and 1,055 theorem dependency reports, including nine new
reports. Only standard foundational axioms occurred; the full build, frozen
source checks, and all four exact-arithmetic suites passed. Proof and build
sources remained unchanged throughout verification. See the
[transversality verification record](../../checks/produced-transversality-verification.json).

October 6, phase reconstructed from actual produced content:
[ProducedPhaseReconstruction](../../Drk/Papers/NoFreeParameters/ProducedPhaseReconstruction.lean)
and [RecursivePhaseReconstruction](../../Drk/Papers/NoFreeParameters/RecursivePhaseReconstruction.lean)
connect the produced sections to the carried determinant of the same CH2/CP2
successor. The decoder reads the entering anchor and an actual produced
section; it does not read the stored phase field.

For a section f, write its two first spatial derivatives and recovered label as

\[
 J_j(f)=\left.\frac{d}{dt}f(t e_j)\right|_{t=0},\qquad
 L(f)_j=\frac13\overline{J_j(f)}.
\]

English: differentiate the section at the origin in each coordinate direction.
For either signed degree-three kernel, these two derivatives recover its label
exactly: L(k_w)=w. This is a spatial readout of the already produced function,
not differentiation of a presentation limit or identification of phase with time.

Choose any retained indexed component whose entering content is \(k_{r u}\), with
known r nonzero. All other indexed content remains present. The one common
successor gives \(f'=k_{r u'}\), so define

\[
 u'_{\mathrm{read}}=r^{-1}L(f'),\qquad
 \delta_{\mathrm{read}}=-\det[u,u'_{\mathrm{read}}].
\]

English: recover the produced anchor from its section label, then recover the
phase from the alternating pairing of the entering and produced anchors. In
the implemented successor \(u'=-\mu_\delta(u)\), so both quantities agree with the
actual anchor and carried phase. Division by r decodes the known input label;
the kernel and its returned representative are unchanged.

The two determinant identities remain distinct:

\[
 \det\operatorname{frame}(\delta_{\mathrm{read}},u'_{\mathrm{read}})
   =\delta,\qquad \det Q_\Sigma=1.
\]

English: the reconstructed produced frame has the carried determinant delta;
the same matrix transporting the complete state preserves determinant. There
is no identification of delta with the determinant of that transport.

The marker relation \(k_{r u}\) is preserved by the actual successor. Induction
therefore applies this reconstruction at every transition of the same admitted
history, using u_m and the actual content at event m+1. This does not assert
that the content at each isolated event determines delta without the entering
anchor; the earlier even-event phase-witness calculation remains intact.
Exact finite-expansion presentations are connected by equality with the full
actual output, without exchanging derivatives and limits.

| Result | Lean theorem | Inputs and scope |
| --- | --- | --- |
| Decode the carried phase from produced content | `ProducedPhaseReconstruction.actual_phase_from_produced` | An admitted state of this construction, one retained section \(k_{r u}\), and \(r\ne0\). The returned phase is proved, not assumed. |
| Rebuild the actual successor frame and distinguish its determinant from the transport | `actual_reconstructed_successor_frame`, `actual_frame_and_transport_determinants` | Same state and readout; frame determinant delta and transport determinant one are proved together. |
| Reconstruct at every actual transition | `RecursivePhaseReconstruction.phase_reconstructed_at_each_event` | The initial marker relation is propagated by induction; no extra marker or phase equation is supplied at later events. |
| Connect all allowed expansions and their realized action | `presentation_phase_reconstructed_at_each_event`, `same_presentations_reconstruct_at_each_event` | Exact expansion independence supplies the same produced function. An action realizing these same presentations has the calculated output without an additional output-agreement premise. |

Scope: this derives a phase readout for the existing dimension-two construction
at arbitrary unit anchors, for both kernel signs. It introduces no new datum
axiom or transverse-motion premise and does not establish universal selection.
In particular it does not derive a global scalar-root reconstruction equation
for an arbitrary-dimensional candidate. An interior marker such as \(r=1/2\)
is suitable for the noncompact analytic test; the general section-decoding
theorem with arbitrary nonzero r is a local chart calculation at the origin.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
91 check files, 1,046 theorem dependency reports, including the 21 new reports.
Only standard Lean foundational axioms occurred. The full 3,153-job build,
76 frozen files, three publication checksums, and all four exact-arithmetic
suites passed. All 199 snapshotted proof/build sources stayed unchanged during
verification. Tests distinguish delta=i from transport determinant one on both
kernel branches, check complex marker coefficients, and reconstruct through the
fourth output using its entering third anchor. See the
[verification record](../../checks/produced-phase-reconstruction-verification.json).

October 6, full successor and presentation connection:
**the implemented CH2/CP2 reproductive construction now supplies both the
nonzero witness and its presentation covariance.** Neither is an extra input
to these construction-specific theorems. The universal necessity question
remains separate and open.

The connection uses the same whole state, including its internal kernel,
determinant phase, anchor, and every indexed content section:

\[
 \mu_{\det(U)\delta}(Uu)=U\mu_\delta(u),\qquad
 Q_{U\Sigma}=UQ_\Sigma U^\dagger,\qquad
 S(U\Sigma)=U S(\Sigma).
\]

English: reconstructing the companion after transporting the complete state
gives the transported companion. This conjugates its return matrix and makes
the whole successor commute with the symmetry. Renewal of admission then
propagates the same identity to every finite reproductive event. This is proved
in [ActualSuccessorCovariance](../../Drk/Papers/NoFreeParameters/ActualSuccessorCovariance.lean),
including `glued_successor_covariance`, `glued_iterate_covariance`, and
`actual_phase_obstruction_inputs`.

[GeneratedSectionPresentations](../../Drk/Papers/NoFreeParameters/GeneratedSectionPresentations.lean)
constructs concrete allowed presentations of this action. Each presentation
is a finite expansion of every **input** section in the maintained kernel
sections; its allowedness does not mention the output. Its evaluation is

\[
 f_i=\sum_w c_{iw}k_w
 \quad\longmapsto\quad
 f'_i=\sum_w c_{iw}k_{Q_\Sigma w}.
\]

English: transport each label by the same state-derived return, retaining its
coefficient. The kernel, phase, and anchor are calculated alongside this content
by the existing whole-state construction. Pullback linearity proves that every
input expansion gives that same actual output. `presentations_realize` therefore
proves `Analytic.Realizes`; `recursive_value_exact` connects every event to the
same renewed branch. These finite evaluations are exact, so their approximation
sequence is constant. Its index has no time interpretation.

The calculated transport of allowed expansions gives, at every stage,

\[
 [A(U\Sigma,Up)]_i(z)=[A(\Sigma,p)]_i(U^\dagger z).
\]

English: moving the whole input and its expansion has exactly the same effect
as pulling back the produced section. `transportPresentation` constructs the
moved expansion from its labels, while `presentation_covariant` and
`phase_presentation_covariant` prove the equality. There is no supplied
`hcalc` in these endpoints. For any expansions of the two phase inputs,
`presentation_witness` and `presentation_witness_ne_zero` calculate

\[
 W(-1,1;e_1/2)=
 \begin{cases}
 6272/3375,&\mathrm{CH}^2,\\
 49/32,&\mathrm{CP}^2.
 \end{cases}
\]

[ActualSectionPresentation](../../Drk/Papers/NoFreeParameters/ActualSectionPresentation.lean)
also calculates the integral representation on a supplied realized domain
with the **same** reproducing measure:

\[
 \int K(z,F_\Sigma x)K(x,w)\,d\mu(x)=K(z,F_\Sigma w).
\]

Here the domain equivalence represents the constructed return in coordinates.
The integral is proved integrable, agrees with actual successor content, and
supplies the same witness and phase covariance. No measure on all of the
noncompact coordinate space is asserted; a fixed-measure analytic realization
is an explicit input to this integral representation.

**Remaining universal identification.** These proofs close the presentation
connection for the existing dimension-two construction. They do not turn that
dimension-two constructor into a dimension-variable necessity theorem. The
source derives the determinant companion as a frame within the state; the
implemented successor uses it as the next kernel-section label. The full-datum
obligation is to derive that use, or another nonzero phase-sensitive shape
response, for a general candidate. Recursion now propagates the calculated rule
without an additional covariance hypothesis; it does not establish that every
candidate chooses this rule. No new datum axiom, state-growth condition,
noncollinearity premise, or phase/time identification has been introduced.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed.
All 89 check files and 1,025 theorem dependency reports passed, including 29
new reports from these three modules. Only standard Lean foundational axioms
occurred. The 76 frozen imported files, three publication checksums, and all
four exact-arithmetic suites passed. No snapshotted proof/build source changed
during verification. See the
[verification record](../../checks/constructed-phase-presentations-verification.json).

October 6, finite produced-section witness and recursive supplier audit:
**a two-point calculation now suffices for the conditional dimension endpoint;
the actual dimension-two successor passes it, while ordinary section projection
has zero witness at every event.**

Retain the whole axis packet, its determinant phase, and the same indexed
content readout. For actual produced sections define

\[
 W(\eta,\delta;z)
 =f_\eta(z)f_\delta(0)-f_\delta(z)f_\eta(0).
\]

English: compare the shape of the two sections using their unmodified values.
A common scalar multiplier cancels in this comparison; no division by an
evaluation, scalar normalization, or replacement kernel occurs.

| Result | Lean location | Status and exact scope |
| --- | --- | --- |
| Construct a unitary fixing the anchor and a second coordinate test line, with any unit determinant phase, when n > 2 | [FinitePhaseObstruction](../../Drk/Papers/NoFreeParameters/FinitePhaseObstruction.lean) | Proved. The third coordinate carries the prescribed phase. |
| A nonzero W forces n = 2 | Same module, `dimension_two_of_phaseWitness` | Proved conditional on calculated weighted section covariance. Distinct anchor/test coordinates exclude n = 1. No prescribed Q, quadratic, differentiability, or coherent output-section assumption. |
| Allowed presentation transport yields actual section covariance | [FinitePhasePresentations](../../Drk/Papers/NoFreeParameters/FinitePhasePresentations.lean), `actual_section_phase_covariant` | Proved from `Realizes`, actual output equations for the packets, continuous evaluations, and calculated transport of already allowed presentations. Kernel invariance alone does not supply that last calculation. |
| A calculated nonzero raw presentation limit supplies W and selects n = 2 | Same module, `dimension_two_of_presentation_limit` | Proved conditional bridge. Only products and differences of continuous evaluations pass through the limit; no derivative-limit interchange. The limit must actually be nonzero. |
| Presentation values differing by a common scalar cannot develop W in their limit | Same module, `scalar_presentations_cross_evaluation_zero` | Proved even when the scalar depends on the approximation stage. |
| The same implemented successor supplies a positive detecting event | [RecursivePhaseWitness](../../Drk/Papers/NoFreeParameters/RecursivePhaseWitness.lean) | Construction-specific. First-event W is 6272/3375 on CH2 and 49/32 on CP2; both use phases -1 and +1, input label e0/2, fixed test point e1/2. |
| The same history renews exact kernel return and propagates verified covariance | Same module | Proved. Finite-iterate covariance follows by induction using the reproductive branch and the same successor. A future nonzero W is still a construction calculation. |
| W can vanish at later events of a valid constructed history | Same module | The actual second and fourth events have W = 0. The selection criterion asks for some positive detecting event, not every event. |
| The raw reproducing integral cannot supply this witness on scalar multiples of one kernel section | [PhaseWitnessSupplierAudit](../../Drk/Papers/NoFreeParameters/PhaseWitnessSupplierAudit.lean) | Proved for the same reproducing measure and kernel: the section is fixed at every iterate, and W = 0 for any input phase-dependent scalar coefficient. This is a diagnostic of that content rule, not a full DRK countermodel. |
| A nonzero derivative of W supplies arbitrarily nearby finite witnesses | [PhaseWitnessVariation](../../Drk/Papers/NoFreeParameters/PhaseWitnessVariation.lean) | Local detection and the conditional dimension bridge are formalized. The actual first-event derivative is (192/625)i on CH2 and (27/64)i on CP2. This varies input phase at a fixed event and fixed spatial probe. |

The finite symmetry argument keeps the determinant-line multiplier explicit:

\[
 f_{\det(U)\delta}(z)=\chi(U,\delta)f_\delta(U^\dagger z).
\]

For n > 2, the constructed U fixes both the coordinate anchor and the test
point while its determinant sends delta to eta. The same scalar chi then
multiplies the evaluations at z and 0, forcing W = 0. A calculated nonzero
witness contradicts that equality. This is a presentation/response obstruction;
it is not described as a returned-kernel defect.

**Supplier audit (updated by the construction above).** Concrete finite-expansion
and integral-readout presentations now exist for the implemented geometric
successor. The generic API still does not select that successor. The working
source's explicitly defined raw integral content rule is

\[
 (P_K f)(z)=\int K(z,x)f(x)\,d\mu(x).
\]

For its reproducing sections, P_K(k_w) = k_w and P_K(c k_w) = c k_w. The new
audit proves that all finite iterates have this property, so retaining the
determinant only in c cannot supply W. The implemented geometric successor
instead has nonzero W through the existing `companion` and `sharedReturn`
definitions. Its integral representation represents that specified action;
it does not independently identify an arbitrary reproductive action with it.

The current working manuscript constructs the determinant-dual functional
and its transverse Riesz representative in the
[frame reconstruction](../../../papers/no-free-parameters/tex/dual-and-restricted-realizations.tex).
Its proved role is a frame within the same state. The missing
universal calculation is that the actual presentation makes a nonzero
shape-changing use of this functional in the produced section. Storing the
determinant in another field or as a common scalar does not establish it.

**Phase variation needs no time identification.** `IntrinsicPhaseSuccessor.phaseCurve`
varies the input's stored phase before applying one successor. Its derivative
is the response across those different inputs. The implemented reproductive
step preserves the stored phase along its own orbit; its Hamiltonian
interpolation uses the already constructed shared return. These are not
identified with the parameter or filter in `Analytic.Presentations`. A nonzero
derivative of the finite witness can prove local finite detection, but neither
that derivative nor curvature alone makes the presentation filter physical
time, or prevents cancellation over a complete cycle.
The `actual_orbit_phase` and `phase_curve_ne_actual_orbit` theorems make
the distinction precise: the stored phase stays delta at every actual
iterate, whereas a phaseCurve input with exp(it) unequal to one cannot equal
any of those iterates. This does not rule out other continuous interpolations.

**Universal obligations:** identify these symmetry-compatible packets
as actual inputs of a general candidate; derive its allowed-presentation
transport and nonzero W (possibly at a later actual event). Both suppliers are
now proved above for the existing constructed successor. No foundational
datum clause, noncollinearity axiom, or assumed phase/time identification was
added. The full universal CH2 selection remains open.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
3,148 build jobs, 86 check files, and 996 theorem dependency reports, including
38 new reports. Only standard `propext`, `Classical.choice`, and `Quot.sound`
dependencies occurred. All 76 frozen imported files and three publication
checksums passed verification; all four exact-arithmetic suites passed. The
189 snapshotted proof/build sources remained unchanged during the run.
The detailed result is recorded in
[the finite-phase verification record](../../checks/finite-phase-witness-verification.json).

October 6, actual phase-dependent section calculation: **the determinant phase
is visible in the produced content of the existing CH2/CP2 successor.**

[PhaseSectionCalculation](../../Drk/Papers/NoFreeParameters/PhaseSectionCalculation.lean)
varies only the stored phase of `axisCandidate`, retaining its kernel, anchor
and every indexed section. For unit delta these are admitted states of the
same `gluedProposal`. The following formulas are calculated from that proposal;
no new successor, normalization or response premise is supplied.

\[
 Q_\delta=\begin{pmatrix}0&\overline\delta\\-\delta&0\end{pmatrix},
 \qquad F_\delta=(0,-\delta),\qquad
 T_\delta k_{c_j e_0}=k_{-c_j\delta e_1}.
\]

English: the carried determinant phase enters the two off-diagonal entries of
the common return, and that same matrix transports both the anchor and all
retained sections. `phaseAxisCandidate_actual_output` keeps the first component
exactly the maintained kernel at this event.

The resulting section values are

\[
 (T_\delta k_{c e_0})(z)=
 \begin{cases}
 (1+z_1\overline{\delta c})^{-3},&\mathrm{CH}^2,\\
 (1-z_1\overline{\delta c})^3,&\mathrm{CP}^2.
 \end{cases}
\]

Their common first spatial derivative at `z = t e1`, `t = 0`, is
`-3 conjugate(delta c)`. Hence, for any retained nonzero label coefficient c,
equality of the produced sections forces equality of the input phases. This
is content sensitivity, not merely a change in a separately stored phase field.
Both produced sections have value one at the origin. Therefore, if they were
scalar multiples, that scalar would equal one; distinct phases with c nonzero
also give distinct projective section classes. This last observation follows
directly from the displayed formulas and the proved section injectivity.
The finite test `c = 1/2`, `z = e1/2` gives:

| Input phase | CH2 produced section value | CP2 produced section value |
| --- | --- | --- |
| +1 | 64/125 | 27/64 |
| -1 | 64/27 | 125/64 |

Both the section labels and test point are inside the noncompact ball. The
unequal entries compare second-component content across different input states;
they are not a defect in the maintained kernel, which is returned exactly.

**Scope of the generation calculation.** The off-diagonal coupling enters at
the existing `CarriedAnchorFrame.companion` and `sharedReturn` definitions. It is
not obtained by identifying the diagonal mixed differential with the finite
return. `Analytic.Presentations.value` is still supplied by a realization;
the generic interface contains no kernel/anchor/determinant evaluation recipe
from which a universal produced-section value could be calculated. Its limit
theorems cannot silently supply that recipe. The above new results establish
the required response for the constructed dimension-two branch, not for an
arbitrary solution of the full datum.

The independent multilinear calculation explains the dimensional distinction:
contracting a carried determinant n-vector with the unit anchor's Hermitian
covector produces an `(n-1)`-vector in the orthogonal complement. At `u=e0` this
is `delta e1 wedge ... wedge e(n-1)`. In dimension two it is precisely the
constructed companion vector. In higher dimension it is a complementary
volume tensor and can vary with phase without selecting a transverse vector.
Repeated contraction by axial covectors vanishes. This exterior-algebra
explanation is a mathematical audit, **not a newly formalized Lean theorem**.
The existing stabilizer obstruction already excludes a natural nonzero
transverse vector for n>2. A universal application still requires deriving why
the actual successor must express the determinant response in that vector
readout, rather than only in other retained state content.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
3,143 build jobs, 81 check files and 958 theorem reports, including the eight
new reports and four exact rational section evaluations. Only standard
`propext`, `Classical.choice` and `Quot.sound` dependencies occurred. Frozen
source verification and all exact arithmetic suites passed; all 189 snapshotted
build/check sources were unchanged during the audit. See the
[verification record](../../checks/phase-section-calculation-verification.json)
and [full log](../../checks/phase-section-calculation-make-check.log).

October 6, phase-presentation connection: **a finite comparison now replaces
the derivative and the separate transverse-response premise.**

The author's admission clarification fixes the intended domain by the selected
kernel's symmetry carried in Sigma. It is not an independent filter for excluding
a test state whose actual reproduction fails. The generic `AdmittedDomain`
interface is broader than that intended definition; its one-way symmetry
inheritance theorem does not yet encode the converse. The packet's complete
stabilizer calculation is already proved, and is distinct from demanding that
every local content field be fixed by every symmetry of K.

[PhaseResponseSelection](../../Drk/Papers/NoFreeParameters/PhaseResponseSelection.lean)
and [PhasePresentationSelection](../../Drk/Papers/NoFreeParameters/PhasePresentationSelection.lean)
connect the proposed symmetry argument as follows. Retain the same whole input

\[
 \Sigma_\delta=(K,\delta,u;\{k_{c_j u}\}_j),\qquad \|\delta\|=1.
\]

The determinant-one anchor stabilizer fixes every such packet. More generally,
an anchor-fixing unitary transports it exactly to Sigma_(det(U) delta), retaining
every section. Here F_delta denotes the direction read from the **actual pair
output of the same action**, not a separately chosen response operator.

1. **Calculated presentations determine covariance.** If two already allowed
   presentations have vector readouts related by U and converge to their actual
   outputs, continuity of the readout and uniqueness of the limit give
   \[
     F_{\det(U)\delta}=U F_\delta\qquad(Uu=u).
   \]
   English: an independently assumed output-covariance equation is unnecessary
   once the relation between the actual allowed presentations is calculated.
   Kernel symmetry alone is not silently substituted for that calculation.

2. **Transversality is derived for a finite difference.** For n>=2, construct a
   unitary fixing u and changing the determinant phase from delta to eta by
   acting on one complementary coordinate. It leaves the longitudinal coordinate
   of every vector fixed. Consequently
   \[
     \langle u,F_\eta-F_\delta\rangle=0.
   \]
   English: any change of actual produced direction under determinant-phase
   variation is automatically complex-transverse. No derivative is needed.

3. **The same-input contradiction selects the dimension.** Every determinant-one
   anchor symmetry fixes both outputs and therefore their difference. Thus
   \[
    n\ge2\ \land\ F_\eta\ne F_\delta
       \ \Longrightarrow\ n=2.
   \]
   English: if the difference is nonzero, the existing double-flip obstruction
   rules out n>2. Conversely, in n>2 every such covariant vector readout is
   independent of the unit determinant phase. Dimension one remains a separate
   candidate because there is no complementary coordinate for this phase test.

This proves the proposed symmetry contradiction without reconstructing a
complete return flow, imposing a commutator formula, or requiring differentiability.
The remaining universal calculations are the transport relation between allowed
presentations and **nonconstant actual produced direction on this phase family**.
The test-state membership is to be interpreted using the author's symmetry
definition above, rather than a freely chosen extra admission restriction.

The existing formula F_delta=-mu_delta, with nonzero derivative -i mu_delta,
is established for the constructed CH2/CP2 successor. Its carrier is `Fin 2`;
it is not already an arbitrary-dimensional necessity theorem. Likewise the
nonzero RKHS phase tangent i k is section-fiber motion, not by itself a transverse
produced-direction response. The new bridge keeps this distinction visible.
For CH2, the explicit phase +1 and -1 directions are -e1 and +e1, so the finite
criterion has the nonzero difference 2e1. Universal selection is still open.

Injectivity of the full successor does not discharge this last calculation:
the determinant phase is itself retained in the produced state (the existing
`GlobalReturnSuccessor.step` sets `phase := s.phase`). Distinct complete outputs
can therefore still have equal direction readouts. This is a distinction between
the whole state and one readout, not a proposed counterexample to the full datum.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
3,142 build jobs, 80 check files and 950 theorem reports, including the 11 new
reports. Only the standard `propext`, `Classical.choice` and `Quot.sound`
dependencies occurred. Frozen source provenance and all exact arithmetic
checks passed; all 186 snapshotted build/check files were unchanged during
verification. See the [verification record](../../checks/phase-presentation-selection-verification.json)
and [full log](../../checks/phase-presentation-selection-make-check.log).

October 6, explicit candidates: **the same complete test packet in every
complex dimension, an actual admitted CH2/CP2 successor, and a geometric
comparison of the other rank-one families.**

A concise [four-page candidate review](../../output/pdf/drk-candidate-geometries.pdf)
presents the formulas, exact defects, status distinctions and remaining target.

For each complex dimension n >= 1, use the signed chart kernels

\[
 K_{-,n}(z,w)=(1-z\cdot\overline w)^{-(n+1)},\qquad
 K_{+,n}(z,w)=(1+z\cdot\overline w)^{n+1}.
\]

The concrete input is

\[
 \Sigma_{\pm,n}=
 (K_{\pm,n},\delta=1,u=e_0; k_0,k_{u/2},k_{-u/2}).
\]

Here u is a carried unit tangent direction, not a point on the noncompact
ball's interior. All three section labels are inside the ball. The kernel,
determinant representative, direction and every content section are retained.
More generally the algebraic construction allows any indexed collection
k_(c_j u); use |c_j|<1 when interpreting those labels on the noncompact ball.
These are explicit geometric test inputs in arbitrary dimension. Under the
author's admission definition, symmetry compatibility supplies membership;
existence of an actual reproductive action on that domain remains a solution
requirement. Their notation alone does not supply that action.

[SymmetricCandidateStates](../../Drk/Papers/NoFreeParameters/SymmetricCandidateStates.lean)
proves that every determinant-one unitary fixing u fixes the complete packet,
including its actual section functions. Its exact logical statement is:

\[
 \forall U,\quad
 (U^\dagger U=I\ \land\ \det U=1\ \land\ Uu=u)
 \ \Longrightarrow\ U\cdot\Sigma_{\pm,n}=\Sigma_{\pm,n}.
\]

In English: the chosen extra content preserves the input symmetry; no state
field is discarded to obtain it. The transport is a comparison operation,
not an independently declared successor. A separate theorem connects an
actual output, its calculated covariance, and an equivariant response readout
to the dimension bound. Only the stabilizer of this input is needed, not a
response function on all possible anchors or exhaustion of all state content.

| Candidate | Concrete response or obstruction | Established scope |
| --- | --- | --- |
| CH1 / CP1 | The complex-orthogonal complement of u is zero. A phase response iu is not complex-orthogonal. | Lean proves that this packet cannot have a nonzero complex-transverse vector. |
| CH2 / CP2 | The determinant companion is mu=e1, the actual successor direction is -e1, and phase variation gives derivative -i e1. | Admission, common whole-state return, renewed admission and predecessors are proved for the constructed proposal. |
| CH3 / CP3 | diag(1,-1,-1) fixes the whole packet and reverses e1. The general theorem moves every nonzero complex-transverse response. | Lean packet obstruction; universal exclusion still requires the actual-response calculation. |
| CH4 / CP4 | diag(1,-1,-1,1) gives the same explicit witness for e1. | Same proved packet obstruction. |
| CHn / CPn, n>2 | Flip two complementary coordinates, choosing one on which the response is nonzero. | The Lean theorem covers every n>2, not just finite examples. |

There is a sharper phase test for these same packets, now formalized in the
phase-presentation entry above. Write F_delta for an
actual produced-direction readout that transforms as a tangent vector. Full
unitary covariance of the same action has the form

\[
 F_{\det(U)\delta}(Uu)=U F_\delta(u),
\]

with the retained sections transported as above. For n>2, invariance under
SU(n-1) forces F_delta into C u. An anchor-fixing unitary can then change
delta by any unit phase while acting trivially on C u. Consequently F_delta
is independent of determinant phase, and its phase derivative is zero.
For n=2 at u=e0, covariance instead permits

\[
 F_\delta=a e_0+b\delta e_1,
 \qquad \left.\frac{d}{dt}F_{e^{it}\delta}\right|_{t=0}
       =i b\delta e_1.
\]

Thus a calculated nonzero actual phase derivative would exclude n>2 and
supply transversality automatically. The constructed candidate below has
a=0, b=-1. Dimension one remains a separate case: its anchor stabilizer
cannot vary determinant phase, and a longitudinal phase derivative is
possible. This test concerns the actual tangent-vector readout; a common
section-fiber phase has a different transformation law and cannot replace it.
Full action covariance and nonzero coupling remain construction calculations.

The same test also has a finite version, requiring no derivative: compare
the otherwise identical packets with delta=1 and delta=-1. For n>=2,
covariance makes the difference of their produced-direction readouts
complex-transverse and fixes it under SU(n-1). If that difference is nonzero,
the stabilizer theorem selects n=2. The constructed CH2/CP2 outputs are -e1
and +e1 respectively, giving difference 2e1. With membership fixed by the
symmetry criterion, universal use requires the same actual presentation
transport and nonzero produced-direction phase coupling.

**The CH2/CP2 candidate is an actual successor.**
[IntrinsicPhaseSuccessor](../../Drk/Papers/NoFreeParameters/IntrinsicPhaseSuccessor.lean)
integrates the previously standalone calculation into the main development.
The one state-dependent proposal uses the carried frame to calculate

\[
 Q=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
 Q^\dagger Q=I,\quad \det Q=1,\quad Q^2=-I.
\]

All fields use this same return. An axis section labelled by c e0 becomes
the section labelled by -c e1. Explicitly:

\[
 \begin{array}{ll}
 \mathrm{CH}^2:&(1-z_0\overline c)^{-3}
                 \longmapsto(1+z_1\overline c)^{-3},\\
 \mathrm{CP}^2:&(1+z_0\overline c)^3
                 \longmapsto(1-z_1\overline c)^3.
 \end{array}
\]

The anchor follows e0, -e1, -e0, e1, e0; every content label follows the same
matrix. Generator regeneration proves that all recursive iterates agree with
the original fixed-sector history. Varying delta(t)=exp(it), while fixing
the input direction and content, remains inside this ONE proposal's admitted
domain and produces direction -exp(it)e1. Its actual derivative is -i e1.
The new packet representation is connected to the existing whole-state type
by an explicit field-preserving projection; it is not a second physical state.
These results establish the constructed proposal's closure. They do not by
themselves prove that every solution of the full datum chooses it, or supply
an unproved global RKHS realization.

**An explicit higher-dimensional return trial.** Embed the same pair block as

\[
 Q_n=e_0e_1^\dagger-e_1e_0^\dagger.
\]

Its trace correction is zero for these orthogonal inputs. For n>=3 it kills
e2. At z=w=e2/2 every positive power of this trial therefore returns kernel
value 1, whereas the maintained value is

\[
 K_{-,n}(z,z)=(4/3)^{n+1},\qquad
 K_{+,n}(z,z)=(5/4)^{n+1}.
\]

| Trial | Maintained K at e2/2 | Returned K |
| --- | ---: | ---: |
| CH3 | 256/81 | 1 |
| CH4 | 1024/243 | 1 |
| CP3 | 625/256 | 1 |
| CP4 | 3125/1024 | 1 |

No normalization is introduced. These are defects of the displayed trial;
they are not an identification of every possible return with Q_n. The existing
`FiniteReturnSelection.higher_dimension_finite_local_defect` gives the general
positive-power obstruction for the full single-pair return family. The new
[exact calculation](../../scripts/check_symmetric_candidates.py) checks the
concrete packets in dimensions 1 through 6 for both signs and records the
[results](verification/symmetric-candidates-results.json).

**Other rank-one geometries: geometric candidates, not new Lean realizations.**
Use a unit anchor u, the geometry's own volume data, and retained sections
based on its real geodesic, k_(exp_o(t_j u)). For an invariant scalar kernel,
an isometry fixing these labels fixes these sections. A bundle-valued kernel
requires its actual fiber transport as well. An ordinary complex determinant
and the complex Bergman formula are not being imposed on the other fields.
The compact/noncompact pairs have the same tangent isotropy test; see
[Kollross, Sections 8-11](https://www.heldermann-verlag.de/jlt/jlt21/kolla2e.pdf).

| Family and compact dual | Symmetry of the retained anchor packet | Candidate response calculation |
| --- | --- | --- |
| Real hyperbolic d-space / sphere S^d | SO(d-1), retaining oriented real volume | For d>=3, a two-coordinate sign flip moves any chosen nonzero real-transverse vector. For d=2, metric and orientation determine Ju=(-u2,u1), so an oriented real plane passes this companion test. |
| Quaternionic hyperbolic n-space / HPn | Sp(n-1)Sp(1), retaining the real volume and real-geodesic section labels | No nonzero real-transverse vector is fixed by the whole anchor stabilizer. This includes n=1. Choosing particular imaginary units would add symmetry-breaking data. |
| Octonionic hyperbolic plane / OP2 | Spin(7) inside Spin(9) | The transverse representation is V7 plus V8; its common fixed subspace is zero. Use the spin representation, not associative octonionic matrix determinants. |

For the quaternionic row, write a real-transverse vector as (a,b), where
a is imaginary and b lies in H^(n-1). The anchor stabilizer acts by

\[
 T_{q,B}(x_0,x')=(qx_0q^{-1},Bx'q^{-1}).
\]

Fixation by T_(1,-I) forces b=0; fixation by the q=i and q=j actions forces a
to be real, hence zero. This uses the actual isotropy representation in
[Serrano, Kohn and Lawn, Section 2.2 and Lemma 2.3](https://link.springer.com/article/10.1007/s10455-022-09855-z).
Real geodesic labels are essential here: arbitrary quaternionic coefficients
could themselves select an imaginary direction and break the input symmetry.

For the octonionic row, the tangent representation splits as
R u plus V7 plus V8. The central -1 in Spin(7) negates its spin representation
V8 and fixes its vector representation V7; the latter covers SO(7), leaving
no nonzero fixed vector in V7 either. The decomposition and compact dual are
described in [Murphy, Section 3](https://arxiv.org/pdf/1102.4756). This argument
uses all anchor-preserving symmetries, not mere commutation with one projector.

The real two-dimensional survivor means that natural companion generation
alone does not select the complex family. The datum's generated phase and
complex-horizontal interpretation still have to participate. Likewise the
quaternionic/octonionic rows become DRK exclusions only after the geometric
packets meet the intended symmetry criterion and the same full datum supplies
a nonzero equivariant transverse output. The current Lean implementation does
not assert those response calculations.

**Remaining universal target, now with concrete inputs:** on the intended
symmetry-defined domain, calculate the same action's allowed-presentation
transport and nonconstant produced-direction response to determinant phase.
The new finite comparison derives transversality and applies the already proved
packet obstruction. For CH2 the constructed action supplies the response
explicitly. Extra state content, the determinant datum and the common recursive
return are retained throughout. The new endpoint is scoped to the complex
family with n>=2; the other family tests retain their stated scope.

Verification: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
3,140 build jobs, 78 check files and 939 theorem reports, including the 36 new
reports, with only `propext`, `Classical.choice` and `Quot.sound`. All 182
tracked build/check source hashes were unchanged during the run. Frozen source
provenance and all exact arithmetic checks passed. The new candidate checks
cover 12 signed geometries, 400 kernel pairs, 240 section values and eight
recursive steps. See [the verification record](../../checks/symmetric-candidates-verification.json)
and [full log](../../checks/symmetric-candidates-make-check.log).

October 6, optimistic selection search: **a new conditional dimension theorem
from intrinsic transverse response, leaving the existing return paths intact.**
[IntrinsicCompanionSelection](../../Drk/Papers/NoFreeParameters/IntrinsicCompanionSelection.lean)
proves that a nonzero response perpendicular to a coordinate anchor, covariant
under determinant-one unitary changes of that anchor with the remaining input
fixed, forces complex dimension exactly two. No commutator formula, scalar
quadratic, trace identity, C7, or whole-state response-exhaustion premise occurs
in this theorem. Its response and covariance hypotheses remain explicit
construction obligations, not new axioms of DRK.

The proof constructs a unitary matrix that flips two complementary coordinate
signs. Its determinant is one, it fixes the anchor and determinant datum, and
it moves the proposed nonzero transverse response. Covariance would fix that
response, a contradiction. Dimension one has no nonzero orthogonal response;
dimension zero has no anchor. In dimension two, the already calculated
`CarriedAnchorFrame.companion` is the relevant constructive candidate.

In first-order notation, for a fixed coordinate anchor u and response rule F:

    [forall U, (U†U = I and det U = 1) implies F(Uu) = U F(u)]
    and <u,F(u)> = 0 and F(u) != 0
    implies n = 2.

In English: an intrinsically generated nonzero orthogonal response cannot
require an arbitrary choice of the complementary frame. This is a symmetry
obstruction to a proposed generated response, not an assertion that every
nonzero residual eventually changes K.

The same module connects this idea to C4. If two already allowed presentations
of the SAME input are related by a continuous output symmetry, their actual
common limit is fixed by that symmetry. A moved readout of that output then
prevents it from being the actual closure value. The transformation of the
presentation values must be calculated; the theorem does not introduce a new
allowed presentation. These two bridges preserve the distinction between
presentation failure and returned-kernel drift.

**Remaining actual-content calculation:** obtain the nonzero transverse
response at an admitted input for which these transformations fix all relevant
carried data. A suitably symmetric admitted kernel-section state could suffice;
it is not necessary to restrict every whole state to one channel. Extra content
may break the stabilizer, and a generic nonzero horizontal input variation can
also break it. Neither can be silently omitted from the input. Proper carriage
and ordinary unitary kernel covariance alone do not supply this calculation.

The source's determinant-companion construction provides a focused candidate:
contracting a unit determinant element with the anchor yields an (n-1)-vector,
which is a vector in dimension two. Identifying that construction with the
actual primitive successor response is still to prove in arbitrary dimension.

**Positive construction calculation, now integrated above:** the existing CH2
fixed-generator sectors can be combined into one state-dependent proposal,
using the carried phase and direction to compute the shared return. Generator
regeneration proves that every orbit of this proposal agrees with its original
fixed-sector orbit; all content components still use the same return. The
common admitted domain consists of canonical-kernel states with valid carried
frames and has both predecessors and forward reproduction.

For this one proposal, the phase-only curve delta(t) = exp(it) delta stays
admitted. Writing mu = companion(delta,nu), the actual produced direction is
-exp(it) mu, with derivative -i mu at zero. The derivative is nonzero and
complex-orthogonal to nu. This is a derivative of an actual successor readout,
not an asserted normed-space structure on the whole state. The earlier
standalone prototype has now been integrated as
[IntrinsicPhaseSuccessor](../../Drk/Papers/NoFreeParameters/IntrinsicPhaseSuccessor.lean),
with its exact packet bridges. The calculation supplies the desired response
for CH2, not its universal necessity. Merely varying phase within the original
single fixed-generator sector would not have supplied this admitted curve.

**Focused universal test:** use a whole state whose retained section content
is k_0 or k_(c nu). The existing `KernelSectionTransport.pullback_section`
proves that transformations fixing nu also fix these sections. Together with
the determinant-one line-character calculation, this gives a concrete route
to fixing the complete input without discarding its extra content. What is
still needed is its admission and the nonzero transverse actual return in an
arbitrary candidate. Existing admission of such section states is proved in
the CH2 constructor. A generic nonzero section-fiber phase alone is not a
nonzero transverse response; the relative first-jet representation can cancel
that common phase.

Only one required event per candidate is needed. If its actual produced
direction is already nonzero and transverse, apply the output-symmetry bridge
directly. Alternatively, fixed output readouts along an admitted curve have a
fixed derivative, by uniqueness of derivatives. This connects the phase-curve
calculation to the same stabilizer obstruction without identifying every
generic successor with the entire CH2 constructor.

Verification: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
3,138 build jobs, 76 check files and 903 theorem reports, including the five new
reports, with only `propext`, `Classical.choice` and `Quot.sound`. Source
provenance and the exact ball-family, matrix and carried-anchor checks passed.
See [the validation record](../../checks/intrinsic-companion-selection-verification.json)
and [full log](../../checks/intrinsic-companion-selection-make-check.log).
That earlier checkpoint checked the phase-successor prototype separately;
the candidate integration above includes its successor in the main build.

October 5, produced-section residual: **proved for the existing shared CH2
successor, including every renewed carried frame.**
[ProducedSectionResidual](../../Drk/Papers/NoFreeParameters/ProducedSectionResidual.lean)
defines the residual of a matrix B relative to the carried-direction projector
P by `P * B * P + (1 - P) * B * (1 - P)`. Its commutator decomposition proves
that this is exactly the part not recovered by `[[B,P],P]`.

The derived companion supplies orthogonality and the zero trace correction,
so `sharedReturn_residual_zero` calculates Z = 0 for the same Q already used
by the successor. `actual_section_response_residual_zero` uses the existing
faithful-jet uniqueness theorem to identify any matrix describing those
actual produced-section derivatives. The check file supplies its derivative
argument directly from `successor_kernelSection_derivative`; no commutator
or zero-residual equation is added as an input. `recursive_residual_zero`
uses the existing reproductive branch to prove the same result relative to
each actual successor's renewed direction. `actual_determinant_character_one`
calculates character one for the same full-carrier return on both signed
determinant lines.

This projector is onto the carried direction in the C2 tangent carrier.
The result concerns the same one-step Q at each event, not the composite
Q^k or the projector onto the homogeneous distinguished line. It resolves Z
for this implemented successor; universal identification of the return from
the full datum remains the separate target described below. The new module
and its seven axiom reports are included in `make check`.

Verification: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed
after this integration: 3,137 build jobs, 75 check files and 898 theorem
reports, including all seven new reports, with only `propext`,
`Classical.choice` and `Quot.sound`. Source provenance and the exact
ball-family, matrix and carried-anchor checks also passed. See
[the validation record](../../checks/produced-section-residual-verification.json)
and [full log](../../checks/produced-section-residual-make-check.log).

October 5, full upstream conjunction audit: **the intended premise is the
entire simultaneous recursive datum. Universal necessity of the intrinsic
return remains open in the current formalization. The quadratic and
quarter-turn are already derived for the computed reproductive action.**

The author's instruction is to use all requirements together on the same
kernel, carried state, actual action, produced sections, metric, measure and
renewed admission. The audit included the joint recursive theorems, C1–C4
presentation connections, C5–C7 routes, reconstructed-return obstructions,
the carried frame, and the Logicality and legacy algebraic sources. It did
not replace that premise by `ClosureProposal`, which explicitly represents
only part of the datum. Nor did it restore the superseded strict-growth or
whole-state single-channel requirements.

**Settled chain.** `GlobalReturnSelection` computes the actual first output
as \(K_\Sigma(Qz,Qw)\), with the full intrinsic
\(Q=A+\operatorname{tr}(A)I\). Carriage and the reproductive branch then give

\[
 K(Qz,Qw)=K(z,w)
 \ \Longrightarrow\ Q^\dagger Q=I
 \ \Longrightarrow\ Q^2=-I
 \ \Longrightarrow\ n=2,\quad e^{(\pi/2)Q}=Q.
\]

The second implication uses the already proved skewness of the same Q.
`quadratic_of_reproductive_branch` and `quarter_return_of_reproductive_branch`
take no quadratic or angle premise. An exact flow \(e^{tQ}\) is not a
substitute for a required actual Q-return and is not a full-datum
counterexample. The outstanding universal identification must not be
described as an additional quarter-angle requirement within this chain.

**What the joint proof currently uses.**

**Correction: `hgram` is already supplied, not a separate open input.**
The older generic theorem retains a parameter with that name, but
`ReturnSupplierBridge.returned_gram_of_scalar_conclusions` derives its
evaluated-kernel equality from the existing scalar conclusions and the
actual transition. `checks/ReturnSupplierChecks.lean` already feeds that
output into the older transition theorem. For the constructed shared
return, `GlobalReturnRealization.returnedKernel_eq_gramReturn` also computes
the actual Gram identity directly, without a `hgram` or `ScalarConclusions`
input. The previous audit incorrectly treated the older signature as an
independent outstanding requirement of these connected routes.

The represented/intertwined selection endpoints in
`QuadraticCommutatorSelection` consume the existing scalar conclusions and
the same intrinsic-generator identification; they do not request `hgram`.
Review those actual dependencies rather than reopening the derived Gram
identity. The supplier's equality concerns evaluated kernels; it does not
assert that the whole successor state is fixed or is itself an RKHS vector.

| Upstream connection | Verified contribution for the same realization | Actual construction calculation still used |
| --- | --- | --- |
| `KernelCarriage` and recursive closure | Same internal K, same kernel symmetries, predecessor and admitted successor | Carried symmetry alone does not identify which symmetry is the actual section update. |
| `ClosureConnections.action_of_presentation_limit` | One calculated allowed presentation identifies the actual output through C4 | The value of that generated presentation is calculated, not supplied by limit uniqueness. |
| `ConjunctiveReturn.joint_recursive_consequences` and `ReturnSupplierBridge` | Exact outputs, analytic stability, renewed variations, balance and scalar conclusions along one history; established scalar conclusions supply the older Gram argument | The generic lemma's `hgram` slot is discharged by the supplier on the existing-scalar route. `hidentify` connects the balanced response to the same Q in the older derivation. A remaining argument slot is not by itself an independent missing premise. |
| `ReturnObstructionUnion.unitary_iff_parts` | For the parts H and S reconstructed from one R, exact kernel return is equivalent to \([H,S]=0\) and \(H^2-S^2=I\) | These equations do not themselves identify S with the calculated intrinsic pair or make \(H^2\) scalar. |
| `RecursiveConstraintLoop.constraintSpace_step` | All recursive tests are imposed simultaneously as \(V_s=\ker C_s\cap T_s^{-1}V_{s'}\) | Computing which directions or return forms fail a future test remains a calculation of the actual action. |
| `RecursiveResponse.exhaustion_of_recursive_constraints` | A future violation contradicts recursive admission | The theorem consumes `hdetect`; `RecursiveJoint.recursive_detection_iff_cyclicity` identifies its content but does not produce it. |
| `GeneratedContentConnections.operator_unique_of_actual_content` | The produced kernel sections uniquely determine the completed section operator | The actual section images are already calculated for the CH2 constructor; the theorem does not calculate them for an arbitrary realization. |

These are dependencies inside the existing joint proofs, not an argument that
checking requirements individually settles their conjunction. The Gram
suppliers above discharge that equality on their stated routes. The remaining
universal review concerns supplying the same intrinsic-generator identification
for an arbitrary full-datum realization, not supplying `hgram` again.
The Logicality source likewise treats the transform as co-determined and
places its existence and uniqueness downstream; legacy uniqueness packages
examined in the audit store an identification or uniqueness premise. No such
premise was promoted to a derived result or imported into the active build.

**The required obstruction coverage.** Write \(\mathcal D\) for the full
intended datum, \(\mathcal R\) for the required intrinsic return structure,
and \(O_\alpha\) for violations of its upstream requirements. This is review
notation, not a new Lean definition of the datum. The proposed contradiction
has the form

\[
 \mathcal D\Rightarrow\forall\alpha\,\neg O_\alpha,
 \qquad
 \neg\mathcal R\Rightarrow\exists\alpha\,O_\alpha
 \quad\Longrightarrow\quad
 \mathcal D\Rightarrow\mathcal R.
\]

In English: an alternative must violate at least one requirement of the same
recursive construction. That coverage implication is the outstanding proof
target. The current `ReturnObstructionUnion` covers Gram/kernel failures;
it does not assert coverage of every way a return can lack the intrinsic
structure. A calculation of the actual generated section/jet action, with
its connection to the actual returned kernel, would supply a direct route.
A required future defect from the conjunction would also suffice for
dimension exclusion, without classifying all whole-state updates.

This audit adds no return-form premise, axiom or Lean theorem. Existing Lean
sources and their completed verification are unchanged. It records an open
derivation from the full datum, not evidence that the full datum permits an
alternative return.

October 5, arbitrary-dimensional finite return: **the finite-power obstruction
is proved; identification of the actual block from the full datum remains
open.** The Hamiltonian work was committed first as `a28d90f`. No core datum
clause or existing construction has been changed in this follow-up.

[FiniteReturnSelection](../../Drk/Papers/NoFreeParameters/FiniteReturnSelection.lean)
uses the same full intrinsic single-pair generator in complex dimension
\(n=m+2\):

\[
 A=uv^\dagger-vu^\dagger,\qquad Q=A+\operatorname{tr}(A)I.
\]

For either signed canonical kernel, and every integer \(r>0\), it proves

\[
 \bigl[\forall z,w,\ K(Q^rz,Q^rw)=K(z,w)\bigr]
 \ \Longrightarrow\ Q^\dagger Q=I
 \ \Longrightarrow\ Q^2=-I
 \ \Longrightarrow\ n=2.
\]

In English: exact kernel return at one positive finite power already forces
the intrinsic quadratic and dimension two. Exactness of the intermediate
evaluations is not an input. Neither are trace balance, determinant one,
horizontal covariance, or a separate nonzero-generator assumption.

The proof uses the existing skewness of Q. Kernel rigidity makes \(Q^r\)
unitary, so the positive semidefinite matrix \(B=Q^\dagger Q\) satisfies
\(B^r=I\). Each nonnegative eigenvalue must equal one, hence \(B=I\).
Skewness gives \(Q^2=-I\), and the established intrinsic single-pair
dimension theorem applies. The lower bound \(n\ge2\) remains explicit.

The checked contrapositive is stronger than one defective example:

\[
 n>2\ \Longrightarrow\
 \forall u,v\ \forall r\ge1\ \forall\varepsilon>0\ \exists z,w,
 \quad \|z\|,\|w\|<\varepsilon\ \land\
 K(Q^rz,Q^rw)\ne K(z,w).
\]

In English: every positive power of every such intrinsic return has a defect
arbitrarily close to the origin in higher dimension. Waiting for more powers
of this same return cannot remove the obstruction. This is a theorem about
the specified return family; applying it to every full-datum solution still
requires calculating that solution's actual block.

The connection audit distinguishes the following existing results:

| Result | What is established | Remaining scope |
| --- | --- | --- |
| `IntrinsicGeneratorRecursion.pairStep_iterate` | The intrinsic pair transported by its own flow regenerates Q; iteration gives \(e^{rtQ}\) in arbitrary dimension. | It does not identify that flow with the actual whole-state successor or with \(Q^r\). |
| `SuccessiveReturnEvaluation.actual_two_kernel_formula` | The constructed CH2 successor twice produces the pullback by \(Q^2\), reading the kernel carried by its preceding state. | Its actual state/frame construction is presently in `Fin 2`. |
| `ActualSuccessorJets.successor_derivative_matrix_unique` | Faithful kernel jets uniquely identify the carrier of that actual constructed successor. | The input section calculation uses the same `Fin 2` construction. |
| `ClosureConnections.future_action_of_presentation_limit` | C4 identifies a future actual output from one calculated, already allowed presentation; recursive admission supplies well-definedness. | It does not supply the presentation's value. |
| `GeneratedPresentationSelection.presentation_limit_iff_quadratic` | The scalar-only proposed presentation formula on an exact branch is equivalent to the intrinsic quadratic. | Reasserting that formula does not calculate the produced sections. |

A sufficient remaining calculation is to obtain, from the full datum's
generated action on its carried kernel sections, a positive finite block
whose section labels are transported by the same \(Q^r\), and to calculate
the actual produced kernel from those sections. In compatible carried
coordinates the target is

\[
 \begin{aligned}
 \psi_r(w)&=\mathcal U_{\mathrm{actual}}^{[r]}(k_w)
             =\mu_r(w)k_{Q^rw},\\
 K_{\mathrm{out},r}(z,w)&=\langle\psi_r(z),\psi_r(w)\rangle.
 \end{aligned}
\]

Here the brackets denote composition along the actual admitted history, not
an independently supplied operator. The pair defining Q must come from that
same state. Any prescribed line transport must be calculated with the full
carrier, not removed by normalization. A transported-frame version using
calculated kernel-preserving frame identifications is sufficient; fixed
coordinates throughout the history are not required. The actual Gram
connection is already calculated in `GlobalReturnRealization.returnedKernel_eq_gramReturn`
for the CH2 constructor; its arbitrary-dimensional analogue is part of this
target, not an automatic consequence of merely having an RKHS.

This does not require the section multiplier itself to equal one. With
exact Gram return, \(K(0,w)=1\), and \(Q^r0=0\), evaluation at the origin
forces \(\mu_r(w)\) to be a constant unit phase, which cancels in the Gram
comparison. The resulting unweighted kernel identity is the input of the
finite-power theorem. The displayed actual-section and actual-Gram formulas
are an **open calculation target**, not new datum clauses or established
consequences. The phase observation here explains the target's scope; no new
general section-multiplier theorem is claimed in the Lean addition.

The source audit did not find an unused formula supplying this target.
The imported DRK analytic construction lets the common limit of permitted
presentations define the action; the presentation calculation still belongs
to the realization. The parent FPL section-projection calculation and its
moving-anchor commutator identify different parts of this construction, but
do not yet calculate this finite actual successor on generated sections.
This is not a counterexample to the intended full datum.

The Hamiltonian addition does not supply the missing equation in arbitrary
dimension: skewness gives \(H=(\pi/2)iQ\) Hermitian and
\(e^{-iH}=e^{(\pi/2)Q}\). The additional equality \(e^{-iH}=Q\)
was derived using the already established CH2 quadratic. That derivation
cannot establish its own arbitrary-dimensional actual-action identification.

Verification: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed
with 3,136 build jobs, 74 check files and 891 dependency reports, including
six new theorem reports. Only the permitted standard axioms occurred. All
source-integrity and exact-arithmetic checks passed; 165 pre-existing source
files remained unchanged. Results are recorded in
[the verification record](../../checks/finite-return-selection-verification.json)
and [full log](../../checks/finite-return-selection-make-check.log).

October 5, Hamiltonian form of the shared return: **H is derived from the same
Q that is regenerated by the actual successor. No independent Hamiltonian is
added to the state.**
[HamiltonianReturn](../../Drk/Papers/NoFreeParameters/HamiltonianReturn.lean)
counts time in evaluation steps and defines

\[
 H=\frac{\pi}{2}iQ.
\]

The established skewness \(Q^\dagger=-Q\) gives \(H^\dagger=H\). The
admitted carried frame supplies the previously proved \(Q^2=-I\), and the
existing Euler formula then gives

\[
 e^{-itH}=\cos\!\left(\frac{\pi t}{2}\right)I+
          \sin\!\left(\frac{\pi t}{2}\right)Q.
\]

In English: H is a self-adjoint description of the existing return, with one
evaluation corresponding to \(t=1\). In particular,

\[
 e^{-iH}=Q,\qquad e^{-2iH}=-I,\qquad e^{-4iH}=I.
\]

The same construction on the homogeneous carrier is
\(\widehat H=\operatorname{diag}(H,0)\). Its distinguished line has zero
Hamiltonian and therefore identity transport:

\[
 e^{-it\widehat H}=\operatorname{diag}(e^{-itH},1),\qquad
 e^{-i\widehat H}=\operatorname{diag}(Q,1).
\]

Thus the two-step full-carrier return remains \(\operatorname{diag}(-I_2,1)\),
and the four-step return is \(I_3\). The compact and noncompact kernels retain
the same shared carrier action. Produced sections use its existing inverse
pullback:

\[
 f_i^{\,\prime}(z)=f_i\!\left((e^{-iH})^\dagger z\right).
\]

Regenerating Q from the successor's carried frame consequently regenerates H.
The Hamiltonian in this formula acts on the intrinsic carrier; its existing
section lift supplies the action on content. This preserves the distinction
between arbitrary sections and first jets, and introduces no quadratic
requirement on the entire section space. The universal action-identification
scope is unchanged.

Verification: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed
with 3,135 build jobs, 73 check files and 885 dependency reports, including
ten new Hamiltonian theorem reports. The checks connect the exponential to
the actual successor content and the existing two-step full-carrier return.
Only the permitted standard axioms occurred. Source integrity and all
exact-arithmetic checks passed; 163 pre-existing source files remained
unchanged. See the [verification record](../../checks/hamiltonian-return-verification.json)
and [full log](../../checks/hamiltonian-return-make-check.log).

October 5, two successive evaluations: **the actual shared successor has now
been calculated twice, carrying its produced kernel and content into the next
evaluation. The result retains the kernel and transports the direction and
content antipodally.**
The existing one-event construction and core datum are unchanged.

[SuccessiveReturnEvaluation](../../Drk/Papers/NoFreeParameters/SuccessiveReturnEvaluation.lean)
uses the existing `GlobalReturnSuccessor` action on either signed kernel
branch. Write an admitted state as
\(\Sigma=(K,\delta,\nu,\{f_i\})\), let
\(\eta=\operatorname{companion}(\delta,\nu)\), and let \(Q\) be its same
regenerated intrinsic commutator. The carried unit frame already gives
\(Q^\dagger=-Q\), \(Q\nu=-\eta\), and \(Q^2=-I\); these identities are
not added as return assumptions. Direct substitution in the actual successor
gives

\[
\begin{aligned}
\Sigma_1&=\bigl(K,\delta,-\eta,\{z\mapsto f_i(Q^\dagger z)\}\bigr),\\
\Sigma_2&=\bigl(K,\delta,-\nu,\{z\mapsto f_i(-z)\}\bigr).
\end{aligned}
\]

In English: the first evaluation turns the carried direction into its
negative companion. The second turns it into its negative original direction.
Each content component follows the same return. The internal kernel field is
the calculated first output, and the second evaluation reads that produced
field; it is not reset independently. Before invoking kernel invariance, the
second kernel calculation is \(K(Q^2z,Q^2w)=K(-z,-w)\). Canonical kernel
invariance makes this exactly \(K(z,w)\), with no scalar normalization.

The forward coordinate actions are \(Q,Q\). Section evaluation uses inverse
pullbacks \(Q^\dagger,Q^\dagger\). Since \(Q^\dagger=-Q\), these inverse
factors can also be written as the proposed pair \(-Q,Q^\dagger\), whose
composite is \(-I\). This is one action represented on coordinates and
sections, not two separately chosen returns. On the full homogeneous
\(\mathbb C^3\) carrier, the composite is
\(\operatorname{diag}(-I_2,1)\), not \(-I_3\); the distinguished line is
retained. Both compact and noncompact branches use this same calculation.

The section formula is \(f(-z)\), not generally \(-f(z)\). It negates first
jets, fixes constant sections, and takes a kernel section \(k_w\) to
\(k_{-w}\). The maintained two-argument kernel itself is unchanged. Because
the carried direction is nonzero, \(\Sigma_2\ne\Sigma\). Four evaluations
return the entire stored state: \(\Sigma_4=\Sigma\).

Scope: these are derived identities of the existing CH2 construction, whose
kernel already returns at every evaluation. They establish its whole-state
four-cycle; they do not impose that period on other DRK realizations or prove
that a general realization must use this finite commutator action. No
finite-cycle weakening of the core datum is made here.

Verification: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed
with 3,134 build jobs, 72 check files and 875 dependency reports, including
seven new theorem reports. The regression proving
\(\operatorname{succ}^2(\Sigma)\ne\Sigma\) passed. Only the permitted standard
axioms occurred. All source-integrity and exact-arithmetic checks passed;
161 pre-existing source files remained unchanged. See the
[verification record](../../checks/successive-return-evaluation-verification.json)
and [full log](../../checks/successive-return-evaluation-make-check.log).

October 5, universal-selection attempt: **universal selection is not yet
established. The remaining scalar presentation condition is now audited in
both directions, rather than treated as an independent action identification.**
The existing constructor-specific selection proof remains intact, and its
quadratic remains a derived result.

Under the existing exact-branch and C4 hypotheses, carriage, and initial
canonical-kernel identification in `GeneratedPresentationSelection`, fix a
pair \(u,v\), its associated full commutator matrix \(Q\), an actual event
\(\Sigma_j\), and an allowed presentation
\(\alpha\). The new converse theorems prove

\[
 \begin{aligned}
 &\left[\forall z,w,\quad
   \lim_{\epsilon}[V^\alpha_{K,\epsilon}(\Sigma_j)]_1(z,w)
       =K_{\Sigma_j}(Qz,Qw)\right]\\
 &\qquad\Longleftrightarrow
    \left[\forall z,w,\quad K_n(Qz,Qw)=K_n(z,w)\right]\\
 &\qquad\Longleftrightarrow Q^2=-I.
 \end{aligned}
\]

In English: exact closure already fixes every allowed presentation's kernel
limit to \(K\). Specifying that same limit as \(K(Qz,Qw)\) therefore tests
whether the proposed \(Q\) preserves \(K\); it does not determine how the
actual successor transports its content. `presentation_limit_iff_kernel_return`
and `presentation_limit_iff_quadratic` prove this without assuming the
calculated limit or quadratic in either equivalence.

The existential version allows the event, presentation and pair to vary:

\[
 \begin{aligned}
 &\exists j,\alpha,u,v,\quad
   \forall z,w,\ \lim_{\epsilon}[V^\alpha_{K,\epsilon}(\Sigma_j)]_1(z,w)
           =K_{\Sigma_j}(Q(u,v)z,Q(u,v)w)\\
 &\qquad\Longleftrightarrow
   \exists u,v,\quad Q(u,v)^2=-I
   \quad\Longleftrightarrow\quad n=2\qquad(n=m+2).
 \end{aligned}
\]

`exists_future_presentation_iff_quadratic_pair` and
`exists_future_presentation_iff_dimension_two` establish these equivalences.
The converse uses the previously calculated CH2 companion pair. It identifies
no arbitrary successor with that pair's action. The existential pair is the
freely quantified pair of the existing scalar endpoint; it is not asserted
to be extracted from an arbitrary state's carried data. Allowing later events does
not strengthen this particular scalar criterion, even when the whole state
evolves. This does not rule out a proof using constraints on the actual
section action across several events.

The source and dependency audit located the same unresolved construction:
the full intrinsic-generation requirement must constrain the **actual
produced sections**, or force an actual future kernel defect. The generic
`JointResponse.Requirements.c3` is still an uninterpreted predicate; no
operational relation connects it to those section images. The frozen
[FPL intrinsic-generation statement](tex/no-free-parameters-hybrid.tex)
requires that connection but does not prescribe a finite update. The current
[section-commutator calculation](/Users/socrates/projects/physics/fpl/papers/no-free-parameters/tex/anchor-response-transport.tex:326)
derives the geometric generator and distinguishes its curvature response
from the section projection update. Neither result establishes that an
arbitrary reproductive event acts by the finite matrix \(Q\).

Consequently the scalar supplier has not been proved from C3 here, and its
existence cannot be inserted as C3's definition to claim universal selection.
This is a limitation of the current formal construction, not a counterexample
to the intended full datum. No extra requirement or axiom has been added.

Verification: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed
with 3,133 build jobs, 71 check files and 868 dependency reports. The
presentation-selection suite now has eight reports, including all four new
converses. Compiled signature checks confirm that the equivalences have no
external calculated-limit premise; the existential statements also have no
externally supplied event, presentation or pair. Only the permitted standard
axioms occurred. Source integrity, all exact-arithmetic checks, and the
unchanged-source hash comparison passed. See the
[verification record](../../checks/universal-selection-supplier-verification.json)
and [full log](../../checks/universal-selection-supplier-make-check.log).

October 5, generated-action connections: **the existing content, carrier,
section-operator and presentation results are now connected without adding a
datum clause or changing C3.** The earlier routes remain intact.

[GeneratedContentConnections](../../Drk/Papers/NoFreeParameters/GeneratedContentConnections.lean)
uses admission in the existing analytic sector
to obtain the unique RKHS representative of each content component. It then
identifies the representative of the actual produced content with the same
generated section operator, through every recursive iterate. Writing
\(c_i(\Sigma)\) for that derived representative and \(U\) for the existing
section operator, the result is

\[
 c_i(\operatorname{succ}(\Sigma))=U c_i(\Sigma),\qquad
 c_i(\operatorname{succ}^{\,j}(\Sigma))=U^j c_i(\Sigma).
\]

In English: there is no separately chosen section attached to each cycle.
Its evaluations determine it uniquely from the actual state's content.
Testing another continuous section operator on admitted kernel-section states
likewise identifies it with this same \(U\). These statements use the existing
analytic realization; they do not construct a new RKHS or equate the whole
state with a section.

[GeneratedOperatorCoherence.operator_comp](../../Drk/Papers/NoFreeParameters/GeneratedOperatorCoherence.lean)
connects the calculated weighted
kernel-section images to composition on the complete section space:

\[
 U_{f,\mu}U_{g,\nu}=U_{f\circ g,\,\nu(\mu\circ g)},\qquad
 U_{f,\mu}k_x=\overline{\mu(x)}\,k_{f(x)}.
\]

In English: the same carrier composition determines the full operator
composition, including its line factors. `projective_operator_comp` derives
the composite labels and factors from the existing homogeneous matrix
multiplication formulas for both signed kernels. The represented domain and
nonvanishing chart denominators remain explicit. No independent composition
law or inverse label map is needed for this equality.

[GeneratedPresentationSelection](../../Drk/Papers/NoFreeParameters/GeneratedPresentationSelection.lean)
connects one calculated future presentation
directly to selection. Let \(\Sigma_j=\operatorname{succ}^{\,j}(\Sigma)\) and
\(Q=uv^\dagger-vu^\dagger+\operatorname{tr}(uv^\dagger-vu^\dagger)I\). For one
already allowed presentation \(\alpha\), the construction calculation is

\[
 \forall z,w,\quad
 \lim_{\epsilon}\bigl[V^\alpha_{K,\epsilon}(\Sigma_j)\bigr]_1(z,w)
       =K_{\Sigma_j}(Qz,Qw).
\]

Given the initial identification with the canonical \(K_n\), carriage and
recursive admission propagate it to the future event. C4 and exact
reproduction then give the proved chain

\[
 \forall z,w,\ K_n(Qz,Qw)=K_n(z,w)
 \quad\Longrightarrow\quad Q^\dagger Q=I
 \quad\Longrightarrow\quad Q^2=-I
 \quad\Longrightarrow\quad n=2\quad(n\ge2).
\]

In English: only the presentation's evaluated kernel component needs
calculating. Its produced whole state is unrestricted. Limit uniqueness is
used in \(\mathbb C\), so the new endpoint also removes the earlier
Hausdorff-state requirement. The quadratic, independent action equation,
repeated internal-kernel identifications, covariance, and determinant balance
are not supplied selection premises. The constructor specialization supplies
the calculation from the already defined shared action; it is a compatibility
check of that existing selection theorem.

**Remaining scope:** the presentation limit displayed above is still a
construction calculation for the same allowed event. These bridges do not
prove that every solution of the full intrinsic-generation requirement has
that return. C3 has not been redefined to assume it. Selection is proved for
the calculated shared-return construction; universal necessity of that
construction remains to be established.

Verification: the full `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check`
passed with 3,133 build jobs, 71 check files and 864 dependency reports,
including all thirteen new reports. Only the permitted standard Lean axioms
occurred. Imported-source integrity and all exact-arithmetic checks passed.
The verified Lean and check sources remained unchanged during the run. See
the [verification record](../../checks/generated-action-connections-verification.json)
and [full log](../../checks/generated-action-connections-make-check.log).

October 5, C1–C4 connection audit: **C4 supplies the identification with the
actual action once ONE already allowed presentation has been calculated.**
It is unnecessary to supply a separate action equality or to calculate every
equivalent presentation again. This is a consequence of the existing
requirements, not a new datum condition.

On an admitted input, well-definedness and the existing analytic realization
give a common output \(y\). Every allowed presentation converges to \(y\).
If the calculation of one such presentation gives \(y_{\mathrm{calc}}\),
uniqueness of the limit in the same Hausdorff output space gives
\(y=y_{\mathrm{calc}}\). `ClosureConnections.action_of_presentation_limit`
formalizes this using only well-definedness, the existing C4 realization,
and the calculated limit. The limiting filter is nontrivial, as in the
existing uniqueness theorem.

`future_action_of_presentation_limit` obtains well-definedness at any
actual future event from recursive admission. In particular, the following
contradiction is now connected directly to the existing defect theorem:

\[
 \begin{gathered}
  \Sigma_j=\operatorname{succ}^{\,j}(\Sigma),\qquad
  \lim_{\epsilon}V^\alpha_{K,\epsilon}(\Sigma_j)=(k,\Sigma'),\\
  \alpha\text{ is an allowed presentation},\qquad
  \operatorname{readout}(k)\ne\operatorname{readout}(K)\\
  \Longrightarrow\quad \Sigma\text{ is not admitted on that reproductive branch}.
 \end{gathered}
\]

`future_presentation_defect_excludes_admission` proves this without taking
the actual-output equation as a hypothesis. C4 supplies that equation;
C1/C2 and recursion supply its contradiction. The successor state is
unrestricted, and the test can occur at any finite iterate. The companion
`admitted_orbit_curve_of_presentation_limits` likewise derives the action
identity used in the existing recursive response calculation from one
calculated presentation per admitted input.

**C3 remains a requirement of the same datum throughout.** The general
`JointResponse.Requirements` currently stores `c3` as an uninterpreted
predicate. Its C1–C4 conjunction does not contain an operational equation
linking that predicate to the actual section images. This interface's
incompleteness is not a proof that the intended C3 is insufficient.
The concrete constructors and their proved returns remain available.

The source audit found no additional existing calculation making their
nontrivial common return an allowed presentation in every realization.
The next construction calculation is therefore narrower than independently
identifying an entire operator: establish one such presentation from C3
and compute it. C4 then identifies its output, and one calculated defect
in that presentation suffices for the recursive contradiction. An arbitrary
expression involving K cannot simply be added to the allowed presentations
to obtain the desired result. No new presentation, C3 axiom, or return-form
condition has been inserted by these bridges.

Verification: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed
with 3,130 build jobs, 68 check files and 851 dependency reports. The
closure-connections suite now has fourteen reports, including all four new
bridges. Its regression checks use two presentations with different finite
prefixes, an evolving whole state, and a single future defect with arbitrary
produced state. Source integrity and exact numerical checks passed. See
`checks/c4-presentation-connection-verification.json` and
`checks/c4-presentation-connection-make-check.log`.

October 5, actual first-response calculation and necessity audit:
**the constructed successor now supplies its first-response identity directly
from actual admitted whole-state variations. Universal necessity of that
successor's finite-return formula remains open.** No datum field, admission
condition, or successor definition was changed in this step.

`FPL.ActualSuccessorJets.kernelSectionState` puts the actual section
\(k_{tv}\) into the existing whole state, retaining its carried kernel and
frame. For either signed kernel, the theorem
`successor_kernelSection_derivative` proves

\[
 \left.\frac{d}{dt}\right|_{t=0}
  \operatorname{content}\bigl(\operatorname{succ}(\Sigma_{tv})\bigr)(z)
   =J(Qv)(z).
\]

Here \(J(v)(z)=3\sum_i z_i\overline{v_i}\), and \(Q\) is exactly the shared intrinsic
return already computed from the carried frame. The parameter \(t\) varies
the section label in the input state; it is not flow time or an iteration
number. The derivative is pointwise in \(z\). No separate response identity
is assumed. `successor_derivative_matrix_unique` then proves the FOL statement

\[
 \forall R,\quad
 \left[\forall v,z,\quad
  \left.\frac{d}{dt}\right|_{0}
   \operatorname{content}\bigl(\operatorname{succ}(\Sigma_{tv})\bigr)(z)
      =J(Rv)(z)\right]
       \Longrightarrow R=Q.
\]

In English: any matrix describing all these actual first responses is the
same calculated carrier matrix. Derivative uniqueness and the injectivity
of the kernel's first-jet map supply this identification.

The admission and analytic scope are checked explicitly. On the noncompact
ball, each in-ball kernel section is represented by the existing RKHS's
`kerFun`; every tangent-label family is analytically admitted near zero.
This uses the existing realization equality between its RKHS kernel and
the signed kernel, not a newly supplied section representative. It asserts
neither RKHS-norm differentiability nor membership of a noncompact jet in
the finite algebraic section span. On the compact branch, the explicit
cubic calculation gives

\[
 J(v)=\tfrac14\bigl(k_v+i k_{iv}-k_{-v}-i k_{-iv}\bigr).
\]

Consequently a literal compact jet is admissible content, and the existing
finite successor sends it to \(J(Qv)\). This realizes the requested common
formula with \(a=0,b=1\); `sharedReturn_nonzero` proves \(bQ\ne0\).
The checks include actual changing compact content and the combined local
analytic-admission/derivative statement for the noncompact ball.

**What the universal audit found.** These theorems calculate and identify
the existing CH2 successor, whose definition already uses the shared return.
They do not quantify over every jointly generated solution in arbitrary
dimension. For such solutions, the remaining calculation is the actually
produced section image \(k_z\mapsto\psi_z(\Sigma)\) under their reproductive
event. The existing section-extension theorem determines the entire
continuous operator once those images are calculated. The existing
recursive-defect endpoint needs only one unavoidable actual event on a
branch, possibly at a future iterate; it does not require every possible
operator or state to fail.

The explicit source prescriptions were checked for this missing supplier:

- [generated-operators.tex:14](/Users/socrates/projects/physics/fpl/papers/no-free-parameters/tex/generated-operators.tex:14)
  calculates the kernel projection, and
  [section-state-candidate.tex:327](/Users/socrates/projects/physics/fpl/papers/no-free-parameters/tex/section-state-candidate.tex:327)
  proposes applying it to both carried
  sections. On their admitted RKHS sections that update is identity; the
  reconstructed packet is fixed (`anchor-response-transport.tex:119–152`).
  This is a calculation of that candidate, not a full-DRK counterexample.
- [anchor-response-transport.tex:178](/Users/socrates/projects/physics/fpl/papers/no-free-parameters/tex/anchor-response-transport.tex:178)
  and lines 225–244 calculate the weighted
  section lift once a carrier motion is specified. Lines 326–348 explicitly
  distinguish its curvature commutator from the projection's update.
- The [DRK source:314](/Users/socrates/projects/physics/fpl/papers/distinguished-reproducing-kernel/tex/main.tex:314)
  defines evaluation through a realization's
  stable family. It does not give an additional formula for that family's
  produced section images. Its co-generation requirement remains part of
  the target; `ClosureProposal` is not substituted for that full requirement.

The mixed-response quadratic is also retained with its exact operator.
For \(M=a_KI+b_Kzw^\dagger\), \(q=w^\dagger z\),
`KernelMixedResponse.scalarDyad_quadratic` implies

\[
 \bigl[M-(a_K+b_Kq/2)I\bigr]^2=(b_Kq/2)^2I.
\]

This centered operator has not been identified with the intrinsic skew
commutator. The already proved skew-part formula is instead

\[
 S(M)=Q((b_K/2)z,w)+i\operatorname{Im}(a_K-b_Kq)I.
\]

Exact kernel transport preserves this overlap-dependent scalar remainder
and conjugates the mixed response. Recursion alone therefore does not
eliminate it. A phase remainder must be connected to an actual output
defect before the existing future-defect exclusion theorem applies.
Neither this remainder nor an independently supplied finite-response
identity has been inserted into the datum.

Verification of this addition: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check`
passed with 3,130 build jobs, 68 check files and 847 dependency reports.
The ten new reports use only the permitted standard Lean axioms. Imported
source checks and all exact numerical checks also passed. The full log is
`checks/actual-successor-jets-make-check.log`; the scope and file hashes are
recorded in `checks/actual-successor-jets-verification.json`.

Current status, dimension-variable shared-return connection:
**the generalized higher-dimensional obstruction is now applied to the actual
computed action. Every nonempty reproductive branch of this shared-return
construction has complex dimension two, among candidates of dimension at
least two. The existing CH2 branch is the surviving instance of the SAME
constructor.**

The new `FPL.GlobalReturnSelection` keeps the whole-state type, the internal
kernel projection, the additional carriage condition, and the whole-state
successor content arbitrary. For the full intrinsic generator

\[
 Q=A+\operatorname{tr}(A)I,\qquad A=uv^\dagger-vu^\dagger,
\]

its action calculates the returned kernel by evaluating the kernel INSIDE
the input state at \(Qz,Qw\). On an admitted state, carriage supplies
\(K_\Sigma=K_n\). Exact return therefore gives

\[
 K_n(Qz,Qw)=K_n(z,w).
\]

The existing generalized obstruction contradicts this in every \(n>2\).
Only one admitted event is needed; no statement that every conceivable
operator fails is used. The higher-dimensional proof does not require
constructing the special two-dimensional companion vector.

**Quadratic dependency correction.** The quadratic is already a consequence
of this actual return, not an additional selection input. On the same
dimension-variable carrier, the calculation is

\[
 \begin{aligned}
  &\forall z,w,\ K_n(Qz,Qw)=K_n(z,w)\\
  &\quad\Longrightarrow Q^\dagger Q=I,\\
  &Q^\dagger=-Q\quad\Longrightarrow\quad Q^2=-I.
 \end{aligned}
\]

The first implication is the existing canonical-kernel rigidity theorem.
Skew-Hermitian symmetry is calculated for the full intrinsic commutator
\(Q=A+\operatorname{tr}(A)I\). Neither step assumes \(n=2\), uses the
two-dimensional companion construction, or supplies a quadratic separately.
The nonzero scalar quadratic then feeds the existing dimension theorem.
The same proved identity supplies the Euler exponential formula; it is not
requested again as an independent property of another operator.

`canonical_kernel_return_of_reproductive_branch`,
`unitary_of_reproductive_branch`, and `quadratic_of_reproductive_branch`
expose these steps in `GlobalReturnSelection`.
`dimension_two_of_reproductive_branch` consumes the last result directly.
`exponential_formula_of_reproductive_branch`,
`quarter_return_of_reproductive_branch`, and
`euler_half_return_of_reproductive_branch` supply, for that same generator,

\[
 e^{tQ}=\cos(t)I+\sin(t)Q,\qquad
 e^{(\pi/2)Q}=Q,\qquad e^{\pi Q}+I=0.
\]

All six new endpoints take the concrete construction, its admitted domain,
and its nonempty reproductive branch. None takes `hquad`, a separate
frequency, a represented second generator, or a dimension-two proof.
This exposes and connects a consequence already used inside the earlier
selection proof; it does not change the definition of the successor.

The older general `hquad` arguments in algebra and transport lemmas describe
what those reusable lemmas consume. They must not be counted as additional
DRK assumptions when their caller supplies this derived proof. In particular,
`ReturnInvariant.quadratic_of_return` and
`BackwardReturnSelection.quadratic_of_local_kernel_return` already derive
the corresponding quadratic for a specified nontrivial two-term return.
`CarriedAnchorFrame.tangentGenerator_square` separately calculates it for
the concrete CH2 existence construction. These are proved suppliers with
different scopes, not outstanding requests to assume the quadratic.

The FOL statement, for every intrinsic pair and every additional whole-state
update in this construction, is

\[
 \bigl[n\ge2\ \land\ \exists D\,
       \operatorname{ReproductiveBranch}(P_n,D)\bigr]
       \Longrightarrow n=2.
\]

`dimension_two_of_reproductive_branch` proves this directly. Its only
proof inputs beyond the concrete constructor are the admitted domain and
its nonempty reproductive branch. It has NO `hact`, `houtput`, nonzero-Q,
quadratic, determinant, trace-balance, covariance, or response-exhaustion
premise. Carriage and the action definition discharge the old local-output
condition. `higher_dimension_no_branch` states the exclusion explicitly.

`ch2_proposal` identifies the ENTIRE dimension-two proposal with the existing
`GlobalReturnSuccessor.proposal` by `rfl`: kernel, carriage, action, and whole
successor all coincide. `ch2_branch` then reuses its already constructed
nonempty recursive branch. The arbitrary successor parameter strengthens
the exclusion: additional evolving content cannot repair a defective first
component. It does not introduce a second return for that content.

This closes the dimension-selection connection for the implemented
shared intrinsic return. The scope remains explicit: its defining action
uses \(R=Q\). No theorem here says that every unspecified abstract
`ClosureProposal`, or every flow with generator Q, uses that action.
Complete DRK co-generation must not be silently replaced by that partial
interface. No further higher-dimensional counterexamples are needed for
this construction.

Verification: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
3,129 build jobs, 67 check files, and 837 dependency reports. This module's
thirteen reports use only the permitted standard Lean axioms. Checks include
the concrete nonempty CH2 branch, exclusion in every higher dimension,
evolving whole-state content, a computed zero output from a zero internal
kernel, retention of the full trace correction, and consumption of the derived
quadratic by Euler return, first jets, and the existing trace-balance results.
Imported-source and exact numerical checks also passed. The complete updated
record is `checks/global-return-quadratic-wiring-verification.json`, with the
full log in `checks/global-return-quadratic-wiring-make-check.log`. The earlier
`checks/global-return-selection-verification.json` records the pre-refactor
baseline with 831 reports.

October 4, constructive identification of the global successor:
**the shared action is now the actual successor of an explicitly constructed
closure proposal, with kernel exactness and recursive admission proved**.
This construction needs no supplied `hact` equality. It does not identify
an arbitrary pre-existing `P.action` with the global action by assumption,
and it does not assert that the complete DRK datum uniquely forces this
realization. Dimension selection within its dimension-variable constructor
is now supplied by `GlobalReturnSelection` above.

There are three connected parts to the calculation.

**One operator on the entire generated section space.** Starting with the
computed section images \(\psi_z\), the new
`DRK.KernelSectionExtension` constructs the operator on the existing RKHS.
Exact Gram return makes all finite linear relations between kernel sections
hold between their images; the dense kernel span gives a unique continuous
linear extension. No Hilbert operator or isometry is supplied as an input.
For the geometric action, the images are

\[
 \psi_z=\overline{\mu_G(z)}\,k_{\phi_G z}.
\]

The already calculated weighted kernel covariance gives their Gram identity.
The inverse label action and nonzero line factors make the extension onto.
The evaluation theorem derives, for EVERY section \(a\),

\[
 \mu_G(z)(U_Ga)(\phi_Gz)=a(z),\qquad
 (U_Ga)(x)=\mu_G(\phi_G^{-1}x)^{-1}a(\phi_G^{-1}x).
\]

The cocycle identifies the factor with \(\mu_{G^{-1}}(x)\).
This connects the completed Hilbert operator to the same explicit weighted
pullback used in the carrier calculations; it is not a second operator
chosen to agree only on test sections. The extension's covariance hypothesis
is a construction identity supplied by the geometric kernel calculation,
not an added DRK postulate. The theorem works in an existing realized RKHS;
it does not separately formalize the analytic Bergman-space construction.

**An explicit whole-state action with a computed first component.**
`FPL.GlobalReturnSuccessor` implements the anchor-centered quarter event of
the shared action. The state contains the internal kernel, its carried
unit determinant phase and unit direction, and arbitrarily indexed content
in the algebraic span of the SAME signed kernel sections. The companion is
derived rather than stored as another independent variable. The stored
phase is the tangent determinant datum \(\delta=\beta^\varepsilon\).

From the distinguished unit frame, calculate ONCE

\[
 Q=\operatorname{tangentGenerator}(\nu_0,m_0),\qquad
 Q^2=-I_2,\quad Q^\dagger Q=I_2.
\]

The concrete quarter event uses the full homogeneous carrier
\(\operatorname{diag}(Q,1)\). Its line denominator is one in this common
reference chart, so its section action is the previously derived
\(U_Qa(z)=a(Q^\dagger z)\). The full carrier's determinant one, inverse,
signed-form preservation, projective action, and section action are proved
and connected to that same successor. This orientation is a kernel-compatible
stabilizer on both signed branches; it is not silently equated to the
compact transvection bracket, whose source sign is reversed.

For a whole state \(\Sigma=(\kappa,\delta,\nu,(a_i)_i)\), compute

\[
 \kappa'(z,w)=\kappa(Qz,Qw),\qquad
 \Sigma'=(\kappa',\delta,Q\nu,(U_Qa_i)_i),\qquad
 \mathcal T(\Sigma)=(\kappa',\Sigma').
\]

Every content component uses the same \(Q\). The kernel really occurs
inside both states. The additional unit direction is proved nonzero, so
proper carriage is not represented by the proposition `True` or by the
kernel alone. The algebraic section span is preserved by the actual
pullback, rather than assuming arbitrary scalar functions are RKHS sections.

The maintained kernel is the explicit signed degree-three kernel. On the
constructed admitted sector, \(\kappa=K\), the frame is unit, and its
regenerated generator equals the ONE shared \(Q\). Kernel covariance now
proves \(\kappa'=K\); the action definition did not assign that answer
in advance. `actual_successor` identifies this computed update with
`proposal.successor` directly. The other core theorems prove exact kernel
return, frame/generator regeneration, and admission of the produced state.

The predecessor is explicit: retain the internal kernel and determinant
phase, use the companion as the prior direction, and apply the inverse
section transport to every content component. The forward action returns
exactly the given state. Together with the seed state this constructs the
nonempty reproductive branch. `KernelCarriage` is connected to the actual
internal-kernel field, enabling the existing history, symmetry, and fixed
kernel-readout theorems to use this branch without fresh admission or renewal
assumptions.

**The finite update and completed section operator are explicitly connected.**
`FPL.GlobalReturnRealization` restricts the chart formulas to the actual
evaluation domain \(X\), through its coordinate map \(c:X\to\mathbb C^2\).
The analytic realization identifies the maintained signed kernel there with
the existing RKHS kernel. The label action represents the SAME \(Q\).
On the noncompact unit ball, that label bijection and its inverse are
constructed from \(Q\) and \(Q^\dagger\); preservation of the ball is proved.
No separate ball-action or covariance hypothesis is needed there.
Kernel covariance is then derived from the already proved unitarity;
it is not another supplied return condition. The module constructs the
section operator above and proves both connections:

\[
 K_{\mathrm{out}}(c(z),c(w))
   =\langle U_Q k_z,U_Q k_w\rangle,
 \qquad
 [\forall x,\ a(x)=a_i(c(x))]\ \Longrightarrow
 [\forall x,\ (U_Qa)(x)=a_i'(c(x))].
\]

Here \(a_i'\) is read from the ACTUAL `proposal.successor`, not a separately
supplied update. The existing `KernelRealization` packages the same kernel
evaluator. For the noncompact branch this restriction matters: totalized
chart formulas on all of \(\mathbb C^2\) are not being called the Bergman
space. Construction of the analytic RKHS is still outside this adapter's
scope; its kernel realization is explicit. Likewise, the displayed content
identity applies when the restricted content has an RKHS representative.
It does not assert that every totalized algebraic section is such a section:
in the noncompact case a kernel label outside the ball can fail that condition.

The adapter therefore also constructs an analytic admitted sector for the
SAME proposal and action: every indexed content component must have an RKHS
representative. This property is proved equivalent before and after the
successor, using \(U_Q\) forward and \(U_Q^{-1}\) backward. It supplies a
nonempty reproductive branch with predecessors. On that branch, section
representatives come from admission, and their continued representation is
proved rather than assumed anew on each cycle. This is a restriction to
actual section content in the constructed realization, not another return
or a new necessity claim about every abstract DRK realization.

**What was constructed, and what was not equated.** The existing manuscript's
section-projection candidate applies \(P_K\), which is identity on admitted
RKHS coefficients. The source separately derives \(U_G\) and says it
commutes with that candidate; it does not claim these two actions coincide.
The transported candidate has content formula

\[
 (U_GP_Ka)(z)=\int
 \mu_{G^{-1}}(z)K(\phi_{G^{-1}}z,w)a(w)\,d\mu_K(w),
\]

which equals \(U_Ga\) for admitted RKHS content. The new construction is
therefore an explicit transported candidate, not a proof that the old
identity projection was secretly this nonidentity return. Source locators:
`generated-operators.tex`, `eq:section-operator` and `prop:section-projection`;
`section-state-candidate.tex`, `eq:sec-candidate` and `thm:sec-admission`;
`anchor-response-transport.tex`, `eq:anchor-exact-section-lift`.

The existence construction uses complex dimension two, the quarter event,
and the compatible-frame admitted sector. `GlobalReturnSelection` now
generalizes its computed action and proves that a nonempty reproductive
branch of that constructor forces dimension two. The finite existence module
proves chart and algebraic-section identities;
the RKHS-extension module proves the completion step once the analytic RKHS
and the same kernel covariance are realized. Neither silently substitutes
the partial `ClosureProposal` interface for complete kernel/state/operator
co-generation. Both the concrete successor and its dimension-variable
selection theorem avoid an `hact` premise. Necessity of this defining action
for every unspecified full-datum realization is outside these construction
theorems.

Verification: the final `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check`
passed: 3,128 build jobs, 66 check files, and 824 dependency reports.
The three new modules account for 47 reports; all dependencies are within
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
The checks include changing whole states and nonzero section content,
arbitrary-cycle transport by the SAME completed operator, and analytic
admission supplying representatives throughout the recursive history.
The imported-source verification and all exact ball, matrix, and
carried-anchor transport checks also passed. See
`checks/global-return-successor-verification.json` and
`checks/global-return-successor-make-check.log` for the complete record.

October 4, correction to the return's scope: **one return must act on the
whole admitted configuration**. The author explicitly rejects separate
returns reconstructed independently for different pieces of its content.
The carried frames, tangent action, homogeneous action, and section lift
must represent that same return. The previous independently reseeded
quarter-turn example is retained only as a diagnostic of the rejected
recipe; its discrepancy is not an obstruction to a shared CH2 return.

**Generate once, act everywhere.** In the carried reference frame, form the
single generator from the determinant companion as below, and retain its
full homogeneous return \(G_t\). Every section and every anchor is then
transported by that same \(G_t\). Other carried frames are data to transport,
not new occasions to choose a physical generator. The required scope is

\[
 \exists G\;\forall z,w:\quad
 \mu_G(z)\overline{\mu_G(w)}
 K(\phi_Gz,\phi_Gw)=K(z,w),
 \qquad \mu_G(z)=d_G(z)^{\varepsilon p}.
\]

Here the realization fixes the signed kernel, exponent, pairing, and line
factor. For the present CH2/CP2 section calculation \(p=3\).
This is a single action with exact comparisons across all its inputs.
Checking each input against an independently changed \(G_z\) does not
establish it. The displayed condition concerns the section realization;
it is not a new assertion that the entire abstract whole-state map must
be complex-linear.

The source's single section action is

\[
 (U_Gf)(z)=\mu_{G^{-1}}(z)f(\phi_{G^{-1}}z),\qquad
 U_G k_w=\overline{\mu_G(w)}k_{\phi_Gw}.
\]

The first formula acts on every section, not just the one used to identify
the carried frame. It determines the produced section content of the whole
configuration at once. The inverse and cocycle give
\(U_GU_H=U_{GH}\); for the fixed generated flow,
\(U_{G_t}^{\,j}=U_{G_{jt}}\). The generating frame travels with the
whole configuration and regenerates its generator along this orbit.
The construction does not reset that generator from each other content item.

**Different frame matrices can describe the same return.** If \(C_w\)
centers an input anchor and \(w'=\phi_Gw\), the representation between
centered input and output frames is

\[
 L_w(G)=C_{w'}G C_w^{-1},\qquad
 C_{w'}^{-1}L_w(G)C_w=G.
\]

Every such matrix reassembles to the identical \(G\). In particular, a
moving anchor requires its produced frame \(C_{w'}\); using \(C_w\)
on both ends would instead describe a fixed chart, not a recentered output.
For successive returns,

\[
 L_w(GH)=L_{\phi_Hw}(G)L_w(H),\qquad
 U_{C_{w'}}U_G=U_{L_w(G)}U_{C_w}.
\]

The section factors travel with these equations. If
\(y=\phi_{C_w}x\), then

\[
 \mu_{L_w(G)}(y)=
 \mu_{C_w^{-1}}(y)\mu_G(x)\mu_{C_{w'}}(\phi_Gx).
\]

Thus local frame changes do not introduce separate returns or adjustable
kernel multipliers. In a common tangent carrier, a passive unitary frame
\(F_i\) represents the fixed generator by \(F_i^\dagger QF_i\).
Replacing that matrix by the same numerical quarter-turn \(J\) in every
frame would produce different physical operators \(F_iJF_i^\dagger\).
Those agree only when the frame transitions commute with \(J\); this is a
test of that attempted reseeding prescription, not a restriction on
legitimate coordinate changes.

**The earlier phase test passes with the one shared return.** Let
\(Q=J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\)
be generated once. Its quarter return sends

\[
 e_1\longmapsto-e_2,\qquad
 ie_1\longmapsto-ie_2.
\]

Consequently the nonreal comparison
\(\left(16/(25-9i)\right)^3\) is returned unchanged. The earlier
independent construction instead used \(Q_{ie_1}=-J\) for the second
input, sending it to \(+ie_2\) and conjugating the comparison. That
was a change of physical return between inputs. The shared return also
passes arbitrary probe-pair comparisons and repeated-cycle tests.

**The associated compact dual can use the same action.** If that associated
geometry is retained, the one base return induces

\[
 (w,[s:v])\longmapsto
 \bigl(\phi_G(w),[s:D\phi_G|_w\,v]\bigr)
 \quad\text{on}\quad
 \mathbb P(\underline{\mathbb C}\oplus T^{1,0}\mathrm{CH}^2).
\]

The derivative preserves the tangent Hermitian metrics at source and
successor, hence the compact metric in each fiber. Composition is the
chain rule. This supplies no independent compact-fiber return and does
not declare the bundle to be the required whole-state format. It also does
not assert that a general SU(2,1) matrix preserves the fixed Fubini--Study
kernel on the underlying global projective CP2.

**Existing Lean already has the shared-action quantifiers.**
`KernelSectionTransport.kernel_unitary_invariant` uses one matrix for all
point pairs, and its `pullback`/`weightedAction` is one linear map on
functions. `ProjectiveKernelTransport.kernel_covariance` and
`chartPullback_section` use one full carrier for all sections; its
composition theorems retain all line factors.
`KernelTransport.adjoint_comp_eq_id` and `inner_preserved` extend exact
kernel-section comparisons to the entire generated Hilbert space through
the density of kernel sections. They assume one continuous linear section
operator; they do not already construct the explicit canonical-RKHS lift.
The manuscript supplies that lift analytically. No new conditional Lean
wrapper was added for this correction.

The remaining identification is between this one represented action and
the complete reproductive successor. The carried-frame construction alone
does not prove uniqueness of the global action or dimension selection.
The numerical regression now includes eight shared-return checks, sixteen
shared kernel-pair checks, and four passive-frame compatibility checks.
All pass. See `checks/single-return-transport-verification.json`.

October 4, carried-anchor reconstruction: **the anchor already supplies the
missing second tangent input in the CH2 coherent-pair realization**. The
following construction uses the determinant phase retained in the actual
anchor section. It corrects the earlier statement that a coherent pair
necessarily needs an independently supplied second tangent. That statement
missed the determinant datum in complex rank two. This is a construction
on CH2, with its compact counterpart retained; it is not a derivation of
rank two from the full datum.

**Extract the inputs from the same state.** On the regular coherent-pair
locus write the carried content as

\[
 a=e^{i\theta}e_z,\quad b=e^{i\phi}e_w,\quad
 c=\langle a,b\rangle_K,\quad 0<|c|<1,
 \qquad n=\frac{\operatorname{Log}_wz}{d_g(w,z)}.
\]

The paper identifies this pair with \((b,c,n)\); these are coordinates of
its existing content, not three new state objects. Its metric convention
is \(g=4\operatorname{Re}h\), so \(\nu=2n\) is an \(h\)-unit tangent
vector. The coherent anchor gives a unit element of
\((\det T^{1,0}X)^\varepsilon\), with \(\varepsilon=-1\) for CH2 and
\(+1\) for CP2. In an orthonormal anchor-centered frame, let its actual
phase be \(\beta\). The tangent determinant datum is
\(\delta=\beta^\varepsilon\), and its companion is forced:

\[
 m=\delta(-\overline\nu_2,\overline\nu_1),\qquad
 \nu^\dagger m=0,\quad m^\dagger m=\nu^\dagger\nu=1,
 \quad\det[\nu,m]=\delta.
\]

This retains the anchor phase that the raw affine point-pair trial lost.
For a unitary tangent chart change \(V\), the anchor transforms by
\(\beta'=(\det V)^\varepsilon\beta\); consequently
\(\delta'=(\det V)\delta\) and \(m'=Vm\). The second input is
therefore intrinsic, including when \(\det V\ne1\).
The source calculation is
`../papers/no-free-parameters/tex/dual-and-restricted-realizations.tex`,
Proposition `dual-frame-bundle`, especially `dual-frame-reconstruction`.
The extraction and reconstruction of \((b,c,n)\) are in
`anchor-response-transport.tex`, Proposition `anchor-coordinates`.

**Transport the whole homogeneous carrier.** In line-last order \((z,1)\),
put

\[
 X_\eta=\begin{pmatrix}0&\eta\\-\varepsilon\eta^\dagger&0\end{pmatrix},
 \quad A=\nu m^\dagger-m\nu^\dagger,\qquad
 [X_\nu,X_m]=\begin{pmatrix}-\varepsilon A&0\\0&0\end{pmatrix}.
\]

The zero bottom-right entry is calculated from orthogonality, rather than
imposed by dropping a line term. Likewise,

\[
 \operatorname{tr}A=0,\quad A^2=-I_2,\qquad
 Q=-\varepsilon A,\quad Q^2=-I_2,\qquad
 R_t=\cos t\,I_2+\sin t\,Q.
\]

Thus on the noncompact branch this is exactly the existing intrinsic
formula \(Q=A+\operatorname{tr}(A)I=A\). The compact branch has the
source bracket's opposite sign. No independent scalar-quadratic or
trace-balance premise was used in this CH2 frame calculation.

For an arbitrary anchor \(w\) in the affine chart, set

\[
 s=\sqrt{1+\varepsilon\|w\|^2},\quad
 M=I_2-\frac{\varepsilon ww^\dagger}{s(1+s)},\quad
 H_w=\begin{pmatrix}M&w/s\\-\varepsilon w^\dagger/s&1/s\end{pmatrix},
 \quad C_w=H_w^{-1}.
\]

These preserve \(\operatorname{diag}(\varepsilon I_2,1)\), have determinant
one, and send \(0\) to \(w\) and \(w\) to \(0\), respectively.
Transport the actual sections by \(U_{C_w}\), read the resulting anchor
phase \(\beta\), and set
\(q=\phi_{C_w}(z)\), \(\nu=q/\|q\|\). These supply exactly the
centered frame above. The complete carrier return in the original chart is

\[
 G_t=H_w\begin{pmatrix}R_t&0\\0&1\end{pmatrix}C_w.
\]

It generally has nonzero entries coupling the distinguished line to the
tangent coordinates. These entries must travel with the state. A further
carrier chart change \(B\) replaces \(G_t\) by \(BG_tB^{-1}\), not by
recomputing a tangent generator from two transformed point labels.

**Reconstruct the produced sections, including their phases.** Write
\(d_G(x)=(G(x,1))_{\rm last}\),
\(\phi_G(x)=(G(x,1))_{\rm tangent}/d_G(x)\), and
\(\mu_G(x)=d_G(x)^{3\varepsilon}\). Then

\[
 (U_Gf)(x)=\mu_{G^{-1}}(x)f(\phi_{G^{-1}}x),\qquad
 U_Ge_x=\frac{\overline{\mu_G(x)}}{|\mu_G(x)|}e_{\phi_Gx}.
\]

Accordingly the produced carried sections for this family are
\(a_t=U_{G_t}a\), \(b_t=U_{G_t}b\). In this particular anchor-fixing
flow \(b_t=b\) and \(\langle a_t,b_t\rangle_K=c\). Equivalently, with
\(r=d_g(w,z)\), reconstruct

\[
 \nu_t=R_t\nu,\quad n_t=\nu_t/2,\quad
 z_t=\operatorname{Exp}_w(rn_t),\qquad
 a_t=\frac{c}{\langle\widetilde a_t,b\rangle_K}\widetilde a_t,
\]

where \(\widetilde a_t\) is any unit coherent section above \(z_t\).
Here tangent vectors in the centered chart are transported back to \(w\)
before applying \(\operatorname{Exp}_w\). The coefficient has modulus one
and removes only the arbitrary choice of section representative. It is
not an adjustment of the maintained kernel or measure. The source section
lift and its pairing preservation are in `anchor-response-transport.tex`,
`eq:anchor-section-generator` and `eq:anchor-exact-section-lift`.

The generating-frame reconstruction is recursive: \(m_t=R_tm\), the carried
determinant is unchanged, and \(A_t=R_tAR_t^\dagger=A\). Hence
reconstructing this generating frame in the produced whole state recovers
the same generator, and another step gives \(G_sG_t=G_{s+t}\).
The family still has a parameter \(t\); this calculation does not assert
that a particular event in it has already been identified with the full
DRK successor. Independently repeating the generator construction for
each other content item does not establish the required common action.
The shared-return calculation above instead keeps one physical return
and proves exact kernel comparisons across its inputs.

A concrete comparison diagnoses the discarded independent construction.
On the noncompact branch,
take the same anchor \(b=e_0\), determinant phase one, and radius
\(\rho=3/5\). The two state directions \(e_1\) and \(ie_1\) produce
quarter-turn endpoints \(-e_2\) and \(ie_2\), respectively. Their normalized
section comparison changes from

\[
 \left(\frac{16}{25-9i}\right)^3
 \quad\hbox{to}\quad
 \left(\frac{16}{25+9i}\right)^3.
\]

These are distinct complex conjugates. All carrier denominators in this
centered test are one, so no section factor was omitted. This rules out
identifying the separately generated returns with one common linear RKHS
unitary. Under the author's clarification, this independently reseeded
recipe is not a construction of the required single return. The shared
return above preserves the same comparison exactly. The diagnostic does
not impose complex linearity on the abstract whole-state map or claim
that all nonlinear state dynamics fail.

**What the compact dual contributes.** In the present construction,
\(\mathbb C^2\) is the tangent space
\(T_L^{1,0}X\simeq\operatorname{Hom}(L,\mathbb C^3/L)\);
\(\mathbb C^3\) retains both the homogeneous line and its quotient.
The negative lines form CH2 inside the underlying projective space
\(\mathbb P(\mathbb C^3)=\mathrm{CP}^2\). The inclusion preserves complex
and projective structure, but it does not replace the hyperbolic metric
and kernel with their compact counterparts:

\[
 K_-(z,w)=(1-z\cdot\bar w)^{-3},\qquad
 K_+(z,w)=(1+z\cdot\bar w)^3.
\]

There is also an intrinsic associated compact-dual bundle
\(\mathbb P(\underline{\mathbb C}\oplus T^{1,0}\mathrm{CH}^2)\).
The source constructs these CP2 fibers; it does not identify them with
the entire state or with the U(2) frame fiber. Using a CH2-by-CP2 product
would instead give the separately proposed kernel \(K_-K_+\).
For this reconstruction, retain \(K_-\) as the maintained candidate and
retain the compact dual as associated geometry. Treating CP2 as a
projection of the whole state would lose at least the coherent section
phase unless that data is separately retained.

**Verification scope.** The source supplies the coherent-state/determinant
identification. `CarriedAnchorFrame.lean` proves nine statements, including
companion uniqueness and the existing intrinsic generator's quadratic.
`ProjectiveKernelTransport.lean` now also proves full-carrier composition,
the denominator and section-factor cocycles, and composed section
reconstruction. The analytic state-to-frame map, full successor
identification, and dimension selection are not thereby formalized.

The full `make check` passed: 3,125 build jobs, 63 check files, and 777
theorem dependency reports, using only the existing foundational axioms.
The new exact Gaussian-rational probes check 216 weighted kernel pairs,
216 reconstructed section values, 36 fixed-anchor values, determinant-phase
covariance, centering independence, and generator regeneration. They also
verify the expected cross-state mismatch above. Both signed branches are
retained. The verification record is
`checks/carried-anchor-transport-verification.json`.

October 4, origin of the CH2 phase defect: **the tested point-pair
interpretation has a presentation obstruction before dimension selection**.
The intrinsic commutator takes tangent vectors at a carried basepoint.
The failing trial instead inserted two affine point coordinates into that
formula and interpreted its exponential as their whole-state successor.
The resulting rule depends on the coordinate origin. This diagnosis does
not change the correct tangent-vector theorems in Lean or assert a defect
of CH2. The following is a written exact calculation, not a new Lean theorem.

**First trace the phase signal without changing the kernel.** For an
orthogonal pair with squared radii alpha,beta in (0,1), compare (u,v)
with (-u,v). At t=pi/(2 sqrt(alpha beta)), the prescribed coherent-section
comparison before and after the raw pair update is, on BOTH signed branches,

\[
1+\left(\frac{1-\alpha}{1+\alpha}\right)^p,
\qquad
1+\left(\frac{1-\beta}{1+\beta}\right)^p,
\qquad p=n+1>0.
\]

Exactness of this particular comparison forces alpha=beta. This is a
necessary balance for that prescription and slice, not a new universal
datum clause. No determinant character was dropped: tr(A)=0 for the
entire phase family, hence the output character is identically one.
Including the input rotation's prescribed common character multiplies
both comparisons by the same phase and leaves their difference nonzero.

Equal radii still do not repair the full coherent-circle prescription.
For u perpendicular to v, both with squared radius r in (0,1), put
kappa=((1-r)/(1+r))^p. Compare the actual section pairs
S=(e_u,e_v) and S'=(-e_(-u),e_v). The same quarter-turn, with the
generator recomputed and the extra section phase retained, gives

\[
\begin{aligned}
S&\longmapsto(e_{-v},e_u),&
S'&\longmapsto(-e_{-v},e_{-u}),\\
\langle S,S'\rangle&=1-\kappa,&
\langle F(S),F(S')\rangle&=-1+\kappa.
\end{aligned}
\]

The defect is -2(1-kappa), nonzero in both branches. The base endpoint
motion changes components while the linear section lift retains the
independent phase on its original component. This is an active-content
test; it must not be relabeled as two passive presentations of one state.

**An earlier, genuinely passive presentation test isolates the origin.**
Work in complex dimension two, with epsilon=-1 for the ball and +1
for the compact chart. Let u=a e_1, v=b e_2, 0<a,b<1, D=1+epsilon b^2.
The SAME canonical geometry has a determinant-one form-preserving carrier
change

\[
g=\begin{pmatrix}
1&0&0\\
0&D^{-1/2}&-bD^{-1/2}\\
0&\varepsilon bD^{-1/2}&D^{-1/2}
\end{pmatrix},\qquad
g^\dagger\operatorname{diag}(\varepsilon,\varepsilon,1)g
=\operatorname{diag}(\varepsilon,\varepsilon,1).
\]

Its projective coordinate change is

\[
\phi(z_1,z_2)=\left(
\frac{\sqrt D\,z_1}{1+\varepsilon b z_2},
\frac{z_2-b}{1+\varepsilon b z_2}\right).
\]

It centers the chart at the second point: phi(v)=0 and
phi(u)=(a sqrt(D),-b). In the original chart Q=ab J_2, so at
t=pi/(2ab) the raw point prescription gives F_t(u,v)=(-a e_2,b e_1).
But recomputing the same raw formula in the recentered coordinates gives
Q(phi(u),0)=0, hence

\[
F_t(\phi(u),\phi(v))=(\phi(u),0),\qquad
(\phi\times\phi)F_t(u,v)
=\left(\left(0,-\frac{a+b}{1-\varepsilon ab}\right),
        (b\sqrt D,-b)\right).
\]

Their second endpoints differ. This also holds for a=b; imposing equal
radii cannot remove the chart dependence. All relevant denominators are
positive. Thus the prescribed coherent-section frame phases are one on
this test, and retaining the raw nonzero bundle factors cannot identify
the different endpoints. The recentered anchor is still the nonzero
section e_0: a zero point coordinate is not zero carried content.

This is a direct instance of the DRK presentation obstruction when both
charts describe the same intrinsic candidate event. The source explicitly
specifies transporting chart outputs to a common space
(`distinguished-reproducing-kernel/tex/main.tex`, lines 314–338), and rejects
unequal outputs there (lines 362–371). Lean already has
`Analytic.unequal_limits_exclude_stability` and
`Analytic.unstable_excludes_admission`. Inequality in the produced-state
component suffices; this route does not require promoting the optional
pair metric to a datum assumption. If a reference point is itself carried,
it must be transformed too; it cannot silently reset to the new chart origin.

**The missing terms are computable carrier transport.** Put k=ab and
H=diag(Q,0) for this trace-zero example. The correct transformed generator
is

\[
\widetilde H=gHg^{-1}
=\begin{pmatrix}
0&k/\sqrt D&kb/\sqrt D\\
-k/\sqrt D&0&0\\
-\varepsilon kb/\sqrt D&0&0
\end{pmatrix}.
\]

It has a nonzero projective velocity (kb/sqrt(D),0) at the new origin.
The raw recomputation Q(phi(u),0)=0 loses precisely these terms involving
the carried line. The exponential identity
exp(t gHg^(-1))=g exp(tH)g^(-1) restores consistency between charts for
this same flow. Correct tangent transport uses the derivative of phi
and the moved basepoint; in particular Dphi_0(v)=bD e_2, not phi(v)=0.

This identifies the next construction calculation without adding a new
selection hypothesis: derive the tangent inputs and base line from the
same whole state, transport the full homogeneous generator, and reconstruct
the produced sections with their prescribed connection. The source's
whole coherent pair is represented by the carried anchor, overlap and
unit tangent direction (`anchor-response-transport.tex`, lines 13–57);
its commutator inputs are tangent directions (lines 326–339).
The compact-dual construction explicitly uses the moving tangent
Hom(L,V/L), including its source line. The raw replacement of these data
by two endpoint coordinates was not proved by `IntrinsicGeneratorRecursion`.

Exact rational checks of the carrier form, inverse, conjugated generator
and differing output anchors passed on both signs (compact b=3/4,
sqrt(D)=5/4; noncompact b=3/5, sqrt(D)=4/5). This diagnoses the failed
successor interpretation. It does not yet identify the corrected intrinsic
construction as the full DRK action or close dimension selection.

October 4, exclusion clarification and a new failing family: **one actual
required kernel defect suffices to exclude a realization; a successful
orbit does not rescue it**. To exclude a dimension, derive such a failure
for every purported DRK realization in that dimension. No proof that every
extra direction fails is needed. The successful component cycles recorded
below are not evidence that a higher dimension satisfies the full datum.

There is now an exact defect for the state-dependent pair update, with Q
recomputed from each pair. It uses the source's kernel-derived coherent
comparison, rather than an independently chosen Euclidean norm. For every
n>2, take three mutually orthogonal carrier vectors u,u',v with

\[
\|u\|^2=\|u'\|^2=\alpha,\qquad \|v\|^2=\beta,\qquad
0<\alpha,\beta<1,\quad\alpha\ne\beta.
\]

The pairs W=(u,v) and W'=(u',v) have the same Gram matrix
diag(alpha,beta). They are related by a unitary fixing v. Their full
computed generators Q=A+tr(A)I both have tr(A)=0. At the same time
t=pi/(2 sqrt(alpha beta)), their actual pair updates are

\[
F_t(W)=\left(-\sqrt{\alpha/\beta}\,v,
                  \sqrt{\beta/\alpha}\,u\right),\qquad
F_t(W')=\left(-\sqrt{\alpha/\beta}\,v,
                  \sqrt{\beta/\alpha}\,u'\right).
\]

Use the source's prescribed coherent sections
e_z=K(.,z)/sqrt(K(z,z)), with p=n+1, and its direct-sum comparison

\[
C((z,w),(z',w'))=\langle e_z,e_{z'}\rangle+
                           \langle e_w,e_{w'}\rangle.
\]

No factor of the returned kernel is adjusted. For the noncompact kernel,
the two evaluated comparisons are exactly

\[
\boxed{C(W,W')=1+(1-\alpha)^p,\qquad
       C(F_tW,F_tW')=1+(1-\beta)^p.}
\]

For the compact kernel they are 1+(1+alpha)^(-p) and
1+(1+beta)^(-p). Hence both branches have a nonzero comparison defect.
The choice u=e_1/2, u'=e_3/2, v=e_2/3 gives t=3pi and the respective
noncompact values 1+(3/4)^p and 1+(8/9)^p; compactly they are
1+(4/5)^p and 1+(9/10)^p. All unused coordinates can be zero, so this
is one symbolic family in every n>2. Both input pairs have the same
internal coherent overlap and contrast.

This is a failure of the recomputed pair map in an actual comparison
derived from K. If the first component of an actual DRK event evaluates
as C_F(x,y)=C(Fx,Fy), this mismatch immediately excludes that event by
`RecursiveDefectSelection`. The two pairs would then be evaluation
arguments, and need not separately be admitted states. What is not yet
supplied is that actual-output identification: the current intrinsic
pairStep acts on tangent-carrier vectors, while the source's coherent
pair is a proposed whole-state presentation. Its direct-sum comparison
and metric are computed in `paired-section-response.tex`, lines 13–36;
the source labels the embedding metric a diagnostic and does not identify
pairStep as its reproductive action.

A check of the intended surviving dimension prevents overstating this
result. The same unrestricted coherent-pair interpretation of pairStep
also fails in n=2. At an orthogonal unequal-radius pair, use the
fixed-Gram phase variation (iu,0). The same quarter-turn moves it to
(0,iv_out). With the prescribed coherent-section lift, including its
connection term, its squared norm changes from f(alpha) to f(beta), where

\[
f(r)=\frac{p r(1+p r)}{(1+\varepsilon r)^2},\qquad
f'(r)=\frac{p[1+(2p-\varepsilon)r]}{(1+\varepsilon r)^3}>0.
\]

Here epsilon=-1 or +1 is the signed branch. The connection and metric
are calculated in `section-state-candidate.tex`, lines 152–199. Thus
unequal radii produce a defect there as well. The result rejects the
unrestricted successor interpretation under this comparison; it does
not by itself prove the desired dimension selection. No new admission,
metric-preservation, exhaustion or scalar-return premise has been added
to the datum or to Lean. The first task remains identification of the
actual reproductive output, with this explicit failing family available
for the contradiction route once that identification is proved.

October 4, attempt to identify the computed return as the DRK successor and
force P=I: **neither conclusion has been established**. The attempted
connections below expose a distinction between the state derivative and
the fixed-generator carrier flow. These are new written calculations;
Lean and the datum's assumptions are unchanged.

**Identifying the successor by an actual presentation.** The existing C4
interface offers a direct uniqueness argument. On an admitted branch,
`Analytic.Realizes` makes every presentation of the actual output converge
to (K, successor(Sigma)). Therefore computing just one of those same
presentations as

\[
\lim_i A(\Sigma,\pi,i)=(K,F(\Sigma))
\]

would prove successor(Sigma)=F(Sigma), by uniqueness of limits in the
Hausdorff output space with a nontrivial limit filter. No separately
postulated action equality, ambient admitted neighborhood or differentiability
would be needed for that step. Both output components must be calculated.
The section convolution and the transported Gram integral calculate the
kernel component; neither calculates the full produced state as pairStep.

The source's explicit section-state construction instead calculates
Sigma_a -> Sigma_(P_K a): `section-state-candidate.tex`, equations
sec-candidate and sec-derivatives. Its anchor transport is shown to commute
with the identity action on admitted section content, rather than being
identified with that action (`anchor-response-transport.tex`, immediately
after Proposition anchor-return-transport). `KernelCarriage` identifies the
internal kernel; `KernelRealization` constructs its sections. Neither defines
a pair-valued readout of the whole successor or provides the missing content
presentation. Thus the unique-limit route has not yet identified pairStep
as the full DRK successor.

**Compute the pair successor before differentiating it.** In the specified
pair construction, let W=[u v] and use its actual Gram matrix G=W^dagger W.
Set

\[
J_2=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad
A=WJ_2W^\dagger,\quad \tau=\operatorname{tr}(J_2G),\quad
Q=A+\tau I,\quad M=J_2G+\tau I_2.
\]

Then QW=WM, so induction on powers and the exponential series calculate
the successor on the same pair as

\[
\boxed{F_t(W)=e^{tQ(W)}W=W e^{tM(G(W))}.}
\]

This is the existing `IntrinsicGeneratorRecursion.pairStep`, expressed with
two columns. The same unitary step preserves G, so iteration gives
F_t^[k](W)=W exp(ktM) and recomputes the same Q. These are consequences
of the specified construction, without assuming the generator stays fixed
under a variation of the input state.

Indeed, write B=exp(tM). For an arbitrary real variation V of W,

\[
\begin{aligned}
\delta G&=V^\dagger W+W^\dagger V,\\
\delta M&=J_2\delta G+\operatorname{tr}(J_2\delta G)I_2,\\
DF_t(W)[V]
 &=VB+W\int_0^1e^{(1-r)tM}(t\,\delta M)e^{rtM}\,dr.
\end{aligned}
\]

This is the full derivative of this candidate pair update. It includes the
variation of its regenerated generator. For the projector P onto im(W),

\[
(I-P)DF_t(W)[V]=(I-P)V B.
\]

Since B is invertible, transverse variations are retained. Along a
fixed-Gram family, delta G=0, so the derivative simplifies to VB. In
particular, for an orthonormal pair and a unit w orthogonal to it, the
curve W(s)=[cos(s)u+sin(s)w, v] has fixed Gram I_2. Directly,

\[
F_t(u,v)=(\cos t\,u-\sin t\,v,\ \sin t\,u+\cos t\,v),\qquad
DF_t(W)[(w,0)]=(\cos t\,w,\sin t\,w).
\]

The frozen matrix exp(tQ(W)) would instead send (w,0) to (w,0).
These are different derivatives: `KernelJetGenerator.flow_derivative`
varies time with Q fixed, whereas `RecursiveResponse.hasFDerivAt_orbit`
varies the input to the actual whole-state successor. Their identification
cannot be made by renaming variables.

There is also a precise failure of the attempted channel-containment step.
The calculated displacement (R-I)x is pair-supported when tau=0.
`WholeStateResponse.exhaustion_of_actual_action` needs full successor
differences F(s+hv)-F(s) in that channel. The transverse calculation above
does not satisfy that containment. In particular, a half-turn on a fixed
balanced Gram leaf gives F(W)=-W and DF[V]=-V, while the ambient coordinate
return remains I-2P. A whole-state half-turn does not by itself establish
P=I on the ambient kernel carrier.

**Forward composition and several cycles.** Define star here as kernel
convolution with the same maintained measure, without an adjoint. The
explicit transported-section kernel in the calculation below satisfies

\[
G_s\star G_t=G_{s+t},\qquad K\star G_t=G_t\star K=G_t.
\]

This follows by inserting G_t(z,w)=chi(t)K(z,R(t)w), applying the same
kernel covariance and reproduction integral, and retaining
chi(s)chi(t)=chi(s+t). Under trace balance, at t=pi/omega,

\[
R(t)=I-2P,\qquad R(t)^2=I,\qquad G_t\star G_t=K,
\qquad (u,v)\longmapsto(-u,-v)\longmapsto(u,v).
\]

Therefore this explicit recursive two-cycle does not force P=I. The
calculation concerns the section/pair construction; it is not a claimed
realization or counterexample to the complete DRK datum.

**Symmetry route.** Transport of the same pair gives
P_(Uu,Uv)=U P_(u,v) U^dagger. Admitting all such pairs would make their
planes collectively span the carrier. It would not make one pair's plane
the whole carrier. A nonzero projector invariant under every unitary
isotropy symmetry would equal I: otherwise a unitary exchanging a vector
in its image with one in its orthogonal complement contradicts invariance.
Here the current projector moves with the pair. No existing supplier proves
that it depends only on the maintained K and basepoint. `KernelCarriage`'s
kernel-symmetry equality does not assert that evolving content or its
current pair plane is fixed by every symmetry.

The current result is thus an explicit candidate successor formula, its
full state derivative and its forward recursive composition. Identifying
it with the full DRK successor still requires calculating the produced-state
part of an actual reproductive presentation. Even that identification,
by itself, would not turn the displayed recursive identities into P=I.
A selection proof must derive a constraint from the joint construction
that excludes this surviving complement, or use a different obstruction.
No exhaustion, single-channel or scalar-quadratic premise has been added.

October 4, explicit finite-return calculation: the specified transported-section
construction and the existing intrinsic pair update can now be evaluated
without assuming a common Euler formula. The results below are written
calculations, checked against the cited Lean definitions and identities;
the new integral composition and closed exponential expression have not been
added as Lean theorems. They do not declare the section/pair construction to
be the complete co-generated DRK successor.

**The actual section integral.** Put p=n+1. In the noncompact ball model,

\[
K_-(z,w)=(1-z\cdot\bar w)^{-p},\qquad
d\mu_- = \frac{n!}{\pi^n}\,d\lambda_{2n}.
\]

For a multi-index alpha, the kernel coefficient and the fixed-measure moment
are reciprocal:

\[
C_\alpha=\frac{(n+|\alpha|)!}{n!\alpha!},\qquad
\int x^\beta\bar x^\alpha\,d\mu_-(x)
=\frac{\delta_{\alpha\beta}}{C_\alpha}.
\]

Consequently the calculated reproduction and its complete first-jet matrix
are

\[
\int K_-(z,x)K_-(x,w)\,d\mu_-(x)=K_-(z,w),\qquad
p\int\bar x_i x_j\,d\mu_-(x)=\delta_{ij}.
\]

These are the coefficients of the maintained pairing, not an adjustment
at evaluation. The compact calculation has the same reciprocal-moment
identity, with

\[
K_+(z,w)=(1+z\cdot\bar w)^p,\qquad
C^+_\alpha=\frac{p!}{\alpha!(p-|\alpha|)!},\quad |\alpha|\le p,
\qquad
d\mu_+=\frac{(2n+1)!}{\pi^n(n+1)!}
 (1+|x|^2)^{-2n-2}d\lambda_{2n}.
\]

Angular orthogonality and the radial beta integral give
integral x^beta conjugate(x^alpha) dmu_+ = delta_(alpha,beta)/C^+_alpha
on these polynomial degrees. Thus its convolution also returns K_+
exactly and its complete first-jet matrix is I_n.

On the section candidate Sigma_a -> Sigma_(P_K a), the
produced-state derivative is P_K and its first-jet restriction is I_n.
This is the linear section candidate described in `SectionRecursion`,
not the commutator flow and not a requirement that every DRK state be fixed.

**Transport followed by reproduction.** Keep both branches, with epsilon=-1
for the noncompact kernel and epsilon=+1 for the compact determinant-section
kernel. For a form-preserving homogeneous transformation g, let phi_g be its
affine action and d_g its affine denominator. Its prescribed section factor is
m_g(z)=d_g(z)^(epsilon p). On the common charts, the actual kernel of U_g P_K is

\[
\begin{aligned}
(U_gf)(z)&=m_{g^{-1}}(z)f(\phi_{g^{-1}}z),\\
G_g(z,w)&=m_{g^{-1}}(z)K(\phi_{g^{-1}}z,w)
          =\overline{m_g(w)}K(z,\phi_gw).
\end{aligned}
\]

Use the original reproducing measure on the same section space. At n=2,
these are dmu_- = 2/pi^2 dV and
dmu_+ = 20/pi^2 (1+|x|^2)^(-6) dV, as fixed in the source
`compact-dual-kernel.tex`. Hermitian symmetry, the reproduction integral and
`ProjectiveKernelTransport.kernel_covariance` give the first composition
directly:

\[
\begin{aligned}
\int G_g(x,w)\overline{G_g(x,z)}\,d\mu(x)
 &=m_g(z)\overline{m_g(w)}
   \int K(\phi_gz,x)K(x,\phi_gw)\,d\mu(x)\\
 &=m_g(z)\overline{m_g(w)}K(\phi_gz,\phi_gw)\\
 &=K(z,w).
\end{aligned}
\]

The inverse-pullback expression gives the other composition by the same
reproduction calculation:

\[
\int G_g(z,x)\overline{G_g(w,x)}\,d\mu(x)=K(z,w).
\]

Thus (U_g P_K)^* (U_g P_K) = (U_g P_K)(U_g P_K)^* = P_K.
These are equalities for the two composed kernels. The transported kernel
G_g itself need not equal K. In particular, this calculation supplies no
formula identifying the output of the full DRK action with det(R) times K.
All prescribed section factors remain in the calculation.

**The intrinsic finite return on first jets.** Now use the same single pair,
A=uv^dagger-vu^dagger and tau=tr(A). Its homogeneous stabilizer flow is

\[
g(t)=\operatorname{diag}(e^{tA},e^{-t\tau}),\qquad
\det g(t)=1.
\]

The affine return and the section character are therefore calculated as

\[
Q=A+\tau I,\qquad R(t)=e^{t\tau}e^{tA}=e^{tQ},\qquad
\chi_\varepsilon(t)=e^{\varepsilon pt\tau}
                     =(\det R(t))^\varepsilon.
\]

For j_v(z)=p z dot conjugate(v), the actual section and relative jet actions
are

\[
U_tj_v=\chi_\varepsilon(t)j_{R(t)v},\qquad
U_tk_0=\chi_\varepsilon(t)k_0,\qquad
\operatorname{Hom}(\mathbb Ck_0,\text{first jets}):
  j_v\longmapsto j_{R(t)v}.
\]

The character cancels in this induced Hom because its source and target
carry that same calculated character. This is
`KernelSectionTransport.relative_jet_transport`; no returned kernel is
rescaled. The first and second real-time derivatives at zero are j_(Qv)
and j_(Q^2 v), respectively. The remaining calculation is the complete
matrix exponential, not a postulated two-term return.

For an independent pair, set Delta=||u||^2 ||v||^2-|v^dagger u|^2>0 and
let P project orthogonally onto span_C{u,v}. P is calculated from this
pair's Gram matrix, as in the square calculation below. Since
A^2=tau A-Delta P, putting J=A-(tau/2)P gives

\[
J^2=-\omega^2P,\qquad
\omega^2=\Delta+\frac{(\operatorname{Im}\tau)^2}{4}.
\]

On the pair plane Q=(3 tau/2)I+J; on its orthogonal complement Q=tau I.
The resulting full return is

\[
\boxed{\displaystyle
R(t)=e^{t\tau}(I-P)+e^{3t\tau/2}
 \left(\cos(\omega t)P+\frac{\sin(\omega t)}{\omega}J\right).}
\]

This expression has R(0)=I and R'(t)=Q R(t), which also verifies it without
assuming the desired quadratic on the complete carrier. Trace balance is
not imposed in this formula. Under the specialization tau=0, it becomes

\[
\boxed{\displaystyle
R(t)=I+(\cos(\omega t)-1)P+\frac{\sin(\omega t)}{\omega}Q,
\qquad Q^2=-\Delta P,\quad\omega=\sqrt\Delta.}
\]

Its Hermitian and skew-Hermitian parts are H=I-P+cos(omega t)P and
S=sin(omega t)Q/omega. Direct multiplication gives

\[
[H,S]=0,\qquad H^2-S^2=I,\qquad R(t)^\dagger R(t)=I.
\]

The difference from the previously proposed common Euler return is exactly

\[
R(t)-\left(\cos(\omega t)I+
              \frac{\sin(\omega t)}{\omega}Q\right)
   =(1-\cos(\omega t))(I-P).
\]

Away from full-period times, that common formula holds precisely when P=I.
At the half-turn the calculated return is I-2P, becoming -I when P=I.
Dropping the complement term gives a Gram defect
-sin^2(omega t)(I-P); keeping the calculated term gives exact Gram return.
Thus that defect belongs to the truncated formula, and cannot be attributed
to this actual exponential. At half-period times the displayed Gram defect
is zero even if the two returns differ; a Gram identity alone does not
identify their finite action.

Finally, `IntrinsicGeneratorRecursion.pairStep_generator` and
`pairStep_iterate` recompute the same Q from the moved pair and give this
same return with t replaced by kt after k cycles. The pair plane, its
projector and its Gram invariants are preserved. This checks the recursive
loop of the specified pair update; iteration retains the complement term.
The new result is the explicit finite return and both section compositions.
Unconditional DRK selection still needs the full reproductive construction
to supply a further constraint that eliminates the complement, or a
different dimension obstruction derived from the full joint datum.

Independent numerical verification checked the closed expression against a
separately coded Taylor matrix exponential with scaling and squaring, using
standard-library complex arithmetic: six dense independent pairs in
dimensions 2, 3 and 4, including nonzero-trace and trace-balanced cases,
at 39 times. Maximum entrywise differences were 2.85e-15 for the full
exponential, below 8.2e-15 for the balanced residual identity and 4.20e-15 for
the half-turn. These are numerical checks of the written derivation,
not additional Lean verification or full DRK realization tests.

Earlier Lean verification, before the written calculation above: the integrated
`make check`, including the acceleration module, passed:
3124 build jobs, 62 check files and 763 theorem dependency reports, using only
Lean's standard `propext`, `Classical.choice` and `Quot.sound` axioms.
Imported-source, ball-family and matrix checks also passed. The actual run
and source hashes are recorded in
[the verification record](../../checks/actual-return-acceleration-verification.json).

October 4, audit of the revised determinant / central-remainder / evaluated-image
routes: the determinant cancellation route is valid with its calculated
actual-output formula, but the other two proposed shortcuts do not discharge
the remaining construction. This is a written audit; Lean is unchanged.

1. `DeterminantConnections.orbit_determinant_one` consumes the formula that
   the actual output is det(U(state)) times K. Exactness then fixes that
   determinant to one at each admitted event. `TraceReturn` additionally
   needs an admitted continuous variation and its computed derivative to
   identify the same Q. Differentiating the discrete orbit index does not
   supply that variation. `CommutatorSelection.dimension_two_of_actual_return`
   already packages this chain with a nonzero scalar quadratic. For n>=2,
   `QuadraticCommutatorSelection.dimension_two` does not need the trace
   step at all once that same full single-pair quadratic is proved.
2. `KernelMixedResponse.scalarDyad_skew_generator_iff` detects failure of
   identification with a specified tangent generator, not a Gram defect.
   `RecursiveDefectSelection.future_parts_failure_excludes_admission`
   requires an actual future output and an already proved parts failure;
   it does not produce either from a nonzero central remainder.
3. `ConjunctiveReturn.recursive_evaluated_response_with_c7` constructs
   the absorber as T(A), and proves T(A)=A. Its inputs already include
   `ScalarConclusions` (hence the quadratic) and invariance of the supplied
   A. Surjectivity on A does not prove dim_C A=1 or cyclicity from a seed.
   `JointResponse.higher_complex_dimension_kernel_defect` still needs the
   one-dimensional absorber and n-1-dimensional admitted response.

The central-remainder issue has a direct algebraic check. If S=Q+i rho I,
then [H,S]=[H,Q]. The remainder cannot create noncommutation. Its other
contributions also need not cause a balance failure:

\[
H^2-S^2=H^2-Q^2-2i\rho Q+\rho^2I.
\]

This is not merely an arbitrary choice of scalar-dyad coefficients. For the
actual noncompact degree-three mixed kernel derivative, take

\[
d=\frac{2+\sqrt3+i\sqrt{5\sqrt3-7}}3,\qquad q=1-d,
\qquad a=\frac3{d^4},\qquad b=\frac{12}{d^5}.
\]

These are `scalarCoefficient false 1` and `pairCoefficient false 1` at
overlap q. Let e=(1,1)/sqrt(2), w=sqrt(|q|) e and z=q/sqrt(|q|) e.
Both points lie inside the unit ball since |q|^2=(sqrt(3)-1)/3<1, and
their linear-first overlap is q. With P=e e^dagger, their calculated mixed
matrix is M=aI+bqP, with nonzero off-diagonal entries. The identities

\[
|d|^2=|4-3d|^2=\sqrt3,\qquad
|a|=|a+bq|=1
\]

give M^dagger M=I. Consequently both reconstructed-part equations hold,
while its calculated central remainder is nonzero:

\[
\operatorname{Im}(a-bq)
=-\frac{4(705+41\sqrt3)}{729}\operatorname{Im}d<0.
\]

These identities were independently checked in exact quadratic-field
arithmetic. They are written calculations, not newly added Lean theorems.
They refute the implication from nonzero central remainder to Gram failure
for the actual mixed-kernel coefficients. They do not identify M as the full
DRK successor or assert a full DRK realization. The existing mixed-operator
covariance preserves its Gram identity under exact unitary transport; it
does not supply an inevitable later defect. A future defect must still be
calculated from the actual successor's output law.

October 4, follow-up calculation of the reproductive action: **the requested
scalar acceleration and same-action commutator identification remain open**.
The following is a written calculation added after the recorded verification;
it does not change Lean or claim a new formal theorem.

The section reproducer is P_K f(z)=integral K(z,x)f(x) dmu(x), with
P_K restricted to H_K equal to the identity. For a calculated section symmetry
U(t) preserving H_K, reproduction on both sides therefore gives

\[
P_K U(t) P_K\big|_{H_K}=U(t).
\]

Thus inserting actual section reproduction preserves the differentiated
transport; it does not introduce a scalar acceleration. On the relative
first-jet carrier the already calculated intertwiner gives

\[
G_Q J_p(v)=J_p(Qv),\qquad G_Q^2J_p(v)=J_p(Q^2v).
\]

The raw section action also has its prescribed determinant character. Its
generator on these jets is G_Q+lambda I, so its square retains
G_Q^2+2 lambda G_Q+lambda^2 I. The intrinsic relative Hom action cancels that
character and leaves Q^2, rather than changing Q^2 to a scalar. See
`KernelJetGenerator.determinant_weighted_jet_derivative`,
`relative_determinant_jet_derivative` and `generator_intertwines_jet`.
The section candidate is not asserted to be the full co-generated DRK action.

Here is the full matrix calculation for that remaining square. Write

\[
\begin{gathered}
A=uv^\dagger-vu^\dagger,\quad Q=A+tI,\quad
\alpha=u^\dagger u,\quad\beta=v^\dagger v,\quad c=v^\dagger u,\quad
t=c-\bar c=\operatorname{tr}A,\\
\Delta=\alpha\beta-|c|^2,\qquad
D=\beta uu^\dagger+\alpha vv^\dagger-\bar c\,uv^\dagger-c\,vu^\dagger.
\end{gathered}
\]

Multiplication, with no dimension or quadratic premise, gives

\[
A^2=tA-D,\qquad Q^2=t^2I+3tA-D.
\]

For an independent pair, Delta>0 and D=Delta P_E, where P_E is the
orthogonal projection onto E=span_C{u,v}. This follows by expanding
P_E=W(W^dagger W)^{-1}W^dagger for W=[u v]. Even if trace balance t=0
is obtained, the complete-carrier result is therefore

\[
Q^2=-\Delta P_E.
\]

English: the square is the desired scalar on the generated pair plane. The
same scalar on the complete carrier requires the actual return to force
P_E=I. This is the remaining term in the calculation, not an exhaustion
assumption to add to the datum. `IntrinsicGeneratorRecursion.pairStep_generator`
and `recursive_generator` preserve the same Q on successive generated pair
steps; repeating those identities does not remove this projector.
Determinant one on the homogeneous carrier does not independently set t=0:
its distinguished-line block compensates the trace. Determinant one of the
same tangent flow would set t=0, but that is a different calculated character.

There is an explicit way the projector would be eliminated. If the actual
return is calculated as R=aI+bQ, with a,b real, then trace balance gives

\[
R^\dagger R=a^2I+b^2\Delta P_E.
\]

Exact return, b nonzero and Delta>0 then force P_E=I: restriction to the
nonzero space E fixes a^2+b^2 Delta=1, whereas a nonzero orthogonal complement
would force a^2=1. The existing backwards-return theorem implements this
kind of cancellation, but its actual two-term return formula is not yet
supplied by the reproductive construction. A unitary return with actual
skew part bQ instead gives H^2=I-b^2 Delta P_E for its Hermitian part H, so
the two-term formula cannot be replaced merely by the existing Gram identity.

Two further source constructions were checked. The moving-anchor bracket in
the parent `anchor-response-transport.tex` computes the intrinsic tangent
commutator (up to its prescribed sign) while distinguishing that transport
from the section successor. The equal-contrast dual return in
`dual-and-restricted-realizations.tex` computes a scalar square on a relative
horizontal Hom space; its matching condition is proposed and that space is
not identified with the full tangent first-jet carrier. Finally, its
determinant-based companion vector completes a pair in C^2, but the
dimension-independent construction produces an (n-1)-vector. Using that
already complete pair to select dimension two would assume the relevant
dimension step. None of these computations supplies the missing actual
two-term identity or a scalar complete-carrier acceleration here.

October 4, subsequent attempt to derive the quadratic from the actual return:
the required scalar quadratic has not yet been derived. Differentiating the
same represented return gives a precise second-order identity. For a twice
differentiable carrier curve R with R(0)=I and exact local kernel return,

\[
\begin{aligned}
R(t)^\dagger R(t)&=I,\\
R'(0)^\dagger+R'(0)&=0,\\
R''(0)^\dagger+2R'(0)^\dagger R'(0)+R''(0)&=0,\\
\operatorname{Herm}\bigl(R''(0)\bigr)&=R'(0)^2.
\end{aligned}
\]

English: exact return determines the Hermitian acceleration from the square
of its own derivative. There is no independently supplied generator in this
formula. To obtain a common nonzero scalar square, the actual acceleration
must now be calculated as that scalar on the same carrier. If R is the
exponential of its generator, its acceleration is already that generator's
square; substituting this only reproduces the displayed identity. The
semigroup recursion does not supply a new scalar equation by that step.
At a nonidentity base return, no chosen reset is required. Use its inverse,
already fixed by exactness, to express both derivatives in the same frame:

\[
\begin{aligned}
Q&=R(0)^\dagger R'(0),\\
Q^\dagger&=-Q,\\
\operatorname{Herm}\bigl(R(0)^\dagger R''(0)\bigr)&=Q^2.
\end{aligned}
\]

The differentiability in this calculation concerns the represented return
curve, not an additional differentiability requirement on the datum's whole
state. This is a conditional carrier calculation: the curve is not yet
constructed from `ClosureProposal.successor`, nor is its relative velocity
identified with `CommutatorSelection.tangentGenerator`.
[KernelReturnAcceleration.lean](../../Drk/Papers/NoFreeParameters/KernelReturnAcceleration.lean)
now proves these identities, including the nonidentity-base form. Both
regression examples passed: a reparameterized return with an additional skew
acceleration term, and a return with a nonidentity unitary base. Its four
public theorems use only Lean's standard axioms. This verifies the displayed
conditional identity, not the required scalar quadratic or unconditional
dimension selection.

The symmetry audit does not yet supply scalarity either. `KernelCarriage`
transfers kernel-comparison symmetries, while `IntrinsicGeneratorRecursion`
proves Q(Uu,Uv)=U Q(u,v) U^dagger. This covariance transforms the pair as
well as the operator; it does not say that the acceleration at the original
state commutes with every unitary symmetry. One possible calculation would
show that its Hermitian acceleration depends only on the maintained kernel
and basepoint, with the additional state dependence cancelling. This has not
been proved or added as a datum requirement.

The source audit distinguishes the following calculated objects:

| Calculated object | Actual polynomial or return | What the source connects |
| --- | --- | --- |
| The section operator P_K from exact integral reproduction | P_K^2=P_K | `generated-operators.tex`, equations `section-operator` and `operator-kernel-composition`. |
| The candidate whole-state action (K,a) -> (K,P_K a) | On a predecessor-closed domain, P_K a=a | `section-state-candidate.tex`, equations `sec-candidate` and `sec-predecessors`; this candidate is not asserted to be the full datum. `SectionRecursion` already formalizes this consequence. |
| The kernel/contact-generated Reeb response | Q_geom= kappa J and Q_geom^2=-kappa^2 I | `paired-section-response.tex`, equation `pair-geometric-generator`; the source explicitly leaves its equality with the whole-state generator unproved. |
| The full tangent commutator | Q=A+trace(A)I, A=uv^dagger-vu^dagger | `anchor-response-transport.tex`, equation `anchor-isotropy-matrix`, and the existing `CommutatorSelection` calculation. |

The first three source files are also in the frozen September 23 working
sources. The anchor-transport calculation is in the later parent manuscript.
The Reeb response acts on its calculated geometric horizontal space. Its
quadratic is not thereby an equation on the full first-jet carrier of the
single-pair tangent commutator. In particular,
`CentralBracketObstruction.central_phase_ne_tangentGenerator` already proves
that a nonzero scalar complex rotation cannot equal that full single-pair
matrix in complex dimension at least two. This rules out one incorrect
identification, not every possible representation or restricted-carrier
connection.

There is an alternative with no second derivatives: a calculated required
event acting by the same Q (up to a fixed nonzero real coefficient) gives its
quadratic immediately from the event's Gram identity and Q's proved skewness.
`RecursiveDefectSelection.dimension_two_of_admitted_quarter_test` already
implements that endpoint, with exactness also proving Q nonzero. No existing
source calculation yet supplies its actual-output formula. Likewise, the
actual produced-state derivative preserves the maintained metric, but the
current single-variation `hidentify` does not identify that derivative with
the intrinsic time generator on every carrier vector. Neither of these
identifications is inserted into the datum as a new premise here.

The review traced exact recursive return, internal carriage, symmetry
transport, the actual response iteration, scalar balance, fixed metric and
measure, the intrinsic commutator, its kernel-jet carrier, and the existing
dimension and C7 endpoints. Two simplifications are now formalized in Lean:

1. Exact return makes any fixed readout of the actual returned kernel locally
   constant along an admitted family, at every future event. Regularity of
   that family, readout or successor need not be supplied.
2. In every complex dimension greater than two, the full intrinsic pair
   generator has a nonzero quadratic residual on one first kernel jet, at one
   evaluation point. A finite return, horizontal covariance, determinant-one
   flow and C7 are not inputs to this obstruction.

Here is what these statements say, keeping the same K, whole state Sigma and
actual successor F throughout. Write first(T_K(Sigma)) for the kernel component
of the existing action; this introduces no new kernel object.

\[
\begin{gathered}
\operatorname{Admitted}(\Sigma)
\Longrightarrow
\forall j\in\mathbb N:\quad T_K(F^j\Sigma)=(K,F^{j+1}\Sigma),\\
\left[\forall t\text{ sufficiently near }t_0:\
\operatorname{Admitted}(\Sigma(t))\right]
\Longrightarrow
\left.\frac{d}{dt}\rho\bigl(
\operatorname{first}(T_K(F^j\Sigma(t)))\bigr)\right|_{t=t_0}=0.
\end{gathered}
\]

English: the whole state can change, while every fixed kernel readout rho
returns the same value. The derivative exists because the composite is
locally constant. rho may be a fixed evaluation of K, or any other fixed
readout. A varying readout or moving evaluation arguments require their own
chain-rule terms; they are not asserted to have zero derivative here.

[RecursiveReadout.lean](../../Drk/Papers/DistinguishedReproducingKernel/RecursiveReadout.lean)
proves both statements from the existing recursive branch. In particular,
`nonzero_orbit_kernel_readout_derivative_excludes_admission` connects an
independently calculated nonzero derivative of this same readout to a
contradiction. The new interface needs neither ambient open admission nor
whole-state differentiability, an independent level-set identity, a period,
or any matrix form of the return.

For the dimension side, retain the full calculated generator

\[
A=uv^\dagger-vu^\dagger,\qquad Q=A+\operatorname{tr}(A)I.
\]

The existing matrix theorem proves

\[
c\ne0\ \land\ Q^2=cI\quad\Longrightarrow\quad n\le2.
\]

Its first-jet version uses the injective jet map already differentiated from
the signed kernel. Let J_p(x) denote that existing first jet and G_Q the
computed geometric section generator. The new direct contrapositive is

\[
\begin{gathered}
n>2,\quad p\ne0,\quad c\in\mathbb R\setminus\{0\}\\
\Longrightarrow\quad
\exists x,z:\quad
\bigl(G_Q^2J_p(x)-cJ_p(x)\bigr)(z)\ne0.
\end{gathered}
\]

English: one kernel-jet direction and one evaluation detect failure of a
common nonzero scalar square. This holds for every pair u,v in the indicated
dimension. [DirectJetObstruction.lean](../../Drk/Papers/NoFreeParameters/DirectJetObstruction.lean)
also specializes to the canonical degree p=n+1. This is a proved quadratic
jet residual; it has not been relabeled as a defect of the actual output K.
The local theorem puts z in every positive ball for the finite function-space
norm. Thus the obstruction is detectable arbitrarily close to the chart
origin, rather than only at a distant evaluation point. This does not assert
that a label direction x is an admitted whole-state variation.

There is also a weaker finite-return endpoint than the earlier two-term
formula. Compute the existing parts of the same return R:

\[
H=(R+R^\dagger)/2,\qquad S=(R-R^\dagger)/2.
\]

`ReturnObstructionUnion.dimension_two_of_local_return_and_selfPart_square`
uses local exact canonical-kernel return and the two construction identities

\[
S=bQ,\quad H^2=aI,\quad b\ne0,\quad a\ne1
\]

to derive

\[
H^2-S^2=I
\quad\Longrightarrow\quad
Q^2=\frac{a-1}{b^2}I
\quad\Longrightarrow\quad n=2\quad(n\ge2).
\]

English: only the square of the self-adjoint part needs to be scalar. The
theorem does not require the self-adjoint part itself to be scalar or the
return to have the earlier two-term form. The identities S=bQ and H^2=aI
remain explicit construction hypotheses of this endpoint; the present
review has not derived them from the full joint construction.

The dependency audit distinguishes existing suppliers from the construction
calculation still needed.

| Item | Existing supplier and scope |
| --- | --- |
| Exact return, renewed admission, predecessor, recursive history | `Closure`, `History`; these are already supplied by the branch and are not requested again. |
| K inside Sigma and preservation of its evaluation symmetries | `KernelCarriage`; these concern the same carried kernel. They do not construct every proposed whole-state variation. |
| Fixed kernel readout has zero derivative at every future event | **New BRIDGE:** `RecursiveReadout`; no added regularity premise. |
| Calculated first jets and their geometric intertwining | `KernelJetCarrier`, `KernelSectionTransport`, `KernelJetGenerator`; injectivity and intertwining are proved. |
| Full finite projective kernel and section transport in a chart | **New BRIDGE:** `ProjectiveKernelTransport`; calculated endpoint fiber factors and the existing tangent/stabilizer specialization. |
| One quadratic jet residual in every n>2 | **New ALTERNATIVE:** `DirectJetObstruction`; no finite R, covariance, trace balance, determinant condition or C7. |
| Scalar square of the self-adjoint part suffices | **New ALTERNATIVE:** `ReturnObstructionUnion.dimension_two_of_local_return_and_selfPart_square`; weakens the finite-return route, with the two actual-part identities explicit. |
| Actual nonzero output defect contradicts admission | `RecursiveDefectSelection`; one required future event is sufficient. |
| Actual nonzero derivative contradicts admitted variation | `RecursiveResponse`, and the simpler new `RecursiveReadout` route. |
| Common nonzero quadratic on the first-jet carrier from the joint construction | **Open:** the existing scalar-return supplier assumes a two-term return; the mixed-kernel calculation supplies a different quadratic. |
| Identification of the new residual with a forbidden actual output response | **Open alternative:** no existing supplier establishes this identity along an admitted family. It is not a new datum axiom. |

The unsuccessful connection is specific. `KernelMixedResponse` computes a
matrix M for a mixed derivative of K and proves its transport identity

\[
M(Rz,Rw)=R\,M(z,w)R^\dagger.
\]

This equation transports M under the kernel-preserving return R. It does
not establish a Gram identity for M. Consequently the calculated polynomial
for M cannot be substituted for the return's Gram equation or for Q^2=cI.
The calculated self-adjoint part of M retains a symmetric dyad, and its skew
part retains the computed central remainder. Neither can be discarded when
attempting the new, weaker actual-return endpoint.
Likewise, `ConjunctiveReturn.generated_algebra_dimension` consumes the nonzero
quadratic; it is not an independent supplier of it. Its earlier supplier
`scalar_consequences_of_joint_return` consumes exact return of a specified
two-term map. Reusing that result does not yet remove the formula premise.

The recursive constraint identity remains useful:

\[
V_\Sigma=\ker C_\Sigma\cap(DF_\Sigma)^{-1}V_{F\Sigma}.
\]

`RecursiveConstraintLoop` proves this equality and its two-event unfolding,
and proves by induction that any family satisfying the current test and
renewal lies in V. These theorems use the actual successor. They do not yet
compute the test C from the intrinsic pair or calculate the size of that
intersection. A half-turn, frozen whole state or two-cycle is unnecessary
for the new readout contradiction.

Thus the shortest remaining task is a calculation within the given joint
construction: either derive the common nonzero quadratic on its first jets,
or show that one of the calculated higher-dimensional residuals violates an
actual required event or variation. In the second route, only one witness is
needed; full response exhaustion and detection of every extra direction are
unnecessary. It is not necessary to reconstruct every finite return first.

The matrix endpoint gives n≤2; its existing n=2 specialization assumes the
complex candidate has n≥2. Excluding n=1 through the actual horizontal
response, classifying the other rank-one families, and realizing the full
datum in the surviving candidate remain separate scopes. The new obstruction
does not silently settle those by its indexing. The abstract `Requirements`
and `C7FromFullConjunction` definitions still have no complete instantiation;
they are optional bookkeeping, not required gates for a direct contradiction.
The partial `ClosureProposal` is not substituted for the full joint datum.

October 4, follow-up review of admission and symmetry: the author's intended
carriage is geometric throughout Sigma, not merely storage of an unrelated
kernel object. The present `KernelCarriage` interface reads the internal K
and proves equality with the maintained K. Its `symmetry_iff` consequently
preserves the entire comparison-symmetry set, at every point of its evaluation
domain and at every admitted successor. It does not weaken that set to a
chosen subgroup. The extent to which this evaluation domain represents the
whole geometry of Sigma remains part of the realization to connect.

For the explicit canonical kernels and linear matrix transformations, the
local-to-global kernel-symmetry step is already closed by composing
`KernelReturnRigidity.unitary_of_local_kernel_return` with
`KernelReturnRigidity.kernel_return_iff_unitary`:

\[
\bigl[K(Rz,Rw)=K(z,w)\text{ locally near }(0,0)\bigr]
\Longrightarrow R^\dagger R=I
\Longrightarrow\forall z,w:\ K(Rz,Rw)=K(z,w).
\]

No extra analyticity assumption is needed for that calculated kernel route.
It should not be recorded as an open global-symmetry requirement. For a more
general analytic realization, mathlib's
`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` supplies continuation of
a local identity on a connected domain. Continuation extends each established
symmetry across the domain; it does not supply additional group elements for
which no local identity has been established.

If a whole-state compatibility identity is needed, there is already a useful
faithfulness supplier: `KernelGeometryMeasure.state_eq_of_section_eq` proves
that equal sections imply equal admitted states when those sections determine
the whole admitted-state metric. No separate injectivity axiom is needed in
that realization. The existing `Analytic.Realizes` interface concerns limits
of allowed presentations, not power-series analyticity of whole-state maps.
The covering theorem similarly uses an already globally kernel-preserving
complete copy; it is not an analytic-continuation theorem for a local germ.
This discussion changes no admission definition or theorem hypothesis.

October 4, clarification of local and global symmetry: a global symmetry can
move one local region of Sigma to another. It need not preserve each region
separately or fix the evolving content in that region. If G acts on the whole
geometry, the subgroup preserving a particular region U may be smaller than
G, even though the full action is defined on Sigma. Thus local components
may display different parts of the symmetry at one reproductive event,
while their relations realize the same global kernel symmetry. This is
consistent with exact K at every event and with an evolving whole state.
It does not require F(Sigma)=Sigma or a period for the whole state.

There is a concrete conditional calculation for the author's opposite-sign
proposal. If the SELF-ADJOINT PART OF THE ACTUAL RETURN has two orthogonal
sectors with eigenvalues +h and -h, write its orthogonal projection as P:

\[
P^2=P=P^\dagger,\qquad H=h(2P-I)
\quad\Longrightarrow\quad H^2=h^2I.
\]

The already proved Gram balance then gives

\[
S^2=(h^2-1)I;
\qquad h=\tfrac12\ \Longrightarrow\ S^2=-\tfrac34I.
\]

Thus opposite signs are compatible with the new weaker endpoint: it asks
for a common square, not a common scalar value of H. If the same S is the
calculated bQ with b nonzero, the existing endpoint gives the dimension
bound. This paragraph records conditional algebra, not a new datum premise
or a proved identification of local content with H. The density-mode
eigenvalues and carrier weights in the papers are not silently substituted
for eigenvalues of this actual return operator.
Nor does this calculation establish determinant one for that finite R.
In complex dimension two, imposing unitarity and det(R)=1 on the same
matrix makes H scalar, so two distinct nonzero opposite eigenvalues of H
would be incompatible with that additional identity. Local content signs,
generator-flow determinants and eigenvalues of the finite return must
therefore be connected by their actual calculations, not identified by name.

The global claim concerns compatible transformations between regions, not
merely a list of local symmetry labels. For a scalar kernel and a global
comparison symmetry g, the relation compares both endpoints:

\[
K(gx,gy)=K(x,y),\qquad gU\text{ need not equal }U.
\]

For the canonical line-valued kernel, this equality uses its prescribed
fiber transport; local scalar coefficients need not be identical in
different frames. The current projective-transport calculation below keeps
those factors explicit. These are coordinate identifications of the same
kernel, not a freely chosen scalar correction to a failed return.

The compact-dual manuscript supplies a concrete calculation of those local
representatives. Write a carrier transformation and its affine action as

\[
g=\begin{pmatrix}A&b\\c&d\end{pmatrix},\qquad
d_g(z)=cz+d,\qquad
\phi_g(z)=\frac{Az+b}{d_g(z)}.
\]

Preservation of the homogeneous Hermitian form gives, on the indicated
affine charts,

\[
1\mathbin{\pm}\langle\phi_g(z),\phi_g(w)\rangle
=\frac{1\mathbin{\pm}\langle z,w\rangle}
       {d_g(z)\overline{d_g(w)}}.
\]

For the same signed kernels, the exact identities are therefore

\[
\begin{aligned}
d_g(z)^p\overline{d_g(w)^p}\,
K_+(\phi_g(z),\phi_g(w))&=K_+(z,w),\\
d_g(z)^{-p}\overline{d_g(w)^{-p}}\,
K_-(\phi_g(z),\phi_g(w))&=K_-(z,w).
\end{aligned}
\]

English: the local coefficient changes by exactly the endpoint fiber factors
prescribed by the carrier action. Including those factors preserves the same
section-valued kernel. At the stabilizer g=diag(A,lambda), its coordinate
action is the existing tangent map lambda^(-1) A. At canonical degree p=n+1,
the determinant relation already calculated in `IntrinsicDeterminantLine`
identifies the corresponding line character. The full projective action
moves a base kernel section and its jets to a new base; the old fixed-origin
jet action is its stabilizer specialization.

For the noncompact ball, the denominator cannot vanish under a transformation
preserving its homogeneous form. On the compact dual it can vanish in one
affine chart: that means the image belongs to another chart, not that the
kernel failed. The geometric metric, volume and section pairing are the
invariant objects. The scalar density in a coordinate integral may transform
with its chart and fiber factors; it is not an independently adjusted measure.
These observations follow from the actual homogeneous and section formulas
in the publication draft's `compact-dual.tex`, `geometric-generators.tex` and
`quantum-kernel.tex`. They hold in arbitrary dimension and do not by themselves
supply the single-pair quadratic or select n=2.

[ProjectiveKernelTransport.lean](../../Drk/Papers/NoFreeParameters/ProjectiveKernelTransport.lean)
now proves the finite carrier reconstruction, signed base and kernel
transformation, exact weighted covariance, section pullback, and the existing
stabilizer/tangent and determinant-character specializations. The finite
kernel calculation uses preservation of the given homogeneous form and
nonzero chart denominators; determinant one is needed only for its stated
determinant-character identification. It does not assume dimension two or
alter DRK admission. Source compilation, its nine focused theorem dependency
reports and moving-chart examples, and the integrated `make check` all passed.
Denominator nonvanishing on the geometric ball, global manifold/chart
assembly and the Chern connection are not new theorems of this module.

The author has also proposed replacing one-event exactness by a finite
return. Whether that means exact recovery of K after several events or a
finite, well-defined output at each event is still being clarified. No
core datum definition has been changed. In particular, the local/global
distinction above alone does not require weakening exact kernel return.
If exact recovery is instead required only after N events, the new fixed-readout
stationarity theorem applies to that N-event return once its exactness is
established. It cannot automatically be applied to each intermediate event.
The corresponding obstruction calculation would then have to test that same
composite return. This is a consequence to review for the proposed variant,
not a change already made to the selection argument.

October 4, clarification of C2 and C3: the author means the complex carrier
C^3 and its local complex tangent C^2, not a cyclic group of order three.
At a represented line L in V, the intrinsic tangent is Hom(L,V/L).
Consequently dim_C(V)=3 gives dim_C(T_L)=2. These are not independently
chosen geometries or unrelated carrier objects. `IntrinsicDeterminantLine`
already calculates this Hom action in coordinates for a general carrier of
dimension n+1, and `ProjectiveKernelTransport` now connects its finite affine
action to that same tangent action. A proof that the complete intrinsic
carrier must have dimension three would therefore select n=2 through the
existing connection. The remaining source audit concerns that necessity of
carrier dimension three; the C^2-to-C^3 relationship itself is not an open
bridge. No temporal order-three requirement is inferred from this notation.

The source audit found that the common-origin draft starts with su(2,1) and
su(3) in `compact-dual.tex`, then introduces their common three-dimensional
carrier. Likewise `CH2LieCommutators` sets `Mat` to Fin 3 matrices and
`Tangent` to Fin 2 vectors. Those calculations verify the chosen carrier
and its tangent; they do not independently derive its rank from reproduction.
The existing single-pair nonzero-quadratic theorem can already be read as a
carrier bound: n<=2 means n+1<=3, with the candidate lower bound giving
carrier dimension three. Thus changing from tangent language to carrier
language introduces no extra selection hypothesis, but also does not remove
the need to use the actual return in the argument. The subsequent shared
return connection at the top of this document supplies the quadratic directly
from that construction's actual kernel output; it is no longer an open
calculation on that path. Necessity of the defining action for every full-datum
realization is a separate question.
More specifically, `QuadraticCommutatorSelection.dimension_le_two` derives
nonsingularity of the pair block from the nonzero quadratic and then proves
span{u,v}=the complete tangent carrier. Adding the represented line gives
the complete homogeneous carrier. Identification of that generated carrier
with the complete one is therefore already a conclusion of this route;
it should not be requested as a separate exhaustion or identification input.

October 4, follow-up audit of two- and three-event proofs: a proof may use
several successive reproductions without requiring Sigma to be periodic.
`History.orbit_output` already supplies exact K at every event, and
`RecursiveConstraintLoop.constraintSpace_two_steps` keeps the later tests
at their actual produced states. `IntrinsicGeneratorRecursion.pairStep_generator`
also computes regeneration of Q from its moved pair; `pairStep_add` and
`pairStep_iterate` genuinely connect repeated pair evaluation to accumulated
flow time. This last construction has not been identified with the whole
DRK successor.

The candidate calculation distinguishes an order-two tangent half-return
from an order-three central lift. Its central carrier generator is

\[
Z=\operatorname{diag}(i/3,i/3,-2i/3),\qquad
e^{tZ}=\operatorname{diag}(e^{it/3},e^{it/3},e^{-2it/3}).
\]

The induced tangent action is e^(it) I_2. At t=pi it is -I_2; at t=2pi it
is I_2, while the lifted carrier is a scalar cube root of unity. These are
different representation periods. They are not yet equations for two and
three applications of `P.successor`. Likewise the 1/2 compact density-mode
eigenvalue and the 2/3 matrix moment in the working operator calculation
are not temporal periods. The candidate's ranks two and three cannot be
silently assumed in a dimension-selection argument.

The following algebraic reduction records a useful mixed-cycle calculation;
it is not a new proved DRK endpoint. For the same actual successor F and
the same complex readout g, calculate factors r_2 and r_3 with

\[
g(F^2\Sigma)=r_2(\Sigma)g(\Sigma),\qquad
g(F^3\Sigma)=r_3(\Sigma)g(\Sigma)
\]

at every required event. The two-step equation at F Sigma gives

\[
r_2(F\Sigma)g(F\Sigma)=r_3(\Sigma)g(\Sigma).
\]

Comparing three two-step blocks with two three-step blocks, a nonzero
g(Sigma) forces

\[
r_2(F^4\Sigma)r_2(F^2\Sigma)r_2(\Sigma)
=r_3(F^3\Sigma)r_3(\Sigma).
\]

English: the two descriptions of the same six-event result must agree.
Both the states and factors may change. For a fixed readout of the maintained
kernel, exact return already gives factor one at every step; that comparison
adds information only when the construction independently computes the
factors of a relevant coupled response. The source fractions have not yet
provided those actual-event equations.

There is also a possible two-/three-event weakening of the self-square route.
Transport each event's Gram identity to the initial carrier. If its calculated
skew part is b_j Q_j and Q_j is the transported same Q, those equations read

\[
A_j-b_j^2Q^2=I,
\qquad A_j=P_j^\dagger H(R_j)^2P_j,
\]

where P_j is the actual accumulated carrier transport. A separately computed
cross-event identity sum_j lambda_j A_j=nu I would then give

\[
Q^2=\frac{\nu-\sum_j\lambda_j}{\sum_j\lambda_j b_j^2}I
\]

when the denominator is nonzero. A nonzero numerator supplies the existing
dimension theorem. This could avoid asking for a scalar self-square at any
individual event. The cross-event identity must be calculated, not inserted
as a new datum clause. The existing covariance equations only conjugate M
and Q, and hence conjugate Q^2; they preserve scalar-square status rather
than establish it. These cycle reductions are possible calculation targets,
not a claim that the half-/third-turn route now closes selection.

October 4, author's clarification of the proof target: the datum is a
simultaneous recursive fixed point. The maintained kernel, generated action,
admitted whole states and renewed return must satisfy one closed loop. There
is no prescribed starting point or linear order of construction. Dimension
and the form of R are to be solved for together. The conditional results below
record verified parts of that joint problem; their presentation order is not
an additional requirement on a solution, and this clarification does not
change their currently checked hypotheses or assert that selection is closed.

October 4, scalar and pair terms calculated from the explicit signed kernel:
[KernelMixedResponse.lean](../../Drk/Papers/NoFreeParameters/KernelMixedResponse.lean)
differentiates the existing `KernelJetCarrier.kernel` at arbitrary valid
evaluation points. In the current signed convention,

\[
q=\langle z,w\rangle,\quad D=1+\varepsilon q,\quad
K_\varepsilon(z,w)=D^{\varepsilon p},\qquad p\geq2.
\]

The negative branch is the normalized ball Bergman expression when p=n+1;
the positive branch is the compact polynomial section kernel. The first
label response and its mixed derivative are proved, rather than supplied
with differentiability premises. For real directional parameters,

\[
D_{z,u}D_{w,v}K_\varepsilon
=A(q)\langle u,v\rangle+B(q)\langle u,w\rangle\langle z,v\rangle,
\quad
A=pD^{\varepsilon p-1},\quad
B=p(p-\varepsilon)D^{\varepsilon p-2}.
\]

English: the actual mixed kernel response consists of a common scalar
pairing and one dyadic term built from the same evaluation pair. As an
operator on u, its matrix is A I+B z w†. This structure therefore has an
explicit kernel source; it was not chosen as a return ansatz. The only
negative-branch chart condition is D≠0, where the displayed rational kernel
is analytic. The coefficients can be complex off the diagonal.

October 4, direct calculation before the optional two-stage route:
`kernel_mixed_operator` now proves the matrix representation itself. Write
M=A I+B z w† for this calculated differential, q=⟨z,w⟩ and u=(B/2)z.
These are abbreviations of the same kernel coefficients and evaluation
points, not new independent datum objects. With the existing full intrinsic
generator Q(u,w)=u w†−w u†+tr(u w†−w u†)I, the direct identities are

\[
\operatorname{selfPart}(M)
=\operatorname{Re}(A)I+\tfrac{1}{2}(Bzw^\dagger+\overline B wz^\dagger),
\]

\[
\operatorname{skewPart}(M)
=Q(u,w)+i\operatorname{Im}(A-Bq)I.
\]

English: antisymmetrization recovers the pair formed from the original
evaluation points. The trace correction in the intrinsic generator is
retained, and its difference from the actual skew response is an explicitly
calculated central term. For a nonempty carrier,

\[
\operatorname{skewPart}(M)=Q(u,w)
\quad\Longleftrightarrow\quad\operatorname{Im}(A-Bq)=0.
\]

This equivalence concerns this natural pair. It neither excludes alternative
pair factorizations nor declares the displayed equality a new DRK axiom.
The signed kernel supplies the coefficient itself:

\[
A-Bq=p(1+\varepsilon q)^{\varepsilon p-2}
       \bigl(1+(2\varepsilon-p)q\bigr).
\]

The same calculation gives the exact quadratic

\[
(M-AI)\bigl(M-(A+Bq)I\bigr)=0.
\]

English: the scalar-plus-dyad response satisfies a computed quadratic with
complex, evaluation-dependent roots. This is not yet the scalar-square
quadratic of the nonzero skew generator required by the selection endpoint.

There is also a direct connection to exact kernel return:

\[
\bigl(\forall x,y:\ K(Rx,Ry)=K(x,y)\bigr)
\ \Longrightarrow\
M(Rz,Rw)=R\,M(z,w)R^\dagger.
\]

`mixed_transport_of_kernel_return` derives this from existing kernel
rigidity and the explicit coefficients. Thus transport of this mixed
response is proved, not supplied as an independent covariance assumption.
This is covariance of the calculated differential under the specified
kernel-preserving matrix; it is not the older, stronger common horizontal
action condition. It does not identify M with the finite return R.

| Lean theorem | Status and role |
| --- | --- |
| `kernel_mixed_operator` | **proved-conditional / BRIDGE**: derivative matrix from the explicit kernel; only the negative-branch analytic chart restriction is supplied. |
| `scalarDyad_selfPart`, `scalarDyad_skewPart` | **proved / BRIDGE**: exact algebraic parts, including the symmetric dyad. |
| `kernel_mixed_skew_generator` | **proved / BRIDGE**: natural intrinsic pair plus the calculated central remainder. |
| `scalarDyad_skew_generator_iff` | **proved-conditional / BRIDGE**: exact criterion for that natural-pair identification on a nonempty carrier. |
| `kernel_central_coefficient` | **proved-conditional / BRIDGE**: central coefficient evaluated from the signed kernel on its chart. |
| `scalarDyad_quadratic` | **proved / BRIDGE**: the mixed response's own quadratic, without a dimension assumption. |
| `mixed_transport_of_kernel_return` | **proved-conditional / BRIDGE**: exact kernel return implies mixed-response transport. |

For the finite-return reconstruction route, the **open** calculation concerns the actual finite
reproductive event on the first-jet carrier, including its coupling to the
whole state. The directly calculated M is a differential of the kernel;
the current proofs do not identify it with that finite event. In particular,
its symmetric dyad and central term cannot be discarded to obtain the
selection theorem's return form. No kernel normalization has been made.

The fallback audit found no existing two-stage supplier of those equations.
The recursive tests below renew actual response constraints, but their
unfolding does not calculate the reproductive event from this M. Under the
specified kernel-preserving matrix, q and the calculated coefficients are
unchanged, so repeating that transport alone cannot establish that a
nonzero central remainder vanishes. This is a statement about that computed
transport, not a counterexample to the full simultaneous datum. The two-stage
route remains available if an actual event equation requires it; no
half-turn or periodic-state condition has been added. Unconditional CH2
selection remains open.

October 4, two coupled reproductive stages:
[RecursiveConstraintLoop.lean](../../Drk/Papers/NoFreeParameters/RecursiveConstraintLoop.lean)
unfolds the existing recursive constraints using the already proved
`ClosureConnections.transport_cocycle`. Abbreviate the existing successor by
F, its existing response at Sigma by L_Sigma, and the existing recursive
constraint space for the specified test C by V_Sigma. These abbreviations
add no fields to the datum. The two-stage identity is

\[
v\in V_\Sigma\quad\Longleftrightarrow\quad
C_\Sigma v=0\ \land\
C_{F\Sigma}L_\Sigma v=0\ \land\
L_{F\Sigma}L_\Sigma v\in V_{F^2\Sigma}.
\]

English: the first event imposes its test; the produced response must pass
the next event's test; after both events, that transported response must
again satisfy the same full family of recursive constraints at the new
state. Both response factors belong to the actual produced history. Whole
states can evolve throughout. The identity requires no separate recurrence,
periodicity, scalar-pair or two-term assumption.

The one-stage equality also shows that this is a simultaneous fixed-point
description of a family of subspaces. Any family obeying its current test
and renewing itself through the actual response is contained in this full
recursive constraint family; `closed_family_le_constraintSpace` proves this
by induction. These identities do not assert that arbitrary tested variations
are admitted. The existing `variation_mem_recursiveConstraintSpace` supplies
the implication from actual admitted variations under its verified derivative
hypotheses. On the return-form route, the construction calculation still needed
is to show that these coupled tests force the scalar pair structure. A direct
dimension obstruction can bypass that route. Unfolding alone does not
identify the twice-transported test with the original test operator.

October 4, obstruction-union route: the requested target is to prove that
failure of the return formula forces at least one of the obstructions already
forbidden by the same joint recursive construction. In logical form,

\[
\neg\operatorname{ReturnForm}(R)
\ \Longrightarrow\ \bigvee_i O_i(R),\qquad
\operatorname{Datum}\ \Longrightarrow\ \bigwedge_i\neg O_i(R).
\]

The two implications together would force the return formula. The first is
the coverage claim to prove; it must not be inserted as a new datum clause.
The obstructions can depend on other parts of the same realization, suppressed
in the notation above. Their formulas and operators must refer to that same
realization before taking the union.

Recursion is available in proving this coverage; it is not itself circular
reasoning. `History.orbit_output` proves exact kernel return at every iterate
of the actual successor, with no premise that any return already has the
desired scalar pair form. One sufficient recursive contradiction route is

\[
\neg\operatorname{ReturnForm}(R_\Sigma)
\ \Longrightarrow\ \exists j\geq0:\
\operatorname{Defect}(T_K(F^j\Sigma)),
\qquad F=P.\operatorname{successor}.
\]

Here the implication must be proved using the simultaneous constraints on
that same construction; it is not a new admission condition.
`future_output_defect_excludes_admission` already excludes such a witness
anywhere in an admitted history. The label j=0 selects an arbitrary event
for inspection, not a privileged beginning of reproduction. This is a
sufficient route; a proof may also use an obstruction to an allowed analytic
presentation of the whole history. What is not yet established is the
coverage calculation that rules out scalar-pair failure by one of these
routes. Reusing an Euler-return theorem whose hypotheses already include
the desired form does not, by itself, provide that calculation.

[ReturnObstructionUnion.lean](../../Drk/Papers/NoFreeParameters/ReturnObstructionUnion.lean)
establishes exhaustive coverage of the **canonical-kernel defect component**
for an arbitrary matrix R. With H and S calculated from R as below, and
nonzero kernel degree,

\[
\begin{gathered}
H=(R+R^\dagger)/2,\qquad S=(R-R^\dagger)/2,\\
R^\dagger R=I
\quad\Longleftrightarrow\quad
(HS=SH)\ \land\ (H^2-S^2=I),\\
\exists z,w:\ K(Rz,Rw)\ne K(z,w)
\quad\Longleftrightarrow\quad
(HS\ne SH)\ \lor\ (H^2-S^2\ne I).
\end{gathered}
\]

The local version finds such a defect inside any positive test ball.
`RecursiveDefectSelection.future_parts_failure_excludes_admission` connects
either failure to one actual future output. Its companion
`parts_constraints_of_admitted_future_output` derives both equations
simultaneously from exact recursive admission and that output's calculated
local evaluation formula. These results do not assume a two-term return,
a scalar Hermitian part, a single-pair generator, or dimension two.
H and S are calculated from the same R, not additional independently chosen
data. Both equations are used together. Their equivalence to the Gram
identity is proved in both directions; neither equation states that H is a
scalar multiple of I or identifies S with the intrinsic pair generator.

The other existing exclusions concern actual scalar/determinant output
defects (`DeterminantConnections`), incompatible or missing allowed-presentation
limits (`Analytic`), improper returned carriage (`Closure`), incompatible
fixed-measure reproduction (`FixedMeasure`), failed actual recursive
response constraints (`RecursiveResponse`), and failed absorption under its
specified response construction (`JointResponse`). Each applies with its
existing construction hypotheses. None is silently made applicable to an
unidentified return or response by putting it in a disjunction.

**Remaining coverage for the return-form route:** `IntrinsicGeneratorRecovery.twoTerm_iff_recovered_pairBlock`
characterizes the formula for specified coefficients. For a fixed intrinsic
pair u,v with nonzero full generator Q, forcing a nontrivial formula requires

\[
\exists a,b\in\mathbb R:\quad b\ne0\ \land\ H=aI\ \land\
\operatorname{traceReduced}(S)=b(uv^\dagger-vu^\dagger).
\]

The existing exclusions have not yet proved that failure of this existence statement
forces a member of the full obstruction union. The Gram equations are one
component of the full conjunction; satisfying them alone is not asserted to
give an admitted DRK realization. In particular, this update does not assert
that a solution of the full datum can lack the scalar pair structure.
The source bridge also retains
the evaluated-output formula for the actual arbitrary R; it derives no
identification of an unspecified state action with R. Thus this update proves
and connects one component of the union; unconditional DRK-to-return-form
coverage and CH2 selection remain open. Existing dimension-obstruction proofs
are retained intact.

October 4, the direct one-defect connection:
[RecursiveDefectSelection.lean](../../Drk/Papers/NoFreeParameters/RecursiveDefectSelection.lean)
connects a single computed kernel defect to the actual recursive history.
It does not require the entire successor-state action to equal a matrix
transport. Here F is the existing produced-state update, `P.successor`.
For one admitted initial state and one future output, the logic is

\[
\begin{gathered}
\Sigma\in D,\qquad T_K(F^j\Sigma)=(k,\Sigma'),\\
\text{recursive exactness}\ \Longrightarrow\ k=K,\\
\exists z,w:\ \operatorname{eval}(k,z,w)\ne\operatorname{eval}(K,z,w)
\ \Longrightarrow\ \bot.
\end{gathered}
\]

English: one unequal kernel value at one required event rejects that
history. No injectivity of the evaluator is necessary. The kernel arguments
z,w are evaluation points, not whole states requiring separate admission.
The produced whole state may change. To exclude an entire branch from a
defect supplier, the proof uses the branch's nonemptiness to obtain an
actually admitted initial state; a failed unadmitted input is insufficient.

`dimension_two_of_admitted_future_test` now feeds the existing calculated
higher-dimensional defect directly into this contradiction. It requires an
evaluated-output formula only on a small ball at one future event:

\[
\begin{gathered}
Q=uv^\dagger-vu^\dagger+\operatorname{tr}(uv^\dagger-vu^\dagger)I,
\quad R=aI+bQ,\quad a,b\in\mathbb R,\ b\ne0,\ Q\ne0,\\
\operatorname{eval}(K,z,w)=K_n(z,w),\qquad
\operatorname{eval}(k,z,w)=K_n(Rz,Rw).
\end{gathered}
\]

English: for n>2, the existing theorem calculates a defect pair inside that
ball. The two evaluation identities make it a defect of the actual returned
kernel, contradicting recursive exactness. Hence n=2 within the candidate
range n≥2. No separate determinant condition, C7, trace balance, common
horizontal action, whole-state equality, or all-event return formula is
used. In the quarter-return specialization R=Q, exact kernel return also
derives Q≠0; nonvanishing is not an extra premise of that specialization.

The contradiction is connected and proved. Unconditional DRK selection is
still not established: the local formula for the actual returned kernel is
an explicit `houtput` input. The audit found no supplier of this calculation
in the current v2, parent, or v2-claude proofs at the time of this entry.
Correction to the dependency description: `ReturnSupplierBridge` already
derives the older `hgram` equality from established scalar conclusions and
an actual transition, and its connection is checked. The later
`GlobalReturnRealization` directly calculates the constructed action's Gram
identity. Neither should be listed as another independent input. The scope
of this historical open target is the arbitrary-dimensional actual-output
calculation required by this particular defect endpoint,
not a need for more failing points or for every possible geometric motion
to fail.

October 3, connecting the recursive generator calculation:
[IntrinsicGeneratorRecursion.lean](../../Drk/Papers/NoFreeParameters/IntrinsicGeneratorRecursion.lean)
computes the update from the current displacement pair, then recomputes the
full generator from the produced pair:

\[
\begin{gathered}
A=uv^\dagger-vu^\dagger,\quad Q=A+\operatorname{tr}(A)I,
\quad U_t=e^{tQ},\\
(u',v')=(U_tu,U_tv),\qquad
Q(u',v')=U_tQ(u,v)U_t^\dagger=Q(u,v).
\end{gathered}
\]

English: this is a computed feedback loop. The returned pair generates the
same full Q; the generator is not held fixed by an independent assumption.
The pair update composes at added times, has the inverse update at negative
time, and its m-fold iterate equals the update at time mt. Every iteration
preserves the full explicit canonical kernel on arbitrary arguments z,w,
both at the next step and under the accumulated transport. The trace
correction is retained throughout. These are geometric pair and first-jet
calculations; identification with the full DRK whole-state action is not
asserted by defining this update.

The older recursive theorem and its `ClosureConnections` adapter retain
explicit `hgram` parameters. These signatures are not the dependency list
of every selection route: `ReturnSupplierBridge` already derives that
equality from established scalar conclusions and an actual transition,
and the existing check wires it into the older endpoint. The scalar-return
selection endpoints therefore do not request another `hgram` input. When
auditing how the scalar conclusions themselves were obtained, trace their
particular proof separately; do not turn the derived Gram output back into
an independent outstanding requirement.
The new recursive calculation above removes an independent assumption that
the evolving pair regenerates Q. It holds in every dimension, so that
regeneration alone does not establish the real two-term return formula.

[IntrinsicRecursionDiagnosticChecks.lean](../../checks/IntrinsicRecursionDiagnosticChecks.lean)
tests that inference on a dense full-generator CH3 example:

\[
u=(1,1,1),\quad v=-\frac{i}{6}(1,1,1),\qquad
Q=\frac{i}{3}\begin{pmatrix}4&1&1\\1&4&1\\1&1&4\end{pmatrix}.
\]

English: the same intrinsic formula computes this Q, including its nonzero
trace correction. Every off-diagonal entry is nonzero, and an explicit left
inverse proves that no nonzero response vector is killed. The entire
canonical kernel is returned exactly by its flow, and recomputation from
the evolving pair returns the same Q at every iteration. Nevertheless,
`Q²` is not scalar. Lean proves the direct consequence

\[
\forall t,a,b\in\mathbb R,\qquad
b\ne0\ \Longrightarrow\ e^{tQ}\ne aI+bQ.
\]

This example tests recursive geometric regeneration plus exact canonical
kernel return. It is not asserted to satisfy the complete co-determined DRK
datum. It shows that the recursive connection just proved does not by itself
remove higher powers generated by Q. To establish selection through the
two-term theorem, a further calculation of the full DRK action must supply
that form or exclude such flows. The calculation is not replaced by a new
datum clause, nor is the existing conditional selection result weakened.

October 3, recovering the full intrinsic generator backwards:
the generator under investigation is still

\[
A=uv^\dagger-vu^\dagger,\qquad Q=A+\operatorname{tr}(A)I.
\]

The trace contribution has not been dropped from the dimension theorem.
The separate common-phase calculation with `iI` is a support calculation;
it does not replace this full intrinsic generator.

[ReturnReconstruction.lean](../../Drk/Papers/NoFreeParameters/ReturnReconstruction.lean)
starts from the specified return matrix R and calculates

\[
H(R)=\frac{R+R^\dagger}{2},\qquad
S(R)=\frac{R-R^\dagger}{2},\qquad R=H(R)+S(R).
\]

English: H and S are read from the same R. They are not independently
chosen operators. H is self-adjoint and S is skew-adjoint. Exact local
kernel return supplies `RᴴR=I`; the calculated parts then commute and obey
`H²−S²=I`. The common two-term form is equivalent to `H=aI`. If the return
already has `R=aI+bQ`, with real b nonzero and Q skew, then `S=bQ` and
`Q=S/b`. This identifies the same Q within that return formula. A single
endpoint R does not, by itself, determine the infinitesimal generator of
an unspecified continuous flow.

[IntrinsicGeneratorRecovery.lean](../../Drk/Papers/NoFreeParameters/IntrinsicGeneratorRecovery.lean)
inverts the full trace correction:

\[
\operatorname{tr}(Q)=(n+1)\operatorname{tr}(A),\qquad
A=Q-\frac{\operatorname{tr}(Q)}{n+1}I.
\]

English: the original pair block is uniquely recoverable from the full
intrinsic tangent generator. Re-adding its trace contribution returns
exactly Q. Consequently the single-pair identity can be checked on this
computed matrix, without supplying a second unrelated generator.
For `H(R)=aI`, the recovered block of S is directly

\[
S(R)-\frac{\operatorname{tr}(S(R))}{n+1}I
=R-\frac{\operatorname{tr}(R)+a}{n+1}I.
\]

For the existing full return `R=aI+bQ`, this is exactly `bA`.
Thus the backwards route computes the relevant block from the actual R,
including the distinguished-line trace contribution. Exactness plus a
nonzero S, scalar H and a single-pair factorization of this recovered block
connect to the existing dimension theorem. These are equivalent tests of
the proposed construction; exact kernel symmetry alone is not asserted to
prove scalar H or that factorization. They must be obtained from the actual
DRK return construction to claim unconditional selection.

[IntrinsicTraceBalance.lean](../../Drk/Papers/NoFreeParameters/IntrinsicTraceBalance.lean)
now derives trace balance and determinant one from this same specified
nontrivial return. For every complex dimension `n≥2`, real `a,b`, and pair
`u,v`, the proved implication is

\[
\begin{gathered}
A=uv^\dagger-vu^\dagger,\quad Q=A+\operatorname{tr}(A)I,\quad
R=aI+bQ,\quad Q\ne0,\quad b\ne0,\\
K(Rz,Rw)=K(z,w)\ \text{locally at }(0,0)\\
\Longrightarrow n=2,\quad \operatorname{tr}Q=\operatorname{tr}A=0,
\quad Q=A,\quad \det R=1.
\end{gathered}
\]

English: the full generator first supplies the dimension result. In dimension
two, the characteristic identity then forces its trace to vanish; a
nonzero scalar single-pair generator is impossible. The pair trace vanishes
by the intrinsic trace relation, and the determinant of the same return is
one. These are results of the specified exact return, not separate inputs.
This does not yet establish that the actual DRK operation has that return
formula. A concrete check retains a nonzero trace term before imposing
exactness: `A=diag(i,0)` gives `Q=diag(2i,i)` and `trace(Q)=3i`, and the
backwards recovery returns exactly A.

The source audit also connects the earlier geometric common-phase formula
to the actual first jets in
[CommonPhaseReturn.lean](../../Drk/Papers/NoFreeParameters/CommonPhaseReturn.lean).
Its central generator is distinct from the full single-pair generator above:
[CentralBracketObstruction.lean](../../Drk/Papers/NoFreeParameters/CentralBracketObstruction.lean)
proves that a nonzero scalar matrix cannot equal `A+trace(A)I` for one pair
in complex dimension at least two. This is a check against substituting a
different known phase supplier into the intrinsic selection argument, not
a claim against the full DRK datum or its intended generator.

October 3 backwards reconstruction follow-up:
the proposed common return can now be tested directly against the canonical
kernel. The carrier quadratic need not be supplied independently in this
route. The identity of the actual DRK return with this construction remains
the working hypothesis being investigated.

[KernelReturnRigidity.lean](../../Drk/Papers/NoFreeParameters/KernelReturnRigidity.lean)
proves that exact equality of either chart kernel near the origin forces
`Rᴴ R = I`. The proof differentiates the same kernel and uses the already
proved injective first-jet map. Thus metric preservation is a consequence
here, not an added premise; kernel equality outside the chart is unnecessary.

[BackwardReturnSelection.lean](../../Drk/Papers/NoFreeParameters/BackwardReturnSelection.lean)
then proves the following conditional reconstruction. Write

\[
Q=uv^\dagger-vu^\dagger+
\operatorname{tr}(uv^\dagger-vu^\dagger)I,
\qquad R=aI+bQ,\qquad a,b\in\mathbb R.
\]

\[
\begin{gathered}
Q\ne0,\quad b\ne0,\quad
K(Rz,Rw)=K(z,w)\ \text{locally at }(0,0)\\
\Longrightarrow R^\dagger R=I
\Longrightarrow Q^2=\frac{a^2-1}{b^2}I\ne0
\Longrightarrow n\le2.
\end{gathered}
\]

English: one nontrivial common real two-term return of one tangent bracket,
if it exactly reproduces the same kernel, forces the quadratic on the
complete carrier. The existing algebraic theorem then rules out every
complex dimension above two. For the existing candidate range `n≥2`, the
conclusion is `n=2`. Neither determinant one, trace balance, horizontal
covariance, response exhaustion nor a quadratic on all sections is an input.
The cases `b=0` and `Q=0` are excluded explicitly because they can give an
identity return in every dimension. This does not require the whole state
to be unchanged or to change at every step.

The endpoint `dimension_two_of_kernel_and_jet_return` allows the return
formula to be stated on the actual first jets instead of supplied as a
matrix identity:

\[
\forall x,\qquad
\mathcal U_Rj(x)=a\,j(x)+b\,\mathcal G_Qj(x).
\]

English: the same coefficients apply to every first response. Injectivity
then identifies `R=aI+bQ`. This is the exact construction formula still to
derive for the actual DRK operation; it is not silently installed as a datum
clause. The quadratic is a result once that formula and kernel return hold.
The defect theorem also finds a witness arbitrarily close to the chart
origin for every higher-dimensional nontrivial return of this specified form.

**Diagnostic distinguishing the two return formulas.**
[BackwardReturnDiagnosticChecks.lean](../../checks/BackwardReturnDiagnosticChecks.lean)
uses the off-diagonal single bracket

\[
Q=\begin{pmatrix}0&1&0\\-1&0&0\\0&0&0\end{pmatrix},
\qquad Q^2=\operatorname{diag}(-1,-1,0).
\]

Its exponential preserves the full CH3 kernel exactly. The common two-term
quarter return is `R=Q`; it sends `z=(0,0,1/2)` to zero and changes
`K(z,z)=256/81` to `K(Rz,Rz)=1`. This is a directional kernel defect, not a
single global scalar multiple of K. The exact exponential retains the extra
fixed-sector term

\[
e^{tQ}=I+\sin t\,Q+(1-\cos t)Q^2
=\cos t\,I+\sin t\,Q+(1-\cos t)P_{\ker Q}.
\]

The matrix and the two kernel values are checked in Lean; this displayed
exponential decomposition explains them directly by the rotating block and
the fixed third coordinate. Here `P_{ker Q}=I+Q²`: the extra term is generated
by the same Q, not supplied by an independent generator. These powers still
act on first jets; they are not higher-degree kernel sections. This diagnostic
does not claim to instantiate the complete DRK datum. It shows why exact
exponential kernel return by itself cannot supply the common two-term formula. Existing recursive
balance proofs carry an actual return formula forward, but currently receive
that formula as input (`ConjunctiveReturn.joint_recursive_consequences` and
`ClosureConnections.joint_recursive_consequences_of_local_action`).

October 3 kernel-derived carrier and geometric intertwiner follow-up:
the three proposed geometric construction steps are now explicit Lean
calculations. This supersedes the earlier statement that the geometric
carrier map and its geometric intertwining were merely supplied inputs.
Identification with the complete DRK whole-state action is a separate claim
and is not asserted by these calculations.

**Step 1 — proved construction.**
[KernelJetCarrier.lean](../../Drk/Papers/NoFreeParameters/KernelJetCarrier.lean)
uses the fixed chart kernels

\[
K_+(z,w)=(1+z\cdot\overline w)^p,\qquad
K_-(z,w)=(1-z\cdot\overline w)^{-p},\qquad p=n+1.
\]

Both give the same pointwise first derivative in the section label:

\[
j(v)(z)=\left.\frac{d}{dt}K_\pm(z,tv)\right|_{t=0}
=p\,z\cdot\overline v.
\]

English: the carrier is the actual first response of the kernel. The map is
real-linear, conjugate-linear in the complex label, and injective for `p≠0`.
Thus every tangent direction is detected. Differentiability and injectivity
are proved from the formula. This is pointwise differentiation in the affine
chart; no norm differentiability in a completed section space is claimed.

**Step 2 — proved geometric transport.**
[KernelSectionTransport.lean](../../Drk/Papers/NoFreeParameters/KernelSectionTransport.lean)
computes pullback by `Uᴴ`. For unitary `U` this is inverse pullback, and

\[
K_\pm(Uz,Uw)=K_\pm(z,w),\qquad
\mathcal U_U k_w=k_{Uw},\qquad
\mathcal U_U j(v)=j(Uv).
\]

English: the same geometric action transports the kernel sections and their
first responses. The last two equations are calculated from the pairing,
not requested as transport hypotheses. The raw weighted section action is
`χ 𝒰_U` and still returns `χ j(Uv)`. The common character cancels in
`Hom(origin kernel-section line, first jets)` because postcomposition
contributes `χ` and inverse precomposition contributes `χ⁻¹`.
The source line is `span{k₀}`: its same character is proved by
`weighted_origin_section`. This is distinct from the ambient projective
line whose earlier character was called `λ`. No kernel is rescaled to
repair a defect. All these identities hold in arbitrary finite complex
dimension.

**Step 3 — proved infinitesimal intertwiner.**
[KernelJetGenerator.lean](../../Drk/Papers/NoFreeParameters/KernelJetGenerator.lean)
constructs `U(t)=exp(tq)` and differentiates the computed section transport:

\[
\mathcal G_qj(v)=j(qv).
\]

English: the geometric generator acts on the kernel-derived carrier exactly
as the coordinate generator. For a skew-Hermitian `q`, the flow is unitary
and preserves the kernel. Skewness is itself proved for the calculated
single tangent commutator, so it is not a separate premise on that branch.
The derivative is pointwise on the exhibited vectors; boundedness of a full
section generator is not imposed.

The intrinsic determinant-line characters are computed from the same flow:
`χ₊(t)=det U(t)` and `χ₋(t)=det U(t)⁻¹`. Their derivatives at zero are
`trace(q)` and `-trace(q)`. Consequently raw determinant-weighted first jets
have derivative `±trace(q) j(v) + j(qv)`. Differentiating the corresponding
relative Hom action gives `j(qv)` after the computed character cancellation.
These are specified determinant-line representation calculations, not an
assertion that the unspecified whole-state action uses either raw lift.

**Connection to selection — proved conditional, with narrower scope.**
The endpoint `dimension_two_of_jet_quadratic` uses

\[
q=uv^\dagger-vu^\dagger+
\operatorname{tr}(uv^\dagger-vu^\dagger)I,
\qquad
\forall x,\quad \mathcal G_q^2j(x)=c\,j(x),\quad
c\in\mathbb R\setminus\{0\}.
\]

English: if this single-bracket return has a nonzero scalar quadratic on
all of its first kernel responses, then `n≤2`; for the stated candidate
range `n≥2`, `n=2`. The carrier, its injectivity and its intertwining are now
calculated. The endpoint has no independent carrier map, algebra
representation, covariance, trace-balance or determinant-one premise. It
also does not impose the quadratic on every section of every degree.

The remaining DRK construction issue is whether its actual return selects
this single-bracket flow and has this quadratic on the complete first-jet
carrier. The geometric kernel supports other unitary flows; the transport
calculation alone does not select a bracket. The paper's quadratic on a
horizontal contact line cannot silently be used on the entire `n`-dimensional
first-jet carrier. That is a domain check, not a new DRK requirement.

**Full-section scope check — proved support.**
For unweighted geometric pullback, the origin section `k₀=1` has generator
zero. It therefore excludes a nonzero scalar quadratic on that whole
section action, already in dimension two. The existing source's degree
weights explain the same distinction. This is not a DRK counterexample,
and it is not a statement about every weighted lift. Earlier
`ScalarConclusions` theorems remain unchanged; their quadratic applies to
their entire declared `H`, whose intended realization must be checked before
applying them to a section space.

**Reusable differentiation support — proved support.**
[KernelJetTransport.lean](../../Drk/Papers/DistinguishedReproducingKernel/KernelJetTransport.lean)
ports the non-arithmetic section-core and derivative-transport arguments
from the parent RH work using only calculus and linear-space imports. It
proves recursively that section derivatives stay in the closed section
span and inherit the original section transport. Its vectorwise generator
lemma permits unbounded generators. No Selberg zero-location or classical
RH assertion is imported. The compact-dual operator construction in
[Bunke–Olbrich, §3.3](https://arxiv.org/pdf/dg-ga/9407013#page=16) motivates
working with the same geometric action; its analytic continuation and trace
theorem are not claimed as new Lean results here.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed
with 3,108 build jobs, 44 check files and 619 axiom reports (36 new).
Only `propext`, `Classical.choice` and `Quot.sound` occurred. The exact
ball-family and matrix regressions also passed. Earlier proof sources
and checks remain unchanged. See the
[kernel-jet verification record](../../checks/kernel-jet-verification.json).

October 3 mechanical connection follow-up: an individual complex volume
representative does **not** have to be identified with the maintained kernel
to use the new Euler defect. That identification was stronger than this
argument needs. The following additional connections preserve the existing
datum and all earlier routes.

The strongest new algebraic route is in
[QuadraticCommutatorSelection.lean](../../Drk/Papers/NoFreeParameters/QuadraticCommutatorSelection.lean).
It uses an arbitrary calculated single tangent commutator, rather than
selecting the balanced diagonal example first:

\[
A=uv^\dagger-vu^\dagger,\qquad Q_{\mathrm{tan}}=A+\operatorname{tr}(A)I,
\qquad Q_{\mathrm{tan}}^2=cI,\quad c\ne0
\quad\Longrightarrow\quad \dim_{\mathbb C}T\le2.
\]

The new step is that the quadratic forces `A` nonsingular, without a
trace-zero or determinant-one premise. If `A` had a nonzero null vector,
putting `t=trace(A)` would give `c=t²`, `t≠0` and `A²=-2tA`. Then
`-A/(2t)` would be an idempotent of trace `-1/2`, contradicting the proved
trace/rank formula for finite-dimensional projections. Since the image of
the now-surjective `A` lies in `span{u,v}`, the dimension is at most two.
For candidates with `n≥2`, it is therefore exactly two. The algebraic
upper bound alone does not exclude `n=1`.

The two endpoints reuse the existing scalar conclusions either through the
same algebra representation or through the real-linear carrier map below.
They need no determinant-output formula, trace balance, horizontal covariance,
admitted time curve, complex-volume fixation, balanced diagonal choice or
new quadratic hypothesis. The actual identification with one tangent
commutator is still explicit. This removes those separate requirements from
this route; it does not prove that arbitrary Lie-algebra elements or sums of
commutators have a two-vector image.

- [IntrinsicReturnConnections.lean](../../Drk/Papers/NoFreeParameters/IntrinsicReturnConnections.lean)
  identifies the represented generated exponential with the calculated common
  Euler return at the frequency already obtained from `ScalarConclusions`.
  For the already balanced generator, the inherited quadratic proves `n=2`,
  and determinant one is then a conclusion. There is no determinant-output,
  admitted-curve or fixed-volume input on this branch. Its full represented
  generator identity is explicit and stronger than merely saying that a
  generator belongs to the relevant Lie algebra.
- [CarrierIntertwiningConnections.lean](../../Drk/Papers/NoFreeParameters/CarrierIntertwiningConnections.lean)
  replaces the abstract algebra representation by an injective real-linear
  map of the actual carrier that intertwines the same two operators. The
  existing quadratic passes through this map. No complex-linearity,
  surjectivity, finite-dimensional full RKHS or response-exhaustion input is
  used. The balanced endpoint computes its trace and commutator identities
  rather than requesting them separately.
- [HermitianVolumeConnections.lean](../../Drk/Papers/NoFreeParameters/HermitianVolumeConnections.lean)
  connects one actual exact kernel output to its evaluated Gram return:
  `Uᴴ G U = G` implies `conj(det U) det U = 1` when `det G ≠ 0`.
  The higher-dimensional common Euler quarter return violates even this
  modulus condition. One actual admitted event therefore gives `n=2`;
  one such computed future defect excludes initial admission by the existing
  recursive closure theorem. The fixed kernel evaluator, its nondegenerate
  Gram matrix and its evaluated action formula remain explicit construction
  data. No whole-state fixation or equality of K with an oriented volume is
  imposed.

The actual carrier identification is still a construction calculation. In
the general single-commutator route its precise equation is

\[
Q(jx)=j\bigl((uv^\dagger-vu^\dagger+
\operatorname{tr}(uv^\dagger-vu^\dagger)I)x\bigr)
\quad\text{for every carrier vector }x.
\]

Here `Q` is the existing return generator, and the injective real-linear map
`j` places the intrinsic carrier in that same response space. Its quadratic
coefficient is taken from the existing scalar conclusions. The new theorem
uses this equation; it does not
assert it for every DRK realization. An induced Lie-algebra action alone
does not transfer an associative quadratic identity. The actual intertwined
action does, as the new real-linear bridge proves.

The source audit found no existing supplier hidden under another variable
name: `ClosureProposal` records the nonzero kernel, carriage predicate and
actual partial action; its branch gives exact recursive output. It does not
construct a tangent representation or single commutator. `KernelCarriage`
propagates existing kernel readouts, and `KernelRealization` supplies the
same RKHS evaluation, but neither identifies that actual generator with the
intrinsic tangent commutator. The optional C1–C7 interface stores predicates,
not a definition of intrinsic operator generation. These facts describe the
current formal interfaces; they are not a counterexample to the intended
full datum or a proposed new DRK requirement.

Validation: the full `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check`
passed with 3,104 build jobs, 40 check files and 583 axiom reports, including
21 new reports. Only the standard axioms `propext`, `Classical.choice` and
`Quot.sound` occurred. The exact ball-family and matrix regressions also
passed. Earlier proof sources remain unchanged. See the
[verification record](../../checks/return-connections-verification.json).

October 3 intrinsic determinant-line calculation, following the full audit:
[IntrinsicDeterminantLine.lean](../../Drk/Papers/NoFreeParameters/IntrinsicDeterminantLine.lean)
computes the induced action on the projective tangent
`Hom(L, V/L)` and its top alternating volume, in arbitrary finite complex
dimension. [DeterminantLineFlow.lean](../../Drk/Papers/NoFreeParameters/DeterminantLineFlow.lean)
computes the corresponding continuous return, derivative and trace.

Write the ambient stabilizer as `g = diag(A, λ)` on a carrier of complex
dimension `n+1`, with `det(A) λ = 1`. The tangent has dimension `n`.
Precomposition by the inverse line action and postcomposition by `A` give

\[
U=\lambda^{-1}A,\qquad
\chi=\det U=\lambda^{-(n+1)}=(\det A)^{n+1}.
\]

The factor `λ⁻¹` is calculated from the Hom action; it is not an independently
supplied return factor. Ambient determinant one also proves `λ ≠ 0`, so no
separate invertibility input is added. For a nonzero tangent volume `Ω`, its
return is `Ω′ = χ Ω`, and exact return is equivalent to `χ = 1`. The compact
tangent determinant has character `χ`; the noncompact cotangent determinant
has character `χ⁻¹`. Both individual exact-return conditions are equivalent.
Their paired character is one in every dimension.

For `A(t) = diag(exp(i t b_j))`, set `s = ∑ b_j` and
`λ(t) = exp(-i t s)`. The induced tangent and determinant returns are

\[
U(t)=\operatorname{diag}(e^{it(b_j+s)}),\qquad
\chi(t)=e^{it(n+1)s},\qquad
\operatorname{tr}Q=i(n+1)s.
\]

Thus `χ(t) = 1` for every real `t` if and only if `s = 0`. This is connected
to the existing determinant derivative in `TraceReturn`. It is a condition
on the complete continuous return, stronger than returning at one selected
time.

| Complex dimension | Ambient dimension | Compact determinant factor | Noncompact determinant factor |
| --- | --- | --- | --- |
| 1 | 2 | `exp(2 i t s)` | `exp(-2 i t s)` |
| 2 | 3 | `exp(3 i t s)` | `exp(-3 i t s)` |
| 3 | 4 | `exp(4 i t s)` | `exp(-4 i t s)` |
| 4 | 5 | `exp(5 i t s)` | `exp(-5 i t s)` |
| n | n+1 | `exp((n+1) i t s)` | `exp(-(n+1) i t s)` |

The weight `n+1` is relative to the ambient distinguished-line phase. If
instead the **tangent** is the central rotation `U(t) = exp(i r t) I_n`, its
determinant is `exp(i n r t)`. These are the same calculation with different
specified rates: take every `b_j = r/(n+1)`.

For every `n ≥ 2`, the rates `(1,-1,0,…,0)` give the nontrivial tangent flow
`diag(exp(i t),exp(-i t),1,…,1)` with exact individual determinant-line
return. For `n > 2` this example has stationary extra tangent directions and
does not satisfy the existing nonzero quadratic on the complete tangent;
it is not claimed to realize the full DRK datum. Independently, the diagonal
unit phases preserve every coordinate in the Hermitian pairing. Consequently
the fixed canonical scalar kernel readout is unchanged under simultaneous
action on both arguments even when `χ ≠ 1`;
the common character cancels with its conjugate. No scalar repair of the
kernel is performed in either calculation.

The common Euler return gives a different, dimension-sensitive result.
[DeterminantEulerReturn.lean](../../Drk/Papers/NoFreeParameters/DeterminantEulerReturn.lean)
calculates the balanced two-coordinate generator in dimension `n=m+2`:

\[
Q_n=\operatorname{diag}(i,-i,0,\ldots,0),\qquad
R_n(t)=\cos t\,I+\sin t\,Q_n,
\]
\[
\det(aI+bQ_n)=(a^2+b^2)a^{n-2},\qquad
\det R_n(t)=(\cos t)^{n-2}.
\]

The polynomial identity is proved for complex `a,b`, and the Euler
specialization uses real sine and cosine. Thus the tangent determinant-line
factors are `1`, `cos t` and `cos² t` in dimensions 2, 3 and 4. At `t=π/2`,
every higher-dimensional member sends a nonzero tangent determinant
representative to zero. It therefore cannot provide invertible transport
on the dual determinant line either. This is a genuine defect of this common
Euler return. Its extra diagonal entries are `cos t`;
the exponential `exp(t Q_n)` instead has extra entries `1` and determinant
one. The two returns coincide in dimension two. Applying the defect to
universal selection requires establishing that this same common Euler
construction, with the calculated single-commutator generator, is the actual
return constrained by the datum. A reduced matrix example alone does not
assert that identification.

An analytic corollary of the proved determinant formula explains the trace
issue: `χ′(0)=0` in every dimension, but `χ″(0)=2-n`. For `n>2` and
`0<|t|<π/2`, the determinant lies strictly between zero and one, so the
individual determinant representative fails exact return even locally,
before any singularity. Its inverse character also differs from one. The
defect begins at second order: `χ(t)=1-(n-2)t²/2+O(t⁴)`. For this common
Euler return `R″(0)=-I`; for the exponential `R″(0)=Q²`, which cancels the
second determinant variation. These derivative and local-inequality
corollaries are mathematical consequences of the formula, not additional
Lean theorem claims in this update.

**Selection consequence.** Exact nonzero determinant-volume return throughout
the calculated common Euler family selects `n=2` within that family. For
general stabilizer flows, exact individual determinant-line return gives
trace balance; that condition alone does not select `n=2`, and combining the
two dual determinant characters does not change that. The existing single-
commutator route remains stronger: the computed tangent generator
`Q = B + trace(B) I` has trace `(n+1) trace(B)`; trace balance makes `Q=B`,
whose image lies in `span{u,v}` for `B=uv†-vu†`. The same nonzero quadratic
makes it surjective and gives dimension two. The new geometric character
calculation does not by itself identify the maintained kernel with a fixed
determinant-line representative or identify the whole-state generator with
that single commutator. These identifications cannot be supplied by fixing
the entire successor state, which the datum does not require.

Validation: the full `make check` passed 3,100 build jobs, 36 check files and
562 axiom reports, including 42 new reports. Only the standard allowed axioms
occurred; all imported-source, publication and exact-arithmetic checks passed.
See the [intrinsic determinant verification record](../../checks/intrinsic-determinant-verification.json).
The earlier review PDFs remain the snapshots described by their own records.

October 3 full selection audit (after checkpoint `ff0cad6`): the new
[audit PDF](../../output/pdf/drk-full-selection-audit.pdf) records the
dependency review, logical statements and English readings. Earlier routes
and review PDFs remain intact. This audit does **not** assert unconditional
DRK selection.

- [ClosureConnections.lean](../../Drk/Papers/NoFreeParameters/ClosureConnections.lean)
  derives the transport cocycle without admission/regularity inputs, propagates
  a proved successor invariant, and obtains actual derivative and metric
  preservation from the same local action and Gram-return formula. Its joint
  wrapper supplies the formerly separate `hdiff` and `hmetric`. The canonical
  scalar-kernel constructors now get a nonzero evaluation from the datum.
- [DeterminantConnections.lean](../../Drk/Papers/NoFreeParameters/DeterminantConnections.lean)
  cancels the datum's nonzero kernel in the actual pair-valued output. A computed
  determinant multiplier gives determinant one and its recursive preservation;
  one computed future defect excludes initial admission. No state calculus or
  equality of input and successor states is required for this argument.
- [BoundaryConnections.lean](../../Drk/Papers/NoFreeParameters/BoundaryConnections.lean)
  supplies generator stability from a nontrivial stable two-term return,
  computes the canonical horizontal dimension, and connects the original and
  return-generated complex dimensions through their common real carrier.
  Primitive absorber identification is still explicit on the C7 route.
- [CommutatorSelection.lean](../../Drk/Papers/NoFreeParameters/CommutatorSelection.lean)
  computes, in arbitrary dimension, `A = uv† - vu†` and its tangent generator
  `Q = A + trace(A) I`. Trace balance gives `Q = A`. Its image is contained
  in `span{u,v}`; the existing nonzero quadratic makes it surjective. This
  proves dimension at most two without covariance or C7. It also identifies
  the previously calculated balanced CH² generator as one such commutator
  and transports the existing scalar quadratic through the same representation.
- [ReturnConstructionConnections.lean](../../Drk/Papers/NoFreeParameters/ReturnConstructionConnections.lean)
  defines the flow as the representation of the existing generated exponential.
  Its Euler formula, initial value, derivative and nonzero quadratic follow from
  the existing scalar conclusions. The combined dimension theorem needs no
  independently supplied flow, frequency, derivative, trace, quadratic or
  lower bound by two: trace balance also excludes dimension one. It retains
  the actual admitted parameter family, determinant-output identity and
  single-commutator identification for that same representation.

The necessary construction question is now precise: does the **same actual**
kernel/state evaluation have this represented generator and this determinant
multiplier? A determinant formula alone does not identify an entire matrix
action. The conjugate-paired multiplier instead fixes determinant modulus;
ambient determinant one is not automatically tangent determinant one. The
canonical central action `iI₂` and the balanced action `diag(i,-i)` have
different traces and determinant evolution, although both have half-return
`-I₂`. They must not be equated by renaming variables.

The diagnostic [dense 4×4 check](../../checks/DenseCouplingChecks.lean) proves
skewness, a nonzero Euler quadratic, trace zero, determinant-one flow and
nonzero entries in every off-diagonal position simultaneously. It is **not**
a full DRK countermodel. It proves that this reduced matrix conjunction alone
does not select dimension two. The
[spectral calculation](../../checks/SpectralMultiplicityChecks.lean) shows
why: trace balance gives equal positive/negative Euler multiplicities, not
rank one. The commutator route obtains an image bound by calculation instead
of inserting minimality or horizontal covariance.

Recursion can replace every-stage inputs only after proving their preservation
by the actual successor. Kernel-defined readouts are already preserved;
arbitrary supplied joint-response maps need a computed intertwining law.
An equivalent reformulation of C7 or cyclicity cannot supply its own premise.
Full geometric realization, candidate coverage and existence remain distinct
from these proved conditional dimension theorems.

Validation: the full `make check` passed all 33 check files and 520 axiom
reports (57 new), with standard axioms only; source and exact-arithmetic
checks passed. See the [audit verification record](../../output/pdf/full-selection-audit/verification.json).

The [active declaration role index](../../docs/lean-review-roles.md) labels
main results, bridges, support, alternative routes, diagnostics and open
targets. The labels describe their role, not whether their realization inputs
have been discharged. Matching comments appear in every indexed Lean declaration.

October 3 addition: [TraceReturn.lean](../../Drk/Papers/NoFreeParameters/TraceReturn.lean)
computes the determinant derivative of an arbitrary full matrix response:
`d(det U)/dt at 0 = trace Q` when `U(0)=I` and `U'(0)=Q`. No common horizontal
action, covariance, diagonal form, or C7 is used. For a specified block
decomposition, the trace is `trace A + trace D`, with unrestricted cross-block
couplings. Those couplings remain in the determinant and can affect higher
orders.

The existing `trace_zero_of_represented_flow` supplier now calls this general
derivative and no longer takes horizontal sign-flip or swap conditions. Its
dimension-selection caller is otherwise unchanged; that caller still uses
horizontal covariance in the separate dimension-dependent rate argument.

The module connects this derivative to the SAME actual kernel return along
admitted curves. Given a verified local formula
`kernelReturn P (γ t) = det(U t) • P.kernel`, exact reproduction and the datum's
nonzero kernel force `trace Q = 0`; nonzero trace gives actual kernel drift
arbitrarily close to the return. That return formula is a realization input,
not a newly asserted datum clause or a consequence proved from proper carriage.

The Hermitian formula `det(U t) * conj(det(U t)) • P.kernel` instead yields
`Re(trace Q) = 0`. This distinction matters for the existing determinant-kernel
source, whose transformation law pairs holomorphic and antiholomorphic
determinant factors (with a reciprocal on the negative branch). A common unit
phase cancels in that pairing. Identifying a phase-sensitive determinant
representative with the maintained return is still unresolved; neither trace
balance alone nor these bridges prove dimension two. The focused checks are in
[TraceReturnChecks.lean](../../checks/TraceReturnChecks.lean).

October 3 validation: the full `make check` passed (3,092 build jobs,
26 check files and 463 axiom reports), as did the separate supplier audit
(26 reports). Only the existing allowed axioms occurred. The original forward
and contrapositive proof sources were preserved, and all exact arithmetic and
imported-source checks passed. See the
[trace-return validation record](../../output/pdf/contrapositive-selection/trace-return-regression.json).

October 2 addition: [CH2BalancedReturn.lean](../../Drk/Papers/NoFreeParameters/CH2BalancedReturn.lean)
derives the balanced tangent generator `diag(i,-i)` from the existing
commutator difference `H1-H2`, then proves its quadratic, Euler exponential,
determinant-one flow and half/full returns. Its declarations have BRIDGE and
SUPPORT source labels; this addition is not yet included in the earlier review
PDF or generated declaration index. The [supplier audit](return-supplier-audit.md)
records its checked connection to the shorter route's matrix conditions and
the scope of the CH² candidate calculation.

Validation: `make check` passed all 25 check files (451 axiom reports), and the
separate supplier check passed 26 reports. The exact arithmetic checks also
passed. See the [balanced-return verification record](../../output/pdf/contrapositive-selection/balanced-return-regression.json).

September 23 source calculation: [kernel boundary factorization](kernel-boundary-factorization.md)
derives the negative kernel's endpoint response and explicit real return
coefficients in the source's centered C² geometric chart. It proves C7 for
that calculated candidate response without a containment premise. Identifying
this earlier geometric response/flow with the intrinsic whole-state evaluation
remains an obligation of that route. The new shared-return dimension theorem
above does not require that boundary-response identification. See FPL-T11 for
the earlier route's scope.

Entry module: `Drk.Papers.NoFreeParameters`. The C7/Euler implication to n=2
is now connected for the generated-boundary response. Full geometric existence
and classification coverage remain separate. The original dimension theorem
takes C7 explicitly. The connected recursive
proof now derives response exhaustion in the skew two-term model without
finite-dimensionality. The evaluated-image route constructs containment;
its intrinsic boundary/primitive-absorber identification remains explicit. The auxiliary tests
remain distinct from the full DRK predicate.

September 23 downstream connection: [C7 + Euler selection](c7-euler-selection.md)
derives the complex response line and n=2 from C7 for the return-generated
absorber and the geometric n−1 count. The existing C7 return proof is also
connected through its shared algebraic core; no new single-channel input is used.

| Claim | File / declarations | Actual scope |
| --- | --- | --- |
| Actual admitted carrier equals the generated carrier for the original Q-event | [ActualGeneratedCarrier.lean](../../Drk/Papers/NoFreeParameters/ActualGeneratedCarrier.lean): `pair_span_eq_top_of_admitted_state`, `homogeneous_eq_top_of_admitted_state` | In arbitrary starting dimension m, one admitted state supplies an exact predecessor event. The computed output K(Qz,Qw) supplies unitarity and Q²=-I; the existing shifted-quadratic lemma makes the pair block invertible, while its image is contained in span{u,v}. Thus this span equals the full tangent carrier, and the lifted pair plus distinguished line spans the full homogeneous carrier. No normalization, orthogonality, independent Gram identity, cycle, or carrier-minimality premise is added. This is the original Q-event constructor; the Cayley output K(Cz,Cw) is a different supplier. |
| Recursive generation from the same carried pair | [RecursivePairCarrier.lean](../../Drk/Papers/NoFreeParameters/RecursivePairCarrier.lean): `wordPair_span`, `generatedCarrier_eq_activeCarrier`, `generated_limit_mem`, `cayley_pairStep`, `carried_cayley_recurrence` | The pair span is unchanged through arbitrary finite words of exact rotations, including Cayley events. The homogeneous line and all finite histories of the transported dual responses generate exactly the original minimal carrier, and limits of those carrier vectors stay there. This equality concerns recursively generated tangent data, not all RKHS content or every admitted realization. The concrete companion bridge is explicitly C². |
| Calculated Cayley confinement and presentation limits | [CayleyCarrierConfinement.lean](../../Drk/Papers/NoFreeParameters/CayleyCarrierConfinement.lean): `event_displacement_active`, `input_increment_active_iff`, `evaluated_limit_complement`, `evaluated_limit_active_iff` | For every input label, the complete Cayley return retains the complementary projection. Its event displacement lies in the active plane, but its input increment does so iff the input variation does. The same identity holds after decoding the exact evaluated-section limit. This is an all-label construction calculation, not evidence that any larger carrier is admitted by the full datum. It prevents substituting event-motion confinement for the actual-successor increment hypothesis. |
| Minimal carrier of a compact/noncompact pair | [JointDualResponse.lean](../../Drk/Papers/NoFreeParameters/JointDualResponse.lean): `jointResponse_kernel`, `no_inactive_iff_active_top`, `activeCarrier_minimal`, `activeSpace_finrank`, `activeCarrier_finrank`, `no_inactive_on_activeCarrier` | The common inactive space is the orthogonal complement of the two-vector span, with zero homogeneous-line coordinate. An orthonormal pair and the shared line generate a minimal invariant carrier of complex dimension three with a two-dimensional tangent span. This module alone does not derive ambient equality; ActualGeneratedCarrier now supplies it for the original Q-event construction. Equality with an arbitrary admitted Cayley carrier remains a separate construction obligation. |
| Kernel observability of stationary directions | [KernelResponseObservability.lean](../../Drk/Papers/NoFreeParameters/KernelResponseObservability.lean): `spectator_curve_observable`, `cayley_spectator_iterate_fixed`, `response_injective_of_jet_factorization`, `dimension_le_two_of_response_factorization` | A generator-inactive direction is fixed by the Cayley successor and retains a nonzero kernel jet. The actual successor derivative must not be identified with the generator. Full-jet factorization through a two-component complex-linear response would force dimension at most two, but this factorization remains a construction obligation. See the joint-dual observability section of [the working manuscript](revisions/boost-exploration-v1.tex). |
| Kernel, metric and measure through the same actual return | [KernelGeometryMeasure.lean](../../Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean): `recursive_maintained_geometry`, `state_eq_of_section_eq`, `scale_eq_one_after_measure_transport` | Exact comparisons and predecessors preserve the existing kernel-determined whole-state metric and its fixed diagonal-weighted Hausdorff measure at every actual iterate. No independent isometry or measure-preservation input is used by the main theorem. The section/action formula, full metric readout and intended measure identification remain explicit. See [the logical steps and input audit](kernel-metric-measure.md). |
| FPL-T11: kernel-derived geometric factorization | [KernelBoundaryResponse.lean](../../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean): `kernel_hasDerivAt`, `horizontal_iff_responses_zero`, `centered_two_return_real_factorization`, `centered_two_response_c7` | Calculates the endpoint jet, horizontal subspace, geometric flow and explicit u,Qu coefficients at every nonzero radius in the centered C² chart. C¹ and C³ calculations expose the scope without declaring retained state content a kernel defect. No full DRK identification or universal selection conclusion. |
| Build on C7: complex response and n=2 | [C7Euler.lean](../../Drk/Papers/NoFreeParameters/C7Euler.lean): `generatedComplexEquiv`, `boundary_selection_of_return_c7`, `boundary_dimension_two_of_return_containment`, `recursive_boundary_dimension_two` | The established negative quadratic/Euler return constructs the complex action and generated absorber on a preserved boundary subspace. C7 gives one complex boundary dimension; the same geometric n−1 count gives n=2. A connector derives C7 via the original containment/inverse-identity proof. The boundary can be proper in the ambient RKHS. No complex-line rank or SingleChannel hypothesis is added. See [the argument and exact inputs](c7-euler-selection.md). |
| Primitive-absorber identification: conditional only | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `absorber_mismatch_has_independent_evaluations`, `identify_evaluated_absorber`, `single_channel_evaluation_iff_c7`; [ConjunctiveReturn.lean](../../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean): `recursive_primitive_absorber_identification` | Mismatch produces two independent actual evaluations. Supplying single-channel evaluation excludes them, but for a nonzero primitive line that premise is equivalent to C7 under the same return. The September 23 audit withdraws this route as an independent datum/C6 bridge; the conditional lemmas remain valid. |
| C7 connected to actual recursive reproduction | [ConjunctiveReturn.lean](../../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean): `recursive_scalar_conclusions_with_c7`, `recursive_evaluated_response_with_c7`, `recursive_evaluated_c7_and_renewed_response` | The joint scalar conclusions give zero defect, contradicting the skew two-term non-C7 defect witness without finite-dimensionality. The evaluated-image route constructs its absorber and containment from a generator-preserved boundary subspace. Both recursive events retain scalar conclusions and the complete renewed Σ′ response. Identification with the primitive geometric absorber remains open. See [the connection](c7-evaluation-connection.md). |
| Candidate application and its scope | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `higher_complex_dimension_kernel_defect`; [Exhaustion.lean](../../Drk/Papers/NoFreeParameters/Exhaustion.lean): `scalar_containment_iff_c7` | For every n≥3, a response of complex dimension n−1 mapped into its complex absorber line has a kernel-pair defect. Identifying that map with the intrinsic candidate return remains open. For nonzero scalar transport, containment is equivalent to C7, so the available phase map cannot discharge that premise under non-C7. See [the candidate application](c7-selection.md). |
| Non-C7 gives a kernel defect, conditional response model | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `kernel_defect_of_not_c7` | Directly proves ¬C7 → ∃z,w, Δ_T(z,w)≠0 when the same response T maps the admitted response into its finite-dimensional absorber. No exact-return premise or two-term formula is used. Channel containment is inherited from the existing conditional exhaustion theorem and remains unproved for the intrinsic DRK action. |
| Existential defect criterion | [ReturnInvariant.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean): `twoTerm_returns_iff_quadratic`, `exists_defect_iff_quadratic_failure`, `exists_defect_of_one_quadratic_failure`; `ConjunctiveReturn.no_kernel_defect_of_scalar_conclusions` | For b≠0 and skew Q, one kernel-pair defect exists iff the mixed-return quadratic identity fails. Failure on one vector suffices. The joint scalar conclusions make all these defects zero; deriving incompatibility with non-C7 from the intrinsic boundary construction remains open. See [the proof attempt](full-conjunction.md). |
| Full conjunction, scalar progress | [ConjunctiveReturn.lean](../../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean): `C7FromFullConjunction`, `scalar_consequences_of_joint_return`, `joint_recursive_consequences`, `normalization_at_every_return` | The full C7 target is recorded as open. The same analytic branch yields recursive pair/response closure, balance and scalar conclusions; the generated algebra's dimension two and Euler/positive return are derived, without channel containment. Actual flow/response formulas remain explicit inputs. See [the attempt and remaining obligations](full-conjunction.md). |
| Direct kernel defect | [ReturnInvariant.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean): `kernelDefect_eq_gram`, `returns_iff_defect_zero`, `not_returns_of_defect_ne_zero`, `nonzero_gram_has_defect`, `kernelDefect_twoTerm`, `kernelDefect_of_quadratic` | Pointwise returned-minus-maintained Gram kernel equals the Gram-operator defect paired with kernel sections. One nonzero value excludes return without C7. The quadratic family has scalar defect (a²+ω²b²−1)K. Candidate-specific action identification remains necessary; ordinary canonical composition factors are recorded separately in [kernel-defect-test.md](kernel-defect-test.md). |
| Mixed real–phase return invariant | [ReturnInvariant.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean): `quadratic_of_kernel_flow`, `negative_quadratic_of_return`, `ellipse_iff_return`, `eigenmode_invariant`, `det_returnMatrix` | Exact return in aI+bQ is equivalent to a²I−b²Q²=I. For b≠0 it derives quadratic closure; nonzero response gives a positive frequency and a²+ω²b²=1. The same invariant composes and constrains eigenfrequencies, without assuming rank or determining multiplicity. Identifying this family with the intrinsic DRK boundary action remains open. |
| Actual produced response and recursive admission | [ProducedResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/ProducedResponse.lean): `pair_hasDerivAt_iff`, `pair_responseSet_eq`, `produced_response_admitted`, `recursive_pair_response`, `recursive_pair_response_mem` | Every actual pair response is exactly (0,w), with w the full actual Σ′ response. Renewed admission retains it through the same recursive history. No chosen channel, rank, future detection or ambient-open admission. This is not a proof of the geometric boundary line claim. |
| Remaining-premise audit | `RecursiveJoint.recursive_detection_iff_cyclicity`; [ResponseGap.lean](../../Drk/Papers/NoFreeParameters/ResponseGap.lean): `actual_pair_response`, `actual_update_is_euler_half_return`, `extra_survives_with_nonzero_balance`, `not_joint_conclusions` | Future detection is equivalent to cyclicity under the other premises. The example's pair derivative is (0,-v): an extra state direction survives in Σ′ without changing K. It refutes whole-chart cyclicity from the analytic conditions, but that chart has not been identified with C7's boundary response. No C7 obstruction or full DRK model is established. |
| Calculated section-state recursion | [SectionRecursion.lean](../../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean): `recursive_domain_iff_fixed`, `transport_fixes_admitted_variation`, `future_detection_iff_initial`, `section_constraintSpace`, `section_return_constraintSpace` | For the explicitly idempotent source projection action, prior production fixes admitted states and admitted curve velocities. Idempotence is an additional hypothesis, not a consequence of exact K return. Repeated coupled tests equal their initial values. The ambient intersection is ker C ∩ ker(CP); the actual returned-kernel derivative gives the whole ambient space. Intrinsic admission/response identification and C5–C7 remain open. |
| Quadratic scalar classification | [QuadraticReturn.lean](../../Drk/Papers/NoFreeParameters/QuadraticReturn.lean): `complex_classification`, `coefficients_of_periodic_return` | A=ℝ[Q], real dimension two, and an actual positive exponential return produce A≃ℂ and e(Q)=iω with ω>0. The quadratic relation and its negative coefficient are derived. These return premises still need a full-datum derivation. |
| Euler and complete horizontal exhaustion | [QuadraticEuler.lean](../../Drk/Papers/NoFreeParameters/QuadraticEuler.lean): `joint_scalar_horizontal_restriction`, `return_flow_formula`, `half_return`, `normalized_half_return`, `least_positive_return`, `cyclicEquiv` | Proves J²=−1, both exact Euler half-returns and least period 2π/ω. C7's nonzero cyclic A-module becomes a complex line under the derived scalar action; no prior complex rank is assumed. Compatible real scalar multiplication is preserved. |
| Joint reproduction/metric results | [MetricReturn.lean](../../Drk/Papers/NoFreeParameters/MetricReturn.lean): `coefficients_of_metric_response`, `complex_classification_of_metric`, `cyclicity_of_actual_action`, `joint_consequences_of_branch` | Exact reproduction supplies stationarity/balance; nonzero phase contribution forces nonzero horizontal response. The quadratic scalar action preserving the real metric gives the complex algebra and positive period; actual channel increments plus metric preservation give complete horizontal cyclic exhaustion. Periodicity and cyclicity are outputs. Intrinsic quadratic generation, the common response realization, phase contribution and channel containment remain explicit. |
| Recursive joint response | [RecursiveResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean): `transport_cocycle`, `AdmittedVariation.iterate`, `recursive_balance`, `exhaustion_of_recursive_balance`; [RecursiveJoint.lean](../../Drk/Papers/NoFreeParameters/RecursiveJoint.lean): `joint_consequences_of_recursion` | Actual output-to-input feedback composes the derivative at successive states. The same admitted variation must satisfy horizontal/real-phase cancellation at every return, without ambient open admission. Future incompatibility excludes a present variation; detection of every off-channel direction gives exhaustion and connects to the scalar/Euler results. Computing those recursive constraints from the intrinsic construction remains open. |
| Joint C5–C7 target | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `Requirements.NecessityTarget`, `necessity_iff_each`, `from_datum`, `failure_excludes_datum` | Full datum and C1–C4 are jointly available. Defines the open target and proves logical bookkeeping; does not assert a proof of that target. |
| Stationary return in the joint argument | [ReturnBalance.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean): `return_hasFDerivAt_zero_of_branch`, `return_hasGradientAt_zero`, `branch_balance`, `exact_return_of_stationary`, `branch_of_stationary_return` | Exact local return gives zero derivative and cancellation through a verified joint response formula. Stationarity throughout a connected open chart plus an exact anchor gives exact return; renewed output admission supplies a structural branch. Intrinsic response identification and C5–C7 necessity remain open. |
| Whole-state response / optional channel criterion | [WholeStateResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean): `response`, `response_space_finrank`, `exhaustion_of_actual_action`, `response_identity_of_open_admission` | The derivative is computed from the actual partial action. Metric preservation retains admitted dimension; local state increments in a finite channel are an optional sufficient hypothesis for exhaustion, not a DRK requirement. Predecessor admission for an idempotent action fixes states and retains all open-chart tangents. |
| C5 phase component | [PhaseResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean): `generated_kernel_supplies_phase`, `phaseLine_equivariant` | Nonzero positive complex K supplies an actual nonzero section-phase derivative and a real line. Boundary/action identification and field selection remain open. |
| Exact K and maintained norm | [KernelTransport.lean](../../Drk/Papers/DistinguishedReproducingKernel/KernelTransport.lean): `adjoint_comp_eq_id`, `inner_preserved`, `norm_preserved` | Continuous complex-linear transport returning the Gram kernel preserves the full H_K norm, using density of sections. No separate isometry is supplied. |
| C7 via response preservation | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `exhaustion_of_kernel_return`, `exhaustion_of_finite_metric_channel`, `dimension_two_of_metric_preserving_channel` | Exhaustion follows when the same norm-preserving response lands in a finite-dimensional admitted channel, without a fixation premise. Channel/action identification remains explicit; the dimension corollary retains the complex-line and CR-count inputs. |
| FPL-001 / C4 | [Analytic.lean](../../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean): common-limit/admission results, `generated_kernel_integral` | Admission forces stable presentations of the same action; a supplied isometric L² realization of H_K gives an integrable kernel pairing returning K. Does not supply the measure or whole-state integral. |
| FPL-001 / C4 follow-up | [KernelRepresentation.lean](../../Drk/Papers/DistinguishedReproducingKernel/KernelRepresentation.lean): `generated_counting_representation`, `basis_independent` | Positive K constructs an integrable representation on Hilbert-basis indices without a supplied L² isometry or measure density. Identifying it with the whole-state action remains open. |
| FPL-002 / C5–C6 | [ScalarResponse.lean](../../Drk/Papers/NoFreeParameters/ScalarResponse.lean): `absorber_rank_one`, `absorber_eq_kernel_orthogonal`, `unique_correction`, `normal_fixed`, `absorber_preserved`, `remainder_in_kernel` | Real Hilbert response space plus nonzero continuous scalar defect yields a canonical real line. Its metric, boundary first-variation interpretation and use by the DRK action remain open. No C7 or rank-one input. |
| Optional scalar route / C7 | Same file: `exhaustion_of_metric_preserving_correction` | If the canonical correction preserves the entire admitted response norm and the absorber is admitted, exhaustion follows. Identification with the full action remains open. |
| FPL-005 / FPL-006 | [Exhaustion.lean](../../Drk/Papers/NoFreeParameters/Exhaustion.lean): `ResponseData.C7`, `response_dimension_one`, `dimension_two`, `dimension_one_excluded`, `higher_dimensions_excluded`, `complexLineModel_satisfies` | Explicit response exhaustion plus a separately supplied complex-line rank and response-degree count. Proves n=2 and excludes n=1 / n≥3 within that model. The example is response-only, not a DRK branch. |
| FPL-T01 | [BoundaryTest.lean](../../Drk/Papers/NoFreeParameters/BoundaryTest.lean): `central_iff_horizontal_zero`, `omega_unitary_invariant`, `bracket_unitary_equivariant`, `vertical_axis_fixed`, `center_preserved_by_bracket_equiv` | Any complex inner product space; explicit Heisenberg bracket. Center is exactly the real axis. |
| FPL-T02 | Same file: `phase_square`, `invariant_real_linear_readout_zero`, `horizontal_complex_dimension`, `ch3_center_test` | No horizontal dimension is selected; linear readout obstruction assumes invariance under −I only. |
| FPL-T03 | [BallNormalization.lean](../../Drk/Papers/NoFreeParameters/BallNormalization.lean): `normalized_radial_mass` | Genuine interval integral, all positive dimensions represented as n+1. |
| FPL-T04 | Same file: `cutoffPrimitive_hasDerivAt`, `raw_radial_cutoff`, `raw_radial_cutoff_tendsto_atTop` | Exact integral and divergent cutoff limit. Does not formalize polar-coordinate change or rule out alternate state norms. |
| FPL-T05 | [Exact arithmetic script](../../scripts/check_ball_family.py) | Finite moment and metric-determinant checks; not a replacement for the full analytic theorem. |

Namespaces: `Drk.FPL.BoundaryTest`, `Drk.FPL.BallNormalization`, and
`Drk.FPL.Exhaustion`, and `Drk.FPL.ScalarResponse`; the analytic bridge is in
`Drk.DRK.Analytic`.
`make check` compiles both the original structural foundation and these new
tests, checks examples and axiom dependencies, and reruns all exact arithmetic.

The mathematical dependency is pinned to mathlib v4.29.1. No historical
`Drk` module or algebraic application bridge is imported. Standard mathlib
axioms (`propext`, `Classical.choice`, `Quot.sound`) are distinguished from
unproved project premises; no custom axiom or `sorryAx` is allowed by the check.

See the [C4–C6 derivation report](c4-c6-derivation.md) for the precise open
construction targets and the [joint C5–C7 report](joint-response-requirements.md)
for the new conditional exhaustion routes. Still to construct: the same
kernel-generated whole-state action, admitted domain, and actual response
linking C1–C7. The original dimension theorem assumes C7; the response-transport
routes derive it under explicit hypotheses. The [quadratic-return route](quadratic-return.md)
now obtains the complex horizontal line from complete cyclic exhaustion by
the generated scalar algebra, while keeping the real vertical line distinct.
Derive and identify that return algebra/action and the geometric response
count, then establish full realization and classification coverage.
See [c7-selection.md](c7-selection.md).

The [joint metric follow-up](joint-datum-results.md) removes positive periodicity
and cyclic exhaustion from the premises of its stronger route. It does not yet
derive intrinsic quadratic generation or channel containment from the datum.

## Real homogeneous degree generalization (2026-10-21)

`RealHomogeneousPowerObstruction.no_linear_reproduction` excludes every natural
degree `p >= 2`, using two polynomial coefficient identities and one common
linear evaluation. For `M = L(a^(2p-2) b^2)`, the identities force
`choose(p,2) M = 0` and `choose(2p,2) M = p`. Two distinct coordinates
embed this contradiction in every larger finite carrier.

`RealHomogeneousPowerReturn.admitted_empty` obtains all integral requirements
from the same admitted predecessor, through `CarriedKernelConvolution`.
`dimension_degree_admitted_empty` specializes the result to degree `n+1` on
`n+1` homogeneous coordinates for every `n >= 1`. The four-family certificate
now consumes this degree-general real constructor. The original cubic APIs
and their regularized-limit theorem remain available. Degree zero, degree one,
and a one-coordinate carrier have explicit reproducing checks; these establish
why the new theorem retains its stated degree and coordinate restrictions.
