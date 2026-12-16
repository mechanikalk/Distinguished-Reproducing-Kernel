# Concise CH²/CP² Lean development

This independent working copy develops a concise, proof-bearing interface to
the existing CH²/CP² compact-dual work. The active goal is to discharge the
CH²/CP² assumptions and outstanding propositions as proved parts of the same
solution, while auditing and reducing foundational dependencies. It is not a
goal of certifying every true arithmetic sentence.

The user permits one possible residual premise: a non-null realization of the
primitive datum exists. The target still requires proving uniqueness at that
scope and deriving the operations `+`, `−`, `×`, `^`, `&`, and `|` from the datum.
The present implementation has not reduced its assumptions to that premise.
It now recovers arithmetic by projective incidence, logical operations in a
compatible geometric context, and quadrance/spread from constructed projection.
New operator-ring and coordinate constructions now avoid Mathlib. Identifying
their carriers with the original complex realization remains open, and Lean's
type-theoretic foundations remain. Uniqueness concerns the implemented
reproductive specification.
The fixed-point target concerns an invariant reproductive solution; individual
whole states in the present construction evolve through a four-event cycle.

**This copy (`concise-ch2-cp2-claude`).** The [model package](verification/work-claude-model/README.md)
constructs a source instead of assuming one. For the Hermitian plane over any field with an
involution, decidable equality, an anisotropic norm and norm closure, it proves the start
conditions and hence `OrbitSource`, `IntrinsicChart` and `WholeComparison` for the compact
cubic, with no axioms. A Mathlib comparison shows that ℂ and ℝ are such fields, so a source
exists on the complex plane given Lean's three standard axioms. An axiom-free instance of the
field is the remaining obligation for existence.

The [native joint checkpoint](verification/work-native-joint-specification/completed-joint-checkpoint.json)
now includes one internally checked certificate for the complete conditional
return specification, its exact numeric encoding and its solution membership.
The [halving checkpoint](verification/work-native-joint-specification/completed-halving-construction-checkpoint.json)
adds a literal incidence construction of halving, a faithful proper extension
of the generated operator ring with an inverse of two, and uniqueness of the
halving operation. The native proposition
`anisotropy → nonzero diagonal → additive halving commuting with J`
is also an actual solution member. Its two geometric antecedents are still
explicit in that earlier unchanged calculus. The stronger verified checker
described below now has unconditional anisotropy and halving certificates.
The native certificate currently expresses its witness with the existing
inverse term; the literal incidence implementation is verified separately.
These results retain the existing point-group, geometric interpretation and
admission foundations. They do not establish a complete scalar field or
uniqueness of a primitive whole-datum realization.

The earlier [foundation checkpoint](verification/work-native-foundations/checkpoint.json)
provides a [Mathlib-free entry point](verification/work-native-foundations/NativeFoundations.lean).
The unchanged complete conditional joint certificate now has sound semantics
over the constructed operator ring without `ComplexInterpretation`. The scalar
ring and reflection laws come from the supplied point-group, quarter-turn and
reflection data. Within that operator-ring route its inverse-labelled operation
is an arbitrary total function, without field inverse laws.

These new routes also evaluate the original literal incidence recipes for
addition, multiplication, negation and subtraction; construct nondegenerate
Hermitian forms and unique coordinate poles; and derive unit projections,
normalized quadrance, directional spread and complementary point-line spread.
Both homogeneous signs have exact bridges to the native `1+h` and `1-h` kernel
bases, with the pairing-argument convention handled explicitly. Explicit
generated/admitted states and their unique outputs are constructed in this
scalar model. The native halving member now has antecedents
`anisotropy → existence of a nonzero scalar-pair point`; its inverse-two
soundness still uses the existing complex semantic bridge.

The remaining conditions are substantive. A verified five-residue model
satisfies the exact encoded admission/generation clauses and nonnull conditions
while containing a nonzero zero-norm point. Separately, two different total
inverse-labelled functions satisfy the full conditional sentence and give
different hyperbolic kernel values at the origin. These results delimit the
current encoding; they do not claim multiple realizations of the intended
complex geometry. They show why the encoded conditional sentence alone does not
discharge the scalar and geometric foundations. Some proofs retain `propext`,
`Quot.sound` and `Classical.choice`.

The [datum-foundation checkpoint](verification/work-datum-foundations/checkpoint.json)
adds a [Mathlib-free concrete entrypoint](verification/work-datum-foundations/NativeDatumFoundations.lean).
The canonical integer action quotient is identified with Gaussian integers and
embedded faithfully into a constructed Gaussian rational field. Every element
of this field is generated from that quotient using the proved reciprocal.
Point-group and companion/reflection laws, positive Hermitian anisotropy,
nontriviality, genuine inverse laws and hyperbolic-ball denominator validity are
proved for this construction, rather than supplied as input laws.

The unchanged full conditional certificate now has semantics over this field
with its actual inverse. Explicit admitted non-null inputs have unique outputs
for both signs. The original guarded scalar checker also has sound semantics
here; the existing conditional halving certificate and numeric code yield
halving after their concrete geometric antecedents are discharged. This does
not change the stored conditional formula into an unconditional native proof.

A separate [comparison bridge](verification/work-datum-foundations/full-datum-bridge/NativeGaussianComplexBridge.lean)
identifies the resulting rational subgeometry inside the original complex
realization and preserves its kernels and companion operation. That comparison
retains Mathlib; it is excluded from the new entrypoint. Proving that the full
primitive datum forces this construction and recovers the entire complex and
analytic geometry remains open. This is not yet axiom-free mathematics or
reduction to a single non-null-existence premise. See the
[precise scope](verification/work-datum-foundations/README.md).

The [scalar-identification checkpoint](verification/work-native-scalar-identification/checkpoint.json)
connects the integer quotient and its rational inverse closure to the actual
anti-linear companion action. It also proves that two phase companions recover
coordinate scalar multiplication. Within the original complex realization,
a separate Mathlib comparison proves that its full unit-phase family generates
every scalar operator; selection of that full carrier remains an open foundation.

The new Mathlib-free compact construction derives the exact kernel-generated
section carrier from finite rows, identifies it with ten coefficients using the
original rational probes, and constructs its positive reproducing pairing.
Arbitrary-function generation is characterized by global equality to the
reconstructed polynomial, not merely agreement at ten samples. The exact native
state relation also preserves phase: two admitted phase inputs can have unique
outputs without belonging to one common history. These results do not establish
primitive whole-datum uniqueness or internal membership of every new geometric
fact. See the [scope and remaining obligations](verification/work-native-scalar-identification/README.md).

The latest [positive-foundation checkpoint](verification/work-native-positive-foundations/checkpoint.json)
adds explicit positive features and constructive rational convergence for the
actual noncompact inverse-cubic kernel. Its exact finite Gram forms are proved
positive semidefinite without an imported positivity or convergence premise.

A stronger checker with proved Gaussian soundness accepts complete numeric
certificates for anisotropy and halving. Genuine inverse laws and inverse
uniqueness use the existing guarded rules. All five certificates are now members
of the original execution datum under the named stronger checker, preserving
its packets and orbit; every old member transfers after re-encoding its proof.
The original scalar-section membership comparison retains Mathlib, while the
new core remains Mathlib-free. Full primitive reconstruction and internal
membership of every geometric fact remain open. See the
[precise scope](verification/work-native-positive-foundations/README.md).

Check the latest [Mathlib-free entrypoint](verification/work-native-positive-foundations/NativePositiveFoundations.lean):

```sh
python3 verification/work-native-positive-foundations/check_entrypoint.py
```

The prior scalar-identification entrypoint remains available:

```sh
python3 verification/work-native-scalar-identification/check_entrypoint.py
```

The prior datum-foundation entrypoint remains available:

```sh
python3 verification/work-datum-foundations/check_entrypoint.py
```

The earlier foundation entrypoint remains available:

```sh
python3 verification/work-native-foundations/check_entrypoint.py
```

This command checks the entry point, not a rebuild of all its imports. Its
import probe excludes Mathlib and Drk. The new packages remain separate from
the existing 166-source Concise and 121-source Joint libraries; those sources
and artifacts are preserved.

The original project is `/Users/socrates/projects/physics/fpl/v2`. Its source,
checks and caches are not edited by this project. `Drk/` is a frozen source
snapshot; new work belongs in the independent copy. Dependency and build caches are
independent filesystem copies, with Lean 4.29.1 and mathlib 4.29.1 pinned.
`provenance/source-snapshot.json` records the source hashes. The original
README and Makefile are retained under `provenance/`.

Run only in this copy:

```sh
cd /Users/socrates/projects/physics/fpl/concise-ch2-cp2
make check
```

The installed native joint library has a separate proof build. With its built
artifacts present, check the two entry points using the pinned Lean toolchain:

```sh
lake env lean -DwarningAsError=true -R Joint Joint/NativeJointRaw.lean
lake env lean -DwarningAsError=true -R Joint Joint/NativeJoint.lean
```

Both [entry-point checks](verification/work-native-joint-integration/entrypoint-checks/result.json)
pass. The [fresh proof build](verification/work-native-joint-integration/main-application/main-proof-build-no-ilean/result.json)
compiled all 121 installed modules with strict Lean `-o` commands after a
successful Lake build of their 109 existing project dependencies. These
entry-point commands reuse those artifacts; they do not rebuild all modules.
The normal `lake --rehash --wfail build NativeJoint` attempt remains unfinished.
The large literal certificate completed in 26 seconds with `-o` alone; the
earlier builds requesting editor-reference metadata were interrupted after
writing its proof artifact. The [build diagnosis](verification/work-native-joint-integration/main-proof-fallback-plan-v2/diagnosis-correction.json)
records the evidence and limits of that diagnosis. No successful native-C or
editor-metadata build is claimed.

[NativeJoint](Joint/NativeJoint.lean) includes the joint specification,
interpretation and solution-membership interfaces.
[NativeJointRaw](Joint/NativeJointRaw.lean) has an `Init`-only external import
closure; its quotient algebra still uses the separately audited quotient
principles. This first integrated library covers eleven frozen packages. The
newer halving and geometric-boundary packages remain in the separate halving
checkpoint linked above. `make check` retains the existing 166-source Concise
contract; the new library has a
[separate integration audit](verification/work-native-joint-integration/nativejoint-integration-audit-proof-only/README.md).
That [audit passed](verification/work-native-joint-integration/nativejoint-integration-audit-proof-only/runs/main-proof-only-1/summary.json)
for all 40,865 owned declarations, including 2,557 theorems. Exactly 40,148
declarations have empty declared-axiom sets; the remaining sets use the measured
`propext`, `Quot.sound` and `Classical.choice` dependencies. All 123 historical
supplier-route comparisons agree. Historical graph and expression-fingerprint
coverage gaps are reported separately; every declaration received the fresh
audit. The integrated proofs preserve the existing explicit model and admission
premises and do not establish foundational closure. The
[integration checkpoint](verification/work-native-joint-integration/completed-integration-checkpoint.json)
binds the fresh builds, independent audit review, preservation checks and the
separately verified twenty-package geometric-halving checkpoint.

The finite cubic core can be checked independently with `make core`.
`make foundation` checks both the finite calculation and its algebraic
interpretation laws, constructive coefficient checker and factor certificates.
These commands invoke the pinned Lean compiler directly
without Mathlib or Lake. The latter inventories every compiled declaration
owned by the 28 core modules and requires empty declared-axiom sets.

The concise entry is [Concise.lean](Concise.lean):

- [CompactCubicCore](Concise/CompactCubicCore.lean) certifies the full cubic
  multiplication and its ten coefficients using only `Init`. Its theorem
  audit requires an empty declared-axiom set.
- [PolynomialSemanticsCore](Concise/PolynomialSemanticsCore.lean) proves
  evaluation and multiplication laws for explicit algebraic interpretations,
  with a constructed natural-number instance and no declared axioms.
- [CubicCheckerCore](Concise/CubicCheckerCore.lean) supplies a structural
  checker for closed literal/addition calculations and conjunctions, proves
  its soundness, and checks the explicit cubic coefficient certificate.
- [ProductCertificateCore](Concise/ProductCertificateCore.lean) constructively
  certifies equality of factor multiplicities, derives word permutations and
  interpreted products, and checks the two exact projective factor certificates.
- [KernelFromCore](Concise/KernelFromCore.lean) constructs the complex
  interpretation and derives both signed kernel formulas from the table.
- [CubicBridge](Concise/CubicBridge.lean) identifies those computed coefficients
  and exponents with the actual complex compact kernel.
- [Geometry](Concise/Geometry.lean) constructs the signed geometric solution
  and its proved certificate fields. Uniqueness is relative to the existing
  full reproductive specification, whose equations remain explicit.
- [Selection](Concise/Selection.lean) exposes the manuscript's trace-shifted
  nonsingularity lemma and its explicit pair-carrier dimension consequences.
- [SolutionMembership](Concise/SolutionMembership.lean) proves that every
  true closed supported arithmetic formula has a checked certificate in a
  reproductive state. Every source section, formula, certificate and valuation
  persists through its complete history.
- [MemberGeometry](Concise/MemberGeometry.lean) connects those packets to the
  same certified signed solution.
- [CubicCertificate](Concise/CubicCertificate.lean) constructs an explicit
  accepted certificate for the computed cubic coefficients, proves its full
  exponent semantics and realizes it in the signed solution with its history.
- [CubicSolution](Concise/CubicSolution.lean) derives the actual signed kernel
  formulas from that accepted certificate through checker soundness and the
  proved algebraic interpretation. The audit checks that these entailments
  do not reuse the independently proved cubic expansion.
- [CubicCheckerBridge](Concise/CubicCheckerBridge.lean) embeds the constructive
  fragment into the unchanged inherited checker, preserving semantics and
  both acceptance and rejection. Its translated certificate belongs to the
  solution and entails its signed kernel formulas.
- [ProductSolution](Concise/ProductSolution.lean) stores both factor certificates
  in one solution packet, preserves them through its history and derives
  projective cancellation through checker soundness and the constructed
  projective quotient interpretation. The actual geometric cross-ratio proofs
  use this route. Scalar field comparison proofs and legal denominators remain.
- [SignedCarrier](Concise/SignedCarrier.lean) supplies the shared signed form
  independently of the certificate and incidence-arithmetic modules, preserving
  the existing `HermitianCycles` declaration names.
- [HermitianCycles](Concise/HermitianCycles.lean) and
  [ClosedCycles](Concise/ClosedCycles.lean) prove projective cancellation,
  antiunitary conjugation, the triangle orbit range and arbitrary closed-cycle
  phase reversal for the actual signed pairings, retaining their domains.
- [TraceProjectors](Concise/TraceProjectors.lean),
  [GenericTraceProjectors](Concise/GenericTraceProjectors.lean) and
  [ClosedProjectorCycles](Concise/ClosedProjectorCycles.lean) construct actual
  rank-one projectors, prove projective descent and pair traces, and identify
  every nonempty finite closed cycle with the correctly ordered operator trace.
  The generic results use arbitrary finite-dimensional complex carriers;
  dimension three is required for the centered trace normalization.
- [OptionLeafCore](Concise/OptionLeafCore.lean),
  [ConstructiveTreeChecker](Concise/ConstructiveTreeChecker.lean) and
  [ConstructiveTraceChecker](Concise/ConstructiveTraceChecker.lean) preserve
  complete inherited proof-tree inference and acceptance using executables
  with empty axiom lists. The six `ConstructiveCodecs` modules now extend this
  through complete numeric decoding and raw acceptance. Actual `ProofMember`
  and stored-formula decoding use the new implementations, with unconditional
  equivalence to the previous state, admission and semantic conditions.
- [GramTriangle](Concise/GramTriangle.lean) supplies the actual normalized
  three-point Gram determinant identity in both conjugation and real-part forms.
- [DiagonalPackets](Concise/DiagonalPackets.lean) proves cyclic phase and
  cross-ratio compatibility for arbitrary diagonally related Gram entries,
  including preservation of their defined domains.
- [FourFamilySelection](Concise/FourFamilySelection.lean) exports the real,
  quaternionic and octonionic exclusions with the manuscript's exact profiles
  and common positive-measure return laws.
- [ChartAdmission](Concise/ChartAdmission.lean) proves the complex nonempty
  admission equivalence on the actual compact chart and noncompact open ball.
  Chart preservation is derived for the constructed witness; unit-anchor and
  same-generator trace conditions remain the explicit source-family restrictions.
- [GeometricNegation](Concise/GeometricNegation.lean) recovers negation from
  two actual homogeneous events, proving its involution and nontrivial action
  on projective rays.
- [ProjectiveArithmetic](Concise/ProjectiveArithmetic.lean) defines arithmetic
  by calibrated-frame joins/meets and natural powers by the constructed product.
  Every intermediate is proved nondegenerate, including zero arithmetic inputs.
  These constructions use the full projective extension of the actual
  noncompact carrier; interior/ideal/exterior comparisons are explicit.
- [ProjectiveInterpretation](Concise/ProjectiveInterpretation.lean) lifts these
  incidence operations to the quotient by nonzero homogeneous scaling, proves
  every polynomial-interpretation law and supplies the factor-certificate
  semantics used by `ProductSolution`. Its division is the lifted incidence
  construction, and the cancellation proof now uses this geometric division.
- [ProjectiveReciprocal](Concise/ProjectiveReciprocal.lean) constructs reciprocal
  and division by joins/meets. Zero maps to affine infinity; finite reciprocal
  and division retain their nonzero denominator domains.
- [CarriedArithmetic](Concise/CarriedArithmetic.lean) evaluates the recipes in
  the actual admitted state's frame, using the inverse dual action for line
  covectors, and proves actual-event transport and intermediate nondegeneracy.
- [CarriedInterpretation](Concise/CarriedInterpretation.lean) forms the quotient
  of actual carried number representatives. Addition, multiplication and division
  evaluate the incidence recipes; all interpretation laws are proved.
- [CompatibleLogic](Concise/CompatibleLogic.lean) constructs intersection/span
  logic on the eight subspaces generated by the actual three-line carried frame.
  Boolean laws and atom-level truth readouts are proved within that context.
- [LogicTransport](Concise/LogicTransport.lean) derives the context and its
  transport from the actual admitted state and successor, including preservation
  of meet/join, atom truth and the signed pairing on both faces.
- [CrossPole](Concise/CrossPole.lean) proves the corrected signed Riesz
  construction, its uniqueness, incidence and covariance, and explicitly
  refutes the manuscript's incompatible slot convention.
- [QuadranceSpread](Concise/QuadranceSpread.lean) constructs the unique signed
  projection and derives quadrance and point-line spread from its retained and
  discarded components. It also derives polar-line spread, normalization and
  basis-change invariance, and antiunitary pair-invariant formulas.
- [ExteriorGeometry](Concise/ExteriorGeometry.lean) constructs the actual exterior
  square, its unique induced form and projective pole equivalence. It proves
  line-packet descent, covariance and every volume-form normalization for the
  two signed carriers. The general carrier theorem is supplied below.
- [GeometricNormalization](Concise/GeometricNormalization.lean) constructs
  projection coefficients, quadrance and spread using actual carried incidence
  division. Their scalar formulas and the number-point identity `q + s = 1`
  are proved on the stated non-null domains.
- [CarriedCertificate](Concise/CarriedCertificate.lean) interprets accepted factor
  certificates in their own actual packet's frame, derives admission from
  membership, and identifies its histories with the original execution orbit.
- [IncidenceCertificateCore](Concise/IncidenceCertificateCore.lean) checks the
  exact addition/multiplication coefficient claims using only Init and the
  constructive core. [IncidenceCoordinates](Concise/IncidenceCoordinates.lean)
  identifies their literal syntax and derives the actual coordinate identities;
  `ProjectiveArithmetic` consumes those certificates.
- [CarriedTransport](Concise/CarriedTransport.lean) moves number representatives,
  assignments and projection data by the actual event.
  [StoredFactorTransport](Concise/StoredFactorTransport.lean) identifies the
  assignments with actual scalar-origin valuation-register readouts.
- [IncidenceSolution](Concise/IncidenceSolution.lean) stores the exact coefficient
  conjunction in a proof packet and derives its valid carried incidence outputs
  from any accepted code, along the packet's exact original execution history.
- [IncidenceNegSubCore](Concise/IncidenceNegSubCore.lean) and
  [IncidenceNegSubCoordinates](Concise/IncidenceNegSubCoordinates.lean) extend
  that route to the literal negation/subtraction trees.
  [SignedIncidenceSolution](Concise/SignedIncidenceSolution.lean) stores all four
  coefficient claims together and identifies the actual register sections,
  scalar readouts and valid carried outputs throughout the original history.
- [CompatibleCertificate](Concise/CompatibleCertificate.lean) gives native
  certificates for finite meet/join expression equalities in the actual carried
  frame. Generic accepted codes imply geometric equality; generated codes are
  accepted exactly for equal expressions in this finite context. Both
  distributivities, packet history and event covariance are proved.
- [ArbitraryHermitianGeometry](Concise/ArbitraryHermitianGeometry.lean) constructs
  the induced exterior form, actual projective quotient modulus, volume/Riesz
  pole equivalence and derived projection spread for every nondegenerate
  three-dimensional complex Hermitian carrier. Basis, volume and spanning-pair
  independence are proved without a signature-classification premise.
- [CompactProjectionOptimality](Concise/CompactProjectionOptimality.lean)
  descends overlap and polar lines to actual projective rays and proves an
  attained overlap maximum, including zero projection. This supplies the
  extremal step used by the compact distance formula below.
- [ReciprocalConstruction](Concise/ReciprocalConstruction.lean),
  [IncidenceReciprocalCore](Concise/IncidenceReciprocalCore.lean) and
  [IncidenceReciprocalCoordinates](Concise/IncidenceReciprocalCoordinates.lean)
  connect literal reciprocal/division trees to finite coefficient certificates.
  [FieldIncidenceSolution](Concise/FieldIncidenceSolution.lean) stores all six
  arithmetic claims in one packet and derives their actual carried outputs,
  finite-domain guards, register sections and exact execution history.
- [ProjectionCoefficientCore](Concise/ProjectionCoefficientCore.lean) and
  [ProjectionCoefficientSemantics](Concise/ProjectionCoefficientSemantics.lean)
  check the finite scalar reductions of the actual Hermitian norm expansion.
  [ProjectionSolution](Concise/ProjectionSolution.lean) connects accepted codes
  to derived projection identities and carried `q + s = 1`, including membership,
  the original history and actual event transport of both vector inputs.
- [CompactAngularDistance](Concise/CompactAngularDistance.lean) constructs the
  actual projective metric and proves an attained unit-phase angle minimum.
  [CompactAngularTopology](Concise/CompactAngularTopology.lean) identifies its
  topology with the independently defined natural projective quotient topology.
  [CompactDistance](Concise/CompactDistance.lean) proves the complete local
  compact-distance/noncompact-residual corollary with actual polar-line
  `Metric.infDist` and attainment, using the explicitly undoubled normalization.
  Equality with the independently printed Riemannian tensor remains separate.
- [PowerCertificateCore](Concise/PowerCertificateCore.lean) checks a finite unit
  and multiplication plan for each external natural exponent, with empty axiom
  sets. [PowerCertificateSemantics](Concise/PowerCertificateSemantics.lean)
  derives the actual nested incidence construction and its nondegeneracy from
  supplied coefficient truth. [PowerCertificateSolution](Concise/PowerCertificateSolution.lean)
  connects arbitrary accepted codes to carried outputs, stored sections and
  exact packet histories. Nat recursion and complex/module semantics remain.
- [HyperbolicPositiveCone](Concise/HyperbolicPositiveCone.lean),
  [HyperbolicArcosh](Concise/HyperbolicArcosh.lean) and
  [HyperbolicTriangle](Concise/HyperbolicTriangle.lean) derive negative-complement
  Cauchy, reverse Cauchy with its equality case, and the factor-two arcosh triangle
  from actual signed Hermitian geometry.
  [HyperbolicMetric](Concise/HyperbolicMetric.lean) packages a genuine metric on
  actual positive projective rays, retaining the exact affine-ball domain.
- [HyperbolicBallEstimate](Concise/HyperbolicBallEstimate.lean) proves the actual
  coordinate bound used by [HyperbolicTopology](Concise/HyperbolicTopology.lean).
  Its global ball-chart homeomorphism identifies three independently defined
  topologies: positive-vector quotient, ambient projective subspace and metric.
- [SignedMetricReadout](Concise/SignedMetricReadout.lean) proves both complete
  local CDI300–310 affine readouts using the actual metric fields and original
  complex signed-denominator quotients. Compact distance is undoubled;
  noncompact distance has the source factor two. Both natural topologies are
  proved; independent tensor/path-length identification remains separate.
- [TrianglePhase](Concise/TrianglePhase.lean) proves general non-determination
  from pair data, and completion by the actual phase class modulo 2π. It also
  refutes the stronger every-fixed-fiber reading with a legal compact example.
- [FoundationBoundary](Concise/FoundationBoundary.lean) gives an unconditional
  family of arithmetic members and records the existing checker's completeness
  boundary. This boundary does not resolve the CH²/CP² geometric obligations.

These are concise interfaces over preserved proofs, not yet a minimized
standalone foundation. Geometric Lean proof fields and internally coded
arithmetic certificates are distinct constructions. The cubic coefficient
claim now has an explicit certificate and a sound geometric interpretation;
a translation of all geometric propositions into the internal calculus has
not been proved.

[The source ledger](docs/compact-dual-source-ledger.md) inventories 198 named
manuscript assertions and 107 definitions from the two target manuscripts,
with exact source spans. A further 89 unnumbered FPL items and 301 CDI items
are recorded with their assumptions. All 202 CDI displays outside named and
proof environments are covered; selected prose coverage remains nonexhaustive.
The ledger also records source convention/domain issues, including an
inconsistent cross-pole formula, without counting them as proved propositions.
[The obligation ledger](docs/concise-obligations.md) separates definitions,
proved conclusions, conditional selection results and open bridges. A
certificate constructor must fill its fields with actual proofs; introducing
an unproved field as a hypothesis does not discharge an obligation.

`make check` builds every concise module, inventories every compiled
theorem in namespace `Concise`, and freshly checks its signature and axiom set.
A second module-ownership audit also checks definitions, constructors and
private/generated declarations. It uses the pinned compiler's exact axiom
dependency policy, with fresh built-in comparisons and comparison against every
public axiom report. It verifies the copied `Drk` sources and
original snapshot hashes. Results
are written to `verification/concise-audit.json`, with exact quantified
hypotheses in `verification/concise-signatures.txt`. The compiler log is
`verification/concise-audit.log`.

After refreshing the mapped source evidence, `python3 scripts/check_source_ledger.py`
verifies exact source spans, full CDI display coverage, compiled theorem
locators and the current report/source hashes attached to proved mappings.
This checks the correspondence records; semantic equivalence of source and
Lean statements still requires the recorded mathematical review.

[The foundations audit](docs/foundations-audit.md) traces the pinned core and
analysis sources. Lean uses dependent type theory, rather than ZFC as its object theory.
The audit separately reports any `propext`, `Classical.choice` and
`Quot.sound` dependencies; accepting those in an audit does not eliminate
them. Custom axioms, `sorryAx`, missing axiom reports and compiler warnings
fail the check. Even an empty printed axiom set would retain Lean's kernel,
type-formation and inference rules as the checking foundation.

Current verified checkpoint: `make check` passes with 3,772 public-namespace
theorem reports and an exhaustive module audit covering 6,119 declarations,
including 4,121 theorems. `make foundation` independently checks 1,470
declarations in 28 constructive modules, including 490 theorems; every
axiom set is empty. All 122 certificate-route and 455 construction-route
checks pass, alongside 27 empty-axiom executable checker routes and 26
universal checker-equivalence routes. The actual membership implementation
has three definition-route checks and five unconditional equivalence checks,
plus seventeen direct structural completeness/membership routes.
The construction audit retains fifteen domain/frame routes and adds twelve
frame-extension/bisector routes. A separate eighteen-route group includes those
twelve and six constructive-scope routes.
Ten actual witness-code generators also have empty axiom sets, with ten
exact-bridge and seven witness-consumer routes checked separately.
The full report retains the three audited Lean axioms listed above. Its 5,908-module compiled import inventory contains no ZFC module;
this is not a consistency-strength comparison.

All 1,823 recorded nonmetadata original files and all 461 copied Drk records
match their hashes. The seven recorded `.DS_Store` files are checked and
reported separately. The raw original snapshot has recorded Finder metadata drift at `papers/no-free-parameters/.DS_Store`.
The historical snapshot hashes and original files were not rewritten. The local dependency map identifies 4,507 reachable theorem
constants in 212 local modules; external library bodies are outside that map's
scope. 35 of the 198 named manuscript assertions now have full checked
correspondences: 33 CDI assertions and two FPL assertions, including the
full specified four-family selection theorem. All 695 exact source records,
35 whole mappings, 136 component records and three separate correction records
pass the source-ledger check.
The projective factor, incidence, projection-reduction, compatible-expression
and finite power-plan components have internal certificates; the complete
geometric statements and other foundational obligations remain open. The goal
is active.

The 152 historical drafts with integrated successors under `staging/` retain their original hashes
and direct-check manifests. Their integrated successors are the main modules
listed above; `verification/staged-drafts.json` links the two without counting
historical drafts twice. Later integration checks, including preserved public
APIs and required/forbidden dependency routes, are saved under
`verification/integration-*.json`. The full current audit remains the authority
for main-module axiom and dependency coverage.

The negation/subtraction core and bridge, compatible-frame meet/join
certificates, and compact projection optimality are now integrated in the main
entry. Their historical direct-check scopes remain in `verification/staged-*.json`.
The independent Riemannian tensor/path-length comparison, unrestricted
geometric proof language and scalar-foundation reduction remain open.

The reciprocal/division, projection-coefficient, angular-metric and
quotient-topology successors now pass the full combined main audit. The
projection certificate encodes finite scalar reductions; the Hermitian
expansion and external vector arguments retain their semantic foundations.
The complete local compact-distance corollary is mapped to the manuscript,
with its undoubled distance convention explicit. Whole-geometric internal
certification, scalar-foundation reduction and the separate Riemannian
tensor/path-length comparison remain open.

The finite power-certificate and positive-ray hyperbolic metric chains now pass
the full combined audit. Power certificates connect a finite unit-and-product
plan to literal nested incidence, carried output, stored sections and exact
history. Every external natural exponent selects its own finite certificate;
Nat induction and complex/module semantics remain external. Formula-node size
is linear in the exponent, with no native integer-encoding size claim.

The noncompact metric has proved triangle and separation laws and exact
factor-two cosh readout. Its natural positive-vector quotient and ambient
projective-subspace topologies both equal the constructed metric topology,
via the global ball chart. Independent Riemannian tensor/path-length comparison
and whole-geometric internal certification remain separate.

All 116 historical staging records now have integrated successors. The complete
Trace/list structural encoders supply actual certificate-code generators and the
supported-membership existence witness. Exact-code theorems preserve the previous
syntax and code values for every input; soundness and semantic bridges retain
the documented foundational dependencies.

The signed rank-one multiplication and projector-idempotence proofs now consume
accepted finite factor certificates. `ProjectorCertificateSolution` places those
factor claims in the same admitted packet and exact history. The finite
arithmetic component is internally certified; the full operator proposition
still has external geometric semantics. `CommutatorSpread` proves the full
four-clause CDI commutator/spread assertion, including the compact and interior
noncompact formulas, with the nonnull domain retained.

`ProjectorCovariance` proves the three-clause projector, centered-projector and
coadjoint covariance proposition on arbitrary finite-dimensional Hermitian carriers, with actual
projective descent, representative independence, signed-matrix and admitted-event
applications. Nonnull guards remain explicit. This maps CDI3410–3423; it does
not supply an internal certificate for the whole geometric assertion or resolve
the separate Hamiltonian normalization issue.

`HamiltonianNormalization` is included in the full audit. It proves the
signed-normalization scalar correction and refutes only the printed
missing-sign equality at CDI3403–3405 using a legal noncompact normalized lift.
The whole Hamiltonian proposition remains open with no promoted components.
This is recorded as separate corrected evidence, not transferred to the
original assertion's proof status.

`ConstructiveSoundness` now proves soundness for the complete unchanged
arithmetic/formula/Trace proof language and arbitrary raw code pairs. All 19
owned theorem declarations have empty axiom sets. Acceptance entails truth
of the actual decoded formula at every Nat valuation; no semantic premise,
closedness restriction or narrowed syntax was added.

`ConstructiveFormulaRoundtrip` now has 60 owned declarations (58 theorems),
all with empty declared-axiom closures. The full term/equation/formula inverse
retains arbitrary binders and exactly the existing encodings and decoders.
All 20 previous public statement types and universes are preserved; proof
bodies are replaced, and historical proof-body evidence remains separately pinned.
The unchanged `ConstructiveCertifiedSoundness.encoded_sound` now also has an
empty axiom closure. Its legacy-checker adapter retains the three audited axioms.

`ConstructiveWitness` now proves full AProof, NProof, TraceProof and arbitrary
child-list encoding inverses directly, including invalid inference trees.
Ten of its twelve owned declarations have empty axiom closures. The two
preserved legacy interfaces retain the three audited axioms because their
types still mention the inherited inference/checker. All five previous public
statement types and universes and all computational code values are preserved.
Structural acceptance is a separate empty-axiom interface, without an added
truth, closedness, binder-distinctness or accepted-proof premise.

The twelve semantic consumer routes continue to use the direct soundness
chain, including actual `ProofMember` soundness. `SolutionMembership` now uses
the direct structural admission and completeness bridges described below; its
original public types and membership definition are preserved. The earlier
436-type preservation result remains historical evidence. The numeric audit
still checks five soundness, seven inverse, two interface and twelve consumer
routes, alongside ten direct witness routes. Lean/Nat, Mathlib-using imports,
axioms retained by semantic completeness, geometric semantics and whole internal
geometric certification remain separate.

All 116 historical staging records have integrated successors; drafts are never
counted as additional main declarations. Current replacement evidence is in
`verification/integration-empty-formula-inverse.json` and
`verification/integration-direct-witness.json`. Prior formula, witness and
consumer manifests retain their original proof claims with explicit successor
or dependency-refresh notes; they do not claim unchanged replacement bodies.

`AffineStabilizerMoment` maps the complete two-clause affine stabilizer moment
readout at CDI3462–3481: the actual block-operator moment ratio and its central
radial specialization. It uses the first-linear frame pairing, actual L2 norm,
projective moment/trace and explicit nonnull guards; physical-chart guards are
derived where needed. The local signed-form convention is reconciled with the
later homogeneous form. This adds one whole source correspondence and two
components, without assuming the Hamiltonian identity. Internal certification
of the whole assertion and elimination of scalar/module foundations remain open.

`RadialMoment` maps the complete three-clause radial moment corollary at
CDI3510–3529. The actual central projective moment is expressed using the
Euclidean feature radius, the doubled compact angular distance and the actual
noncompact distance. Constructed isometric radial curves establish the sine
and hyperbolic-sine readouts, with the exact open-ball domain and zero included.
The doubled compact scale is explicit; it is not silently identified with the
undoubled local-distance convention. The earlier radial/log-kernel assertions
are now supplied by `RadialLogReadouts` below. Independent Riemannian
tensor/path-length comparison, the Hamiltonian identity and whole-geometric
internal certification remain open. Evidence for the moment statement is in
`verification/integration-radial-moment.json`.

`ConstructiveCompleteness` now constructs accepted structural Trace proof trees
for exactly the inherited closed recognized fragment, from its existing truth
hypothesis. All seven supported cases, arbitrary bounded rows and binder guards
are retained; finite child lists are built by induction. This is a semantic
completeness metatheorem, not total proof search or completeness for all formulas.
Its ten owned theorems have measured axiom sets: two empty, five using `propext`
and `Quot.sound`, and three using the standard three axioms.

`SolutionMembership` now derives source admission and the exact stored formula
packet directly from its constructive raw checker. The original `ProofMember`
definition and all fourteen previous owned declaration types and universes are
preserved. Arbitrary accepted codes retain the same source, valuation, formula,
reproduction requirement and full history. Supported-fragment existence uses the
direct completeness theorem and constructive encoder. Seventeen separate routes
check this construction and the retained compatibility/history interfaces. The
module has eighteen owned declarations: seventeen retain the standard three
axioms and the generated valuation matcher has an empty axiom set. No claim of
axiom-free completeness, whole geometry or elimination of Lean/Nat is made.

Current evidence is preserved in
`verification/integration-structural-completeness.json` and
`verification/integration-structural-membership.json`. Previous manifests retain
their original proof-body claims with explicit current-successor links.

`RadialLogReadouts` proves the complete radial contrast pair (CDI1255–1268)
and radial geodesic readouts (CDI1280–1299) from the actual cubic/inverse-cubic
kernel and its positive diagonal square-root normalization. The two signed
contrast formulas and two logarithmic radius formulas are counted as four
components; the existing rho-coordinate identities and actual isometric radial
curves supply supporting evidence. Compact affine points and the exact
noncompact open ball include the origin; nonzero radial overlap is proved.
The compact radial distance is explicitly doubled relative to CDI300–310.
These two whole assertions have no whole-formula internal certificate.

The whole all-pairs assertion CDI1220–1233 remains open. `KernelModulus` now
proves both non-log formulas on the full physical domains, including compact
zero overlap. `LogarithmDomain` proves the exact ordinary-log domain, and the
logarithmic equality is proved with that guard, automatic on the noncompact
Ball. This is a separate domain clarification; totalized `Real.log 0` is not
used to refute or silently discharge the source wording. The
independently printed Riemannian tensor/path-length identification, whole
Hamiltonian identity, scalar/module foundations and internal geometric
certification remain separate. See
`verification/integration-radial-log-readouts.json` and
`verification/integration-radial-log-source-scope.md`.

The finite-list helper `ConstructiveCompleteness.children_from_derivations`
now has an empty axiom set. It retains arbitrary start/count and the same
existential child derivations. All ten old owned types, universes and kinds and
nine other proof bodies are preserved. This reduces one helper from `propext`
and `Quot.sound` to no axioms; it does not make full semantic completeness
axiom-free. Its exact successor evidence is
`verification/integration-empty-completeness-children.json`. Older manifests
retain their historical proof and axiom claims with append-only successor links.

`FrameCompletion` proves projective output invariance for the literal addition,
negation, subtraction, multiplication and externally Nat-indexed finite-power
recipes. It retains a supplied complex-linear equivalence fixing each vector
on the number line, the same line inputs, and validity of every incidence node.
The output incidence follows from the actual final meet. Existence of an
identification between arbitrary completions, field reconstruction, Hermitian
isometry and hyperbolic-ball closure are not asserted. The complex field/module
and projective-incidence foundations remain; this is not a whole internal
geometric certificate. Evidence is in
`verification/integration-frame-completion.json`.

`KernelModulus.source_modulus_pair` supplies exactly the two non-logarithmic
formulas in CDI 1223 and 1225. `LogarithmDomain` and the guarded logarithmic theorem
provide separate domain-clarification evidence for CDI1229–1231: on physical
faces both log arguments are positive exactly when the off-diagonal signed
pairing is nonzero; the noncompact Ball supplies that condition automatically.
The physical compact pair `(1,0),(-1,0)` has zero overlap. This is not a refutation
of an equality using totalized `Real.log 0`, and no unstated extended-real
logarithm convention is supplied. The whole assertion remains open with two
proved components and no internal certificate. Current source totals are
35 whole assertions, 136 component records and three separately checked
correction records. Evidence is preserved in
`verification/integration-kernel-modulus.json` and
`verification/integration-kernel-modulus-source-scope.md`.

`ConstructiveScope` supplies list-based free-register data and the exact inherited
Trace-fragment recognizer. All 35 owned core declarations have empty axiom sets;
the seven executable definitions include the original accepted and rejected
syntax shapes and binder capture guards. `ConstructiveScopeBridge` proves
unconditional agreement with the existing Finset/recognizer interfaces and
retains their measured axiom dependencies. At that checkpoint the completeness and solution-membership proofs were
unchanged. The current completeness proof route is described below; the raw-code
checker and proof language remain unchanged. This
is not an additional Mathlib-free foundation module, all-language completeness,
or removal of bounded semantic double negation. Evidence is in
`verification/integration-constructive-scope.json`.

`FrameCompletionExtension` constructs the previously supplied identification
for the explicit transverse vector-calibrated families `O,X,r,O+X+r` and
`O,X,t,O+X+t`, with `r₂ ≠ 0` and `t₂ ≠ 0`. Its map fixes every number-line vector
and sends `r` to `t`. Literal addition, negation, subtraction, multiplication
and external Nat-indexed finite-power recipes retain validity of every node;
their outputs agree projectively. The general `FrameCompletion` theorem still
retains its supplied-map premise. The current projective-unit calibration
extension below removes that premise within its stated scope. Hermitian
isometry, ball closure and elimination of complex field/module foundations
remain separate. Evidence is in
`verification/integration-frame-completion-extension.json`.

`BisectorDescent.projective_descent` proves the complete signed bisector descent
assertion CDI3995–3998, with one source-clause component. The literal signed
Hermitian polynomial acquires the proved positive common factor under three
independent nonzero representative scales. Its zero locus is an actual set of
projective rays depending only on both focus rays and the test ray. The original
nonnull focus domain is retained; test points need only be nonzero, so isotropic
test rays and zero off-diagonal pairings remain allowed. Equal-pair-modulus
characterization and unitary covariance are proved separately below; metric
interpretation remains a separate assertion. Whole internal `ProofMember` certification remains not-certified.
Evidence and exact scope are in `verification/integration-bisector-descent.json`
and `verification/integration-bisector-descent-source-scope.md`.

The current source checker validates 35 whole named assertions, 136 component
records and three separately checked corrections. The unqualified all-pairs
ordinary-log assertion remains open with its two non-log components; its domain
clarification is not a refutation of totalized `Real.log`. All 116 historical
staging records have integrated successors; their raw bytes remain preserved.

`ProjectiveFrameCalibration` derives representative normalization and a linear
comparison map from projective incidence with the fixed unit point. The
auxiliary representatives `Y,S` and `Y′,S′` may be independently scaled. Their
nonzero joins must contain the fixed unit `I`, and both auxiliary points must
be transverse to the fixed number line. No comparison map or vector-sum fourth
representative is supplied. Literal addition, negation, subtraction,
multiplication and external Nat-indexed powers retain recursive validity at
every construction node and have projectively equal outputs. Fixed `O,X,I`,
complex division, modules and the scalar interpretation remain. This advances
O08 without promoting an additional manuscript assertion.

`ConstructiveScopeCompleteness` proves completeness directly using the
constructed list-based closedness and recognized-fragment predicates. The new
statement has an empty declared-axiom dependency closure; its full proof retains
`Classical.choice`, `Quot.sound` and `propext`. The measured Choice routes include
bounded-row semantic double negation and a separate `Nat.instTransOrd`
implementation path. The exact original seven cases and arbitrary supported
bounded rows, including unbounded existential rows, remain in scope. Truth is
still a metatheorem premise; no total proof search or all-language completeness
is claimed.

`ConstructiveScopeLegacy` proves exact all-input equivalence with the inherited
scope interface. The existing `ConstructiveCompleteness.traceSupported_complete`
keeps its original statement but now calls the new direct proof through that
compatibility theorem. Actual solution-membership consumers therefore use the
new proof. The compatibility statement still mentions inherited Finset scope
and retains its measured dependencies; it is not an empty-axiom theorem. The
previous helper proofs and all other declarations in that module are preserved.

`BisectorReadouts.polynomial_zero_iff_pairEta` proves the complete equal-pair-
modulus assertion CDI3966–3975, retaining nonnull foci and exactly the stated
nonnull test self-pairing. Equal quadrance and equal point-line spread follow
from the already constructed projection readouts, with actual projective
membership as a further consequence. They are derived quantities, with no new
primitive quadrance or spread law.

`BisectorReadouts.bisector_pairing_preserving_image`, in
`PairingPreservingMaps`, proves the complete covariance assertion CDI4023–4030.
Its input is an arbitrary carrier function preserving all signed Hermitian
pairings. A constructed linear recovery map and finite-dimensional algebra
derive linearity and bijectivity; the induced actual projective map then carries
the bisector set onto the bisector of the image foci. Both inclusions are proved,
and isotropic test rays remain allowed. Neither complete assertion has an
internally accepted geometric `ProofMember` certificate. Complex field/module,
finite-dimensional and projective-quotient foundations remain.

The current source ledger records 35 complete named assertions
(33 CDI and 2 FPL), 136 proved clause components and three
separately checked source corrections. Of the 194 CDI asserted environments,
161 remain open; two of the four FPL asserted environments remain open. All
116 historical drafts have audited integrated successors. Earlier proof artifacts
and source claims remain preserved, with the completeness proof replacement
recorded explicitly in the current audit links. The broader foundational goal
remains active.

## Historical 112-source incidence-validity checkpoint

At the preserved 112-source checkpoint, the checked development contained 112 Lean sources,
2,862 public theorem reports and 4,270
module-owned declarations (3,069 theorems). All 95
historical drafts have audited integrated successors; 40 integration manifests
link to the same fresh audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.

For the exact typed join/meet syntax, a nonzero final cross-product result
implies nonzero inputs recursively, including all atom leaves. The existing
checked output-coefficient formulas therefore prove full recursive construction
validity. The actual addition, negation, subtraction, multiplication, reciprocal,
division and finite-power consumer/member/history proofs use this bridge. Five
proof bodies in four existing modules changed; all 253 surviving declarations
in the eight affected modules retain their exact types, universes, kinds and
axiom sets, and the other 248 normalized bodies are preserved. One unused
generated proof helper was retired after checking that it had no incoming
compiled references.

Reciprocal remains projectively valid at zero. Raw projective division is valid
exactly when its two inputs are not simultaneously zero; the existing finite
division consumer still requires a nonzero denominator. No statement, packet
formula, certificate code or scalar domain was weakened. The per-node certificate
prototype remains separately preserved and is not imported.

At that checkpoint, the two power-data interfaces `checked_pointPower` and `power_member_data`
still reached the four older arithmetic-validity theorems through their type and
Number machinery. Their exact dependency paths remain recorded. Removing those
paths requires a lower-layer validity import split and replacement of the
underlying arithmetic suppliers; global removal is not claimed here.

Coefficient-formula solution membership supplies these geometric conclusions
through the existing complex interpretation. Geometric `Valid` is not itself
claimed as a newly encoded internal solution member. Scalar/module foundations,
Nat recursion, Mathlib and the measured standard three Lean axioms remain. The
original 1,830-file snapshot is still reported literally, with metadata drift
separated from strict verification of all 1,823 nonmetadata originals and all
461 copied Drk files. This work did not edit the original development or any
expected snapshot hash.

## Historical 119-source kernel-pairing checkpoint

At the preserved 119-source checkpoint, the checked development contained 119 Lean sources,
2,925 public theorem reports and 4,339
module-owned declarations (3,132 theorems). All 105
historical drafts have audited integrated successors; 41 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections;
all 695 source-record statuses are preserved.

The incidence-validity bridge now has an eleven-declaration lower base and a
five-declaration reciprocal/division facade. Ten public names retain their
statements while changing module ownership. One private helper is renamed and
re-elaborated; its proof body is explicitly not claimed to be identical. Its
generic caller changes the helper reference. Six public arithmetic/carried
proof bodies now use the existing checked coefficient certificates. Compiled
preservation covers 2,367 declarations in the 58 affected module names, with
these stated exceptions. The two preserved power-data interfaces
`checked_pointPower` and `power_member_data` now avoid the six old recipe-validity
suppliers in their complete type/body dependency paths. Fixed coefficient
certificates and the existing scalar and Number foundations remain.

For either face, an arbitrary complex sesquilinear form compatible with the
cubic kernel on the physical ball is exactly `c • signedForm`, where `c^3 = 1`.
Hermitian symmetry is derived for the anchor-normalized representative, which
is uniquely the signed form. Raw pairings retain the scalar phase ambiguity.
The proof uses the nonzero local cubic branch near the anchor and opposite
small affine scales; it does not assume Hermitian symmetry of the raw form or
use projector, quadrance or spread formulas to recover that form.

Actual projectors and retained/discarded norm ratios are independent of this
phase, giving the existing quadrance and spread readouts. Projection uniqueness
keeps the nonnull-pole premise. Totalized ratio equalities do not remove the
nonnull domains needed for geometric normalization. The noncompact kernel
premise is restricted to the actual physical ball; the same ball subset is
sufficient on the compact face.

Accepted cubic coefficient proofs and bare solution members supply these
external geometric consequences through the existing interpretation. This is
not a new internal encoding or solution-membership proof of every geometric
proposition, nor a proof of unrestricted completeness or primitive fixed-point
uniqueness. The compact arbitrary-history bridge has its separately reported
inherited kernel-section supplier; it is not included in the core supplier-absence
claim. Complex scalars, modules, sesquilinearity, chart/ball/kernel semantics,
exponentiation, real topology, Mathlib and the measured Lean axioms remain.

Original proof packages and the sixteen-owner predecessor remain frozen
historical evidence. The original 1,830-file snapshot is reported literally,
including metadata drift, with all 1,823 nonmetadata originals and all 461
copied Drk files independently rechecked. This work did not edit the original
development or any expected snapshot hash.

## Historical 130-source native-geometry checkpoint

At the preserved 130-source checkpoint, the checked development contained 130 Lean sources,
3,335 public theorem reports and 5,192
module-owned declarations (3,629 theorems). All 116
historical drafts have audited integrated successors; 42 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged; this integration adds no
newly mapped whole manuscript assertion.

One full geometric formula is now internally encoded, checked, stored and
proved to reproduce: quadrance plus point-line spread equals one, with both
nonnull self-pairing guards and all six complex coordinate quantifiers. The
same formula schema covers both compact and noncompact signs. It contains
the actual signed pairing, conjugation, inverse, retained projection and
discarded vector expressions. The checker recomputes their guarded algebra;
its input contains complete syntax rather than a geometric theorem name or
an arithmetic sentence asserting checker acceptance.

Term, formula and proof numeral encodings have unconditional decode/encode
roundtrips and injectivity. Raw checking decodes both exact inputs before
checking the formula. The three Init-based core/codec modules have empty
builtin and independently memoized axiom sets, including their generated
declarations. The fresh isolated foundation audit now covers
14 modules and 1,041
declarations (387 theorems), all with empty axiom
sets. This is a dependency result inside the trusted Lean kernel.

The existing execution datum carries the actual formula and proof numeral
sections together with every original source section and every arbitrary
complex valuation register. Native quantifiers range over all actual scalar
sections, and equality compares the interpreted sections. On arbitrary states,
variable interpretation uses their scalar part; the prepared packet registers
and bound values are actual scalar sections. This does not identify arbitrary
non-scalar sections merely from their origin values. Acceptance supplies truth
through a uniform semantics proof; truth is not inserted as a packet data field.
The same admission, successor, events and four-return history retain the whole
packet. The corresponding geometric statement and carried comparison retain
the original nonnull domains. The separately reported carried packet output
and history routes retain the original kernel-section synthesis supplier as
part of their inherited state context. These diagnostics enforce its exact
presence and do not describe those context paths as supplier-free.

The inherited numeral language and earlier coefficient-certificate interfaces
remain intact. Full internal membership of other geometric claims, including
the complete kernel pairing classification, remains open. Complex scalars,
field/star/module structure, chart and kernel semantics, Mathlib and the
measured foundations of the interpretation remain. This checkpoint does not
prove unrestricted completeness, eliminate the scalar substrate, or prove
primitive fixed-point uniqueness. The finite-sample phase successor and
nondegeneracy experiments are not integrated here.

All 4,339 previously owned declarations retain their compiled statements,
bodies, ownership and axiom sets; no prior mathematical module source is
changed. Historical proof packages, stages and claims remain preserved. The
original 1,830-file snapshot is reported literally, including metadata drift;
all 1,823 nonmetadata originals and all 461 copied Drk files are independently
rechecked. This work did not edit the original development or any expected
snapshot hash.

## Historical 140-source defining-companion checkpoint

At the preserved 140-source checkpoint, the checked development contained 140 Lean sources,
3,480 public theorem reports and 5,519
module-owned declarations (3,790 theorems). All 126
historical drafts have audited integrated successors; 43 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged; this integration adds no
newly mapped whole manuscript assertion.

The complete defining companion proposition is now an encoded generic
unique-pair problem. For every complex determinant value and every unit vector
in complex dimension two, there exists exactly one orthogonal companion with
that determinant. The problem contains the universal parameters, unit premise,
existential pair, both output equations and uniqueness. No nonzero coordinate
or determinant restriction has been added; a zero determinant is allowed.
This is companion uniqueness for each parameter choice, not uniqueness of the
primitive realization, initial state or mathematical universe.

The executable rule checks explicit polynomial linear combinations of equality
premises with exact coefficient-list lengths. A uniform soundness proof derives
existence from the supplied witnesses and uniqueness from the supplied ideal
identities. Problem and certificate numeral encodings have unconditional exact
decode/encode laws and injectivity for arbitrary indices and lists. Raw checking
decodes both complete objects before running the generic checker; malformed or
extra payloads are rejected. No theorem-name opcode or assumed target truth is
used. The four new core/codec modules have empty builtin and independently
memoized axiom sets, including generated declarations. The fresh isolated
foundation audit now covers 18 modules and
1,215 declarations (430
theorems), all with empty axiom sets inside the trusted Lean kernel.

The existing execution datum carries the actual problem and certificate
numeral sections, every original source section and all arbitrary complex
valuation registers. Native universal and unique-existence quantifiers range
over actual scalar sections, with exact assignment and section equality.
Acceptance supplies truth through generic semantics. The same admission,
successor and events preserve the packet through its complete history and
four-return cycle. Arbitrary accepted-code soundness does not call the fixed
companion certificate; the dedicated existence endpoint does supply that
certificate. Inherited state-context dependency paths remain explicitly
reported, rather than being claimed absent from the scalar substrate.

The earlier native quadrance/spread schema remains intact. This new complete
companion clause is progress toward the full reproductive Specification; its
kernel, phase, direction and arbitrary section-expansion clauses remain
separate work. Primitive realization coverage and the intended larger
uniqueness theorem also remain open. Complex scalars, field/star/module laws,
section semantics, Mathlib and the measured logical foundations of the
interpretation remain. This does not establish an axiom-free foundation for
all mathematics or derive Lean's checking rules from the datum.

All 5,192 previously owned declarations retain their compiled statements,
bodies, ownership and axiom sets; no old mathematical module source is changed.
Historical proof packages, stages and claims remain preserved. The original
1,830-file snapshot is reported literally, including metadata drift; all 1,823
nonmetadata originals and all 461 copied Drk files are independently rechecked.
This work did not edit the original development or any expected snapshot hash.

## Historical 155-source whole-kernel return checkpoint

At the preserved 155-source checkpoint, the checked development contained 155 Lean sources,
3,673 public theorem reports and 5,926
module-owned declarations (4,014 theorems). All 141
historical drafts have audited integrated successors; 44 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged. These native problem schemas
add no newly mapped whole manuscript assertion. The audit contains
1,032 selected route records: the
67
distinct new selected roots comprise 35
ordinary routes and 32 context diagnostics;
the ordinary routes also appear in the construction audit. The
409 per-declaration policy gates,
including 2 shared old equations,
are accounted for separately rather than counted as additional selected roots.

Two complete conditional kernel-return problems now have encoded generic
proofs, exact scalar and native-section meanings, and reproductive membership.
The first states equality of the entire signed two-point degree-three kernel
under an arbitrary unitary two-by-two matrix. The second states the same whole
kernel return for the actual carried tangent generator, including its trace
term, from unit-direction and unit-phase premises. Both compact and noncompact
faces are covered. The inverse is the existing total complex inverse, including
its value at zero; this does not assert analytic continuation through poles.

The generic equality calculus checks explicit premise lookup, guarded ideal
consequences, reflexivity, symmetry, transitivity and operation congruence.
Its problem syntax records parameters, guards, all equality premises and the
conclusion. Complete problem/proof numeral decoders reject malformed or trailing
payloads, with unconditional exact encode/decode and injectivity laws. No
acceptance proxy, theorem-name opcode or assumed target-truth field is used.
The six new core/codec modules have empty builtin and independently memoized
axiom sets. The fresh isolated foundation audit now covers
24 modules and 1,407
declarations (471 theorems), all with empty axiom
sets inside the trusted Lean kernel.

The existing execution datum carries both numeral sections, every original
source section and arbitrary complex valuation registers. Native quantifiers
range over actual scalar sections. Generic accepted-code soundness derives the
encoded proposition without a fixed target certificate. Dedicated construction
endpoints supply the explicit certificates. The source-frame endpoint extracts
kernel carriage and both unit conditions directly from the actual reproduction
witness before applying arbitrary-code soundness. Exact events, whole history
and the four-return cycle preserve the same packet.

Inherited scalar/basis support and source admission/history dependencies remain
explicit context diagnostics with exact TYPE/BODY paths. They are not claimed
absent from the carrier foundation. Arbitrary-code entailments exclude fixed
certificates and the old substantive frame, unitarity and kernel-return laws.
The earlier quadrance/spread and unique-companion members remain intact.

The implemented reproductive Specification already has an external definition
and external existence/unique-output proofs. Its remaining internalization
includes the clause for every indexed section and every finite expansion,
followed by one native Specification sharing the same companion and output
across all clauses. Input kernel, unit-phase and unit-direction foundations,
primitive-realization coverage/selection/uniqueness, and scalar/logical/section
foundations remain open. This does not derive all mathematics or Lean's own
checking rules from the datum.

All 5,519 previously owned declarations retain their compiled statements,
bodies, ownership and axiom sets; only the umbrella import list changes among
old sources. Historical proof packages and claims remain preserved. Unchanged prefix rules
add exactly two newly visible generated equations to 257 old exclusion fields;
all prior exclusions, required suppliers and dependency counts are preserved.
The exact 930 previous route records remain frozen as historical evidence. The raw
1,830-file original snapshot remains reported literally, including metadata
drift; all 1,823 nonmetadata originals and all 461 copied Drk files are rechecked.
This work did not edit the original development or any expected snapshot hash.

## Native finite expansions and external Specification assembly

The current checked development contains 166 Lean sources,
3,772 public theorem reports and 6,119
module-owned declarations (4,121 theorems). All 152
historical drafts have audited integrated successors; 45 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged. This integration adds no newly
mapped whole manuscript assertion.

The complete finite-expansion clause now has generic checked proofs, exact
scalar and native-section meanings, and reproductive membership. Its meaning
quantifies every indexed source section and every finite presentation of that
section. The finite list may have arbitrary length and arbitrary complex rows,
including the empty list. The theorem relates the whole transported section
sum to the pullback section, rather than selecting a particular presentation
or reading only one point. A singleton expansion recovers the underlying
kernel identity; the converse holds for every finite presentation.

The generic finite-sum checker applies checked equality proofs row by row.
Its scope check keeps bound variables out of ambient parameters, guards and
premises. Complete problem/proof numeral decoders retain all six problem
fields and the finite binders, reject malformed or trailing payloads, and have
unconditional roundtrip and injectivity proofs. Native rows consist of actual
scalar sections; the interpreted conclusion equates entire section sums.
Both code sections, every original source section and all valuation registers
persist through the same execution datum and exact history.

A separately labelled external assembly now derives a unique full reproductive
Specification output from arbitrary accepted companion and expansion proofs
for an admitted source. It uses one companion, one matrix and one output across
all clauses. Its uniqueness proof uses the checked companion statement. This
is an external Lean assembly of accepted clauses; the whole Specification is
not yet a single numerically encoded, checked and reproductive proposition.
The separate typed joint-sentence experiments are not integrated here.

The audit has 1,119 selected report locations.
The 60
distinct new roots comprise 27 ordinary
routes and 33 context diagnostics;
the ordinary routes are also checked in the construction audit. The
193 new per-declaration policy
gates are counted separately. The external assembly's eight declarations and
seven selected routes are labelled explicitly. Exact inherited scalar,
section-definition, finite-presentation existence and admission/history support
remain recorded. Pure generic acceptance and semantic soundness routes exclude
fixed target certificates and old substantive transport or Specification
conclusions. Actual member/source wrappers retain their exact inherited datum
basis paths, including pullback_section; no blanket independence is claimed
for those wrappers. Nine inherited admission/history endpoints retain exactly
their predecessor support sets.

The four new core/codec modules have empty builtin and independently memoized
axiom sets. The fresh isolated foundation audit covers
28 modules and 1,470
declarations (490 theorems), all with empty axiom
sets inside the trusted Lean kernel. The full geometry still retains its
measured scalar, section, logical and library dependencies.

All 5,926 previously owned declarations retain their raw compiled statements,
bodies, ownership and axiom sets. All 1,032 previous selected route records,
327 defining-clause owner gates and 409 kernel-return owner gates, including
the two shared old equations, remain exact. Only the umbrella import list
changes among old sources. Historical proof packages and claims are preserved.
The raw 1,830-file original snapshot is reported literally, including metadata
drift; all 1,823 nonmetadata originals and all 461 copied Drk files are rechecked.
This work did not edit the original development or any expected snapshot hash.

The remaining internalization target is one checked native Specification with
shared companion/output and all clauses. Input kernel, unit-phase and
unit-direction admission foundations, primitive-realization coverage,
selection and uniqueness, and scalar/logical/section foundations remain open.
The present results do not derive all mathematics or Lean's checking rules
from the datum.
