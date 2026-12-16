# CH²/CP² proposition and assumption ledger

Scope confirmed December 7, 2026: all CH²/CP² assumptions and propositions,
with the additional preference to avoid ZFC+ dependence. This first ledger
covers the concise entry and the principal outstanding bridges. It is not
yet an exhaustive inventory of every proposition in the historical papers.
Compiled signatures and transitive axiom reports determine checked status.

The user has explicitly accepted one possible residual mathematical premise:
a non-null realization of the intended datum exists. This is an allowance for
an existence premise, not a claim that the present development has reduced
all its dependencies to that premise. The intended result must prove uniqueness
of the non-null fixed point and derive the CH²/CP² propositions and operations
`+`, `−`, `×`, `^`, `&`, and `|` from that realization. Its precise notion of
realization, non-nullness and equality of solutions must be specified. The
current uniqueness theorem is relative to the implemented reproductive
specification; it does not yet prove uniqueness among arbitrary realizations
of the intended datum.

Here a fixed point must be distinguished from a stationary whole state. The
implemented kernel returns exactly at every event, and the specified signed
kernel/successor family is unique. Individual admitted states have four-event
return; their direction changes sign after two events. Since that direction
is nonzero, a one-event stationary state is impossible in this model. Neither
a unique initial state, a unique orbit nor a unique admitted subdomain is
asserted by the existing family-uniqueness theorem. The intended fixed-point
classification must say which of these objects, or which equivalence class,
it classifies.

Keep the accepted existence premise separate from every proposition to be
derived. A realization type or fixed-point predicate must not silently include
operator laws, certificate soundness, uniqueness, or the desired conclusions
as extra fields. Merely containing a proposition, or preserving it under a
return, does not discharge that proposition's proof dependencies. An inhabited
syntax of propositions establishes an expression witness; its implication to
a non-null geometric realization remains a separate bridge unless existence
is taken as the explicitly accepted premise. Lean's checking rules remain a
separately reported metatheoretic dependency.

| ID | Proposition or input | Current disposition |
| --- | --- | --- |
| A01 | Full finite cubic multiplication, exact ten-term coefficients and support | `CompactCubicCore` computes and certifies the polynomial using only Init; all its theorems must pass a zero-axiom audit. |
| A02 | Finite coefficients match the implemented compact kernel | `KernelFromCore` interprets the computed table in the actual complex algebra and proves both signed kernel formulas. `CubicBridge` also identifies it with the historical ten-mode representation. |
| A03 | Polynomial evaluation preserves the finite certificate | `PolynomialSemanticsCore` proves evaluation, multiplication and normalization for an explicit algebraic interpretation, with a constructed natural-number instance. Its exhaustive module audit reports no declared axioms. The generic algebraic laws are explicit interpretation hypotheses; concrete instances supply their proofs. |
| A04 | Constructive checking of the cubic arithmetic claim | `CubicCheckerCore` gives a structural closed-arithmetic fragment checker, proves its soundness and supplies the explicit accepted cubic certificate. `CubicCheckerBridge` preserves its syntax, semantics and inference in the unchanged inherited checker; the bridge retains the inherited foundational dependencies. |
| A05 | Constructive checking of factor permutations | `ProductCertificateCore` checks finite multiplicity formulas and proves their equivalence with product-word permutation, then interprets the resulting products. All its declarations have empty axiom sets. |
| G01 | One signed kernel/successor family satisfies the implemented full specification | Constructed by `Geometry.canonical_certificate`; uniqueness proved for that specification. |
| G02 | Exact kernel return and renewed admission | Derived from each specified whole output by `Geometry.exact_return`. |
| G03 | The two signed kernels determine each other | Derived reciprocal-reflection identity, `Geometry.dual_return`; not an identification of their section spaces. |
| G04 | Reproductive branches and unique complete histories | Constructed for both signs, with all indexed content retained. Analytic realization here is convergence of exact finite presentations as constant sequences, not a geometric integration theorem. |
| G05 | Compact section transport and homogeneous cubic kernel return | Derived for the same ten-mode unitary at every event; `Geometry.compact_section_return`. |
| G06 | Actual generator identities and computed response exhaustion | Signed `Geometry.recursive_geometry` derives trace zero, negative quadratic, horizontal carrier/C7, primitive line and nonzero response at every event. |
| G07 | Dimension two within the pair-generated family | `Geometry.dimension_selection`; unit anchor and trace balance remain explicit family conditions. |
| G08 | Projective descent and antiunitary action on signed invariants | `HermitianCycles` and `ClosedCycles` prove rescaling cancellation, cross-ratio conjugation, the actual triangle orbit range, and arbitrary closed-cycle conjugation/phase reversal. Source domains and nonzero conditions remain explicit. These are Lean geometric proofs, not yet internal arithmetic certificates. |
| G09 | Signed normalized three-point Gram identity | `GramTriangle` uses the actual matrix determinant and the source's norm-square pair modulus, proving both the conjugation and real-part formulas with only nonzero diagonal assumptions. |
| G10 | Full specified four-family selection | `FourFamilySelection` excludes every admitted state of the source's real/quaternionic/octonionic families. `ChartAdmission.complex_chart_admission_iff` gives the exact nonempty-admission equivalence on compact affine/noncompact ball carriers. The source family restrictions remain explicit; unrestricted-datum coverage is separate. |
| M01 | Supported closed arithmetic truth has a certificate realized in the solution | `SolutionMembership.supported_solution_iff`; source existence is constructed. Closedness and recognized syntax are explicit scope conditions. |
| M02 | Full source, syntax, proof code and valuations survive reproduction | `SolutionMembership.proofMember_history`, `proofMember_source_sections`, `proofMember_four_returns`. |
| M03 | Successful checker instances have certificates in the same checker and solution | `SolutionMembership.checker_solution_iff`; instance representation, not universal self-authority. |
| M04 | Arithmetic proof packets use the same certified geometric output rule | `MemberGeometry` bridge. |
| M05 | The cubic coefficient calculation is an explicit member of the signed solution | `CubicCertificate` constructs an accepted certificate for all 16 bounded coefficients and proves that its formula means equality at every exponent. It needs no arithmetic truth or certificate-existence premise. A false mixed coefficient is proved rejected. |
| M06 | The internal coefficient proof entails the actual signed kernel formula | `CubicSolution` derives the polynomial permutation from checker soundness, interprets it in the constructed complex algebra, and supplies a member with the same solution's full history and kernel. The audited entailment route does not reuse the independently proved cubic expansion. Its geometric interpretation is still an external Lean theorem. |
| M07 | Internal factor proofs entail actual projective cancellation | `ProductSolution` stores both exact factor-count certificates in one actual solution/history packet. `HermitianCycles` and `DiagonalPackets` use this soundness route in their geometric cross-ratio proofs. The complete projective statement still has external field/domain semantics and is not itself a fully encoded internal formula. |
| P01 | Finite natural-power plans have accepted internal certificates and actual incidence semantics | `PowerCertificateCore`, `PowerCertificateSemantics` and `PowerCertificateSolution` connect each external Nat exponent to literal unit-and-product construction, arbitrary accepted-code interpretation, valid carried output, stored sections and exact history. Nat induction and field/module foundations remain external. |
| G11 | Both local pair-distance readouts and natural projective topologies | `SignedMetricReadout.metric_readout` proves CDI300–310 for actual compact and positive-ray metrics with separate affine domains and exact undoubled compact/factor-two noncompact scales. `HyperbolicTopology` identifies its metric topology with both independent natural topologies via the global ball chart. Independent tensor/path-length identification and whole internal certification remain separate. |


The defining inputs must remain visible:

- `State compact Index` uses the existing complex two-coordinate carrier,
  kernel field, phase, direction and indexed section content.
- `GluedAdmitted` is exactly the selected kernel together with a unit phase
  and unit direction. Admission is not a freely chosen extra predicate in
  the concise construction. A nonempty admitted seed is proved.
- `Specification` fixes the companion orthogonality/determinant equations,
  the pair-generated tangent return and the action on every finite section
  expansion. The common action is derived from those equations.
- `Certificate` fields are proved outputs of that specified problem.
  Existence of the certificate does not derive the problem's defining
  equations from a completely unrestricted abstract datum.
- The geometry uses the existing real/complex analysis and section-space
  constructions. Its foundational dependencies are measured transitively.

| ID | Remaining obligation | Required evidence |
| --- | --- | --- |
| O01 | Exhaustive proposition inventory | The source ledger inventories 198 named assertions and 107 definitions in the two selected manuscripts, with 35 full checked assertion mappings. A further 89 FPL and 301 CDI unnumbered items are inventoried. Every CDI display outside named/proof environments is covered; prose coverage remains nonexhaustive. Preserve assumptions, domains and the recorded source-convention issues. |
| O02 | Coverage beyond the implemented specification | Derive the specification/actual-output identities for the full intended datum, or delimit the class precisely. `ActualReturnJetCoverage` supplies conditional finite first-jet reductions, not arbitrary coverage. |
| O03 | Selection inputs from the same intended datum | Derive unit-anchor, trace or alternative lower-bound suppliers where needed for arbitrary candidates. Do not add them silently as selection axioms. |
| O04 | Global compact/noncompact geometric interpretation | The angular compact metric and positive-ray hyperbolic metric, their natural quotient/subspace topologies and the global noncompact ball chart pass the full audit. Both local pair-distance readouts (CDI300–310) and the complete normalized compact-distance/noncompact-residual corollary are mapped. Global line-bundle, independently specified Riemannian tensor/path-length compatibility, and Fubini–Study integration remain separate where target propositions require them. The homogeneous polynomial model alone does not prove these. |
| O05 | Geometric propositions as internally coded proofs | Cubic coefficients, projective factor counts, all six arithmetic incidence coefficient claims, finite projection-norm reductions, finite power coefficient plans for each external natural exponent, finite signed-matrix factor reordering, and finite compatible meet/join expression equalities now have explicit accepted certificates, solution membership and sound geometric interpretations. A finite native geometric term/formula grammar, guarded checker and uniform scalar semantics now support one complete six-coordinate quantified quadrance/spread formula with both nonnull guards. Its exact proof/formula codes are carried by the existing execution datum, and arbitrary accepted code supplies truth and reproductive membership. The complete companion clause is also an internally encoded generic unique-pair problem: every unit complex two-vector and every complex determinant value have exactly one orthogonal companion with that determinant. Checked equality-premise certificates supply its existence and uniqueness, and exact problem/certificate codes have native scalar-section interpretation and reproductive membership. Two complete conditional whole-kernel return problems are also encoded and checked generically: arbitrary unitary-matrix preservation and actual carried-frame return from the two unit premises, for both signs. Their exact problem/proof codes have native scalar-section meaning and reproductive membership. The complete all-index/all-finite-expansion clause is now also generically checked, exactly interpreted over arbitrary finite lists of actual scalar sections and reproduced as a member. A separately labelled external assembly proves unique full Specification output from accepted companion and expansion clauses with one shared companion/output. One jointly encoded and checked Specification member remains open; input admission and scalar foundations remain explicit. A Lean `Prop` field is not automatically a `TraceProof` certificate. |
| O06 | Internal authority and admission | Source-admission arithmetization, recursive native checker execution and intended logical authority remain separate obligations in the inherited Logicality work. |
| O07 | Foundational and library reduction | The fresh isolated foundation audit covers 28 constructive modules without Mathlib/Lake; all 1,470 declarations (490 theorems) have empty axiom sets. Complete proof-tree and arbitrary-code checkers now have 27 empty-axiom executable roots and 26 universal equivalence routes. Ten actual witness-code generators have empty axiom sets, with exact-code preservation and seven consumer routes checked. Actual membership and stored-formula decoding use them, with three definition-route and five unconditional equivalence checks preserving the previous full state/semantic condition. The full geometry and inherited-checker bridge still use Mathlib and the three audited Lean axioms. Continue removing dependencies without weakening intended statements. ZFC is not the Lean object theory, but absence of its library modules does not compare consistency strengths, and an axiom audit does not derive Lean's inference rules. |
| O08 | Operations derived from the compact-dual datum | Incidence arithmetic, reciprocal/division, finite natural-power plans and actual-state frame transport are constructed. `CarriedInterpretation` proves laws for literal carried operations; `GeometricNormalization` makes quadrance/spread actual carried number points. `CompatibleLogic` supplies the eight-subspace context. Scalar/module foundations, Nat recursion and ambient logic remain. ProjectiveFrameCalibration derives auxiliary representative normalization and the comparison map from incidence with fixed O,X,I, retaining transversality and recursive validity. Derivation of the scalar substrate and calibration from the primitive datum remains open. |
| O09 | Non-null existence, uniqueness and assumption discharge | A single explicit non-null existence premise is permitted by the user. State its exact predicate and prove the intended uniqueness (with the correct equality or equivalence of solutions). Show that every other requested proposition has a proof whose dependency graph contains only that premise and the explicitly retained primitive/checking foundation. Internal membership or fixed-point closure alone is insufficient evidence of this discharge. |
| O10 | Integrate the recovered operations with solution semantics | `ProductSolution` now uses constructed quotient division/cancellation. `CarriedCertificate` interprets accepted factor claims in their own actual packet frame, derives admission from membership and identifies the exact execution orbit. `GeometricNormalization` uses actual-state incidence division. `CarriedTransport` and `StoredFactorTransport` now supply actual quotient transport and stored scalar-origin valuation identity. `FieldIncidenceSolution` stores and interprets all six arithmetic incidence coefficient claims in one packet, with actual register-section identities and exact history. `ProjectionSolution` stores the norm-reduction certificate, derives actual projection and carried quadrance/spread identities, and proves their event covariance. `CompatibleCertificate` connects finite meet/join equalities to their own packet and event transport. `PowerCertificateSolution` connects each external natural exponent’s finite coefficient plan to actual nested carried output, stored sections and exact packet history; the complete geometric claims and universal induction are not internally encoded. Projector, centered-projector and coadjoint covariance now hold on the actual projective quotient and admitted event. The native geometric extension now stores and checks the full guarded six-coordinate quadrance/spread formula in actual scalar-section packets, with exact reproduction and history. The complete companion unique-existence problem is now encoded and checked generically, interpreted over actual scalar sections, and retained with all source sections and valuation registers through the same packet history. Two complete whole-kernel problems now also belong to actual scalar-section packets with all original sections and valuation registers, exact reproduction and event history. The actual-frame endpoint extracts kernel and unit conditions directly from reproduction. The arbitrary finite-expansion clause now has exact native scalar-section interpretation and reproductive membership, preserving every indexed source and every finite presentation. A separate external assembly supplies unique full Specification output from accepted clauses. One jointly encoded Specification member, other geometric claims, the full internal logical calculus and remaining native arithmetic remain open. Scalar comparison proofs and ambient type theory remain dependencies. |

The goal remains active until the agreed propositions and their necessary
bridges are proved or a precise mathematical obstruction is established.
No open item may be closed by a new `axiom`, `sorry`, unchecked computation,
or an assumed field asserting its conclusion.

The full direct numeric soundness chain has 19 owned theorems with empty
axiom closures. All 60 owned direct formula-inverse declarations and designated
formula soundness now also have empty closures. Ten direct witness inverse/check
theorems have empty closures; the two unchanged legacy interfaces retain the
three audited axioms. Twelve semantic consumers keep their existing statements.
Direct supported completeness is now proved for the structural checker; its
measured semantic axioms, Lean/Nat and geometric foundations remain.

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
