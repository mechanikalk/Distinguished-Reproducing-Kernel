# Foundations audit for the separate concise copy

This note records a source audit of the pinned Lean 4.29.1 / mathlib 4.29.1
installation. It does not claim that the full CH²/CP² construction is already
independent of classical axioms. The current axiom report, when generated, is
`verification/concise-audit.json`; theorem hypotheses are recorded separately in
`verification/concise-signatures.txt`.

## Accepted existence boundary and operator provenance

The user permits leaving the existence of a non-null realization as one
explicit premise. The target is to derive uniqueness and the remaining
CH²/CP² propositions from that premise and the primitive datum. This allowance
does not authorize assuming the desired laws inside a realization structure.
We have not yet proved that this is the only remaining mathematical premise.
The existing `Geometry.exists_unique_certified_family` selects one signed
family satisfying the already specified reproductive equations; coverage of
arbitrary realizations of the intended datum is still open.

The existing event is not a stationary-state fixed point. In
`SuccessiveReturnEvaluation.actual_two_successors`, two events negate the
nonzero carried direction; `IntrinsicPhaseSuccessor.glued_orbit_eq_fixed`
transfers this to the actual glued rule. Four events return the complete state,
as also recorded by `Logicality.Datum.four_returns`. Thus the proved uniqueness
concerns the specified signed family and each initial state's complete history,
not a unique stationary state or a unique orbit. The intended larger fixed-point
claim needs an equally precise object and equality/equivalence relation.

The user requires the operations themselves to arise from the datum, with the
hyperbolic projective geometry supplying arithmetic. Quadrance and spread are
also derivation targets, not permitted primitive geometric inputs. The new
recovery layer constructs the operations geometrically, but the full
independence requirement is not yet met:

| Operation | Constructed recovery and current substrate | Remaining derivation |
| --- | --- | --- |
| Addition and subtraction | `ProjectiveArithmetic` uses typed joins/meets; `CarriedArithmetic` evaluates them in the actual admitted state’s carried frame and proves nondegeneracy and event covariance. `CarriedInterpretation` lifts actual carried addition to its scaling quotient. | Remove the scalar/module substrate. Calibration uses the three carried vector lifts and their sum; it is not recovered from three unphased projective rays alone. |
| Multiplication | Both projective interpretations use literal incidence multiplication and prove every interpretation law. `CarriedCertificate` interprets the accepted formulas in their own actual packet frame, with admission derived from membership. | Remove the existing field used by comparison proofs and account for the remaining native calculus. Its old `sectionProduct f g = readOrigin f • g` is not a ring product on arbitrary sections. |
| Reciprocal and division | `ProjectiveReciprocal` constructs both by incidence. Standard and actual-state quotient division have intrinsic nonzero denominator domains. `ProductSolution` uses constructed quotient cancellation, and geometric normalization uses actual-state division. | Correctness proofs still compare with the existing complex field. Zero reciprocal reaches affine infinity; finite arithmetic must keep its domain guard. |
| Powers | `ProjectiveArithmetic.power` iterates constructed multiplication. `PowerCertificateCore` checks each finite unit-and-product plan; `PowerCertificateSemantics` derives the actual nested incidence result from supplied coefficient truth, and `PowerCertificateSolution` derives stored carried outputs and exact history from arbitrary accepted codes. | External Nat recursion, complex/module semantics and any stronger exponent domain remain. No internally quantified universal power or induction theorem is claimed. The four-event geometric cycle is separate. |
| Conjunction and disjunction | `CompatibleLogic` constructs actual subspace intersection/span and proves an eight-element Boolean context. `LogicTransport` derives its context, atom truth readouts and transport from the actual admitted state and successor. | Relate this finite context to the intended internal proof calculus and account for the ambient Lean logic and complex-module foundation. No distributivity of all projective subspaces is claimed. |
| Quadrance and spread | `QuadranceSpread` constructs the unique projection vector. `GeometricNormalization` uses actual carried incidence division to construct projection coefficients and normalized retained/discarded norm points, and proves `q + s = 1`. `ExteriorGeometry` supplies the actual exterior/projective-polar identification and arbitrary-volume normalization for both signed carriers. | Derive the signed pairing, scalar readout and vector-module operations without the existing complex substrate; retain non-null domains. The local compact metric/polar-line interpretation and arbitrary nondegenerate Hermitian-carrier transfer are proved; global tensor/path-length comparison remains open. |

Similarly, `PolynomialSemanticsCore.Interpretation` takes operation laws as
explicit hypotheses. Its empty declared-axiom audit proves conditional
identities without adding axioms; it does not derive those operations or laws
from the compact dual. The complex instance supplies the laws using existing
Mathlib arithmetic. The projective quotient instance instead uses the actual
join/meet operations, proves their laws and supplies the product-certificate
interpretation used by `ProductSolution`. Its coordinate comparisons and ring
laws still use the existing field laws, so a further independence argument is
required to remove that field from the initial specification.

`CarriedCertificate` derives packet admission from the same proof member and
identifies every packet with the original execution orbit. `CarriedTransport`
constructs the literal event action on quotient number representatives and
moves their assignments, projection inputs, quadrance and spread.
`StoredFactorTransport` identifies the canonical assignments with actual
scalar-origin valuation-register readouts and carries their product claims
through that event. This does not reconstruct an entire section from its
origin value. Projection is a vector and may be zero; a nonzero projective
projection still requires its domain condition.

`IncidenceSolution` stores the exact addition/multiplication coefficient
conjunction in a packet of the unchanged native calculus. Generic coordinate
and member/history theorems use the supplied accepted code's soundness and
formula truth, not the fixed certificate or precomputed coordinate theorems.
The concrete existence theorem separately supplies computed acceptance. The
stored native valuation is Nat-valued; generic external scalar inputs remain
complex-valued. Neither this bridge nor its exact orbit/register identity
encodes the complete geometric claims in the internal proof language.

`Concise/GeometricNegation.lean` defines its
operation by two consecutive actual homogeneous events, reading the second
generator from the actual successor. Regeneration and the proved quadratic
then give `(Z0,Z1,Z2) -> (Z0,-Z1,-Z2)`, including affine and carried-line
comparisons. Its involution, state independence and nontrivial projective
action are proved. This is a concrete operator-recovery result in the current
model; the event's own transitive complex-arithmetic dependencies remain.

`ProjectiveArithmetic` uses the actual noncompact signed form on the common
homogeneous carrier. The calibrated frame contains interior, ideal and exterior
points, so the arithmetic uses its full projective extension. All finite
representatives and every intermediate join/meet are proved nonzero; join/meet
uniqueness and independence of representative scaling are also proved. The
boundary predicate `Ideal` explicitly requires a nonzero vector as well as
isotropy. `Isotropic` retains the raw quadratic condition, and `zero_not_ideal`
proves that the null vector is excluded from the projective boundary.

The compatible logical context uses the actual carried frame and both signed
pairings. Its three atoms need not be interior hyperbolic point rays. The
disjunction readout is inclusion of a whole frame atom in a compatible span;
arbitrary vector membership in a span is not the disjunction of membership in
its summands. `LogicTransport` obtains the unit frame from actual admission and
proves transport by the actual homogeneous event, including preservation of
the signed pairing on both faces. No covariance law is added as a hypothesis.
Integration with the internal logical proof calculus remains separate work.

For polar-line spread, a raw pole's uniqueness uses a fixed-volume Riesz
equation. Incidence and the signed form determine its projective ray. The
proved volume-normalization independence removes this choice from the spread.
The manuscript's reversed Riesz slots are refuted by an explicit theorem in
`Concise/CrossPole.lean`; corrected mixed identities and covariance carry the
required conjugate determinant factors.

An expression for `P` is a witness of syntax. A bridge from that witness to a
non-null fixed point must be proved or covered by the accepted existence
premise. Once a fixed point is obtained, membership of `P` must carry a checked
proof and a sound interpretation; neither preservation nor membership alone
removes a dependency on an assumed `P`. The dependency audit therefore tracks
existence, uniqueness, internal membership, semantic interpretation and
assumption discharge separately.

## What “no dependency on ZFC+” can mean here

The current development is expressed in Lean's dependent type theory. It does
not take the set-theoretic axioms of ZFC as explicit propositions or use ZFC's
membership relation to define its kernel. The full audit records the compiled
import inventory in `verification/concise-imports.json`, including its Lean
audit tooling, and reports any `Mathlib.SetTheory.ZFC` imports separately in
`concise-audit.json`. It also checks that every concise source module appears
in the compiled entry. This import inventory is not a theorem-dependency or
consistency-strength calculation.

The verified checkpoint records 5,853 imported modules, including audit tooling,
and no `Mathlib.SetTheory.ZFC` module. The complete development still imports
Mathlib for real/complex numbers, matrices, geometry, analysis and the inherited
checker bridge. The eleven constructive core modules are Mathlib-free:
their imports are `Init` and the local finite core, and `make foundation` checks
them directly without Lake or any Mathlib search path. Empty axiom dependencies
and absence of Mathlib imports are separate properties; neither implies that
the full analytic construction has been replaced by a standalone foundation.

Mathlib's separate `Mathlib/SetTheory/ZFC/Basic.lean:14–24` says that it constructs
a model of ZFC **using** the underlying type theory, and proves its set-theoretic
choice statement from Lean's choice. Avoiding this module is therefore different
from removing choice or establishing a weaker consistency strength than ZFC.
No comparison of consistency strengths is established here.

The installed core explicitly declares these axioms:

| Declaration | Pinned source | Meaning |
| --- | --- | --- |
| `Classical.choice` | `Init/Prelude.lean:795` | Extract an element of an arbitrary nonempty type. |
| `propext` | `Init/Core.lean:1591` | Logically equivalent propositions are equal. |
| `Quot.sound` | `Init/Core.lean:1787` | Related representatives have equal quotient classes. |

The core source root is
`/Users/socrates/.elan/toolchains/leanprover--lean4---v4.29.1/src/lean/`.
The choice documentation at `Init/Prelude.lean:778–788` explains its global form
and its role in deriving excluded middle. The actual derivation is
`Classical.em` in `Init/Classical.lean:35–65` and uses choice, function
extensionality and propositional extensionality. `funext` itself is proved using
`Quot.sound` at `Init/Core.lean:2278–2287`.

An empty `#print axioms` report means the theorem does not depend on declared
axiom constants. It does not erase Lean's rules for types, universes, inductive
definitions, computation, or equality, or independently establish the kernel's
correctness. For a concrete example, proof irrelevance is built into conversion:
`Init/Core.lean:839–840` proves `proof_irrel` by `rfl`.

## Why the present analytic route retains more than finite computation

The signed chart kernel is defined using complex numbers at
`Drk/Papers/NoFreeParameters/KernelJetCarrier.lean:26–31`. Its import list at
lines 1–7 already includes derivatives, complex finite dimensionality and
topology. The first-derivative theorem is at lines 90–100.

In the pinned mathlib:

- `Mathlib/Data/Complex/Basic.lean:33–37` defines a complex number as two reals.
- `Mathlib/Data/Real/Basic.lean:33–37` defines real numbers through Cauchy
  completion.
- `Mathlib/Algebra/Order/CauSeq/Completion.lean:33–34` defines that completion
  as a quotient of Cauchy sequences.

The logical certificate completeness proof also explicitly invokes `classical`
at `Drk/Papers/Logicality/TraceFormulaDerivations.lean:156` and chooses a family
of child certificates at line 246. This identifies actual places to investigate;
it does not show that classical choice is mathematically necessary for every
possible reformulation. Merely deleting `noncomputable` or removing umbrella
imports cannot replace these constructions with constructive ones.

## A concrete smaller foundation target from this geometry

The affine CP² cubic kernel is exactly
`(1 + z₀ * conjugate(w₀) + z₁ * conjugate(w₁))³`. Its existing ten monomials and
weights are explicit data, not conjectures:

- `CompactCubicSections.lean:30,34`: exponent pairs
  `(0,0), (1,0), (2,0), (3,0), (0,1), (1,1), (2,1), (0,2), (1,2), (0,3)`.
- `CompactCubicSections.lean:42`: weights `1,3,3,1,3,6,3,3,3,1`.
- `CompactCubicSections.lean:142–149`: the current complex-valued expansion
  theorem `kernelSection_eq_synthesis`.

Here these file names refer to `Drk/Papers/NoFreeParameters/` in this copy.

The implemented `Concise/CompactCubicCore.lean` now represents finite bivariate
polynomials by repeated exponent pairs, multiplies the three-term polynomial
three times, and certifies exactly this ten-term table. All twelve theorems (ten public and two private helpers) have passed direct
Lean compilation and report empty axiom sets. Numeric
checks use kernel reduction; complete multiplicity preservation uses an
explicit inductive permutation proof. The initial generic permutation decider
introduced classical dependencies and was replaced after the axiom audit.
`make core` independently repeats compilation and the zero-axiom check without
Lake or Mathlib. The stronger `make foundation` check compiles all eleven constructive modules
directly with the pinned compiler in an isolated temporary import tree, without
Lake or a Mathlib search path. It enumerates every owned declaration, including
private/generated constants. All 549 declarations pass with empty axiom sets,
including 186 theorems: 12 in `CompactCubicCore`; 31 in `PolynomialSemanticsCore`; 48 in `CubicCheckerCore`; 31 in `ProductCertificateCore`; 30 in `IncidenceCertificateCore`; 8 in `IncidenceNegSubCore`; 7 in `IncidenceReciprocalCore`; 4 in `ProjectionCoefficientCore`; 6 in `PowerCertificateCore`; 5 in `OptionLeafCore`; 4 in `ProjectorCertificateCore`.

`IncidenceCertificateCore` checks full finite coefficient support for the exact
addition/multiplication ASTs. Its 156 declarations include a truth-based
semantic entry point, so an arbitrary inherited proof code need not decode
into a core proof tree. `IncidenceCoordinates` supplies the literal syntax
translation and complex signed-polynomial interpretation; the existing
`ProjectiveArithmetic` coordinate theorems now use these certificates. A
shared `ProjectiveConstruction` module prevents an import cycle and proves
incidence, scaling and validity independently of the certificate. Its carrier
is still complex coordinate space. `ComplexInterpretation` retains the existing
field-law interpretation without importing the upper kernel/state machinery.

`IncidenceNegSubCore` adds finite coefficient certificates for the literal
negation and subtraction constructions. Their generic meaning remains a
balanced signed-polynomial identity in an explicitly supplied algebraic
interpretation. `IncidenceNegSubCoordinates` derives the complex coordinate
identities, and `SignedIncidenceSolution` places all four arithmetic claims in
one actual packet with its register sections and exact execution history.
This does not derive subtraction in every semiring or remove the complex field.

`IncidenceReciprocalCore` adds the literal reciprocal/division coefficient
claims, and `FieldIncidenceSolution` combines all six arithmetic claims in one
native packet. Arbitrary accepted codes entail actual carried constructions
and their correct finite-domain guards along the exact original history.
The inherited native register is still Nat-valued; complex semantic inputs
and its type-theoretic checking foundation remain external.

`ProjectionCoefficientCore` certifies two finite reductions of the cleared
projection-norm expansion. `ProjectionCoefficientSemantics` independently
derives that expansion from the signed pairing and consumes supplied formula
truth. `ProjectionSolution` connects arbitrary accepted codes to projection
claims, actual carried quadrance/spread, packet history and event covariance.
The geometric vector parameters, sesquilinearity and complex-field laws remain
external semantic inputs; only the finite coefficient reductions are encoded.

`CompactAngularDistance` and `CompactAngularTopology` construct a metric on
actual projective rays and prove its natural quotient topology.
`CompactDistance` proves the locally normalized compact polar-line formula,
including an attained actual metric infimum, and the signed residual/Gram
clauses. This uses real/complex analysis and the audited axioms. The undoubled
normalization is explicit; equality with the separate Riemannian tensor or
doubled radial convention is not asserted.

`PowerCertificateCore` is the ninth independent foundation module. It checks
only the finite unit-and-multiplication coefficient plan for each external
natural exponent. Its semantics and solution modules connect any accepted code
to the actual nested incidence construction, valid carried output, stored
sections and exact original history. Nat induction and the scalar/module
interpretation remain external; no whole geometric or universal-power internal
certificate is claimed.

`HyperbolicPositiveCone`, `HyperbolicArcosh` and `HyperbolicTriangle` derive the
actual geometric overlap bound and triangle inequality. `HyperbolicMetric`
constructs a metric only on positive projective rays. `HyperbolicBallEstimate`
and `HyperbolicTopology` prove global ball-chart homeomorphisms and equality of
independent positive-vector quotient, ambient projective-subspace and metric
topologies. `SignedMetricReadout` gives both full complex affine readouts with
exact local scales, completing CDI300–310. No distance law or topology equality
is assumed. Independent Riemannian path-length identification and whole internal
certification remain separate; the field and analytic substrate is retained.

`CompatibleCertificate` similarly connects native finite proof trees to the
actual carried meet/join operations. Its completeness theorem concerns the
generated code for finite expressions in one compatible frame. The native
language has no general subspace sort, and the formula's negative polarity is
not a construction of geometric complement.

The full report's `core_theorem_count` uses public name prefixes, which may
include generated downstream declarations and exclude private core names.
The independent foundation report instead uses exact module ownership. The
eleven core modules' owned declarations, names, kinds, source hashes and empty
axiom sets are reconciled against the main audit separately.

`PolynomialSemanticsCore` proves polynomial evaluation and multiplication laws
for an explicit commutative algebraic interpretation. Its generic statements
retain the interpretation's operation laws as hypotheses. Its natural-number
instance supplies these laws constructively. An otherwise unused generated
structure-injectivity theorem introduced `propext`; generation of injectivity
theorems is disabled specifically for that structure. The actual interpretation
proofs remain checked. A library associativity proof with a `propext` dependency
was also replaced by an inductive natural-number proof.

`KernelFromCore` supplies the concrete complex interpretation and proves the
compact cubic and noncompact inverse-cubic identities. `CubicBridge` separately
connects the same computed data to the historical complex expansion. Their
verification belongs to the full audit. The corresponding sign-reflected numerator is the denominator
polynomial of the CH² inverse-cubic formula. This is the algebraic coefficient
content of the actual signed kernels, not an unrelated arithmetic example.

Such a certificate does **not** by itself construct complex analysis, reciprocal
values on their domains, the CP² quotient manifold, or the full solution's
existence and uniqueness. It must retain a separately proved interpretation
bridge to the current complex-valued kernels. That bridge can initially carry
the present axioms while the finite certificate remains independently usable.

`CubicCertificate` constructs a certificate in the inherited arithmetic
checker without appealing to semantic completeness or assuming the desired
truth. It checks every coefficient in the finite bounding square; proved support
bounds extend the formula's semantics to every exponent. The rejected claim
that the mixed coefficient is five provides a negative checker regression.
The certificate is a symbolic natural-number encoding; this does not establish
efficient numerical execution of its entire code.

`CubicSolution` then uses that checker's soundness to recover the polynomial
permutation and interpret it in the actual complex algebra. Its two kernel
entailments are dependency-audited to require the soundness route and exclude
the independent expansion proofs. The existence of the reproductive model is
separately proved by the inherited geometric construction. The finite formula
is an internal proof member; its interpretation into complex geometry is an
external Lean theorem. Neither this pipeline nor the new signed-cycle proofs
have yet removed the full development's classical/quotient dependencies.

The inherited checker definitions themselves carry declared axioms, before
their soundness proofs are considered. Reproving soundness alone therefore
cannot make a theorem mentioning that unchanged checker have an empty axiom
set. Their current reports are saved in
`verification/inherited-checker-axioms.json`. Compiled dependency inspection
located implementation-level causes: the generated sparse match helper for
`checkClosed` reaches `propext` through natural-number bitwise infrastructure;
the mutual-recursion termination proofs of `inferTraceProof` and
`encodeTraceProof` reach all three standard axioms; decoder termination proofs
also use extensionality and classical natural-number pairing lemmas. These
paths are properties of the existing implementation, not proofs that finite
checking mathematically requires those axioms.

Integrated constructive modules now remove those dependencies from five executable
replacements on the same inherited syntax: closed equality/inequality,
`AProof` inference, `NProof` inference and `NProof` tree acceptance. The
9-declaration `OptionLeafCore` imports only Init and has empty axiom sets.
`ConstructiveTreeChecker` covers all eight `AProof` and seven `NProof` constructors;
all five executable roots have empty axiom sets, and universal compatibility
theorems prove exact inference and acceptance for arbitrary existing trees.
Of its 61 owned declarations, 56 have empty sets; the five compatibility proofs
retain `propext` and/or `Quot.sound`. The bridge still imports the inherited
Drk/Mathlib modules. Its Option leaf is included in the independent core count;
the two full-syntax checker modules belong to the full main audit.
Evidence and the independent scope review are preserved in
`verification/integration-constructive-checkers.json`.

`ConstructiveTraceChecker` now covers the complete inherited `TraceProof`
trees and their nested child lists using explicit structural recursion. All
three executable roots (`infer`, `checkChildren`, `check`) have empty axiom
sets. Universal Option-result and Boolean equalities preserve acceptance and
rejection for every old tree and every child list, including arbitrary starting
numerals. Of its 24 owned declarations, 20 have empty axiom sets; the four
compatibility theorems retain all three standard axioms through the old
implementation. Strict compilation and executed positive/negative examples
passed. This module still imports Drk/Mathlib and is included in the main
audit. The tree layer contributes eleven empty-axiom executable roots and nine
universal compatibility routes to the combined checker audit. Evidence
is preserved in `verification/integration-constructive-checkers.json`.

The six integrated `ConstructiveCodecs` modules preserve complete term, equation,
formula, arithmetic-proof, quantified-proof and mutual Trace/list decoding for
every natural input. Structural fuel has a separately adequate budget at each
syntax layer. All binders, references and unsuccessful proof syntax are retained.
The raw checker proves Boolean equality for every proof/formula code pair.
The fourteen decoder/checker executable roots have empty axiom sets; fifteen universal
equivalence routes are audited separately. All 114 owned declarations, including
76 theorems, are audited; 68 have empty axiom sets. Equivalence proofs and full
module imports still retain the documented standard axioms and Mathlib.

Actual `SolutionMembership.ProofMember` now calls the new numeric checker, and
`ConstructiveStoredFormula` decodes the formula stored in the same actual
section. Unconditional equivalences preserve the entire state, valuation,
formula view, admission, reproduction and truth conditions. A separate audit
checks all three definition routes exclude the inherited decoding/checking
implementations, and checks five compatibility routes. Full geometric membership
is not claimed to have an empty axiom set. The integrated structural Trace/list
encoders now supply actual certificate witnesses. The direct numeric soundness layer now has empty declared-axiom closures.
Full encoding inverses now have empty declared-axiom closures. Legacy
compatibility, axioms retained by direct supported completeness, and external
scalar foundations remain further obligations. Evidence is
preserved in `verification/integration-constructive-codecs.json` and
`verification/integration-membership.json`.

`CubicCheckerCore` isolates a smaller closed-arithmetic checker using only
literal/addition terms, equality/conjunction formulas and structural proof
trees. It computes accepted conclusions, proves checker soundness, constructs
the cubic certificate and proves its all-exponent semantics. Its own support
test avoids the extensional proof dependencies of the library membership
decider. It does not claim to decide the inherited checker's full language.

`CubicCheckerBridge` proves a faithful embedding into the unchanged inherited
syntax: term values, formula meanings and inferred conclusions are preserved,
and acceptance is equivalent for every translated certificate/formula pair.
The concrete translated certificate supplies solution membership and the
actual signed kernel identities. Those bridge theorems retain the inherited
axioms; the direct foundation audit checks the independent fragment separately.

A realistic reduction order is: finite polynomial and matrix computation;
effective certificate construction instead of existential choice; pointwise
relations instead of equalities between whole functions; then constructive
scalar completion and analysis if the full analytic claims are still required.
Every layer should have its own axiom audit. The target for the core layer is
an empty declared-axiom list, with its remaining type-theoretic foundation stated.

Finally, axiom minimization does not turn the unchanged internal checker into
a complete checker of arbitrary truth. `Concise.FoundationBoundary` records
the existing true closed formula without a certificate in that checker. A
foundational redesign must state its proposition language and proof rules
explicitly and prove what those rules establish.

## Exhaustive declaration and axiom auditing

`verification/prototype-CH2MemoAxioms.lean` mirrors the pinned compiler's
`collectAxioms` declaration cases, builds their dependency graph once, and
computes axiom reachability without pruning cycles. On the 1,289-declaration
checkpoint, its complete results matched every official owned-declaration
axiom set and all 785 public theorem reports. Sixteen direct comparisons also
cover each relevant declaration kind, private constants and a missing name.
The exact input/report hashes are retained in
`verification/prototype-CH2MemoAxioms-comparison.json`.

The integrated helper, `scripts/verification/ExportConciseDependencies.lean`,
now uses that exact policy for the module-owned declaration audit. The separate
public-theorem pass still invokes Lean's built-in `#print axioms` exhaustively;
every public result is compared with the memoized result. Every run also
compares sixteen built-in samples covering all collector cases and a private
declaration. A version/commit guard pins the policy to Lean 4.29.1, and source
hash guards reject changes during verification. Definitions, private/generated
declarations and unreferenced owned declarations remain in scope.

The original prototype's internal phase timings were unreliable and do not
establish a speedup. The integrated audit records elapsed subprocess time for
the complete exporter, including metadata export and the seven unchanged
built-in inherited-checker queries. That is a broader workload than the
prototype, so their elapsed observations are not a like-for-like comparison.

`ProjectorCertificateCore` adds the exact four-factor reordering certificate
used in the signed 3-by-3 rank-one multiplication. Its eight owned declarations
(four theorems) independently compile with no Mathlib and empty axiom sets.
Generic accepted-code and same-packet membership entailments recover the actual
matrix identities without the old multiplication/idempotence shortcuts. The
full matrix propositions remain externally interpreted.

`ConstructiveTraceEncoder` covers every Trace proof tree and every child list,
including inference-invalid trees and arbitrary child lists. Both executable encoders have
empty axiom sets. Of 19 owned declarations, 17 have empty sets; the two universal
old-code equality bridges retain the standard three axioms. Together with the
checker layers, the audit now enforces 27 empty-axiom executable roots and 26
universal equivalence routes.

Actual witness computation has a separate audit: ten certificate-code definitions
have empty axiom sets and exclude the legacy Trace/list encoders and listed
checking/semantic shortcuts. Ten exact-bridge routes and seven consumer routes
preserve the old formulas, code values and full membership conditions. All 114
existing source-declared public types are unchanged. A finite-index numeral
previously introduced `propext` through its `NeZero` instance; explicit bounded
constructors remove it, with definitional equalities proving the complete old
formula and proof-tree syntax. At that checkpoint the full soundness/completeness proofs, lower
syntax, Nat and kernel foundations remained. The newer direct soundness audit
below reduces that proof dependency; completeness, Nat and kernel foundations remain. Evidence is in
`verification/integration-constructive-encoders.json` and
`verification/integration-witness.json`.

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

All 1,823 recorded nonmetadata original files and all 461 copied Drk records
match their hashes. The seven recorded `.DS_Store` files are checked and
reported separately. The raw original snapshot has recorded Finder metadata drift at `papers/no-free-parameters/.DS_Store`.
The historical snapshot hashes and original files were not rewritten.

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
