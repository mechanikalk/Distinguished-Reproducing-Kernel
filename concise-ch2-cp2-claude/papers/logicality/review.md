# Logicality: full-datum audit and repair

Repair begun October 27; current status updated October 28, 2026. The active
module is a view of the **complete existing reproductive construction**, using
the current working-tree Lean proofs. The previous weak API and its toy models
have been removed. Logicality remains a separate import and has no growth condition.

The source baseline is the June 15 published [PDF](pdf/logicality.pdf), together
with the author's removal of input-to-output growth in the separate
[working revision](revisions/2026-10-26-no-growth/main.tex). Neither manuscript
was edited in this repair. Published locators in the [ledger](claims.md) refer
to the original PDF. The repair checked the local manuscript and Lean sources;
it does not claim a new PDF rendering or publication verification.

## What failed

The earlier formalization replaced simultaneous reproductive requirements with
`Data` fields allowing an independently supplied basis, action, carriage relation
and admission predicate. `StructuralSolution.generated` related that chosen set
to an image; it did not restore the omitted construction. Identity-action and
singleton-domain examples could then satisfy the weaker statements by definition.
The assistant incorrectly transferred those results to claims about the full
datum, including domain selection, Gödel witnesses and consistency.

Lean checked the propositions it was given. It did not establish that the
propositions represented the paper. The failure was in specification fidelity
and inference scope: existing suppliers were not traced before declaring an
obligation open, the full premise was weakened before testing examples, and
successful compilation was treated as evidence of source correspondence.
Stationarity itself was never the defect; growth has been removed.

The prior documentation-only correction was insufficient. This repair removes
the offending constructors, their callers, their checks, and their compiled
artifacts. The old material is retained only in a checksummed
[superseded archive](verification/pre-full-datum-repair-manifest.json). Its proofs
are not imported or cited as current Logicality evidence.

## The complete premise now used

`Datum` has exactly two fields: the existing construction's compactness sign and
section-index type. State, kernel, evaluator, action and successor all come from
that construction. There is no public constructor accepting an independent
basis, action, admission set, carriage relation, valuation or rule relation.

`Output` is definitionally the existing
`ReproductiveSpecificationSymmetry.Specification`, with all of its clauses:

- The input carries the same internal kernel and satisfies the existing frame
  conditions.
- The companion satisfies the orthogonality and determinant equations; the
  return uses its computed tangent generator.
- The returned kernel is the input kernel evaluated under that generator; the
  successor's internal kernel is that very returned kernel.
- The phase and direction obey the specified update.
- Every indexed content section is evaluated by the same generator, for **every**
  finite expansion of that section. No component or presentation is discarded.

`Admissible s` is existence of such a whole output. `Event s t` is this full
relation with the returned kernel equal to the datum's basis. The existing proofs
then identify admission with carriage, actual prior production, and continued
reproduction. Exact return and renewed admission are derived from the full
specification. They are not independent fields asserted by a model author.

| Obligation | Current Logicality evidence | Existing supplier |
| --- | --- | --- |
| Same evaluated action on every input | `proposal_eq_evaluated`, `action_eq_evaluated` | `GeneratedConstructionIdentification.proposal_eq_actual` |
| Full output equals common evaluation limit on admitted inputs | `output_iff_evaluated_limit` | `presentations_eq`, `specification_iff_presentation_limit` |
| Same input carriage, exact returned kernel, renewed carriage | `admissible_iff_carriage`, `output_basis`, `output_admissible`, `admitted_internal_basis` | `Specification`, `exact_return_and_admission` |
| Nonempty domain selected by the same reproduction | `nonempty`, `admissible_iff_reproduces`, `admissible_iff_prior_event`, `admitted_image_eq` | `recursive_specification`, `glued_branch`, `RecursiveResponse.admitted_image_eq` |
| Unique complete output and history | `exists_unique_output`, `exists_unique_history`, `history_identification` | `output_unique`, `ConstructedUniqueness` |
| All content transported under allowed unitary changes | `output_transport`, `event_transport`, `orbit_transport`, `evaluated_presentations_transport` | `ReproductiveSpecificationSymmetry` |
| Existing dimension selection preserved | `DomainSelection.admission_iff_dimension_two`, `branch_iff_dimension_two`, `history_in_selected_family` | `ConstructedSelection` |
| No growth requirement | `four_returns` for every admitted state | `glued_orbit_eq_fixed`, `actual_four_successors` |

The dimension-selection statements retain the original unit-anchor and
same-generator trace certificates and their actual dimension-variable constructor.
The history bridge identifies the implemented full-state history with that very
family. No new lower-bound, growth or domain-selection premise is introduced.
This does not reopen the reproduction-based selection already proved.

## Disposition of every former module

| Former file | Repair |
| --- | --- |
| `Core` | Replaced independent `Data`/`setData`/`StructuralSolution` with the complete construction and its full output relation. |
| `DRKBridge` | Replaced arbitrary forward/reverse constructors with readouts of this same complete datum into existing DRK notation. |
| `Presentation` | Domain and rules now derive from the full relation. No independently chosen compatible rule set remains. |
| `ConstructedBridge` | Removed. Evaluated-action identity lives in `Core`; actual cyclic return lives in `History`. |
| `SpecifiedConstruction` | Removed. Its valid construction-specific content is integrated into the core, histories and symmetry, without passing through the weak API. |
| `DomainSelection` | Rewritten directly over current selection suppliers and connected to the same full history. |
| `RepresentativeTransport` | Removed arbitrary-equivalence transport. `Symmetry` uses the proved unitary transformation of all fields and presentations. |
| `Diagnostics` | Removed identity, empty-rule, arbitrary-domain and drifting-action examples. None establishes a counterexample to the full datum. |
| `ObjectLogic` | Removed the detached propositional calculus; fresh-atom unprovability does not interpret logical authority. |
| `SemanticBridge` | Removed the externally chosen valuation/domain bridge. It does not derive the paper's semantics from reproduction. |
| `WitnessDiagnostics` | Removed payload and status-certificate identity models and the alleged consistency counterexample. |

[The declaration audit](verification/full-datum-audit.json) inventories every
former source declaration and all 82 formerly audited theorem names, records
its disposition, and maps every current declaration to its role and suppliers.

## Corrected consequences and remaining paper obligations

For this complete constructed solution, `Admissible s ↔ Reproduces s`. Therefore
`Admissible s ∧ ¬Reproduces s` is impossible. The module no longer manufactures
such a witness by weakening the solution premise. Admission failure is equivalent
to failure to reproduce. Not having a proof of admission is still not a proof
of admission failure.

Rules are precisely whole-state events, with both forward continuation and
predecessors. Derivation endpoints reproduce even for zero steps, provided the
starting state is admitted. Formal closure from all admitted states equals that
domain. Whole-state output uniqueness retains every content component; it says
nothing against structured or collection-valued content. The old branching and
empty-rule examples are not objections to the paper.

Unitary covariance transforms both kernel fields, the frame and every section.
The returned representative is still exactly the same selected kernel. Arbitrary
rescaling and quotient equality are not silently substituted for exactness.

The module establishes a concrete reproductive realization and its connection to
the existing selection proofs. It now also derives native additive and numeral
arithmetic, reversible syntax/proof codes, native truth, effective checking and
numerical substitution, with faithful full-state/event representations. These
are limited fragments, detailed in [internal-authority.md](internal-authority.md).
Native register execution, numeral quantifiers and uniform recursive arithmetic
graphs for the complete equational checker and term/equation substitution are
now proved. The specified seven-rule `NProof` calculus also has proved soundness,
an exact arithmetic checker graph and a closed true sentence with neither it nor
its negation certifiable. Its actual stored code/truth/unprovability has full
events, histories and four-return. The explicit `TraceProof` extension now
derives exact numeral instances of that original checker graph, with coded
certificates and full reproductive packets. The unchanged extension now also represents its own checker, has coded
derivations of its own checker instances, and carries its own closed semantic
Gödel witness. Required internal derivability and diagonal proofs, recursive native algorithm
execution, identification with the paper's intended theory, internal authority
and the paradox/physical-authority consequences remain open correspondence
obligations.
No fresh propositional atom, assumed semantic model or attached status certificate
is accepted as a replacement. Their next steps are specified in [lean.md](lean.md).

## Validation and future acceptance

The independent entry point imports 48 modules and is not imported by `Drk`,
the DRK umbrella or the FPL umbrella. Its 839 explicit declarations include
599 theorems, all with registered axiom audits. Lean regression checks enforce
the two-field constructor, absence of removed weak APIs, definitional equality with the full
specification, and existence of an actual four-return cycle for both signs.
[Verification](verification.json) records build results, dependency hashes,
import boundaries, stale-artifact removal and the required repository checks.

A future extension must identify the source premise and existing supplier before
introducing an abstraction. A new representation requires a proved bridge to
this same whole output and its recursive history. An example only bears on the
full datum after that premise is established. Kernel checking and this source-
correspondence audit are separate requirements; neither substitutes for the other.

## Historical admission-reflection stage (2026-10-27)

[AdmissionReflection](../../Drk/Papers/Logicality/AdmissionReflection.lean) derives
admission of the input from admission of its actual successor, using the calculated
cubic norm relation, recovered unitary frame, and inverse kernel return. This
holds for every candidate and extends to every finite actual orbit.
[WitnessEvaluation](../../Drk/Papers/Logicality/WitnessEvaluation.lean) proves the
exact whole-witness/evaluator criterion, internal-basis preservation and history
identification. No new action, domain, semantic valuation or status field is used.

These 19 additions do not interpret arithmetic or prove the paper's Gödel
conclusions. The [obligation report](internal-authority.md) records exactly what
remains. In particular, an assumed source-admission premise has not been hidden
inside the no-admission-promotion result, and a stronger formal theory has not
been identified with a different kernel without proof.

## Historical native interpretation stage (2026-10-27)

The four native-fragment modules added 40 theorems. Syntax is interpreted by the
actual carried section operations. Normalization adequacy ranges over every
admitted native state; completeness uses full admitted reproductive separating
states. No external atom valuation is an input. The representation retains the
entire original state and recoverable syntax, computes both meanings and their
residual, and commutes with the actual successor and full specified event.
Substitution is effective on codes and corresponds to a proved native section
replacement that preserves admission and commutes with the full successor.

The code-level checker certifies universal additive identities. The proof does
not identify the reproductive action with execution of the decoder/checker, or
identify this fragment with arithmetic. Internal execution, arithmetic
representability and diagonalization were the next obligations at that stage;
their current status is tracked in the [obligation report](internal-authority.md).
No new logical axiom or growth premise
is added, and the existing domain-selection proofs remain suppliers.

## Historical numeral-arithmetic stage (2026-10-27)

Four further modules added 62 theorems. Native numerals are multiples of the origin
kernel section; native addition, origin evaluation and scalar action give a
faithful numeral arithmetic. Arithmetic references read constant components;
this does not weaken the earlier full-section meaning or discard other state
content. Explicit proof rules are checked and proved sound in that native
interpretation. Coding and numerical substitution transform both equations and
proofs, with no assigned status certificate.

The whole equation/proof representation is injective and preserves the original
full admission and event relation. Accepted raw codes produce a specified
reproductive witness with a proved zero truth residual; the result extends to
actual histories and coordinated numerical self-instances. The source audit
records every supplier. None of these results identifies code-level checking
with native execution, or self-numeral substitution with the logical diagonal
lemma. Quantified arithmetic and representability of the numerical proof and
substitution relations were the next dependencies at that stage.


## Historical native execution and arithmetic graph stage (2026-10-27)

Four more modules added 47 theorems without changing any prior Lean supplier.
The native register interpreter computes with the existing section operations,
preserves every source section and exact admission, and commutes with the full
specified successor/event. Its numerical simulation is proved as complete-state
equality. Closed-checker acceptance is equivalent to computed native register
equality with closed syntax. This does not identify a register write with a
reproductive step or establish recursive decoder/checker execution.

The native numeral quantifier range is generated from zero and the actual kernel
origin section; it is not an extra admission condition. Arithmetic formulas expand
pairing, quotient/remainder, numerical proof-code instantiation, substitution
leaves and the actual reflexivity checker clause using only native equality,
arithmetic, connectives and quantifiers. Formula meaning is defined directly on
native sections; numerical correspondence is proved. No arbitrary truth model,
checker atom or new semantic premise is supplied.

The exact reflexivity theorem characterizes raw checker acceptance for tag zero,
including wrong-conclusion rejection. At that stage recursive proof/substitution trace formulas,
an internal quantified proof calculus and its representation theorems, the logical
diagonal witness and authority claims remained open. That stage covered
319 declarations and 216 theorems in 20 independent modules; these counts do not
count paper obligations.


## Historical uniform recursive trace stage (2026-10-27)

Six modules extended the existing 216-theorem baseline with derived finite beta
sequence coding and fixed arithmetic graph formulas for closed evaluation,
general term/equation substitution, numerical substitution and the complete
existing recursive checker. Soundness and completeness are proved on raw codes.
Failure has its own zero code; a used proof row must contain a positive
conclusion code, and child proof codes strictly decrease. The original eight
rules, syntactic transitivity condition and actual substitution operation remain
exact targets. Finite-table existence is proved using the existing pinned
mathlib beta coding theorem rather than assumed.

The native bridges retain the full source state and complete reproductive event.
No semantic-model field, oracle formula atom, natural-valuedness admission filter,
new axiom, package, or growth premise is added. Prior Lean suppliers and checks
are preserved. That recursive-trace stage had 460 declarations and 313 theorems
in 26 independent modules. At that stage formula coding/substitution under
binders, internal quantified proof rules and their strength/representation proofs,
recursive native algorithm execution, and the logical diagonal/authority witnesses
remained open. The graph correspondence closes a specific representation construction;
it does not close those remaining paper obligations.


## Historical quantified formula and proposal review (2026-10-27)

The [submitted completion proposal](proposal-review.md) has been reviewed against
the current verified tree. Its atomic-only proof wrapper rejects quantified
conclusions by syntax tag and does not close the intended Gödel or authority
obligations. The exact supplied script also fails direct Lean checking; the
original source, log and successful narrowly scoped diagnostic are archived.

Four added modules retained and repaired the useful constructions: reversible
quantified syntax coding, numeral binding, represented code graphs and native
semantic diagonalization. Free-register analysis proves the closed-sentence
version for single-input targets. Actual formula/valuation storage retains every
source section and derives truth from the stored code and native interpretation.
Full admission, event, history and four-return bridges remain the original
reproductive ones. No substitute quantified checker or truth/status bit is added.

That formula stage had 535 declarations and 373 theorems in 30 independent
modules, with prior Lean suppliers unchanged. Internal quantified proof rules,
representation/strength and internal diagonal proofs, native recursive algorithm
execution, and the whole Gödel status witness were still open. The semantic
diagonal construction was proved and no longer missing syntax infrastructure.

## Historical quantified calculus and stored status (2026-10-28)

Five further modules added 69 theorems, giving that stage's total of 640 explicit
declarations and 442 theorems in 35 independent modules. `NProof` supplies seven
explicit, sound rules, including numeral-witness introduction for arbitrary
quantified bodies and universal generalization of theorems with no open
assumptions. Formula substitution respects binder shadowing. A fixed arithmetic
formula is proved equivalent to the complete checker on every raw code pair.

The closed diagonal sentence is true and neither it nor its negation has an
accepted certificate. Unprovability uses proved soundness and the exact diagonal
equivalence; it does not use syntax-tag exclusion. The checker accepts the exact
existential/conjunction wrapper used by the diagonal construction in a positive
regression. No assumed consistency, arithmetic completeness or induction premise
is added to obtain this result for the specified calculus.

The formula packet retains every original source section, the actual sentence
code and every valuation section. Its native truth and unprovability are derived
readouts, preserved across the original full events, histories and four-return
orbit for every admitted source in the existing Nat-indexed arithmetic datum,
for both compactness signs. No-promotion and distinct-returned-basis
exclusion are properties of this evaluator. They do not establish that an arithmetic
authority assertion is underivable or show that a semantic theory extension changes
the reproduced kernel.

The [quantified review](quantified-incompleteness.md) records the exact calculus
and correspondence boundaries. Identification with the intended theory, required
internal representation/strength and diagonal proofs, recursive native checker
execution, and the paper's authority and basis-change claims remain open. The
specified calculus, semantic incompleteness result and actual stored status
witness are established and are no longer listed as missing.

## Historical checked internal graph instances (2026-10-28)

Five modules add 54 theorems for the explicit finite-verification extension
`TraceProof`. Its rules check closed negative comparisons with their actual
binder indices and all `B + 1` exact numeral rows of a bounded table. The
executable checker does not consult semantic truth. A syntactic fragment
recognizer, its substitution invariance, and completeness for true closed
formulas in that fragment are proved. Kernel computation verifies that the
actual expanded original checker graph belongs to this fragment.

`checkerInstance_codedTrace_iff` establishes an exact equivalence between the
original `checkNProof` accepting and existence of a coded `TraceProof` of its
closed graph instance. This is an actual accepted finite certificate, with
reversible recursive coding. The completeness proof uses metatheoretic witness
selection; it does not extract a proof-search program. The original `NProof`,
its codes and its checker-specific Gödel sentence are unchanged.

The certificate packet retains the actual sentence and certificate codes, every
valuation entry and every original source section. Its truth, complete events,
histories and four-return are derived from the existing full specification, for
every originally admitted source and both signs. No additional admission filter,
semantic axiom, growth requirement or external model is supplied.

The [blueprint review](internal-representation-review.md) distinguishes these
results from representation of the extension's own checker, its internal
derivability conditions and diagonal equivalence, Gödel II, intended-theory
identification and native algorithm execution. Those were the remaining obligations
at that stage; the next section records the own-checker construction. In particular,
the old checker's unprovability theorem is not transferred to the new calculus.


## Own-checker representation and reproductive satisfaction (2026-10-28)

Eight modules add 103 theorems while preserving every prior mathematical
supplier and checker code. The actual `TraceProof` checker now has a uniform
arithmetic graph on all raw code pairs. Its bounded clause reconstructs the
actual encoded list and verifies every exact substituted row, including length
and endpoints. Exact retained-binder syntax codes are represented arithmetically.
The graph's free registers and membership in the supported trace fragment are
checked by kernel computation.

`traceCheckerInstance_coded_iff` proves same-checker instance representation,
using the earlier proved finite-derivation theorem. Certificate existence is
proved; extracted total proof search remains separate. A fresh diagonal sentence
for that same unchanged checker is true and neither it nor its negation is
certifiable, using actual graph equivalence and soundness. Its whole stored
witness has the original complete reproductive events and four-return cycle.
The old checker's unprovability result is not reused for the changed target.

The kernel criterion is preserved and reflected throughout actual valid-frame
orbits, including for wrong-kernel sources. Event-certified native/stored
satisfaction is characterized by original admission and truth; the full source,
actual syntax/certificate and all valuation entries are retained. This does not
arithmetize source admission or prove internal self-authority.

The [new proposal review](self-representation-review.md) identifies the precise
remaining internal diagonal, derivability, Gödel II, intended-theory, native
execution, source-authority and semantic basis-change obligations. The new
results do not claim that `TraceProof` proves the old Gödel sentence, that all
native truth is decided, or that a classical equality test is executable.
