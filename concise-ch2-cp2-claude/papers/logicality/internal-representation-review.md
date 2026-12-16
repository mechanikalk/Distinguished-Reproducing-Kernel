# Internal representation blueprint review

This report records the preceding 40-module, 496-theorem stage. The later
own-checker graph, instance self-representation and new diagonal witness are
reviewed in [self-representation-review.md](self-representation-review.md).
The original checker and all results described here remain unchanged.

The [2026-10-28 blueprint](verification/proposals/2026-10-28-internal-representation-blueprint.txt)
correctly identifies a gap between the existing arithmetic interpretation of
`checkNProof` and a checked derivation of that arithmetic formula. Its proposed
finite verification rules provide a constructive direction. The claims about
Gödel II, self-authority and effective native execution require additional
proofs beyond those rules.

This review uses the current seven-rule `NProof`, its exact uniform checker
graph, and the complete reproductive `Datum`. The implemented construction is
a separately named, sound `TraceProof` extension. Existing proof codes, checker
results and the Gödel sentence referring to `checkNProof` remain distinct from
any future checker for that extension. No growth condition or new admission
premise is introduced.

## Finite verification and exact syntax

`NProof` has equality and closed-disequality leaves, conjunction and disjunction
introduction, existential introduction, and universal generalization of a
theorem without open assumptions. It has no rule that combines proofs of all
finitely many numeral instances into the bounded-table formula used by the
recursive graphs. Its universal rule concludes `¬ ∃ i, ¬ body`, whereas the
table condition has the exact form `¬ ∃ i, (¬ (bound < i) ∧ ¬ row)`.
This is a specific calculus-closure obligation, not a failure of reproduction
or a counterexample to the paper's intended theory.

Closed negative comparisons and finite bounded verification can be added with
proved soundness. The chosen bounded certificate supplies exactly `B + 1` child
proofs, each checked against the exact row instance at its list index. Bound zero
therefore requires a proof of row zero, and a larger bound cannot omit or reorder
its rows. This realizes finite case exhaustion without an assumed induction
schema or a rule accepting an arbitrary semantic truth proof as a certificate.

The exact syntax matters. `lessFormula a b` chooses its existential register
from `max (referenceBound a) (referenceBound b)`. Numeral substitution retains
existing binder names. Substituting register 7 in
`lessFormula (.ref 7) (.lit 2)` therefore retains binder 8, while rebuilding the
comparison from two closed terms chooses binder 0. Their meanings agree, but
their formula codes differ. The same issue occurs inside pairing, beta lookup
and bounded-table expansions.

`TraceProof` consequently checks the original expanded formula with explicit
binder indices. A metatheoretic semantic equivalence is not an existing
`NProof` inference. `closedNotLess` checks closed terms using the retained
comparison binder; `bounded` checks a closed bound, distinct comparison and row
binders, and every exact numeral-substituted row. The fragment recognizer also
checks the bound's freshness. No rule silently replaces the submitted formula
by an alpha-equivalent or semantically equivalent one.

## What the representation theorem establishes

`checkerInstance_codedTrace_iff` proves that a finite, accepted, naturally coded
`TraceProof` exists for

```lean
bindNumeral 0 pCode
  (bindNumeral 1 fCode uniformNProofTraceFormula)
```

exactly when the existing `checkNProof pCode fCode` accepts. The proof supplies
actual finite witnesses and recursively checked subcertificates for
the expanded formulas: closed calculations, comparison branches, beta entries,
bounded rows, and the nested arithmetic/substitution trace calls. The final
wrappers retain that exact syntax. `TraceProofCoding.lean` supplies effective
recursive proof/list coding, decoder roundtrips and the raw-code checker
`checkTraceProofCode`. The witness is an actual code accepted by that checker.

`BoundedProofChecking.lean` proves checker soundness and the embedding of existing
`NProof` derivations. `TraceScope.lean` supplies the substitution/scope facts.
`TraceFormulaDerivations.lean` proves that every true, closed formula in its
syntactically recognized fragment has a checked finite derivation. The actual
expanded old-checker graph is recognized by kernel computation, without a
formula-specific whitelist. `InternalRepresentation.lean` instantiates that
completeness result and proves the converse using the extension's soundness.

The completeness theorem uses existential and finite witness selection in
Lean's metatheory. The verifier and coding are executable; the theorem does not
provide an extracted total proof-search program. Truth is a premise of this
metatheorem, never a branch or semantic atom in the executable checker.

`traceCertificatePacket` stores the formula code at register 0, the actual
certificate code at register 1, and every original valuation entry `ρ j` at
register `j + 2`. Every original source section is recoverable. The existing
`StoredFormulaHolds` readout sees the augmented valuation `(qCode, ρ 0, ρ 1, …)`;
this is not asserted to be the original `ρ` for arbitrary open formulas.
`checkerInstance` is closed, and an arbitrary checked formula is true at every
valuation by proved soundness. These facts justify the stated packet truth
results. Reproductive conclusions quantify over every admitted source state in
the existing arithmetic datum, with the original admission premise and both
compactness signs. The actual certificate, formula and valuation sections are
retained throughout the history and four-return cycle.

This establishes derivability of instances of the **old checker graph in the
new extension**. It does not establish representation of the new extension's
own checker, general Σ₁ completeness, or the Hilbert–Bernays–Löb derivability
conditions. Those require their own syntax, coding, checker-graph and internal
derivation proofs. A certificate constructor that merely imports an unchecked
truth or checker-status assertion would not close this obligation.

## Gödel II and sound extensions

The blueprint's proposed short Gödel II argument is not available in the current
calculus. `NProof` has no modus ponens or general propositional elimination, and
the existing diagonal equivalence is proved in Lean's metatheory, not as an
accepted formula of `NProof`. Instance representation alone also does not give
internal provability distribution or positive introspection. These are named
proof obligations here, not assumptions installed to obtain the conclusion.

Even the proposed reduction from reflection at the Gödel sentence to that
sentence requires internal propositional reasoning and an internally derived
fixed-point equivalence for the same proof system. The longer consistency claim
needs a proved connection from the chosen consistency formula to those internal
derivations. A constructor-shape rejection of a consistency or reflection
formula would describe a checker limitation, not establish Gödel II or the
paper's internal-authority claim.

A finite axiom extension can be defined and proved sound when every included
axiom has a proved interpretation. Open axioms require validity at every
valuation; validity at one valuation suffices only after a suitable closedness
argument. Adding the existing true Gödel sentence is compatible with soundness.
The resulting extension requires its own effective axiom checks, uniform proof
graph and diagonal sentence. The old unprovability theorem cannot be applied
to proofs in that changed calculus. A general conditional soundness theorem
also does not discharge the soundness of a particular supplied axiom set.

## Native execution and source authority

`nativeIfEq` as proposed compares `readOrigin f` and `readOrigin g`, which are
arbitrary complex numbers. A classical conditional on that equality can be
defined mathematically and shown to commute with section transport. This does
not supply an effective equality-test algorithm on the existing section carrier.
An executable branch needs an effective representation of the numeral registers,
implemented comparison operations and a proved simulation correspondence.

Likewise, a native table step must compute its output from previously computed
registers using implemented primitives. Writing
`naturalSection compact (nProofCheckingCode c)` would store the result of the
external recursive calculation. A trace existence theorem or a semantic row
formula does not itself implement decoding, branching or the nested substitution
and checker calls. Those algorithms need explicit dependency, termination and
simulation proofs. Commutation with `successor` proves compatibility with the
existing reproduction; it does not identify a register write with a reproductive
step.

The present formula interpretation also does not encode source admission.
For fixed `ρ` and `φ`, `nativeFormula_prepare` identifies
`NativeFormula (prepareRegisters s ρ) φ` with `numberFormula ρ φ` for every
original source state `s`. Thus that formula's truth is independent of the
source's carried kernel and frame. Connecting a formula about proof checking
to the admission of an arbitrary source requires an explicit source
representation and a proved bridge. Stored truth, unprovability and consistency
readouts do not supply that bridge by themselves.

## Kernel and admission scope

The existing `successor_admissible_iff` proves that the actual successor cannot
manufacture admission. From a distinct carried kernel one can infer initial
nonadmission and hence nonadmission along the full orbit. It does not follow
from that theorem alone that the carried kernel remains unequal to the selected
kernel at every step: nonadmission can also arise from the frame clauses. A
kernel-inequality transport result needs the appropriate valid-frame/unitarity
argument.

`evaluateWitness_specification_iff` already excludes a full specified output
for an unadmitted source under the maintained evaluator.
`distinct_basis_excludes_output` excludes a different returned basis under that
same full specification. `FixedMeasure.scale_eq_one_of_same_measure` concerns
nonzero scalar multiples reproducing under the same measure, and
`KernelReturnRigidity` concerns the stated matrix action on the selected chart
kernel. Neither identifies arbitrary semantic axiom addition with a kernel
change. The existing no-promotion results remain valid with their precise
scope; semantic basis-change claims remain separate obligations.

## Historical stage validation

The five-module implementation adds 70 explicit declarations and 54 theorems.
The independent Logicality entry has passed its full Lake build. All 496
Logicality theorem reports pass fresh compilation across 11 check targets,
including the 54 new reports and 46 regressions in
`checks/LogicalityRepresentationChecks.lean`. Repository integration passes
412 targets with 4,338 reports. The reports use only `propext`, `Classical.choice`
and `Quot.sound`. A compiled type/body audit checks 12 key roots and their 22,266
transitive dependencies, including actual premise binders and supplier paths.
The verification record tracks the checked sources and their hashes.
This review certifies neither an extracted proof-search program nor
self-representation of the extension. The extension's own arithmetic checker
graph, internal derivability conditions, Gödel II and the paper's authority
identification remain open. The archived blueprint is evidence, not an imported
Lean module.
