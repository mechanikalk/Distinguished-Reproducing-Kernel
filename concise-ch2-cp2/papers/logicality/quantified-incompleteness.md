# Quantified checker and semantic incompleteness

This report records the seven-rule stage. The later finite-verification extension
and its exact old-checker instance derivations are reviewed in
[internal-representation-review.md](internal-representation-review.md); the
original `NProof` and its checker-specific Gödel sentence remain unchanged.

The seven-rule `NProof` calculus now has an executable checker, proved numerical
and native soundness, reversible total proof coding, and one fixed arithmetic
formula representing successful checks on every raw proof/formula code. Its
closed diagonal sentence is true, has no accepted proof, and has no accepted
proof of its negation. This is a proved incompleteness result for this specified
calculus. It does not identify that calculus with an unspecified theory in the
published Logicality paper.

## Calculus and exact substitution

`QuantifiedProofChecking.lean` defines these rules:

| Rule | Accepted conclusion |
| --- | --- |
| `eq` | Equality inferred by the existing eight-rule `AProof` checker |
| `neqClosed` | Negated equality of closed terms whose computed values differ |
| `conj` | Conjunction of two inferred theorems |
| `disjLeft`, `disjRight` | Disjunction with an inferred theorem on either side |
| `existsIntro i n body p` | Existential body whose capture-aware numeral instance is exactly the conclusion of `p` |
| `allIntro i p` | Universal generalization, encoded as negated existential negation, of the theorem inferred by `p` |

There are no open assumptions in `NProof`. Consequently, universal generalization
is sound because the inferred premise holds at every valuation. The checker does
not claim to implement a full first-order sequent calculus, bounded induction,
or arithmetic completeness. Those properties are not premises of the proved
semantic incompleteness result.

The blueprint's proposed `boundedAllStep` was not a specified inference rule:
its premise/conclusion checks and bounded-case proof were missing. The current
calculus uses sound universal generalization, whose premise is a theorem valid
at every valuation. Bounded-case exhaustion and arithmetic completeness remain
separate proof obligations.

`substituteNFormula` stops at a binder for the substituted register and descends
under other binders. The replacement is a closed numeral, so it cannot capture
another register. Its semantic substitution lemma is proved by induction.
`NProof.bindNumeralIntro` is a derived rule, using reflexivity, conjunction and
existential introduction. In particular, `checked_substZero_example` proves
acceptance of the exact requested sentence
`substZeroFormula 7 (.equal (.ref 0) (.lit 7))`.

## Exact arithmetic representation

`FormulaSubstitutionTrace.lean` supplies the extra graph needed for arbitrary
quantified bodies. A beta table follows all five formula constructors, including
binder shadowing. Equality leaves invoke the existing equation-substitution
trace. The input code bounds table indices, not output-code sizes.

`UniformQuantifiedProofTrace.lean` uses zero for unused proof-table rows and
formula-code-plus-one for accepted conclusions. Every used proof premise has a
strictly smaller code. Arithmetic leaves invoke the existing complete arithmetic
checker trace; disequalities invoke closed evaluation; existential introduction
invokes the new formula-substitution trace. The theorem
`number_uniformNProofTraceFormula` proves both directions of equivalence with
`checkNProof` on all raw codes. All macros expand into the original five
`NFormula` constructors. There are no checker, truth or substitution atoms.

## Diagonal proof and stored witness

`GodelIncompleteness.lean` instantiates the existing diagonal construction with
`¬ ∃ proofCode, uniformNProofTraceFormula`. Free-register computation proves the
checker graph has exactly inputs 0 and 1, the unprovability target has only input
1, and the resulting sentence is closed. Both updates in the general diagonal
identity are retained until the checker-graph equivalence discharges them.

`godelNFormula_unprovable` uses only `checkNProof_sound_number` and
`number_godelNFormula_iff`: an accepted certificate makes the sentence true;
its diagonal equivalence then denies that certificate. No remainder test or
constructor exclusion is used. Truth follows from this unprovability and the
same equivalence. Soundness then excludes a certificate for the negation.
No new axiom, assumed consistency, or assumed diagonal/representation premise
is added. The supporting Lean proofs use only the repository's permitted
logical axioms, as checked separately by the axiom audit.

This sentence refers to this particular checker. Extending the calculus requires
extending its soundness and exact checker-graph proofs, then constructing the
corresponding new diagonal sentence. The short contradiction argument can be
reused, but it does not assert that the old sentence remains unprovable in every
sound extension.

`GodelAuthorityWitness.lean` reads unprovability from the actual stored numeral
code. It does not store an assigned status bit. For every admitted source state,
the complete packet retains the source, code, every valuation section, native
truth and unprovability across events and the four-return orbit. The same status
readouts are preserved and reflected for arbitrary admitted packet candidates.

The no-promotion theorems also cover unadmitted sources: neither the true,
unprovable sentence nor a genuinely checked formula changes the original
admission criterion. A different returned basis is excluded by the original
full output specification. These are exact properties of that evaluator, not
an internal assertion that the arithmetic calculus proves its own authority.

## Remaining paper-level correspondences

The new proofs do not establish recursive decoder/checker execution by the
reproductive successor, identify `NProof` with the paper's intended theory,
prove arithmetic representation or diagonalization *inside* `NProof`, supply
bounded induction or arithmetic completeness, or show that semantic theory
extension changes the reproduced kernel. Those claims require their own
constructions. The stored witness does establish the actual code/truth/proof
status carriage requested for this specified calculus.

## Verification and provenance

The request is preserved in
[the submitted blueprint](verification/proposals/2026-10-28-quantified-godel-blueprint.txt).
The implementation adds five modules: the four proposed modules plus the
capture-aware formula-substitution graph required by the general existential
rule. All 69 new theorems are registered in
`checks/LogicalityQuantifiedChecks.lean`, alongside 23 regressions covering every
rule, rejected invalid premises, nested binders, exact wrapper acceptance,
checker-graph acceptance/rejection, diagonal status and full-state carriage.
Current validation results and source hashes are recorded in
[quantified-interpretation.json](verification/quantified-interpretation.json).

An independent compiled-dependency audit covers 14 key substitution, checker,
diagonal and full-state results. It traverses 22,065 actual type/body dependencies,
including 1,028 project declarations, and finds only `Classical.choice`,
`Quot.sound` and `propext`. Its theorem-type review checks the stated acceptance,
admission and event premises; soundness, consistency, representability and the
fixed point are proved suppliers, not extra assumptions. The
[dependency review](verification/quantified-dependency-review.json) records the
exact theorem types, direct unprovability dependencies and paths to the existing
full specification. This selected-root audit supplements the 442-report check;
it is not a proof of the remaining paper-level correspondences.
