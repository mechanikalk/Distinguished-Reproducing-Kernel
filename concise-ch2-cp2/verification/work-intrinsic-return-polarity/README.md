# Which kernels does exact return select?

For every binary relation passing the [joint geometric tests](polarity-inputs.md), the two algebraic tables exist. At a fixed admissible unit they are unique entry by entry. Either incidence can be the input. On the same names the two tables are retained throughout repeated successful evaluations exactly when a single diagonal unit reading agrees at every step.

In scalar notation write h for the recovered pairing and 1 for the chosen unit. The [formula theorem](ReturnPolaritySelection.lean#L65) gives the following pair.

* **Compact** — K(x,y) = (1 + h(x,y))³.
* **Reciprocal** — L(x,y) = (1 − h(x,y))⁻³ where defined. The algebraic table assigns zero at the pole. The pole remains identifiable.

These tables are relations on triples of names. Agreement means equivalence for every x, y and output z. No equality of functions, analytic domain or complex scalar field is built into this claim. [An interior comparison](ReturnPolarityRecovery.lean#L51) detects the two natural exponents independently. The compact power and reciprocal power fit that comparison together if and only if both exponents are 3. The full table identities come from the joint tests. A single sample would not determine an arbitrary function.

## What is required?

There are two [equivalent tests for existence](ReturnPolaritySelection.lean#L55). They are alternatives.

1. [Geometric input](ReturnPolarityCore.lean#L38). There must be trial marks e, o and a motion M on Q satisfying `gr_base`. This requires symmetry of incidence, a parallel displacement from o to e with a contact alternative at every step, paired walks to the axial targets, motion into alignment, and a turn with a crossed comparison. The initial e need not be the unit eventually used. No prohibition on self-incidence, growth law, sign choice or prescribed unit scale is added.
2. [Evaluation input](ReturnPolarityObservation.lean#L42). Present the rows of Q, allowing their opposite incidence, by a correspondence covering both sets of names. Match a mark whose axis has unambiguous names. A [retained answer](ReturnPolarityKeep.lean#L39) must pass the full productive evaluation of the sparse seed, keep its entries, add no new incidences, and have a common contact for the outputs at (o,o). Every inhabited finite batch must extend to a larger stage storing the earlier comparisons. This last condition requires fresh rows and storage for pairs. The outputs are the answer and its shift obtained by moving the probes in both argument orders. The test supplies no exponent or signed kernel formula.

[One common contact](ReturnPolarityKeep.lean#L43) supplies the commutative multiplication test in the presence of the retained answer. The full test is [equivalent](ReturnPolarityKeep.lean#L58) to requiring [one unspecified diagonal reading](ReturnPolarityTrial.lean#L39) with the other evaluation conditions. The proof of [the geometric input from evaluation](ReturnPolarityObservation.lean#L74) uses these conditions. Deriving them from bare preservation, a consistent unit and continued production of new comparisons remains open.

## How the two sides are distinguished

* The additive inverse on rows defines the [opposite incidence](ReturnPolarityBase.lean#L36) by reversing the second point. [Recomputing it twice](ReturnPolaritySum.lean#L65) returns the starting relation. The [trial geometry survives](ReturnPolarityTransport.lean#L69).
* [Exactly one side](ReturnPolarityChoice.lean#L69) has a self-incident point. The [other side](ReturnPolarityCore.lean#L46) admits compact return with a [unit on the original axis](ReturnPolarityOrient.lean#L49). The self-incident rows form [one orbit](ReturnPolarityUnit.lean#L72). The precise condition on a [usable unit name](ReturnPolarityUnit.lean#L67) handles duplicate names. A relation that fails every compact trial can [succeed as the reciprocal input](ReturnPolarityExample.lean#L67).
* [Arithmetic and Boolean operations](ReturnPolarityOpsLogic.lean#L81), the [pairing](ReturnPolarityPairing.lean#L58) and [each signed formula](ReturnPolarityPairing.lean#L86) survive the switch of input. The [raw star relation](ReturnPolarityPairing.lean#L126) changes its argument by a sign. The [measurements using both orders](ReturnPolarityRecovery.lean#L66) recover quadrance and spread. The [reciprocal table alone](ReturnPolarityPoleRecover.lean#L65) reconstructs both tables.
* The two output incidences have [the same symmetries](ReturnPolarityExample.lean#L40) yet no correspondence between them preserving incidence. One has a loop and the other has none. The symmetry group in isolation cannot tell them apart.
* [Either output](ReturnPolarityRepeat.lean#L73) can furnish the next incidence. A [new successful evaluation](ReturnPolarityHistory.lean#L38) may choose fresh marks, presentation and outputs. [At every finite step](ReturnPolarityHistory.lean#L51), a shared diagonal spread reading between the old reciprocal and new compact table is necessary and sufficient for retention of all entries of both tables. The points read can be unrelated. This compares successful evaluations on the same carrier. The diagonal test alone cannot certify a candidate evaluation.

## What remains open?

[Comparing two solutions](ReturnPolarityClass.lean#L62) reduces to finding a correspondence of their input relations, allowing reversal of one polarity. This is equivalent to carrying either full kernel and also to carrying both together with their units. Nothing here asserts the existence of this correspondence for all successful inputs.

[A countable solution](ReturnPolarityExample.lean#L82) passes the tests. Neither of its tables can match a solution whose compact rows distinguish all predicates on natural numbers by consistent readings, even on a subset. The latter property is a hypothesis on the target. The proof supplies no such second model. Identifying a canonical analytic completion and proving selection of the full complex hyperbolic and projective planes require additional work.

[Recording the proof](ReturnPolarityRecord.lean#L69) includes both returned observations, the existence equivalence, and the rule for further records, at arbitrary finite depths on the two tables. [Reading a record of P is equivalent to P](ReturnPolarityRecord.lean#L54). The construction starts from a successful observation. Recording does not discharge that premise or justify Lean's underlying proof rules.

## Verification

The [inventory](polarity-inventory.md) covers all 140 new theorems and ten definitions in 32 modules. Lean 4.29.1 reports no axiom dependencies on these 150 declarations. The [replay log](polarity-replay.log) records 8,544 submitted declarations including 6,498 proofs, plus 102 generated recursors. An initially empty kernel checked all 8,646 at trust level zero and rejected a deliberately corrupted proof. The membership tests in the log operate on proof verification results. The separate theorem about the recovery propositions themselves is [po_record](ReturnPolarityRecord.lean#L69).

The [dependency audit](polarity-audit.json) excludes Mathlib, quotient primitives, opaque declarations, placeholders and Lean's three standard axioms from the checked proof dependencies. The abstract results use 6,669 declarations and no model fields. Only the two closed examples require concrete models. The geometric test expands to 15 project definitions, two structures with their constructors and 13 logical declarations. The evaluation test has 105 dependencies including the productive evaluation and growth rules. Its definition uses neither the geometric admission test nor the target powers or kernels.

The [historical ledger](polarity-history.json) keeps 4,908 of 7,343 earlier statements accounted for. There are still 2,435 open. The new results receive no automatic credit against those earlier statements.

Run the offline integrity and inventory checks, including the [preceding package](ReturnUniform.zip), with

~~~sh
python3 -B check_polarity.py
~~~

For a fresh combined proof replay with the local Lean installation and compiled predecessors in [lean_path.txt](lean_path.txt), use

~~~sh
ulimit -s 65520
python3 -B replay_polarity.py
~~~

The elaborator imports local modules. The fresh kernel starts with zero imports and checks the required declarations again. This depends on Lean's proof theory and kernel implementation.
