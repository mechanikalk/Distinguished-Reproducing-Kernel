# Literal truth codes under the historical helper hypotheses

The [new Lean proofs](Collapse.lean) work at the same universe instances as the pinned comparison. The historical conjunction H comprises 153 simplification statements, two search statements and eight other historical conclusions. The theorem `sixOf` extracts six literal simplification rules and double negation elimination from H. These are explicit hypotheses, and the reverse implication to H is open.

The six rules are the numeral inequality test 1, certificate polarity 34, constant quantification over an inhabited small type 36, nonmembership in the empty list 45, equality of dependent functions 47, and list universal testing 48. The classical logical principle follows from the preceding archive's reduction.

## What is internalized

The map `codeTruth P := ∀ _ : PLift (¬P), False` uses no assumptions. Under the hypotheses above

* A code implies the proposition and conversely. Two codes are literally equal exactly when their original propositions are logically equivalent.
* Every code equals a Boolean predicate of the form `b = true`. This is an existential theorem in Prop without any algorithm for deciding arbitrary propositions.
* Coding commutes by literal equality with conjunction, disjunction, negation and universal quantification over every small type. For the universal case two constant Boolean functions on lifted refutations give a test by equality of dependent sections. A failed universal forces that equality to be false. The successful case uses rule 48 on the empty list, including empty index types.
* For any whole comparison K and every finite depth n, `allCodes` proves the function equality `(fun P => codeTruth (fold_record K n P)) = codeTruth`. Before coding, `loop` already gives the logical equivalence on the whole comparison without any helper hypothesis.

## Boundaries

Propositional extensionality is equivalent under these conditions to every proposition already being fixed by coding. Soundness specifically for the quotient of Prop by logical equivalence is equivalent to every proposition already sharing its quotient class with its code. Equality of two quotient classes implies equality of codes even without that soundness assumption. The general quotient soundness axiom concerns all relations.

The fixed-point conditions are not proved. Theorems about the codes do not supply the historical helpers, global choice or a proof of any arbitrary proposition. No additional historical statement earns unconditional credit.

## Rechecking

The [combined input](legacy-input.txt) was reconstructed from the pinned parent archive. The empty-kernel replay at trust level zero checked 7,369 declarations including 4,517 submitted proofs. All 25 new roots have empty axiom lists, with 23 corrupted proof controls rejected. The [audit](legacy-audit.json) records 163 literal historical comparisons and the proof scopes. The full historical comparison includes selected Mathlib and Drk declarations, primitive quotients and opaque real helpers. The proof closure of `allCodes` includes no quotient primitives or opaque declarations.

For the offline check run `python3 -B check_legacy.py` in this directory. For a fresh kernel check on the original historical installation run

```sh
ulimit -s 65520
python3 -B replay_legacy.py
```
