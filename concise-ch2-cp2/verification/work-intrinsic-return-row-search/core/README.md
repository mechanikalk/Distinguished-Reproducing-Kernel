# When does an arithmetic proof return?

**Standalone check passed.** A guarded Lean run checked [SearchCore.lean](SearchCore.lean) directly with only `Init` imported. All 185 explicit declarations, including 132 theorems, reported [empty axiom lists](init-check.txt). The [combined standalone replay](../paths/search-coverage.tsv) also checked the original 304 core declarations and 51 probes. The [expanded standalone replay](../paths/expanded-totals.tsv) checked all 354 core declarations and the same probes. The two historical formulations of arithmetic completeness remain open in general. [The return datum itself](../paths/DATUM.md) has a separate proof. The direct check excludes [Contact.lean](Contact.lean) and the [counting-row modules](ROWS.md). Verification through the full project imports remains pending.

The [two-face interpretation and cubic certificate](ROWS.md) now apply the arithmetic search to generated rows of the solution. They include a direct proof producer for the entire finite coefficient language and a row interpretation for general supported searches.

## A numerical question about a proof

For a proof tree p, let w(p) be the largest numeral supplied by an existential introduction anywhere in the tree. Include the base proof and all children of a bounded universal. Use zero for an empty collection. The numeral written in a term, the length of a child list and the size of an encoding need not be bounded by w(p).

For a supported formula φ, T(φ,B) inserts a guard requiring each positive existential witness to be at most B, then runs a finite Boolean test. A bounded universal keeps its original range. The fragment includes equality, disequality, the checked negation of strict comparison, conjunction, disjunction, existential quantification and a specific negative encoding of bounded universal quantification with freshness conditions. See [Supported](SearchCore.lean#L394).

For a closed supported φ, [scThreshold_bounded](SearchCore.lean#L2357) proves

    T(φ,B) = true  ↔  ∃ p, infer p = some φ ∧ w(p) ≤ B.

The right side uses the original unguarded φ. In the [construction of p](TraceFromCut.inc), induction on formula size replaces an existential variable by its witness numeral. Substitution commutes with inserting the guard even when an inner quantifier shadows a register. At a bounded universal the capped children are decidable, so double negation can be eliminated for each such child. The child proofs are assembled in order. In the [reverse direction](CutFromTrace.inc), simultaneous induction on accepted proof trees and their child lists checks each guard against the same bound. This direction also covers supported open formulas for every register assignment.

For example, the row “for every j ≤ 3 there is a k equal to 2j + 1” needs 1, 3, 5 and 7. The least successful B is 7. The formula “there exists n equal to 7 or there exists n equal to 1” has two different successful witnesses. A proof using 7 can be valid even though 1 is the minimum.

## A fixed point with a testable convergence bound

For any Boolean stream b, [scTurn](Return.inc) sends n to the first successful index among 0 through n, or to n + 1 when that prefix has no success. The map is an explicitly constructed search procedure. If m is the first success, the map sends every n below m to n + 1 and every n at least m to m. Thus m is the unique fixed index and every starting index reaches it in at most m + 1 steps. The proof needs no monotonicity of the stream. An identically false stream makes the map the successor function.

With b(B) = T(φ,B), a fixed index exists exactly when φ has an accepted proof. The index is the minimum w(p) over all such proofs. Many different proofs can have the same minimum. See [scThreshold_point and scThreshold_attractor](SearchCore.lean#L2443).

In [the geometric comparison](Contact.lean), the stage j sample lies above the separator 2 exactly when scTurn(b,j) ≤ j. A high sample therefore supplies a finite bound and determines the fixed index. The paired readings come from the compact comparison tables. The arithmetic test selects which reading to use. These statements do not derive the test or the update map from bare reproduction.

## The remaining logical implication

Write H for “some B passes”. Truth of a closed supported formula supplies ¬¬H by the earlier weak construction. The bounded universal is written negatively, so an individual unrestricted child initially comes with only double-negated truth. Decidability of each test for any given B does not decide H.

[`scOne_derivation` and `scOne_complete`](SearchCore.lean#L1798) are definitions of propositions. Each asks for an accepted proof of every true closed supported formula. One expresses the restrictions using predicates and the other uses Boolean checks. An empty axiom list for either definition says only that its statement can be formed without axioms.

[`scThreshold_exact` and `scThreshold_complete`](SearchCore.lean#L2419) prove that each proposition is equivalent to `scThreshold_rule`, the implication ¬¬H → H restricted to these formula streams. The open step is to exhibit a successful bound. Equivalently, from a refutation of the assertion that every index advances by one, exhibit a fixed index. In the geometric comparison, this means passing from leastness of the upper endpoint 8 to a sample above every lower threshold. The construction still uses Lean's natural numbers, logical rules and inductive types.

## How much of the search has to be recovered?

[One monotone test of a single register](../fold/FoldSearch.lean#L31) suffices to state the remaining implication. The [equivalent logical form](../fold/FoldSearch.lean#L57) uses a single negatively expressed universal bounded by zero, an existential and a finite body. This reduction preserves the full scope of the two original propositions.

The [geometric proof](../fold/FoldUnitSearch.lean#L26) puts a restriction of one selected table in correspondence with each true closed supported formula. The constant row still returns the unit. Reconstructing the unit at the original blank is equivalent to producing an accepted proof. See the [proof guide](../fold/README.md) for the distinction between a finite stage and the union.

## What the separate arithmetic check proves

[Positive.lean](Positive.lean#L94) proves that an accepted proof exists exactly when some common bound suffices for the positive existential witnesses. In this interpretation a [bounded universal](Positive.lean#L50) gives an actual successful test for each input. [Both versions of completeness](Positive.lean#L159) follow with the original truth interpretation for a guarded fragment. Its bounded universal quantifiers have finitely testable bodies. Existentials outside them may still be unbounded.

[SearchExtremes.lean](SearchExtremes.lean#L98) constructs two sentences with the same test answers at every budget. Their original truth conditions are respectively existence of a proof and double negation of that existence. This reduces the remaining question to a [preservation property](SearchExtremes.lean#L129) without deciding it.

The separate Init check of SearchCore followed by these two files yielded 206 empty axiom lists. [The additional 21 reports](positive-check.txt) accompany the [original 185](init-check.txt). These additions and four row modules passed the [expanded replay](../paths/extensions.tsv). See [verification scope](ROWS.md) for the distinction.

## Evidence and scope

* The [source inventory](inventory.tsv) lists 185 explicit declarations in SearchCore and 9 in Contact, including 140 theorems across the two files. The generator always labels planned `#print axioms` commands `pending`. These labels are independent of run results.
* [Source origins](origins.tsv) records source intervals and SHA-256 digests. [prepare.py](prepare.py) adapts local excerpts and joins the new proof fragments. It gives `closedCase` a stable public name and replaces the historical register update with a local dependent conditional and two pointwise laws. There is no global equality of functions in these laws.
* [Archived type comparison](history.tsv) follows 423 names from complete and 429 from derivation, 438 distinct in total. All 17 direct references are accounted for. The archive marks no reached declaration as an axiom. The single Mathlib definition in those paths is Function.update. Both original proof bodies used Classical.choice, Quot.sound and propext. Matching names, constructor syntax and archived dependencies is weaker than checking kernel equivalence. Generated matchers, derived equality, private names and their dependencies still require independent verification.
* [Finite tests](finite_check.py) use independent Python procedures to evaluate guarded syntax and to build and check proof trees of the original syntax for the cases exercised. They cover 490 distinct formulas at B from 0 to 8, with 3,128 successes in 4,410 cases, plus 480 substitution cases. Six corrupted proofs must fail. All 4,096 binary prefixes of length 12 are tested at every starting index from 0 to 11. There are 49,140 starts on prefixes containing a hit. The zero prefix advances at every tested stage. These checks cover a finite sample of the mathematics and a subset of the native proof constructors.

## Standalone replay and source checks

[replay_inputs.py](replay_inputs.py) assembles 304 core declarations in the original replay or 354 in the expanded replay, together with 51 probe declarations for [verify_bridge.py](../signed/verify_bridge.py). It removes module imports and replaces individual axiom queries with a joint check of the named declarations and their dependencies. In the assembled source and root list, the local syntax namespace `Drk.Logicality.NativeArithmetic` becomes `Concise.ReplayArithmetic`. This keeps the archive checker's exclusion of external `Drk` declarations intact. The direct Lean check used the original names.

The combined replay uses archived proof terms and the signed modules. Its result requires a [receipt](../signed/standalone/bridge-receipt.json) matching the current inputs. The direct check alone gives no result for that replay. The [row notes](ROWS.md#checks-and-dependencies) explain how to validate the receipt.

From this directory, the following commands read local sources, compare archived tables and run the finite tests. Neither invokes the compiler. The first is also included in the second.

~~~sh
python3 -B prepare.py
python3 -B check.py
~~~

For the finite tests alone, `python3 -B finite_check.py` requires only the Python standard library. Keep the generated SearchCore file isolated from the old Mathlib-based checker because they use overlapping names.
