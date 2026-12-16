# When does an arithmetic proof return?

**Source draft. No Lean process has checked these files.** The [standalone file](SearchCore.lean) imports only `Init`. The [optional comparison](Contact.lean) also imports the separate geometry. The two historical proof-search propositions remain open. No axiom, proof of completeness, existence of a fixed point or identification with the full compact dual has been added as a premise to settle them.

The [two-face interpretation and cubic certificate](ROWS.md) now apply the arithmetic search to generated rows of the solution. They include a direct proof producer for the entire finite coefficient language and a row interpretation for general supported searches.

## A numerical question about a proof

For a proof tree p, let w(p) be the largest numeral supplied by an existential introduction anywhere in the tree. Include the base proof and all children of a bounded universal. Use zero for an empty collection. The numeral written in a term, the length of a child list and the size of an encoding need not be bounded by w(p).

For a supported formula φ, T(φ,B) inserts a guard requiring each positive existential witness to be at most B, then runs a finite Boolean test. A bounded universal keeps its original range. The fragment includes equality, disequality, the checked negation of strict comparison, conjunction, disjunction, existential quantification and a specific negative encoding of bounded universal quantification with freshness conditions. See [Supported](SearchCore.lean#L394).

For a closed supported φ, the statement proposed in [scThreshold_bounded](Threshold.inc) is

    T(φ,B) = true  ↔  ∃ p, infer p = some φ ∧ w(p) ≤ B.

The right side uses the original unguarded φ. In the [construction of p](TraceFromCut.inc), induction on formula size replaces an existential variable by its witness numeral. Substitution commutes with inserting the guard even when an inner quantifier shadows a register. At a bounded universal the capped children are decidable, so double negation can be eliminated for each such child. The child proofs are assembled in order. In the [reverse direction](CutFromTrace.inc), simultaneous induction on accepted proof trees and their child lists checks each guard against the same bound. This direction also covers supported open formulas for every register assignment.

For example, the row “for every j ≤ 3 there is a k equal to 2j + 1” needs 1, 3, 5 and 7. The least successful B is 7. The formula “there exists n equal to 7 or there exists n equal to 1” has two different successful witnesses. A proof using 7 can be valid even though 1 is the minimum.

## A fixed point with a testable convergence bound

For any Boolean stream b, [scTurn](Return.inc) sends n to the first successful index among 0 through n, or to n + 1 when that prefix has no success. The map is an explicitly constructed search procedure. If m is the first success, the map sends every n below m to n + 1 and every n at least m to m. Thus m is the unique fixed index and every starting index reaches it in at most m + 1 steps. The proof needs no monotonicity of the stream. An identically false stream makes the map the successor function.

With b(B) = T(φ,B), the proposed fixed index is precisely the minimum w(p) over all accepted proofs of φ. Uniqueness concerns an index. Many different proofs can have the same minimum. See [scThreshold_point and scThreshold_attractor](Threshold.inc).

In [the geometric comparison](Contact.lean), the stage j sample lies above the separator 2 exactly when scTurn(b,j) ≤ j. A high sample therefore supplies a finite bound and determines the fixed index. The paired readings come from the compact comparison tables. The arithmetic test selects which reading to use. These statements do not derive the test or the update map from bare reproduction.

## The remaining logical implication

Write H for “some B passes”. Truth of a closed supported formula supplies ¬¬H by the earlier weak construction. The bounded universal is written negatively, so an individual unrestricted child initially comes with only double-negated truth. Decidability of each test for any given B does not decide H.

The draft reduces each original proof-search scheme to the rule ¬¬H → H on these particular streams. Equivalently, from a refutation of the assertion that every index advances by one, exhibit a fixed index. In the geometric version, the two sides correspond respectively to leastness of the upper endpoint 8 and the ability to exhibit a sample above every lower threshold. The rule is still a proposition to prove. The equivalences do not grant it. The exercise still uses Lean's natural numbers, logical rules and inductive types.

## Evidence and scope

* [Inventory](inventory.tsv) lists 185 explicit declarations in SearchCore and 9 in Contact. All 194 checks are planned. This includes reused statements and 140 theorem declarations across the two files. None is newly counted as kernel-verified.
* [Source origins](origins.tsv) records source intervals and SHA-256 digests. [prepare.py](prepare.py) adapts local excerpts and joins the new proof fragments. It replaces the historical register update with a local dependent conditional and two pointwise laws. There is no global equality of functions in these laws.
* [Archived type comparison](history.tsv) follows 423 names from complete and 429 from derivation, 438 distinct in total. All 17 direct references are accounted for. The archive marks no reached declaration as an axiom. The single Mathlib definition in those paths is Function.update. Both original proof bodies used Classical.choice, Quot.sound and propext. Matching names, constructor syntax and archived dependencies is weaker than checking kernel equivalence. Generated matchers, derived equality, private names and their dependencies still require independent verification.
* [Finite tests](finite_check.py) use independent Python procedures to evaluate guarded syntax and to build and check proof trees of the original syntax for the cases exercised. They cover 490 distinct formulas at B from 0 to 8, with 3,128 successes in 4,410 cases, plus 480 substitution cases. Six corrupted proofs must fail. All 4,096 binary prefixes of length 12 are tested at every starting index from 0 to 11. There are 49,140 starts on prefixes containing a hit. The zero prefix advances at every tested stage. These checks cover a finite sample of the mathematics and a subset of the native proof constructors.

From this directory, the following commands read local sources, compare archived tables and run the finite tests. Neither invokes the compiler. The first is also included in the second.

~~~sh
python3 -B prepare.py
python3 -B check.py
~~~

For the finite tests alone, `python3 -B finite_check.py` requires only the Python standard library. The generated SearchCore file stands alone. Its historical namespaces denote local declarations, so keep it isolated from the old Mathlib-based checker. The full geometry has separate, much larger dependencies. No compilation, kernel replay or new axiom audit has been performed.
