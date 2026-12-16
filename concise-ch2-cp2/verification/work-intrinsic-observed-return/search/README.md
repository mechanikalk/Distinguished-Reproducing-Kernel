# Constructive search with at most one solution

**Both historical statements remain open.** The new proofs identify precisely what is left when a returning map has at most one fixed point and the possibility that every point moves has already been ruled out.

The [two propositions](Unique.lean#L12) reproduce `Concise.ConstructiveScope.derivation` and `Concise.ConstructiveScope.complete` with the original binder order. The replay compares the underlying Lean expressions with the historical types. Their definitions name the propositions without assuming them or invoking the old proofs. The [audit](search-audit.json) therefore records `newly_proved = []`.

## What uniqueness buys

The earlier finite-row argument reduced completeness to finding an index passing a bounded arithmetic test. The following new reductions keep all the arithmetic inside the original language.

1. [Bounded complementation](Unique.lean#L65) constructs a bounded formula for failure of any finite row without adding free registers. This includes alternating quantifiers whose bounds depend on earlier variables.
2. [First success](Unique.lean#L161) constructs another finite row with only one possible free register. At candidate index `n` it requires the original row at `n` and its bounded complement at every smaller index. It accepts **at most one** natural number. A positive witness for the input row yields a witness for this new row.
3. [Exact equivalences](Unique.lean#L273) show that each full historical statement is equivalent to the following restricted principle. Given any such one-register finite test with at most one success, if universal failure is impossible, then some natural number passes. This uses just the all-zero initial register environment. The equivalence recovers every original environment.

The proof distinguishes uniqueness from existence. It establishes the reduction without assuming a general principle of search.

## A concrete return map for the original checker

For each formula, let the Boolean stream at `n` report whether the historical constructive checker accepts proof code `n`. The [return map](Unique.lean#L356) acts on two copies of the natural numbers. Before any acceptance, it exchanges the two copies of each number. Beginning at the first accepted code it pairs the true copy with the next false copy. This leaves precisely the false copy of the first accepted code fixed.

* [Involution](Unique.lean#L369) and [at most one fixed point](Unique.lean#L441) hold for every Boolean stream. A fixed point exists [exactly when a proof exists](Unique.lean#L455).
* [Non-nullity](Unique.lean#L460) follows for every true closed supported input with precisely the original hypotheses. Assuming that every point moves leads to contradiction.
* [Fixed-point extraction](Unique.lean#L476) from this negative conclusion for the checker streams is equivalent to each of the original statements. [For arbitrary Boolean streams](Unique.lean#L491) the corresponding rule is equivalent to binary Markov's principle. The latter result does not establish that the restricted rule implies full Markov.

This involution encodes the checker. No identification with the geometric CH²/CP² return map has been proved.

## What finite observations can rule out

[The late-proof theorem](Unique.lean#L520) proves that for each finite code bound, **every sufficiently large literal reflexivity** `k = k` has no accepted code through that bound. The proof inspects the actual decoder and the uniquely inferred formula for each code. These equations are true, closed, supported and have proofs.

[The finite comparison](Unique.lean#L607) uses the false equation `0 = 1`. For any observation radius and any proposed point bound, a true literal equation gives the same return values as the false equation throughout that radius, yet its unique fixed point lies beyond the bound.

Consequently [no total bound determined by finite observations at that false input](Unique.lean#L630) can suffice for every true input. This also excludes [bounds continuous at the all-false checker stream](Unique.lean#L562). The obstruction leaves open methods using formula syntax, additional information in a truth proof, or searches only defined on successful inputs. It supplies no independence result.

## Positive witness extraction

[The least-index procedure](Unique.lean#L241) uses well-founded recursion on unsuccessful steps. A positive existence proof supplies accessibility. [The output](Unique.lean#L302) contains the least accepted natural number, the decoded proof tree and their correctness proofs. [Uniqueness](Unique.lean#L324) holds for the entire output. [Guarded inputs](Unique.lean#L335) already have a producer under their original truth hypothesis. [Existence of a producer](Unique.lean#L346) on all historical inputs is equivalent to the restricted one-solution principle. No choice operation is needed after positive existence has been established.

## Verification

Run `python3 -B check_search.py` here with the pinned `../StateExtension.zip` present. This offline check reconstructs the submitted input, checks the two target names against the historical partition and validates the saved inventory, evidence and hashes. On the original workspace, `python3 -B replay_search.py` checks the source pins and runs Lean 4.29.1 against the installed compiled libraries. The [combined input](search-input.txt) includes archived scope and finite-row proofs followed by [Unique.lean](Unique.lean), a Lean source fragment.

Two runs produced identical records. All 54 new roots, comprising 33 theorems and 21 definitions, have empty axiom lists. The direct closure has 1,134 declarations, including 205 Drk, four Batteries and five Mathlib declarations. The Mathlib names are `Function.update`, `Function.update_of_ne`, `Function.update_self`, `Nat.pair` and `Nat.unpair`. The isolated historical comparison uses those libraries during elaboration.

The [empty-environment replay](search-replay.log) checked 5,811 submitted declarations and 110 generated recursors at trust zero with zero imports. The only opaque declaration is the checked identity function `Lean.opaqueId` from `Init.Core`. The replay rejected a corrupted proof. All three membership passes cover 3,978 theorem declarations including their actual hypotheses.
