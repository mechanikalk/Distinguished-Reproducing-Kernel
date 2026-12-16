# The nine repaired signatures and finite diagonal tests

[Joint equivalence](Boundary.lean#L256) · [Nine historical statements](Boundary.lean#L1) · [Combined source](legacy-input.txt) · [Audit](legacy-audit.json) · [Replay](legacy-replay.log)

All nine open repairs are **literal equalities of propositions**. One splits a universal quantifier on \(\mathrm{Fin}(n+1)\) into its first entry and its tail. One compares the two nonzero tests for \(-a\) and \(a\) in a subtraction monoid. Seven have the same signature for the zero test on a vector after prefixing one coordinate. No historical proof has been counted as newly unconditional.

## What the nine require

[The nine-way equivalence](Boundary.lean#L30) holds at each universe \(u\). Given the earlier helper 1 at \(u\), helper 47 at \((1,u+1)\), and double negation elimination, **only the finite quantifier split remains**. The vector proof compares functions, splits the resulting finite universal and converts the tail back to function equality. The negation proof separates zero from nonzero and applies helper 1 only in the second case.

There is also [a vector reduction independent of the quantifier split](Boundary.lean#L69). With the same three conditions and helper 36 at 1, it suffices to test tails of lengths zero and one. A nonempty tail is represented either by one zero or by one of its nonzero entries. This comparison preserves the literal zero label of both the tail and the entire prefixed vector. No dimension bound on the original input is used.

## Which longer finite rows can still matter

[The finite reduction](Boundary.lean#L161) works under helpers 1, 36, 47 at the small instances and double negation elimination. Retain the split tests on one and two entries. For a longer row, retain only the following cases.

* Some entry cannot be written literally as an equality of two elements of any small type.
* Every entry holds and at least two entries are unequal as propositions.

For the excluded failures, the [finite equality construction](Boundary.lean#L122) represents each universal by a single equality. The two-entry split closes this representation under conjunction. Failure then identifies both sides literally with false. For a uniform success, the two-entry split gives idempotence and the nonempty constant-quantifier law handles both universals. The proof gives no example of either remaining case and establishes no independence claim.

## What the vector test gives back

[One prefixed entry and a constant tail of length one](Boundary.lean#L192) suffice for three earlier obligations. Here the only other inputs are helpers 1, 36 and 47. These deductions use neither double negation elimination nor the finite split.

* [Empty lists](Boundary.lean#L223) satisfy the entire diagonal and false-absorption condition.
* [The six projective atoms](Boundary.lean#L230) all have self-comparisons that absorb false on either side of conjunction.
* [The natural-number condition](Boundary.lean#L240) loses its middle equation, since false conjoined with any natural self-comparison is false.

The key is to compare a pair of arbitrary entries with a constant vector. Repeating the constant yields idempotence. Using one different entry makes the comparison literally false in either order.

## The joint boundary

[The combined theorem](Boundary.lean#L256) concerns the earlier 163 statements together with the nine at the small universe. It keeps the five direct historical helpers 36, 42, 45, 49 and 54 and the [remaining explicit conditions](Boundary.lean#L249). The vector consequences above remove three obligations from that list, and the restricted finite split is included. This exchange applies to the joint package. It does not show that the earlier 163 alone imply the new split or the vector test.

The three section tests still entail double negation elimination under the previous equivalence. The anchors, proof-argument rule, empty sections, remaining list and Boolean tests, tree comparisons, absorbing-zero test, two natural-number equations and finite cases above remain open. The number of independent assumptions is unknown.

## Verification

Run `python3 -B check_legacy.py` here for offline verification. It reconstructs the combined input from [the pinned previous archive](../ReturnLanguage.zip) and this supplement. For fresh verification, run `ulimit -s 65520` then `python3 -B replay_legacy.py` on the original installation with the compiled historical workspace.

The checker adds the nine original type expressions directly to their proposition probes before replay, preserving metadata and universe parameters. It verifies the expressions again in the checked environment and excludes all 172 historical proof constants. The joint theorem uses the small instances. The separate nine-way and short-vector equivalences retain arbitrary universe parameters with correspondingly indexed premises.

All 38 new declarations have empty axiom lists. At trust level zero the empty-environment replay checked 7,556 declarations including 4,606 submitted proofs. It rejected a corrupted proof for each of the 21 new theorems. The historical comparison includes selected Mathlib and Drk declarations, quotient primitives and opaque constants. All 18 subproofs audited separately from the joint equivalence avoid quotient and opaque declarations.
