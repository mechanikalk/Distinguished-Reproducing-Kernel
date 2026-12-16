# Reducing the Boolean and list obligations

[Main equivalence](Boundary.lean#L287) · [Lean supplement](Boundary.lean) · [Combined input](legacy-input.txt) · [Audit](legacy-audit.json) · [Replay](legacy-replay.log)

Let \(H\) be the conjunction of the 153 historical simplification statements, two search statements and eight other archived conclusions, at their exact universe instances. Write \(D(a)\) for the Lean proposition \(a=a\) and \(T=D(\mathrm{true})\). All comparisons of propositions below use literal equality.

The theorem `focusExact` proves \(H\leftrightarrow (\mathrm{seven}\land \mathrm{focused})\). The [seven helpers](legacy-input.txt#L8099) are 1, 36, 42, 45, 47, 49 and 54. The [remaining tests](Boundary.lean#L281) narrow three parts of the prior boundary. Each replacement works in both directions under existing conditions. No historical proof is newly unconditional.

## Two equations follow from other tests

The [Boolean table](Boundary.lean#L14) previously required five equations. Three implication tests remain, namely \((\neg\mathrm{False})=T\), \((\mathrm{False}\to T)=T\) and \((T\to T)=T\). Two are now proved independently of those three.

* \((T\lor T)=T\) follows from the absorbing-zero test on the naturals at 1 and the first anchor \(D(1)=T\).
* \((T\to(\mathrm{false}=\mathrm{true}))=(\mathrm{false}=\mathrm{true})\) follows from helper 1, the first anchor and \((\neg D(1))=\mathrm{False}\).

Neither proof uses double negation elimination.

## When repetitions matter

The [append reduction](Boundary.lean#L120) leaves the neutral equations for disjunction with false at false and on self-comparisons. The only remaining unbounded run tests concern letters \(a\) for which \(D(a)\ne (D(a)\lor D(a))\).

Under the existing absorbing-zero test, [such a letter rules out a decision procedure](Boundary.lean#L67) for equality with that one letter. Indeed, if one can decide \(x=a\) for every \(x\), define a product returning \(a\) when \(x=a\) and the second factor otherwise. With zero set to \(a\), this product has an absorbing zero and no zero divisors. The zero test then gives the required idempotence. Full decidable equality on the type is unnecessary. No decision procedure is postulated for arbitrary types.

## Which universal list tests remain

[Pruning](Boundary.lean#L167) preserves the literal membership labels of every wanted letter. [Applied to the universal list test](Boundary.lean#L206), it removes all entries whose membership implication already equals \(T\). It also removes repetitions unless the letter fails the idempotence equation above. The proof preserves literal equality of the quantified proposition, an exceptional witness and every failing listed point. This is an existence theorem using double negation elimination. It supplies no executable filter on arbitrary types.

[Two tests](Boundary.lean#L235) remain on these reduced lists, one for the constant true predicate and one for a predicate with a failing listed point. Both still require an exceptional implication with neither ordinary label, \(T\) or false. Every listed success now has \(D(a)\ne T\). [On the naturals](Boundary.lean#L266), every listed failure has an ordinary false implication. Thus any remaining failing natural-number test contains both a failure and a success, and has no repeated entry.

Double negation elimination, the two anchors, the proof-argument rule, empty sections, tree tests, the empty-list diagonal test, the absorbing-zero test and the natural-number tests remain open. The proof does not assume uniform self-comparison or propositional extensionality. Minimality and independence are open.

## Verification

Run `python3 -B check_legacy.py` here for offline verification. It reconstructs the checked input from the [pinned previous archive](../ReturnResidual.zip) and this supplement. To run Lean again on the original installation, run `ulimit -s 65520` followed by `python3 -B replay_legacy.py`. Fresh replay requires the compiled historical workspace.

All 26 new declarations have empty axiom lists. The empty-environment replay at trust level zero checked 7,491 declarations, including 4,572 submitted proofs. It rejected a corrupted proof for each of the 18 new theorems. The historical comparison includes selected Mathlib and Drk declarations, quotient primitives and opaque constants. All 13 separately audited reductions outside the full equivalence avoid quotient and opaque declarations.
