# Which equalities does the historical family force?

**Function extensionality descends to further universes. Propositional extensionality remains open.** The earlier proof of excluded middle from the historical rules permits a proof by cases on each proposition. Each branch leaves a precise equality to establish.

[All 162 names](equality-index.md) · [Arbitrary universes](Cost.lean#L86) · [Common universe](Cost.lean#L19) · [Replay evidence](equality-replay.log)

## What splitting on truth actually gives

Write `profile P Q` for `∀ _ : PLift P, Q`. The wrapper makes the proofs of `P` elements of an ordinary type. Under the historical rules a true antecedent makes this expression [literally equal to Q](Truth.lean#L22), and a refuted antecedent makes it [literally equal to ¬False](Truth.lean#L26).

The new [pointwise criterion](Truth.lean#L59) uses those profiles to test a proposition in both contexts.

| Context | Requested equation | Exact remaining obligation |
|---|---|---|
| Assume `P` | `profile P P = profile P (¬False)` | If `P` holds, identify `P` with `¬False` |
| Assume `¬P` | `profile (¬P) P = profile (¬P) False` | If `P` is refuted, identify `P` with `False` |

For a given `P`, the two equations together hold exactly when `P` is literally one of `False` and `¬False`, equivalently [when `¬¬P = P`](Truth.lean#L71). Excluded middle decides which equation needs work. Applying the nonempty constant quantifier rule in that branch gives back the original proposition. That step gives no identification with the corresponding truth value. Across all propositions the two tests are [equivalent to propositional extensionality](Truth.lean#L77). No independence assertion follows.

At a common universe, [the complete equivalence](Cost.lean#L53) identifies the historical family plus these two tests with propositional extensionality, excluded middle and the endomorphism test below. This equivalence uses no additional universe specializations.

### A unique interpretation

Suppose an interpretation `R : Prop → Prop` fixes `False` and `¬False`, and maps equivalent sentences to literally equal outputs. Under the historical rules, [the unique such function is double negation](Truth.lean#L148). Its outputs are [equal exactly on logically equivalent inputs](Truth.lean#L175). Its [fixed inputs](Truth.lean#L169) are exactly the sentences passing both tests. This locates the issue with reading the solution back as literal equality of input propositions.

There is a provable fragment on which readback works. It includes double negations and propositions equal to [Boolean truth tests](Truth.lean#L86). It is closed under [conjunction and disjunction](Truth.lean#L102), [lifted implication with any antecedent](Truth.lean#L110), [finite universal quantification](Truth.lean#L124), and [equality of finite dependent vectors when each coordinate comparison belongs to the fragment](Truth.lean#L138). [Ordinary implication](Truth.lean#L116) uses the four earlier universe specializations called `extra`. Within this fragment, [equivalence implies equality](Truth.lean#L65).

## A single test for dependent function extensionality

For every ordinary type `A` at a fixed universe level, consider just maps `r : A → A` satisfying `r x = x` at every point. Ask whether `r` is then equal to the identity function. [This is equivalent to full dependent function extensionality at that level](Self.lean#L35), without using excluded middle.

The key step uses a family whose fibres have at most one element. A section defines an endomorphism of its total space by replacing the second coordinate with the section value. The resulting map fixes every point. If it equals the identity, [reading it along any other section](Self.lean#L21) gives equality of the sections. For general pointwise equal functions, take the fibre over each input to be the subtype of outputs equal to the first function's value.

The endomorphism test at the common maximum level [gives the mixed ordinary type cases](Descent.lean#L20) by lifting and projecting. A [second descent](Descent.lean#L9) works for arbitrary sorts, including propositions, from the displayed larger ordinary type. This uses an available common high level. No argument raises an arbitrary fixed level to all larger universes.

For a table with an orbit source, the endomorphism test is also [equivalent to preserving every verified observation of the entire map](Cost.lean#L66). The observation may mention the map as an object. In particular it can test equality with the given map. Derivation of that preservation rule is still required.

## What remains of the three original schemes

[The unrestricted equivalence](Cost.lean#L86) keeps two original schemes, `raw15` for constant quantification over nonempty domains and `raw23` for the independently polymorphic function rule. At a [common ordinary level](Cost.lean#L19) only `raw15` remains unchanged. These counts refer to original signatures carried unchanged. **The replacement tests themselves remain obligations.** There is no minimality claim.

The reduction rests on two tests at each displayed function signature.

* [Self-comparison](PointTest.lean#L10) requires that `(f=f)` be literally equal to `∀ i, f i=f i`.
* [Failed comparison](PointTest.lean#L16) requires that whenever some coordinate differs, the product `∀ i, f i=g i` be a literal truth value. That product is refuted, so its only possible value is False.

On a singleton index set the second test [recovers the negative equation rule](PointTest.lean#L24), and hence `raw01`. Excluded middle then splits comparison of two functions into a failed coordinate or pointwise agreement. In the second case dependent function extensionality identifies the functions, leaving the self-comparison test. This gives [both directions](PointTest.lean#L34).

[The independent-level statement](Cost.lean#L76) keeps pointwise extensionality for both mixed pairs and the two tests at four specialized pairs. [The common-level statement](Cost.lean#L11) uses the endomorphism test and both comparison tests at five pairs. [Further mixed ordinary pairs](Cost.lean#L34) require exactly the two comparison tests once the common maximum level is available. The theorem [for every table satisfying WholeComparison](Cost.lean#L49) connects this to the earlier table formulation.

Both versions keep the preceding universe instances and tests. The left side includes the eight instances inside `historical`, four from `extra` and two from `transport`. The other right-side conditions cover coordinate deletion, constant quantifiers, occurrence counts and their arithmetic, three literal equations, zero-product diagonal tests, the certificate and projective reflexivity tests, and stability of the specified lifted equations. No premise has been silently discharged by counting only unchanged signatures.

## Checks

Run `python3 -B check_equality.py` in this directory with `../SymmetryCore.zip` present. The portable check compares the 162 historical names and their exact signatures, verifies the earlier declarations and root dependencies, and reconstructs [the assembled Lean source](equality-input.txt). For a fresh Lean 4.29.1 run use `python3 -B replay_equality.py` on the original workstation with the compiled historical libraries. Elaboration uses earlier computational libraries including Mathlib and Drk. The independent kernel replay starts empty at trust zero with zero imports.

[The log](equality-replay.log) records 521 roots, 6,098 submitted declarations, 146 generated recursors and 4,138 proofs. The new source contributes 40 theorems and 13 named definitions. All roots have empty axiom lists and a corrupted proof was rejected. Each of the three membership checks preserves the hypotheses of every theorem. [The audit](equality-audit.json) retains the previous 153 proved logical counterparts, nine open counterparts and 162 open original equalities. The field `newly_proved` is empty.
