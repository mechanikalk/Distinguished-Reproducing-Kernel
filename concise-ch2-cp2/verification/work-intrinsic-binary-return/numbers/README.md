# Which remaining arithmetic statements follow from the logical ones?

[Main implication](ThreeRules.lean#L152) · [Cauchy equality](RealRead.lean#L51) · [Projection equivalence](Extensionality.lean#L41) · [Proof inventory](numbers-index.md)

The eight outstanding historical statements with cleared type dependencies all follow from three historical logical rules, one used at two universe instances. This is a conditional reduction. The three rules remain unproved and the historical count receives no new credit. Independently, **69 additional supporting obligations** have proofs. The total rises from 146 to 215 of 470.

## The three rules

[The exact expressions](ThreeRules.lean#L7) come from the original theorem types. Their interpretations are as follows.

* A numeral interpreted distinctly from zero has its equality to zero equal to the proposition False. The two interpretations may be any two elements.
* Function equality equals pointwise equality as a proposition. The proof uses functions with ordinary type domains and functions with propositional domains.
* In every group with zero, the proposition that a quotient is zero equals the disjunction that the numerator or denominator is zero.

[Decision functions](ThreeRules.lean#L72) specialize the earlier logical supplement's construction. The last two rules applied to Boolean functions on the type of decisions of a proposition P yield weak excluded middle. The first two rules turn the negation of an inhabited proposition into False by literal equality. Consequently [triple negation](ThreeRules.lean#L134) takes logically equivalent propositions to equal propositions.

This permits one [test on raw rational Cauchy sequences](ThreeRules.lean#L146). For each sequence x, use the triple negation of equivalence of the constant one sequence to x. The test accepts zero and rejects one. It has literally equal values on equivalent sequences. It therefore descends using the primitive quotient eliminator. The lifted test separates the complex constants, and function equality supplies the assignment and vector identities. This gives all eight statements. This route uses neither a general quotient soundness hypothesis nor a general propositional extensionality hypothesis.

## Cauchy sequences

The [readback theorem](RealRead.lean#L51) assumes only the soundness direction for the historical rational Cauchy equivalence. Under this assumption, separation of zero and one is equivalent to the entire converse direction. If two stored values agree, their representatives are equivalent.

Fix an arbitrary positive tolerance and take the Cauchy cutoff for half that tolerance on the difference sequence. If one later value is too large, [all later values are bounded away from zero](Cauchy.lean#L55). The [pointwise reciprocal](Cauchy.lean#L38) is then Cauchy. Translating by one sequence and multiplying by the reciprocal would equate the stored zero and one. This proves the required estimate at each tolerance without choosing a sequence of cutoffs.

[One test suffices for all classes](Observation.lean#L34) under the same soundness assumption. Conditional on the original binary quotient compatibility proof, [the eight statements are equivalent to existence of the single raw test](Observation.lean#L38).

## Function equality

[The graph construction](Extensionality.lean#L10) proves that uniqueness of the inverse function of a bijection implies dependent function extensionality. The projection from the graph of a function has two inverse sections when two functions agree pointwise. Equality of the sections recovers equality of the original functions. This yields an exact equivalence with the generic coercion proof at matched universes.

[Pointwise zero and scalar identity laws](SectionLaws.lean#L13) each give the same principle at the stated universe levels. In each fiber over a point x, retain values equal to f(x). Constant addition returning f(x) satisfies both zero laws there. The corresponding law on sections forces equality of any two sections. The same argument works for the natural scalar action. These results concern generic laws on arbitrary dependent functions.

## Supporting proofs and verification

The [decrease proofs](Decrease.lean#L34) bound the actual natural square root iteration by its radicand and bound both projections of the pairing decoder. [Forty checks](Decoding.lean) then establish the decreasing measures for the historical arithmetic and proof decoders and the trace inference recursion. The other repairs include natural semiring laws, [homomorphism composition and permutation invariance of folding](Homomorphisms.lean), and eight unchanged proofs whose dependencies cleared.

The fresh environment contains 7,640 declarations, including 4,847 theorems. It has zero imports, trust level zero and no axiom declarations. The final replay rejects a corrupted proof.

The [kernel audit](numbers-audit.json) checks the original types and universe parameter lists of all historical repairs. For the 17 conditional targets it compares the checked proposition bodies against the original types after expanding one compiler-generated finite-index proof, and verifies absence of their historical proofs. The [recording checks](numbers-replay.log) preserve theorem hypotheses. The replay includes Lean's primitive quotients and selected computational definitions from earlier libraries, including Mathlib and Drk. The direct geometric proof is separate.

Run the portable check from this directory with the parent archive in place.

```sh
python3 -B check_numbers.py
```

To reproduce the fresh check with Lean 4.29.1 and the compiled historical workspace, run

```sh
ulimit -s 65520
python3 -B replay_numbers.py
```
