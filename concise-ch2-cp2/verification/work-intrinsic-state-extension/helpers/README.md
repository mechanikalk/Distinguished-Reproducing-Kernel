# Rewriting the 162 generated proposition equalities

**153 exact biconditionals proved. Nine biconditionals remain open. All 162 original proposition equalities remain open.** The archived names comprise 156 simplifier helpers and six constructor injectivity equalities. None of the 162 pairs of propositions passed a direct definitional equality check under the original binders. That test only rules out the immediate reflexivity route.

The [inventory](helpers-index.md) links each historical name to a proof or an explicitly unproved proposition and records the direct and transitive users. The [audit](helpers-audit.json) keeps `newly_proved` empty. Its `proved_iff` field counts logical replacements separately.

| Historical partition | Original helpers | Biconditionals proved | Biconditionals pending |
|---|---:|---:|---:|
| `open_filtered` | 153 | 151 | 2 |
| `open_repaired` | 9 | 2 | 7 |

[Logic.lean](Logic.lean) uses `helperIff%` to retain each binder and both sides of the proposition equality. It replaces only the final equality with a biconditional. The comparison check examines all 162 target types. The nine `pending` declarations are definitions of propositions and carry no proofs. None of the 153 proofs adds premises.

## What logical substitution recovers

For any `P` and `Q`, [the transport lemmas](Logic.lean#L305) prove that equality of propositions is equivalent to transport from `C P` to `C Q` for every predicate `C : Prop → Prop`. A biconditional suffices in every context known to respect logical equivalence. The [worked example](Logic.lean#L324) uses both directions beneath implication, conjunction, negation and an existential quantifier. Generalizing this transport to arbitrary contexts from a biconditional alone would give propositional extensionality.

The nine remaining logical statements have three forms.

* **One dependent function equality.** [The reverse direction](Logic.lean#L164) is precisely function extensionality at the same universes. Evaluation in the forward direction and [transport through any pointwise test](Logic.lean#L352) are proved.
* **Seven zero-vector tests.** [The vector proofs](Logic.lean#L250) recover the head and tail from equality with zero, and both directions for pointwise zero. The full biconditional reduces exactly to `Matrix.vecCons 0 0 = 0` as an equality of functions for every length and zero type.
* **One division test.** [The group-with-zero proofs](Logic.lean#L273) establish `a/b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0` and `a = 0 ∨ b = 0 → a/b = 0`. A zero quotient yields the double negation of the disjunction. [A decision for numerator zero and stable denominator equality with zero](Logic.lean#L332) suffice for the full result, in particular when equality is decidable. Without those conditions the positive disjunction remains open. The unrestricted rule would imply that inversion reflects zero.

## Which historical proofs use the helpers?

A separate [dependency check](consumers.json) took the transitive closure of the 2,718 historical roots with nonempty axiom lists. The other 4,625 roots had empty axiom lists and therefore cannot refer to these historical proofs, each of which used propositional extensionality.

* **133 helpers have no surrounding users** in this inventory. These include all six constructor equality helpers, all seven zero-vector tests and the quotient test.
* **29 helpers occur directly in 21 declarations** comprising 20 named theorems and the generated `Concise.ConstructiveScope.supported_of_check._unary`. Every direct occurrence is within a proof body. Of those 29 helpers, 28 have proved logical replacements. The remaining helper is the dependent function rule used by `Concise.CrossPole.crossPole_eq_zero_iff`.
* **169 declarations depend transitively on the helpers**, including 166 theorems and three definitions. The inlining test reconstructed all 169 under fresh names and checked that their expressions referred to none of the 162 original helpers or the 169 original consumer names. The kernel accepted each copy and a wrapper at each original type. Of these types, 161 were expression-identical and eight involved renamed dependencies.

The inlining test uses the historical imported environment. It removes references to helper names by inserting their original proof bodies, which still use the historical axioms. It supplies no credit for axiom-free replacements. The [consumer log](consumers.log) and [Lean input](consumers-input.txt) are separate from the clean proof replay.

## Reproduction

With the pinned `../GrowthClosure.zip` present, run `python3 -B check_helpers.py` here. This offline check reconstructs the inputs, checks the inventory and compares the recorded evidence and hashes. It does not run Lean.

On the original installation with Lean 4.29.1 and the built historical libraries, run `python3 -B replay_helpers.py` for a fresh proof replay and `python3 -B replay_helpers.py --consumers` for the independent inlining check. Both checks were run twice with matching results. The script assembles [the actual Lean input](helpers-input.txt) by combining the archived support material with [Logic.lean](Logic.lean). The latter is a source fragment.

The empty-environment [kernel replay](helpers-replay.log) covered 217 roots, consisting of 208 theorems including two earlier support repairs and nine proposition definitions. The log's count of two exact replacements refers to those support repairs. All 217 roots have empty axiom lists, and none of the 2,718 historical axiom-dependent declarations appears in their closure. The direct dependency closure includes 165 Mathlib, 25 Drk and one Batteries declaration. This isolated comparison therefore still needs the historical source libraries for elaboration.

With the membership checks included, the kernel checked 5,727 submitted declarations and 145 generated recursors at trust level zero with zero imports. It rejected a corrupted proof. The three membership checks cover all 3,906 theorem declarations at their actual types, preserving any premises.
