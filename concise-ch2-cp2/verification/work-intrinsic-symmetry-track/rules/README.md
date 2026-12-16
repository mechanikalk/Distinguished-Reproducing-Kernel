# Can a returned bit identify its proposition?

A table with `WholeComparison K` lets us compare the readings of any two sentences at any finite return depths. The [first test](Distinction.lean#L24) proves exactly when an observed disagreement is possible. One sentence must hold and the other must be refutable. [Repeating the observation](Distinction.lean#L55) preserves this criterion at every pair of finite depths.

**The missing step is now an exact statement about the table.** If a shared reading of `¬¬P` and `¬¬Q` always forces the Lean equality `P = Q`, then propositional extensionality and excluded middle follow. Conversely those two principles suffice. This follows from [same_bit](Literals.lean#L57) and [separates_iff](Reflection.lean#L15), independently of the historical rules. The proof uses the fact that `R ∨ ¬R` and `True` always share a double-negated unit reading.

Under the [historical rules](Reflection.lean#L57), the shared-bit test is equivalent to each of the following individually.

* Equality of equivalent propositions.
* Reflection of equality by negation, meaning `(¬P) = (¬Q) → P = Q`.
* Involutivity of negation, meaning `(¬¬P) = P`.

The historical rules alone give [equality of double negations](Reflection.lean#L64) whenever all observations agree. Whether they suffice to remove both negations remains open. The argument establishes no independence result.

## What the table can force

[Assignment](Literals.lean#L11) allows a relation between propositions and geometric bits. Require a bit for every sentence, the unit for true sentences and table complements for a sentence and its negation. No choice function, uniqueness or binary connective law is supplied.

[Normalization](Literals.lean#L26) proves that every such assignment gives exactly the readings of `¬¬P`, point by point. One exists precisely under weak excluded middle `∀ P, ¬P ∨ ¬¬P`, equivalently [coverage of negated sentences](Literals.lean#L49). [The four operations](Reflection.lean#L111) then implement conjunction, disjunction, implication and negation on those representatives. Preserving disjunction under double negation [already costs](Reflection.lean#L123) weak excluded middle. All of these are relational statements and need no equality between functions representing assignments.

To test dependent functions, use every coordinate and possible value, comparing the two equations at arbitrary finite return depths. [An observation differs](Distinction.lean#L72) exactly when there is a coordinate with unequal outputs. Write `separatesMaps` for the rule identifying functions when no observation differs.

* [The nine pending biconditionals](Distinction.lean#L111) are jointly equivalent to `separatesMaps` at sorts `1, u+1` and coverage of negated sentences. This is also the cost of adding a total assignment to that function test.
* [The full historical family together with reflection](Reflection.lean#L45) is equivalent to separation of propositions and both function tests at sorts `v, w` and `1, u+1`. Each direction holds for every table satisfying `WholeComparison`. These separation principles remain to be proved.

## Eight retained original schemes

[Reduction](Telescope.lean#L202) proves both directions for the historical family with explicit universe instances. The old count was 36 distinct signatures for 162 historical names, reduced first to 22 and then to 13 with additional tests. The [new right side](Telescope.lean#L195) keeps **eight original schemes** and the conditions below. This is a reduction of the proof obligations. It gives no minimality claim. [The inventory](rules-index.md) lists every name and the logical counterpart already proved for 153 of them.

| Piece | What is still required |
|---|---|
| Original schemes | `raw01` negative numeral equality, `raw15` nonempty constant quantifier, `raw18` list append, `raw21` empty membership, `raw22` singleton membership, `raw23` dependent function equality, `raw24` finite quantifier, `raw27` extracting a coordinate |
| Literal equalities | `(true=true) = (¬False)`, `(false=false) = (¬False)`, `((1:Nat)=1) = (true=true)` |
| Four families of tests | Quantifying the constant `¬False` over any type, the zero-product test at two zero inputs, the earlier certificate reflexivity test and the projective reflexivity test |
| Two table principles | `separatesMaps` at sorts `1, u+1` and existence of an assignment |

The historical side keeps the eight original specializations inside `historical`. The four additional specializations previously named `extra` are `raw15.{0}`, `raw23.{1,1}`, `raw27.{1}` and `raw31.{0}`. This proof uses [two further specializations](Telescope.lean#L189) of retained polymorphic rules, `raw27.{u+1}` and `raw23.{u+1,1}`. They allow predicate transport over a list's index type. The right side explicitly reduces both levels of `raw31` and `raw25` to tests at levels zero and `u`. No inference from a single arbitrary level to all levels is used.

Five reductions explain the change from 13 to eight.

1. [Polarity](Telescope.lean#L120) follows by induction on the Boolean expression. The three literal identities anchor its two truth values.
2. [De Morgan equality](Telescope.lean#L40) follows jointly. Extracting the only coordinate of `Unit` gives `(P ∧ (Q → P)) = P`. This [normalizes implications with refuted domains](Telescope.lean#L19) and therefore every negation under weak excluded middle.
3. [List quantification](Telescope.lean#L93) needs only the constant quantifier test after the retained rules. The induction step uses quantified extraction.
4. [Zero products](Telescope.lean#L66) reduce to the case where both inputs are zero. The other cases use empty and singleton lists and negative equations.
5. The original division rule then follows from the earlier division equivalence and the two table principles in [reduction](Telescope.lean#L202).

## Checks

Run `python3 -B check_rules.py` from this folder with the pinned `../BinaryReturn.zip` present. This portable check verifies the saved evidence, reconstructs the combined input, compares the 162 signatures, and checks the prior declaration types, root dependencies, source fingerprints and inventory. For a new Lean 4.29.1 run, use `python3 -B replay_rules.py` on the original workstation with the compiled historical libraries. The four Lean files are fragments assembled in [the recorded input](rules-input.txt).

The elaborator uses historical types and computations from the earlier tree, including Mathlib and Drk. The replay reconstructs the dependency closure in a fresh kernel environment with zero imports at trust level zero. [The log](rules-replay.log) reports 416 roots with empty axiom lists, 5,991 submitted declarations and 146 generated recursors. The new source contributes 34 theorems, 12 named definitions and one generated matcher. The kernel rejected a corrupted proof. Each of the three membership scans covers 4,058 theorem declarations with their hypotheses retained.

[The audit](rules-audit.json) records no new unconditional proofs of the 162 exact equalities. Nine of the 162 logical counterparts remain open. Conditional reductions and membership of conditional theorems do not discharge the conditions.
