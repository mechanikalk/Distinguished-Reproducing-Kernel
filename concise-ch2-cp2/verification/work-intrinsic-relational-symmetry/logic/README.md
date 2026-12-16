# Logical strength of the generated equalities

**The 162 historical proposition equalities reduce to 22 distinct statements.** These 22 cover 45 names. The other 117 names follow by implication. The missing nine logical biconditionals have a separate exact characterization. No historical proof is claimed outright, so [the audit](logic-audit.json) has an empty `newly_proved` array.

## Original equality targets

[The index](logic-index.md) maps all 162 names to their 36 distinct statements. The replay compares the complete propositions, including universe parameters and binders. For one `Fin` rule Lean factors a numeral proof into `raw24._proof_1`. The comparison restores that proof and checks both structural agreement and definitional equality.

[Compression](Strength.lean#L528) proves that 14 of the 36 statements follow from the remaining 22. The proof uses the retained rules at the universe levels shown in [instances](Strength.lean#L503). Those eight specializations occur on both sides of the equivalence. Every conclusion retains the original equality of propositions. There is no claim that 22 is minimal or that any of the 22 have been established unconditionally here.

* [119 numeric rules](Strength.lean#L330) amount to the single scheme `x ≠ y → (x = y) = False` on every type. For example, the original test for `2 = 0` quantifies over unconstrained interpretations of zero and two. Setting those to any two distinct elements recovers the whole scheme. Even the product rule alone suffices by using left projection as multiplication.
* [The seven vector equalities](Strength.lean#L350) follow from the historical function equality rule and the split of a universal statement over `Fin (n+1)`. This argument works at the level of equality of propositions.
* Other deductions cover products, involutive negation, star, list membership, Boolean tests and [certificate equality](Strength.lean#L455). [The exact division equality](Strength.lean#L480), given three other original rules, is equivalent to the propositional split `x = y ∨ x ≠ y` for every pair of elements of every type at that universe.

## The nine open biconditionals

The previous supplement proved 153 biconditionals. Of the other nine, one concerns dependent function equality, seven concern the zero vector, and one asks whether `a / b = 0 ↔ a = 0 ∨ b = 0` for every `GroupWithZero`.

[The joint theorem](Strength.lean#L269) proves that all nine together are equivalent to both of the following.

1. Dependent function extensionality for the functions in question. At scalar universe `u` the joint test uses domains in `Type 0` and codomains in `Type u`, enough for every vector test and the division construction.
2. For every `α : Type u` and every `x y : α`, one has `x = y ∨ x ≠ y`. This is a disjunction in `Prop`. It supplies no executable equality algorithm.

The [alternate characterization](Strength.lean#L279) replaces item 2 by stability of equality on every type together with weak excluded middle, `¬P ∨ ¬¬P` for every proposition `P`.

Two concrete constructions establish the reverse implications.

* [The first group](Strength.lean#L82) starts from a type with a basepoint to which every element is double-negation equal. A new element acts as the unit. Multiplying any two old elements returns the basepoint, which serves as zero. Every old element has inverse zero. This satisfies the historical cancellation field because a proof that an old element differs from zero would contradict its double-negation equality. [Inverse reflection alone](Strength.lean#L101) for all such groups is equivalent to eliminating double negation from arbitrary equalities.
* [The second group](Strength.lean#L161) consists of Boolean-valued functions on the type `Decidable P`. No decision of `P` is supplied. Two decisions must agree, and assuming no decision exists leads to contradiction. With the stated function extensionality, pointwise Boolean conjunction defines multiplication, and inversion is the identity. The indicators of positive and negative decisions have zero product. [The division rule](Strength.lean#L205) would force one indicator to vanish, giving weak excluded middle.

[The final theorem](Strength.lean#L644) quantifies over propositional extensionality as a hypothesis. Under that hypothesis, the entire historical family is equivalent to the stated instances of dependent function extensionality together with full excluded middle. Propositional extensionality is absent from the checked dependency closure. This is a conditional implication, with no claim of independence or of an unconditional construction of the missing rules.

## Verification

With `../ObservedReturn.zip` present, run `python3 -B check_logic.py` in this directory. It reconstructs [the combined Lean input](logic-input.txt), verifies the signatures and index against the pinned archives and checks the recorded hashes and evidence. The offline check does not invoke Lean.

For fresh elaboration and replay use `python3 -B replay_logic.py` in the original workspace with Lean 4.29.1 and the built historical libraries. [Strength.lean](Strength.lean) is a fragment appended to the pinned prior source. The two earlier support repairs are `Nat.succ_ne_zero` and `SubtractionMonoid.toSubNegZeroMonoid._proof_1`. The [log](logic-replay.log) counts these separately. Its older statement comparison counter does not include this supplement's 162 signature comparisons.

Two fresh runs produced identical records. All 320 roots, including 50 new theorems and 53 new definitions, have empty axiom lists after the two archived repairs. This comparison still uses historical library definitions. The direct closure contains 1,146 declarations including 170 Mathlib, 25 Drk and one Batteries declaration. It contains no historical axiom-dependent proof from the 2,718-name exclusion list.

Including the membership rules, the empty kernel checked 5,889 submitted declarations and generated 146 recursors at zero trust with zero imports. It rejected the corrupted control. The three membership checks each cover 3,987 theorem declarations with their hypotheses intact.
