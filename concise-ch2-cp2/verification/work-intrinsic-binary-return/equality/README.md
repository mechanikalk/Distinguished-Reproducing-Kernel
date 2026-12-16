# Which logical equalities survive the reduction?

[Proof inventory](equality-index.md) · [Exact equivalence](Finite.lean#L294) · [Reflection of negation](Negation.lean#L57) · [Algebraic test](Tags.lean#L161)

The 162 historical names have 36 different signatures. The previous supplement reduced the 36 schemes to 22. The new [basis](Finite.lean#L288) uses **13 of the original schemes and two tests on reflexive equations**. These tests still require proofs. All 162 original names remain open in the ledger.

The theorem explicitly keeps the earlier eight universe specializations and [four further instances](Finite.lean#L286) on both sides of the equivalence. The four instances use retained polymorphic rules at the levels of propositions, ordinary types, functions between ordinary types and natural-number multiplication structures. There is no assertion of minimality or of a reduction from one arbitrary universe instance in isolation.

## Why the list and constructor rules shorten

* [Two-point functions](Finite.lean#L7) encode a pair of equations, even when the two types differ. If they cannot hold together, their conjunction equals False by applying the negative equation rule to the functions. The [empty concatenation rule](Finite.lean#L29) follows by separating the case in which both lists are empty.
* The [certificate test](Finite.lean#L71) asks only that for each expression `t` the proposition `t=t` equals `¬False`. This is equivalent, given the displayed retained rules, to all three constructor equalities. Splitting the two arguments of a constructor into equal or unequal cases leaves only reflexive equations to compare.
* In the [projective test](Finite.lean#L109) the proposition `t=t` must equal the conjunction of the reflexive equations on the atoms of its construction tree, with the tree's own bracketing. This single test replaces the three other constructor schemes.
* [Extracting the last coordinate](Finite.lean#L146) from a universal statement on two or three elements gives [commutativity](Finite.lean#L175) and [associativity](Finite.lean#L186) of conjunction as equalities of propositions.
* [Choose a register number as zero](Finite.lean#L203). Multiplication keeps its left argument unless the right one is that register, when it returns zero. This is enough to use the historical zero-product rule. It gives idempotence of disjunction for that register's reflexive equality and hence [two possible membership equations](Finite.lean#L232) for each finite list. These imply [the register-removal scheme](Finite.lean#L254).

## What separates these equations from propositional extensionality?

For any proposition `P` the [double-negation test](Negation.lean#L35), conditional on the historical family, shows that `¬¬P` equals either `False` or `¬False`. The first occurs exactly when `¬P` holds, the second exactly when `¬¬P` holds. This provides no general step from `¬¬P` to `P`.

[The residual theorem](Negation.lean#L70) proves the following three conditions equivalent under the historical family.

1. Logical equivalence implies equality of propositions.
2. Equality of the negations of any two propositions implies equality of the propositions.
3. `(¬¬P) = P` for every proposition.

Condition 3 is equality in the type `Prop`. Its implication from left to right would eliminate double negation. [The unconditional equivalence](Negation.lean#L57) identifies the historical family together with condition 2 with propositional extensionality, the two indicated instances of dependent function extensionality and excluded middle.

## An algebraic limit on one argument

The [two-coordinate calculation](Tags.lean#L7) separates truth in the first coordinate from equality tested by equivalence in both. Both coordinates range over propositions. Conjunction, disjunction and universal quantification act separately on each coordinate. The antecedent of an implication uses only the first. Thus `(True, True)` and `(True, False)` agree in truth and their negations agree in both coordinates, yet their second coordinates disagree.

The five schemes with free proposition or predicate arguments are checked for [arbitrary pairs](Tags.lean#L30). For the other 31, the [translation](Tags.lean#L75) preserves their ordinary parameter types and mathematical operations and places each side of the terminal equation on the diagonal. At the function levels needed by the seven vector tests, [all these tests together with the displayed distinction](Tags.lean#L161) hold exactly when the nine historical biconditionals do. These amount to the specified dependent function extensionality and the propositional equality split on arbitrary elements.

This calculation tests an interpretation of the displayed operations only. It leaves the underlying typed parameters unchanged. It gives no model of the Lean kernel and proves no independence of propositional extensionality. Deriving condition 2 inside Lean from the historical family remains open.

## Checking the evidence

From this directory, run `python3 -B check_equality.py` with the parent `RelationalSymmetry.zip` present. It verifies the archived input and reproduces the target inventory, links, source fingerprints, proofs' dependency lists and saved checks.

For a fresh Lean replay run `python3 -B replay_equality.py` on the original workstation with Lean 4.29.1 and the earlier compiled libraries. The [exact source](equality-input.txt) appends the three Lean fragments to the pinned logic development. The elaborator reads historical types and computational libraries, including Mathlib and Drk. The separate kernel reconstructs the required declarations without retaining those libraries as imports. Two earlier support proofs are replaced at their exact original types. The 162 proposition equalities are read as types, with one factored numeral proof restored for the structural comparison.

[The log](equality-replay.log) shows 370 roots, including 34 new theorems and 16 new definitions, all with empty axiom lists. The kernel checked 5,944 submitted declarations plus 146 generated recursors in an empty environment at trust zero and rejected a corrupted proof. The three membership scans each cover 4,024 theorem declarations, with their hypotheses retained. The [audit](equality-audit.json) lists dependencies and carries an empty `newly_proved` array. A proof of an equivalence or reduction does not establish its open premises.
