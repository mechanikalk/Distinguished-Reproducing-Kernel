# Which historical statements can computation recover?

The [index](numbers-index.md) pairs 37 historical statements with new proofs. The Lean kernel accepts these proofs at the exact old statements **in the historical environment**. Their independent replay has a narrower scope. It checks 17 proofs at definitionally equal types and 20 proofs for arbitrary operations.

The original statements still reference declarations outside the independent replay. They remain part of the 2,271 unresolved types. The strict ledger therefore retains 63 of the 386 arithmetic targets and 253 of the 470 direct supporting obligations. The additional support theorem `List.mem_append` has its exact historical type and lies outside those groups.

## Seventeen comparisons by conversion

[Computation.lean](Computation.lean) uses an existing constructive register scan for two closed tests. The scan accepts the cubic certificate and rejects the diagonal formula. On these two inputs the answers agree by computation with the historical finite set implementation. Fifteen more statements retain the original binders and compare the right side with itself. Reflexivity supplies the proof term. The separate conversion check establishes why that proof works at the original statement.

[The replay](replay_numbers.py) tests all 2,271 unresolved types, keeping their binders. It tries reflexive equations or biconditionals using each side in turn, and the inequality of false and true for Boolean disequality. It skips candidates mentioning any of 924 unresolved references in the historical types. The [survey](numbers-audit.json) records 16 successes on the right side and one on Boolean disequality. In 85 cases a candidate passed the reference filter but failed conversion. The remaining 2,169 had no candidate passing the filter. Other reductions may work.

## Twenty comparisons by substitution

[Evaluators.lean](Evaluators.lean) defines evaluators on the historical complex carrier using arbitrary functions for negation, addition, multiplication, inversion and conjugation. They need no algebraic laws. The evaluator ignores changes to unused variables, and pointwise agreement suffices for equal finite totals. [Substitution.lean](Substitution.lean) proves that simultaneously replacing two distinct variables gives the same value as evaluating after assigning the two replacements. The proofs include the corresponding rules for lists of equations and the formula constructors.

Only the external comparison supplies the historical operations. This isolates the role of those operations in the evaluation proofs. Deriving the operations themselves from geometry remains a separate obligation.

## Verification

The [assembled Lean input](numbers-input.txt) contains both checks. An isolated environment with zero imports and trust level zero admits 8,418 declarations, including 5,243 theorems, with no axiom declarations. Its dependencies include primitive quotients and definitions drawn from the compiled project, Mathlib and Drk. None of the 37 original theorem names or the supplied interpretation occurs there. [Three membership tests](numbers-replay.log) retain the hypotheses of each statement.

The historical comparison checks equal universe parameters and kernel definitional equality. It then checks the new proof term against the original type at trust level zero, using a fresh name, after applying the interpretation where needed. For the 17 direct conversions it also rejects an invalid term at each original type. These comparisons use a larger environment whose declarations can have axiom dependencies.

For an offline check keep `../SymmetryCore.zip` beside the numbers directory and run

```sh
python3 -B check_numbers.py
```

To repeat the kernel checks using Lean 4.29.1 and the original compiled workspace run

```sh
ulimit -s 65520
python3 -B replay_numbers.py
```
