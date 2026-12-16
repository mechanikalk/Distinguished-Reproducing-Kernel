# What remains in the scalar proofs?

[Declaration inventory](support-index.md) · [Equality of classes](DoubleNegation.lean#L76) · [Completion laws](Completion.lean#L57) · [Kernel report](support-audit.json)

**50 additional library declarations now replay without axiom declarations.** Of these, 48 occur beneath the original direct obligations in the dependency graph. Two more concern constant sequence order and left folds of permuted lists. The direct count remains 253 of 470. The historical arithmetic count stays at 63 of 386. None of the conditional results is credited as a new proof of its premises.

## Exact recoveries

The 50 declarations comprise 48 theorems and two definitions. The checker replaces 47 proof bodies and verifies their original types and universe parameters. The theorem about evaluating sequence powers and the original power and preorder definitions replay unchanged after the repairs. All 50 previously depended on `propext`. The original dependency graphs also reached `Quot.sound` for 40 of them and `Classical.choice` for 36.

* The [limits proofs](Vanishing.lean) cover sums, signs, products, constant sequences, equivalence and subtraction. The [bounds](Bounds.lean#L38) combine a tail estimate with an upper bound on the initial finite portion.
* The [order proofs](Order.lean) establish the preorder of sequences before passage to a quotient. Equivalent representatives can replace either input of a strict comparison. Antisymmetry gives equivalence of sequences.
* The [list proofs](Membership.lean) preserve membership, pairwise conditions and absence of repetition under permutation. [Boolean equality](BooleanEquality.lean) extends erasure, insertion and union to every lawful Boolean comparison.

## The nine original proof bodies

The [dependency check](support-index.md#nine-open-direct-proofs-reduced-to-single-axiom-references) isolates exactly one remaining axiom dependency in each of nine original proofs. This is a statement about those proof bodies. It does not imply that every proof of the same proposition needs the axiom.

Three have only `propext` left. The actual biconditionals are already proved for [membership](Membership.lean#L35), [absence of duplicates](Membership.lean#L62) and [strict comparison](Residue.lean#L5). Each original statement asks for equality of the two propositions. Six others have only `Quot.sound` left. They convert preservation of a relation into equality of quotient values.

[The joint implication](Residue.lean#L23) shows that propositional extensionality and quotient soundness at the indicated universe suffice for all 23 accessible direct obligations and the eight outstanding arithmetic statements. The proof takes those principles as hypotheses. It supplies no unconditional proof of them.

## When can equality of classes recover the original relation?

For an equivalence relation R on an ordinary type, [the conditional theorem](DoubleNegation.lean#L76) gives

```text
equality of quotient classes of x and y  ↔  ¬¬ R x y
```

It uses three specific historical schemes at the displayed levels. These are the numeral equality for distinct interpretations of two and zero, the zero test for division in every group with zero, and binary quotient compatibility. The argument adapts the earlier logical supplement's construction to prove [stability of equality](DoubleNegation.lean#L35). An [observation on representatives](DoubleNegation.lean#L55) gives the other direction. Accordingly, equality of classes recovers R precisely when double negation can be removed from R.

For Cauchy sequences, [stability of tending to zero](Completion.lean#L14) is unconditional for a ring with an absolute value into a linearly ordered field. At each positive tolerance, a failed estimate after a Cauchy cutoff would contradict convergence at half that tolerance. Thus double negation can be removed one tolerance at a time.

Combining these results gives [six exact completion statements](Completion.lean#L57) at the ordinary type universe along with the eight arithmetic statements. These include the equality and zero tests, injectivity of the constant embedding, and nontriviality for rings, division rings and fields under the original hypotheses. The three historical schemes remain premises throughout.

## Verification

The fresh environment has 8,212 declarations including 5,201 theorems, zero imports, zero trust and no axiom declarations. The replay checks 39 conditional proposition bodies against their original types and universe parameters. A generated finite-index proof is expanded for one comparison. The replay rejects a corrupted proof and [verifies three forms of membership](support-replay.log), retaining the hypotheses of the statements. It uses primitive quotients and computational declarations from the historical workspace, including Mathlib and Drk.

For an offline check of the saved evidence, keep the pinned archive at `../SymmetryTrack.zip` and run

```sh
python3 -B check_support.py
```

To rerun the kernel check in the original compiled workspace with Lean 4.29.1, run

```sh
ulimit -s 65520
python3 -B replay_support.py
```
