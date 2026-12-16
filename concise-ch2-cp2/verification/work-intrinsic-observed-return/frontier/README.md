# Cauchy completion and rational support

**No new historical CH²/CP² target is counted.** The [previous archive](../StateExtension.zip) identified 386 statements that depend on quotient primitives but have no surviving axiom path after ignoring all theorem bodies. Each still has at least one unresolved supporting proof. The [replay report](frontier-audit.json) therefore sets `newly_proved` to the empty list.

The prior dependency graph identifies 470 distinct axiom-dependent supporting theorem names for those statements. This replay checks 106 of them, including 80 of the 113 shared by all 370 statements that involve Cauchy sequences. The shared 33 still unresolved all concern rational arithmetic. These counts describe supporting obligations. They overlap earlier repairs and must not be added to the historical theorem total.

## What now checks

* [Foundation.lean](Foundation.lean) exposes the recursive budget in Lean's Euclidean algorithm. Once the budget exceeds the first argument, the answer is independent of the budget. The resulting recursion equations and direct order proofs recover the field and lattice interfaces used by the historical sequence definitions.
* [Sequence.lean](Sequence.lean) constructs a positive half-radius in an ordered field, derives symmetry from equality of squares and nonnegativity, and proves closure of Cauchy sequences under addition and negation. Pointwise substitution suffices to transport the sequence condition. Vanishing difference is an equivalence relation. The file also proves the absolute-value laws from the supplied ordered ring structure.
* [Arithmetic.lean](Arithmetic.lean) derives the two divisibility properties of gcd, its greatest-divisor property, commutativity and positivity of the required quotients. These recover proof obligations for rational casts, reciprocals and denominators. The exact quotient identity then proves that dividing numerator and denominator by the gcd gives coprime results, including the negative numerator case. The historical `Rat.normalize` definition now checks.
* [Products.lean](Products.lean) proves a natural-number Bézout identity by the Euclidean recursion. This supplies coprime cancellation, powers and the cross-reduction proof for rational multiplication.
* [Sums.lean](Sums.lean) proves the signed numerator and denominator gcd identities used by both addition and subtraction.
* [Order.lean](Order.lean) checks totality, reflexivity and the relation between strict and nonstrict comparison on the original Boolean rational comparison.
* [Units.lean](Units.lean) proves multiplication commutativity, both unit laws and both zero products, as well as both additive zero laws, addition commutativity and subtraction as addition of a negative.

Ten of the twelve previously exposed supporting obligations now check. Rational order transitivity and antisymmetry are still open. These twelve are marked individually in the index. The graph now identifies 13 unresolved common obligations whose types have no surviving axiom path after the checked repairs.

The original definitions of `CauSeq.Completion.Cauchy` and `CauSeq.Completion.mk` check under their historical names, including Lean's primitive quotient. This gives a generic construction with the original algebraic parameters. Building the historical real numbers requires the full ordered rational field instance, which is still open.

The [index](frontier-index.md) distinguishes direct replacements from unchanged proof bodies. In the [report](frontier-audit.json), `selection.blocked` gives the remaining obligations for each target and `selection.common_remaining` lists the unresolved shared obligations. The 16 cases involving multiset predicates without Cauchy sequences still have the earlier multiset obligations. The graph tracks dependencies of the historical implementation. It does not establish logical necessity in every representation.

## Verification

A fresh Lean kernel with zero imports and trust level zero checked 6,284 submitted declarations plus 195 generated recursors. It rejected a corrupted equivalence. The [log](frontier-replay.log) verifies all three membership checks for 4,194 proofs. Membership records proved statements with their hypotheses.

The kernel retained all 198 historical support names, exact type expressions and universe parameters. It replaced 51 theorem bodies and checked all other support values unchanged. The 320 roots, including local helpers, have empty axiom lists. The replay uses Lean's quotient primitives and includes 644 Mathlib, 4 Batteries and 3 Drk entries, all checked by the kernel. This is a historical comparison separate from the Mathlib-free geometric development.

Run the portable check from the folder containing `StateExtension.zip`.

```sh
python3 -B frontier/check_frontier.py
```

It reconstructs the selected obligations from the pinned graph, validates the combined Lean input and compares the saved evidence. A fresh replay in the original workspace uses the existing compiled libraries and Lean 4.29.1 installation specified in [archive.py](archive.py).

```sh
python3 -B frontier/replay_frontier.py
```

[The combined input](frontier-input.txt) is authoritative. The seven Lean fragments are assembled in dependency order for elaboration. Two unrelated instances are removed from instance search in this isolated run to avoid dependencies on their proof bodies. No library files are changed. The default replay compares its results to the saved evidence. The optional `--save` switch refreshes the replay files.
