# A joint reduction of historical proposition equalities

[The 153 helper statements](legacy-input.txt#L6292) · [24 retained premises](legacy-input.txt#L6447) · [Joint proof](legacy-input.txt#L6633) · [Audit](legacy-audit.json)

## One rule accounts for 119 helpers

The 153 historical helpers in `open_filtered` include 17 copies of seven tests on numerals, products, powers and casts. Their conclusions use literal equality of propositions. The arithmetic [equivalence](legacy-input.txt#L6168) works at an arbitrary common carrier universe. It says that all 119 statements together are equivalent to just the product test `t004`.

* The [numeral rule](Rules.lean#L9) applies to an arbitrary type and arbitrary interpretations of two and zero. Consequently for any two distinct elements it identifies their equality proposition with False.
* Conversely the product test only requires a multiplication, a zero and no zero divisors. For any distinct x and y, take y as zero and make every product x. This [constant multiplication](Rules.lean#L16) satisfies the no-zero-divisors condition because the product can never equal y. Applying the test to x times x recovers the numeral rule.
* Now elementary nonvanishing proofs suffice for the remaining tests. The numeral rule turns each nonvanishing result into the requested equality with False.

The unresolved part is exactly that last change from a refutation to a literal proposition equality. Neither the product rule nor the numeral rule has been assumed as a kernel axiom.

## All 153 helpers and the ten further targets

At the [listed instances](targets.txt), 24 of the 153 helpers imply all 153. The 24 are therefore equivalent to the 153 together with eight further arithmetic statements and two constructive search statements, by the [joint proof](legacy-input.txt#L6633). The last ten consequences use the three-rule reduction from the pinned earlier archive. The 24 are sufficient. No minimality claim is made.

Beyond arithmetic and repeated statements, the [additional reductions](Rules.lean#L83) use the product zero test with De Morgan's law, and list append membership with singleton membership. For a star operation, the division rule gives stability of equality between two propositions. If the original value is zero, substitution equates the two tests. Otherwise the numeral rule reduces both equality tests to False.

Each line of [targets.txt](targets.txt) gives the index, original name, representative index and universe levels used in the joint proof. A dash denotes a monomorphic statement. The checks of all historical expressions use the original polymorphic binders and universe parameters. Only the joint implication specializes these to the listed levels. The 119-case reduction has its own polymorphic proof.

## Limits and verification

There are **zero new unconditional historical proofs**. The new equivalences retain their assumptions. They narrow the remaining work on the original statements. The exact-type comparisons expand the existing generated proof argument in the affine tail identity. None of the 163 historical proof constants is present in the independent replay.

Two fresh replays produced the same [report](legacy-audit.json) and [log](legacy-replay.log). Each kernel started with no imports at trust level zero and checked 7,332 declarations including 4,484 submitted proofs. The 19 theorem roots and 156 definition roots all have empty axiom lists. Corrupted variants of all 19 new theorems were rejected. Three recording checks cover the submitted proofs with their hypotheses retained.

The arithmetic reduction reaches 612 declarations. The implication from 24 to 153 helpers reaches 797. Neither uses quotient primitives or opaque definitions. The joint implication including the additional ten consequences reaches 2,438 declarations and includes primitive quotients, two opaque definitions and selected Mathlib, Drk and Batteries declarations. It is separate from the intrinsic geometric proof.

For the offline check leave the pinned archive one directory above this folder. Fresh replays use Lean 4.29.1 and the historical libraries on the original installation.

```sh
python3 -B check_legacy.py
ulimit -s 65520
python3 -B replay_legacy.py
```
