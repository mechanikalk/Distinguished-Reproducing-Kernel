# A common generated plane in every solution

**The [selection theorem](ReturnSubplaneRecord.lean#L66) constructs one returning plane and proves that it has a copy in every solution of the current formal return law.** This is a statement about a whole two-coordinate plane, including points off the scalar axis. The larger examples still need not be equivalent to this plane.

## What is preserved

[The copy](ReturnSubplaneCopy.lean#L52) is a relation on the actual point names, total on the reference plane. This convention allows repeated names for an off-axis row. It takes the unit to the unit and preserves and reflects

- incidence recovered from the compact table, and both signed tables including their output coordinates
- addition, subtraction, multiplication, exponentiation in the project's recursive sense, both truth operations and inversion on its domain
- quadrance and spread for both signs, and the compact measurements read directly from the table.

All outputs of either table on corresponding input pairs in the larger solution are in the image. The [domain calculation](ReturnSubplaneForms.lean) treats the hyperbolic measurement only where its denominator is nonzero. The [table calculation](ReturnSubplaneDual.lean#L46) separately respects the existing convention for the reciprocal at zero. [Both tables recover the same compact quadrance and spread](ReturnSubplaneFrame.lean#L48). No equality between compact and hyperbolic metrics was assumed.

The proof starts from the [universal reference](ReturnSubplaneUniversal.lean#L72), whose fixed line is the previously constructed square-root closure of the rationals. It lifts a comparison of those fixed scalars to complex coordinates and then to both grid coordinates. [Exactly two scalar comparisons](ReturnSubplaneRigidity.lean#L105) exist up to pointwise equivalence, related by conjugation. [Choosing the image of a skew unit](ReturnSubplaneImage.lean#L56) fixes the scalar comparison. The [point image](ReturnSubplaneImage.lean#L94) is the same for either orientation in the chosen frame. No uniqueness of all embeddings under arbitrary changes of frame is asserted.

## What is generated

For a fixed marked plane, consider all predicates containing the unit and [closed under these constructions](ReturnSubplaneClosure.lean#L49).

1. Take sums, negatives, products and inverses whenever defined.
2. Include every square root of an included scalar.
3. Form every point of the given grid from two included coordinates.

These clauses test a predicate on the plane. They impose no new closure or generation premise on the return law. The zero and skew unit [follow within each predicate](ReturnSubplaneLeast.lean#L48). The operations and the grid still refer to the marked geometry. The theorem does not construct a geometry from a bare symbol for one.

[The least such part](ReturnSubplaneLeast.lean#L82) consists precisely of the grid points whose two complex coordinates each have both fixed components constructible from the marks. The [root argument](ReturnSubplaneClosure.lean#L79) shows why taking *all* square roots in a larger solution stays in this part. The source supplies a root and the only other possibility is its negative. [Adding both kernels and all defined quadrance and spread outputs](ReturnSubplaneFeedback.lean#L87) leaves the least part unchanged.

The constructed copy [covers the entire target](ReturnSubplaneRecord.lean#L66) exactly when every self-adjoint scalar of its frame is generated. This equivalence is a criterion for coverage. The return law permits a proper image.

## Where generation stops

The [strict example](ReturnSubplaneStrict.lean#L51) uses the existing growing history over the complexification of a larger ordered field containing a real cube root of two. That root eventually belongs to every later state. It lies outside the least closed part even after feedback.

The doubled unit belongs to every copy of the reference plane. [No cube root of it](ReturnSubplaneGap.lean#L63) belongs to any such copy. The proof applies to any source-total comparison carrying the unit, addition and multiplication from a source without that root. If a preimage existed, multiplication would supply its square and reflect the cube equation. In the larger history, a finite compact comparison returns the doubled unit. [Both inputs cannot lie in any one copy](ReturnSubplaneGap.lean#L84). This separates closure under forward evaluation from finding inputs for a prescribed output. The latter operation has not been added to the datum.

[Finite recording](ReturnSubplaneRecord.lean#L82) places the existence of the copy, the feedback equivalence and the recording rules back in both tables at arbitrary finite depths. Recording an implication retains its hypotheses. Selection of the analytic complex plane and derivation of the full formal return law from a weaker primitive datum remain open.

## Verification

The [inventory](subplane-inventory.md) gives the statements of all 102 new theorems and all nine definitions in 23 modules. Every new declaration has an empty axiom list. The [construction inputs](subplane-inputs.md) include the closure predicate, all its underlying project definitions and the remaining logical primitives.

The [kernel replay](subplane-replay.log) checked 9,160 submitted declarations, including 6,957 proofs, plus 102 recursors in a fresh environment at trust level zero. It rejected a deliberately corrupted proof. The [dependency audit](subplane-audit.json) contains full signatures and overlapping dependency sets for these roots. Each scope counts just the declarations reached from its specified roots, so the total can differ from that of the [predecessor](ReturnGenerated.zip).

| Audit key | Count | Scope |
| --- | ---: | --- |
| `basis` | 20 | The construction predicate |
| `plain` | 65 | The two signed output tests and their measurements |
| `direct` | 7,157 | 95 new declarations whose proofs use no concrete field model |
| `weak` | 2,194 | Existence with chosen orientation, the conjugate alternative and the common image |
| `chain` | 7,946 | Leastness and feedback |
| `readings` | 8,683 | Universal copy and the condition for full coverage |
| `operators` | 8,947 | The strict example and recording |

The checked closure excludes Mathlib, opaque declarations, placeholders, quotient primitives, Classical.choice, propext and Quot.sound. The proofs still use Lean's inference rules. The [historical ledger](subplane-history.json) retains 4,908 of 7,343 earlier statements, leaving 2,435 unresolved. Its counts are separate from the new declarations.

Run the offline inventory and archive checks with

~~~sh
python3 -B check_subplane.py
~~~

Fresh elaboration of these sources uses the local Lean 4.29.1 toolchain and [compiled predecessors](lean_path.txt) before the separate kernel replay in an empty environment.

~~~sh
ulimit -s 65520
python3 -B replay_subplane.py
~~~
