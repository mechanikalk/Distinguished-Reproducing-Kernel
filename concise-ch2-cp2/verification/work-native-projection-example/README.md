# Quadrance, complementary spread and the recovered sum

The [70-line Lean example](ProjectionArithmetic.lean) starts from either of two hypotheses in the [whole-table development](../work-native-whole-return/whole-return.md).

* [SharedEdge.projection_arithmetic](ProjectionArithmetic.lean#L27) starts with a marked incidence site and a specified edge shared with the table constructed from its probe symmetries.
* [Reproduces.projection_arithmetic](ProjectionArithmetic.lean#L58) starts with an occupied table on a marked incidence site and pointwise agreement with the full-table update.

For each point pair, project out and back starting at the unit. Call the result \(s\). The point \(q\) that completes it to the unit under the geometric sum is the quadrance. The proof identifies both values with the compact projective definitions and proves existence and uniqueness. It then checks the same identity in three ways.

\[
   s +_{\rm geometry} q = e,\qquad
   s +_{\rm spread\ graph} q = e,\qquad
   s +_{\rm quadrance\ graph} q = e .
\]

Here \(e\) is the unit. The project uses the complementary spread convention. Each graph covers **all pairs**. The constructions recover the same compact kernel, the arithmetic of points on the unit axis, powers at generated exponents and the two bit operations. Inversion requires a nonzero scalar.

Neither starting hypothesis supplies a measurement table or arithmetic operations. The geometric site and the return rule remain part of the hypotheses. [Open questions](../work-native-whole-return/foundation-progress.json) include explaining why primitive reproduction would select those requirements.

Run `python3 -B check.py` from this directory in the recorded Lean 4.29.1 workspace. The [checker](check.py) verifies the previous checkpoint, compiles this separate example with warnings as errors, runs the two proofs through the empty-environment kernel checker and compares the [replay inventory](example-audit.json). The 3,762 submitted declarations exclude axioms and Lean's natural numbers. Lean's kernel rules still apply.
