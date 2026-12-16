# Which part of the two kernels is selected?

**A marked returning plane fixes both signed formulas. Any two such planes also have a unique arithmetic comparison on the scalars generated from the marks. Both kernels agree there. The full tables can still be inequivalent.**

Let \(Q,e,f,o\) be a frame with the existing return law and start conditions. Here \(e\) denotes the multiplicative unit and \(o\) the additive zero. A generated scalar is one obtained from \(o,e\) by the geometric operations of addition, negation, multiplication, inversion of nonzero values and nonnegative square roots. The starting definition is the least class closed under those rules, expressed by quantifying over all closed predicates. No condition requiring every scalar to be generated has been added to the datum.

## What the theorems say

1. **Fixed frame.** The earlier theorem `rf_signed` identifies the tables of every `rf_observe` with the compact cubic and the reciprocal cubic of the two signed forms. For generated self-adjoint inputs \(x,y\), put \(p=xy\). The [evaluation theorem](ReturnGeneratedValues.lean#L114) identifies their values with the readings of
   \[
     (1+p)^3,\qquad \operatorname{inv}_0((1-p)^3),
     \qquad \operatorname{inv}_0(0)=0 .
   \]
   Away from zero the second operation is ordinary inversion. The convention at the pole is part of the existing total table. On the whole plane the product \(xy\) is replaced by the projective pairing.
2. **Between frames.** The [unique comparison](ReturnGeneratedComparison.lean#L78) is total in both directions on the generated parts. It matches the marks, preserves and reflects sums, products, incidence and norm comparisons, and agrees with every full fixed-line comparison wherever the input is generated. Uniqueness means pointwise logical equivalence of the graphs. The [two-table theorem](ReturnGeneratedTables.lean#L85) proves that both outputs stay in these parts and that the graph preserves and reflects both tables, including their third coordinates.
3. **Where the agreement stops.** In [one closed theorem](ReturnGeneratedRecord.lean#L53) two histories agree on those restrictions and match \(d=e+e\). Both satisfy the unit condition, the skew phase, all axial square roots, growth covering every finite batch, and the stated thermal tests. One records a compact value \(d\) at some finite stage. The other never does. No relation total in both directions on the full point sets can carry even one of the two tables. Having the scalar \(d\) and attaining \(d\) as an output are distinct properties.
4. **An explicit extra scalar.** The compact reading of \(d\) requires a cube root of \(d\) by the earlier range theorem. [No generated scalar](ReturnGeneratedWitness.lean#L54) cubes to \(d\). [A larger example](ReturnGeneratedWitness.lean#L68) has an actual self-adjoint \(x\) with \(x^3=d\) outside that closure. Its ground field starts with \(\mathbb Q[\sqrt[3]{2}]\) before adjoining square roots. The other ground field starts with \(\mathbb Q\). Both planes use complexified fields. This is a difference between two solutions that already have the skew phase.
5. **Full equivalence to a reference.** The [classification theorem](ReturnGeneratedClassification.lean#L54) constructs a solution whose self-adjoint line is generated. An arbitrary solution is equivalent to this reference as a pair of tables if and only if every self-adjoint scalar in its witness frame is generated. This criterion is [independent of the frame](ReturnGeneratedCriterion.lean#L83) and [fails in general](ReturnGeneratedClassification.lean#L70). It characterizes the class of the reference. It does not characterize every possible larger extension or single out the analytic complex plane. Imposing it would rule out a real cube root of two.

## How the comparison is built

The proof uses the rational square-root tower already constructed in the project as a common index for readings. It imposes no external field on the plane.

- [Rational readings](ReturnGeneratedRational.lean#L122) begin with geometric numerals and fractions. The [quadratic extension](ReturnGeneratedQuadratic.lean#L109) interprets \(a+b\sqrt d\) by the corresponding field operations. The [order argument](ReturnGeneratedStep.lean#L103) selects the nonnegative root.
- [Each finite stage exists](ReturnGeneratedTower.lean#L74). [Agreement on a stage](ReturnGeneratedStages.lean#L76) and [coherence between stages](ReturnGeneratedCoherence.lean#L75) allow representatives to be related without choosing one map for each stage.
- [The image theorem](ReturnGeneratedClosure.lean#L63) proves both inclusions. Induction over the tower puts each reading in the closure. Closure of the image under the five rules gives the reverse inclusion. [Pairing readings of the same number](ReturnGeneratedComparison.lean#L54) then supplies the comparison whose uniqueness was proved separately.

[Finite recording](ReturnGeneratedRecord.lean#L72) records the shared comparison, the failure of universal generation and the recording rules at arbitrary finite depths. An implication retains its hypotheses when recorded. Lean's inference rules are still used. These results concern the present formal return law. They leave the derivation of that law from a weaker primitive datum and analytic completeness open.

## Scope of verification

The [statement inventory](generated-inventory.md) covers 108 theorems and 13 definitions in 24 modules. Every one has an empty axiom list. The [replay](generated-replay.log) checked 9,220 submitted declarations, including 7,009 proofs, plus 102 additional recursors in an initially empty environment at trust level zero. It rejected a deliberately corrupted proof. The checked closure excludes Mathlib, placeholders, opaque declarations, quotient primitives, Classical.choice, propext and Quot.sound. The source modules import the earlier local proofs. A fresh replay needs those compiled predecessors. The empty environment is the target of kernel replay.

The [input inventory](generated-inputs.md) prints the comparison and the definitions on which it rests. The [audit file](generated-audit.json) gives the complete signatures. Counts below are overlapping dependency sets, including their roots.

| Audit key | Count | What was checked |
| --- | ---: | --- |
| `basis` | 25 | The comparison predicate |
| `plain` | 1,065 | Pointwise uniqueness given two comparisons |
| `direct` | 7,143 | All 18 declarations in the rigidity and criterion modules without concrete field constructions |
| `weak` | 1,947 | Existence of each finite interpretation |
| `chain` | 2,056 | Equality of the image and the generated part |
| `readings` | 3,013 | Canonical comparison and both signed tables |
| `operators` | 9,100 | Reference classification, strict extension, common restriction, disagreement and recording |

The [historical ledger](generated-history.json) retains 4,908 of 7,343 earlier statements. The 2,435 unresolved entries are separate from the new comparison results. The [predecessor archive](ReturnCubicLine.zip) contains the two field constructions and earlier replays.

The offline inventory and archive check runs with

~~~sh
python3 -B check_generated.py
~~~

To re-elaborate with the local Lean 4.29.1 toolchain and [compiled predecessors](lean_path.txt) and compare the resulting replay, run

~~~sh
ulimit -s 65520
python3 -B replay_generated.py
~~~
