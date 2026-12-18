# Does exact return force the later geometry?

**The current return equations admit a nine-point example that fails the geometric condition at every mark.** This separates two questions about the proof.

* Can the later inputs all be supplied in one constructed solution? [The existence theorem](RHCalibrationClosure.lean#L75) does this for the two returned tables and the longer geometric condition.
* Must every pair passing the same two recovery computations and the unit test satisfy that condition? [The converse fails](RHNineClosure.lean#L83), even if the two faces give identical directional readings and differ on contact at the unit.

The opening [equations (4) and (5)](Directions.lean) still define a direction and agreement in that direction for any relation. They place no restriction on which relations exist. The tests below use the [actual two recovery operations](RHCalibrationFibre.lean#L47) from the preceding development. These operations already specify how to apply the cubic and the reciprocal. The example addresses the sufficiency of those tests, leaving the selection of the operations themselves a separate question.

## A small exact calculation

Take pairs of residues modulo three. Write \(O=(0,0)\), \(I=(1,0)\) and \(h(x,y)=x_1y_1+x_2y_2\). An output \(a\) names the point \((a,0)\). The only scalars are \(0,1,-1\). Each satisfies \(a^3=a\) and each nonzero scalar is its own inverse. The [existing convention](RHCalibrationTables.lean) gives zero at the reciprocal pole.

| Pairing \(h\) | First face \((1+h)^3\) | Second face \((1-h)^{-3}\) |
| --- | --- | --- |
| \(0\) | \(1\) | \(1\) |
| \(1\) | \(-1\) | \(0\) |
| \(-1\) | \(0\) | \(-1\) |

In particular the two tables differ at \((I,I)\). Both have just one constant row, at \(O\), with value \(I\). All nine points are distinguished by their rows. The two contact relations give [the same directions and the same readings](RHNineClosure.lean#L31).

For a nonzero reference \(k\), [directional agreement](RHNineRead.lean#L40) is exactly equality of \(h(k,x)\) and \(h(k,y)\). The directional rules themselves recover [addition](RHNineAlgebra.lean#L39), [scalar action](RHNineAlgebra.lean#L77) and [the pairing](RHNinePairing.lean#L68). In the counterexample proof the small arithmetic tables provide a way to check the outputs. The recovery operations take only a single input table.

For either input \(U\) among the two faces \(K,L\), [Lean proves](RHNineReturn.lean#L37) entry by entry, with every output label fixed,

\[
\operatorname{RecoverFirst}(U)=K,\qquad \operatorname{RecoverSecond}(U)=L .
\]

## The same unit and the two kinds of turn

The pairing is anisotropic. The [plane rotation](RHNineMotion.lean#L29) \((a,b)\mapsto(-b,a)\) takes each point to a perpendicular point and preserves every label on both faces. Every nonzero point has period four.

The earlier motion test asks about pairs of motions preserving each direction. [Their classification](RHNineSigns.lean#L103) shows that both motions must act everywhere by the same sign. Both signs occur. The comparison computed through these motions [agrees cell by cell](RHNineClosure.lean#L45) with the one read from the directions. Every paired motion preserves all table labels. The original [unit test](RHNineUnit.lean#L114) holds at every mark.

A plane rotation exchanges directions. A scalar action must preserve each one. On this axis the only squares are \(0\) and \(1\). Consequently [no recovered scalar squares to \(-1\)](RHNineMotion.lean#L51). The earlier [axial witness](RHNineUnit.lean#L122) would require a single direction-preserving motion whose square sends \(I\) to \(-I\). Every such paired motion squares to the identity.

## Why changing the mark cannot help

The later row condition implies that adding the marked unit to itself three times cannot give the blank. The [proof](RHNineReturn.lean#L44) uses the original positivity result for the first two counts. Here the recovered addition satisfies

\[
e+(e+e)=O \quad\text{for every point }e.
\]

This [rules out every mark](RHNineReturn.lean#L58) on both faces. In the older terminology, `FrameUnit` holds while `FrameAccess` fails. The [combined theorem](RHNineClosure.lean#L59) lists the tests side by side. A premise that can be proved from earlier results costs no extra choice. Here the implication from these return tests to the required geometric premise is false.

The distinction concerns this precise reading of reproduction. A stronger requirement on how the whole state generates its transformation would need an independent formulation and a proof that it excludes this example. Adding the desired geometry to the opening definition would hide that question.

## Verification

Run `python3 -B audit/check_nine.py` from this folder to rebuild as needed and replay the proof. The checker runs one guarded Lean process at a time. The `--inventory` option checks the saved [theorem inventory](verification/nine/inventory.tsv) and [totals](verification/nine/totals.json) without starting Lean.

The eleven test modules contain 100 named theorems, 19 definitions including the point abbreviation, and one inductive type. All are local to the example. The independent return calculation replays 274 declarations, including 104 theorems. Its dependencies exclude the marked geometry, the longer condition, and the prior constructed model. The combined audit also checks that positive model separately from the example, with 6,724 declarations across both and 5,108 theorem statements recorded. The replay starts with an empty Lean environment at trust level zero, rejects axiom declarations and tests rejection of a corrupted existence proof. This leaves Lean's type theory and kernel as the basis of verification.
