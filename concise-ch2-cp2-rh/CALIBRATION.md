# What does a directional reading determine?

The opening remains [equations (4) and (5)](Directions.lean). Write \(E(k,x,y)\) for \(x\equiv_k y\). **For a geometry admitted by the earlier row criterion, \(E\) and the unit row determine both tables.** Either table already carries that unit.

A premise has two possible roles here. It can delimit the geometries for which a theorem holds. Or it can name an intermediate object that a previous theorem produces. The case of the origin illustrates the difference.

## The origin and the direction

The origin reads the entire row. From \(E\) alone define

\[
B(x)\iff\forall u,v,\quad E(x,u,v)\ \Longrightarrow\ \forall k,\ E(k,u,v).
\]

[The proof](RHCalibrationDirection.lean#L24) identifies \(B\) with having a blank row. Each nonblank reference has a transverse direction whose reading agrees with zero at that reference, although its whole row differs from zero. This rules out every nonblank reference.

[The next theorem](RHCalibrationDirection.lean#L38) then recovers (4) from (5).

\[
x\in A_k\iff B(x)\ \lor\
   \forall u,v,\quad E(k,u,v)\ \Longrightarrow\ E(x,u,v).
\]

A change of the name of a blank row has no effect on either returned table. [The proof](RHCalibrationReturn.lean#L32) treats every such name, without choosing a representative.

## The pairing

Fix one argument and change the other within its directional reading. With a blank fixed argument, the pairing is zero throughout. These two rules give a test comparing a cell \((x,y)\) with the reference cell \((a,e)\). [The entire test](RHCalibrationPairing.lean#L24) uses intermediate names and comparisons. [Its proof](RHCalibrationPairing.lean#L53) shows that a short chain suffices and that every passing chain reads the same scalar row. The proof uses arithmetic established on the admitted geometry. The test itself has no arithmetic input.

[Addition, scalar action and pairing](RHCalibrationTransfer.lean#L45) can all be read from \(E\). The mark fixes the common unit. [The two formulas](RHCalibrationTables.lean) apply the already selected cubic to that reading. The cubic occurs explicitly in the evaluator. The earlier theorem `hs_exact_four_parameters` addresses why the exponent and scale are forced for the stated observation family. Re-evaluating a formula alone does not select its exponent.

## What can vary?

[Both faces](RHCalibrationFaces.lean#L20) have identical directional readings and differ at the unit contact. [At a fixed mark](RHCalibrationFibre.lean#L23), those are exactly the two admitted contact relations with that agreement predicate. Testing contact of the unit with itself tells which relation is being read. [Changing the unit](RHCalibrationReturn.lean#L66) leaves the two tables unchanged exactly when the new name has the same row.

[The two recovery operations](RHCalibrationFibre.lean#L47) accept one table each. They take the unit from a constant row, extract contacts, form \(E\), and compute both outputs. [Repeating the calculation](RHCalibrationFibre.lean#L72) gives the original entries again. Equality here is pointwise agreement at every triple, with no rescaling.

## Which premises remain?

| Result | Input that remains |
| --- | --- |
| [Every direction together recovers row equality](Directions.lean#L17) | Any relation |
| [The two computations recover the original tables](RHCalibrationFibre.lean#L53) | An admitted solution and either one of its tables |
| [Construct the tables at some unit](RHCalibrationClosure.lean#L23) | The earlier row criterion, which includes geometric requirements |
| [Recover the longer geometric predicate](RHCalibrationPrecision.lean#L52) | A marked row geometry and single-valued reference readings on names |
| [Produce and record a working instance](RHCalibrationClosure.lean#L75) | No hypothesis |

The construction theorem for an instance does not prove that every fixed point of the two computations has the required geometry. That implication remains open for a proposed reproduction law. The longer predicate in the older package cannot discharge itself.

## Verification

[The checker](audit/check_calibration.py) separates the two computation bodies from their correctness proofs, the row criterion, the longer predicate and the closed existence theorem. The [inventory](verification/calibration/inventory.tsv) lists each new declaration and its proposition inputs. [The replay summary](verification/calibration/totals.json) includes the transitive dependencies of both computations.

Run `python3 -B audit/check_calibration.py --inventory` for a saved-evidence check. Omit `--inventory` for a fresh kernel replay with the pinned compiler and serial memory guard.
