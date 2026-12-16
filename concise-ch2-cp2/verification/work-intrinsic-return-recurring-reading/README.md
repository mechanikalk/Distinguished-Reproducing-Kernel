# Positive comparisons, growth and exact return

[Datum](ReturnReadingCriterion.lean#L39) · [Recovery](ReturnReadingTower.lean#L39) · [Reading back the rules](ReturnReadingClosure.lean#L39) · [Proof dependencies](reading-scopes.md) · [48 local theorems](reading-inventory.md) · [Every recorded type](paired-inventory.md) · [Historical audit](historical-statements.md)

This is a separate successor to the orbit-contact development. The [equivalence](ReturnReadingCriterion.lean#L56) preserves the original relation \(Q\). The [sharper equivalence](ReturnReadingFrame.lean#L76) preserves the reference \(e\), the origin candidate \(o\) and the actual displacement \(M\). No new models are admitted or excluded. The [fixed-reference equation](ReturnReadingCriterion.lean#L64) determines both cubic tables pointwise at a valid mark.

## What the datum still asks for

The [base](ReturnReadingFrame.lean#L40) uses symmetric binary incidence \(Q\), the parallel displacement taking \(o\) to \(e\) and the earlier requirement that any contact of \(e\) can be moved into its direction by an incidence-preserving bridge. As before, at each step the old point meets \(e\) or the new point meets a radial probe of \(e\). There is a point \(f\) missing every radial probe of \(e\), and a bridge \(D\) taking \(f\) to \(e\). In addition the following tests operate jointly.

1. **Visibility.** A row silent on the two directions \(e,f\) has no positive comparisons anywhere. This is a negative implication on the table. It neither names an empty row nor supplies a decision procedure.
2. **Preservation.** Each radial target \(a\) is \(o\) or admits paired line motions \(H,J\) preserving and reflecting incidence. The two product orders with \(D,H\) must pass the earlier overlap test. The [new target test](ReturnReadingPreserve.lean#L38) requires that any label retaining all the positive comparisons of \(e\) after two column steps of \(J\) must equal \(a\). This is a uniqueness implication. No endpoint, isolating column, or separate test on negative readings is supplied.
3. **Stationary points.** If \(M(x,x)\), some positive comparison absent at \(x\) must recur somewhere after two steps. This [test](ReturnReadingCentre.lean#L68) refers only to \(Q,M\). One can equivalently [test for new comparisons or a comparison lost and immediately regained](ReturnReadingCriterion.lean#L84).
4. **Products.** For each pair of simultaneous line motions \(D,H\), compare \(H\) with its transport through \(D\). On each of two passes, the transported relation may be read in either direction, independently. A positive comparison must recur after the two passes. [The proof](ReturnProdLabReturn.lean#L66) recovers the earlier oriented condition. It uses intermediate geometry derived from the frame.

The expression for the new datum uses 15 project definitions and two project structures. These are vocabulary counts. The requirements are mathematical restrictions on \(Q\). A derivation of all of them from unrestricted exact reproduction and growth is still missing.

## Why positive comparisons suffice

For every occupied row \(x\) there are two columns \(u,v\) such that for every \(z\)

\[
  Q(z,u)\land Q(z,v)
  \quad\Longleftrightarrow\quad
  \forall t,\;Q(x,t)\leftrightarrow Q(z,t).
\]

[Two positive readings](ReturnReadingPreserve.lean#L90) imply agreement on all columns. The reverse follows by applying agreement at the two chosen columns. Repeated names for a row are allowed. At the reference, the proof uses one radial contact and a second contact obtained by crossing the two directions. A bridge and a paired motion transfer the test to every live direction.

Consequently [inclusion of positive contacts](ReturnReadingPreserve.lean#L109) between an occupied row and another row in a fixed table forces equality of the rows. An initially empty row is an essential exception. This result concerns the same column labels within one table.

There is no use of this recovered theorem to assume its own input. First, totality of the paired motion and preservation force the actual second endpoint and the reflection law by [the target argument](ReturnReadingPreserve.lean#L42). Visibility then [forces the empty origin](ReturnReadingOrigin.lean#L168) and [all the former isolating trials](ReturnReadingView.lean#L107). The two-column theorem enters the converse, which proves the new test from the previous geometry.

## Growth and freezing

[The motion theorem](ReturnReadingGrowth.lean#L61) establishes the following equivalence under the base conditions alone.

* If there is a stationary label, a reading that it lacks recurs somewhere after two steps.
* Either every radial start eventually acquires a new positive comparison, or some comparison is present, absent and present again on three successive states.

A fixed point makes it possible to center the square of the motion at that point. [One recurring reading](ReturnReadingCentre.lean#L38) which the fixed point lacks then forces \(M(e,o)\) and \(Q(e,e)\). In the growing case no row stays put. The motion and reference recovered by this test satisfy the previous orbit calibration.

A [checked example](ReturnReadingClosure.lean#L116) keeps \(Q,o\) fixed and changes the mark and displacement. The history from the origin grows at every step in the second presentation. Another point stays frozen and no positive comparison can be lost and immediately regained. This is why growth at just the origin cannot replace the test everywhere.

[The history theorem](ReturnReadingHistory.lean#L40) concerns the normalized motion \(N\) of the solution. Starting at \(o\), every positive time \(n+1\) adds a row absent at every earlier time. Two columns of the first table's link relation test for exactly this row. Their additive opposites perform the same test on the other link relation. Along any trajectory from the origin the two tests hold together exactly at \(n+1\). This is a pair of positive tests at every step. An individual column may have been positive before. The previous one-column result still gives a fresh single reading within one or two steps.

History retains earlier rows and their comparisons on the same tables. A single live row cannot grow by strict inclusion at fixed coordinates. These statements do not show thermodynamic evolution or derive the original growth requirement from a temperature bound.

## Membership and limits

[The recovery theorem](ReturnReadingTower.lean#L39) takes only the reduced datum. It retains the arithmetic and separated chart, the two cubic tables on the original point type, matching quadrance and spread, point logic, the unique uniform unit on the chart, axial phase and formal response at \(3/2\). Each returned link relation satisfies the same datum at the same marks. The two actual displacements are the normalized motion and that motion with its input negated.

[The common recording](ReturnReadingClosure.lean#L39) includes the three marked inputs, the two-column time test, the reference criterion and the reading rule. The [existence theorem](ReturnReadingClosure.lean#L83) supplies one solution for all propositions and all finite depths. [The membership equivalence](ReturnReadingClosure.lean#L73) retains all hypotheses. At depth zero a statement is the original Lean proposition. Repeated recording does not create a proof of an antecedent or derive Lean's own inference rules.

A [completion test](ReturnReadingClosure.lean#L93) can fail, and [two admissible solutions](ReturnReadingClosure.lean#L101) disagree on the interior test at twice the unit. The analytic uniqueness of CH²/CP² remains open. The [earlier ledger](historical-statements.md) has 2,435 outstanding names out of 7,343. The present audit adds no historical credit.

## Verification

All 48 local theorems and four definitions in 14 modules have empty axiom lists. The [file receipts](module-check.log) check elaboration in a fresh directory. The three proof replays start in empty Lean 4.29.1 kernel environments with no imports, no constants and trust level zero. Each negative control rejects a corrupted proof. The smaller replays agree with the exact corresponding dependency sets recomputed from the full graph.

| Replay | Submitted declarations | Theorem proofs | Additional recursors |
|---|---:|---:|---:|
| [Marked equivalence](reduction-replay.log) | 574 | 428 | 8 |
| [Entire input equivalence](criterion-replay.log) | 1,389 | 1,093 | 25 |
| [Full graph](reading-replay.log) | 10,764 | 8,294 | 105 |

The marked equivalence reaches neither the intermediate `Spine` geometry nor `Nat`, `Bool`, the cubic formulas or the final chart. The entire input equivalence reaches `Spine` in the derivation for products, while still excluding those four later ingredients. The growth equivalence also uses the intermediate geometry along `rdr_growth` → `rdr_alternatives` → `mt_growth` → `mt_gain` → `mt_clean` → `Spine`. The [calibration equivalence](ReturnReadingFrame.lean#L71) precedes this step. The full tower uses natural numbers for paths and recording depths and Booleans to select the face.

The full graph checks 10,869 declarations including generated recursors. The audit rejects axioms, proof holes, quotient primitives, Mathlib and the excluded family-search declarations. Some excluded modules occur on the earlier import path. Model roots are separated from abstract recovery. Exactly 5,735 theorem proofs occur in recovery, 455 more in other abstract results and 2,104 more in the extended audit including constructed examples. All 8,294 original theorem types, with their hypotheses intact, were recorded at all pairs of finite depths under the solution predicate. The count excludes the generated recording checks.

The recovery and other abstract proofs are checked with a ban on the constructed field models. The unconditional solution and the example with a second mark are checked separately within the same full replay. Each diagnostic closure is checked against its permitted parent graph and independently recomputed from the direct dependency edges. The offline checker pins the inherited declarations, types, owners and dependency edges. The live check also compares all 10,709 of them with the predecessor report.

Run `python3 -B check_reading.py` for the offline verification of saved evidence. The archive supplies the Lean sources for this step and the pinned predecessor input. Replaying the actual proofs requires the prebuilt predecessor objects and Lean toolchain referenced by `lean_path.txt` and `lean.sh`. The live history check also needs the 42 predecessor reports. Use these commands from this directory.

```sh
ulimit -s 65520
python3 -B check_modules.py
python3 -B replay_reduction.py
python3 -B replay_reduction.py --criterion
python3 -B replay_reading.py
python3 -B check_reading.py --history
```
