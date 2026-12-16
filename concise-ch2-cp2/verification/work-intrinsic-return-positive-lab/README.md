# Forward incidence and return

This isolated check imports the recurring-reading development. Its [input](ReturnPositiveLabTurn.lean#L112) is equivalent to the earlier `rdr_datum` on the same relation. The [marked equation](ReturnPositiveLabTurn.lean#L131) preserves the reference and both faces.

The [reflection theorem](ReturnPositiveLabInverse.lean#L111) uses symmetry, a direction outside the reference axis, and forward reach on that axis except possibly at one label. It applies to any [pair of line motions](ReturnPositiveLabMotion.lean#L37) carrying each positive comparison forward. A preimage of the reference has a return, even if it belongs to the exceptional row. Composing the motions then fixes the reference. Positive comparisons propagate that fixed row to both components, giving reflection of every comparison.

The [turn test](ReturnPositiveLabTurn.lean#L38) requires a second forward action taking a single mark back, with a composite preserving directions. The two actions need not be given as inverses. Every earlier bridge passes the test by taking its converse. Under the axis and direction conditions, [the turn reflects incidence](ReturnPositiveLabTurn.lean#L70).

The radial trial and product test now refer to forward incidence only. Enlarging the universal product test to cover all forward pairs gives an equivalent condition in the frame. The input still requires coverage, preservation of directions, displacement with parallelism, recurrence, and the simultaneous tests. These results do not establish those conditions for a bare relation.

## Local check

With the preceding build available, run from this folder.

```sh
ulimit -s 65520
for unit in Motion Inverse Datum Turn
do
  file="ReturnPositiveLab${unit}"
  sh lean.sh -s 131072 -o "$file.olean" "$file.lean" || exit 1
done
```

All 25 theorem and 7 definition axiom reports were empty in the local checks. This folder contains no independent empty-kernel replay.
