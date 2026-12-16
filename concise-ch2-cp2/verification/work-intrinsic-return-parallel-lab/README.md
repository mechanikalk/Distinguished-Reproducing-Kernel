# Forward preservation of equal readings

This isolated successor to the contact-projection development gives a [new datum](ReturnParallelLabDatum.lean#L38) on the same relation. In its [displacement rule](ReturnParallelLabShift.lean#L36), a total onto correspondence carries equal readings at each live direction to equal readings. The input no longer states a converse for that rule.

The [local contact test](ReturnParallelLabRead.lean#L37) changes at the same time. Each contact with the reference must admit a turn onto its axis. When the displaced contact is silent in the transverse direction, that turn must work for every contact with a similarly silent image. The old experiment supplies this test by reflecting just this one class. The proof does not establish that deleting reflection alone from the old experiment would suffice.

The distinguishing pair already present in the product test excludes a stationary axis. The [empty-row argument](ReturnParallelLabEmpty.lean#L73) excludes an isolated occupied loop by propagating its preimage through shared positive comparisons. The transverse quiet class then identifies the reference direction. A forward map fixing the empty row [preserves each direction](ReturnParallelLabStage.lean#L117). By [normalizing at two marks](ReturnParallelLabReflect.lean#L99), every forward map of the stated kind [reflects equal readings](ReturnParallelLabReflect.lean#L119). This works before applying either recurrence or the universal product test.

The [marked equivalence](ReturnParallelLabDatum.lean#L46) retains the actual displacement and the reference and origin labels. The [full equivalence](ReturnParallelLabDatum.lean#L55) keeps the distinguishing witness and its product test together. Neither result supplies existence from a bare relation.

## Local verification

With the contact-projection build available, run from this folder.

```sh
ulimit -s 65520
for name in Shift Empty Stage Reflect Read Datum
do
  f="ReturnParallelLab${name}"
  sh lean.sh -s 131072 -o "$f.olean" "$f.lean" || exit 1
done
```

All 32 theorems and 5 definitions have empty axiom reports. This folder contains no independent empty-kernel replay.
