# One fixed motion and its cyclic reading

[Main equivalence](ReturnPhaseLabDatum.lean#L59) · [Fixed mark and both kernel faces](ReturnPhaseLabDatum.lean#L75) · [Scalar argument](ReturnPhaseLabCycle.lean#L42)

This directory uses the compiled modules of the separate recurring-reading copy. All new source, build outputs, and logs are local.

## Relational statement

Fix the original incidence relation Q and keep the recurring base `rdr_base Q e o M ∧ rg_recur Q M`. The [base supplies](ReturnPhaseLabDatum.lean#L37) a paired motion P,J with P taking e to i and J taking j to e, with distinguishable comparison rows at i and j. Choose **any** such pair once.

For each paired motion A,B, let T act by running B backwards and then applying P. Starting at e, compare T followed by A with A followed by T. Ask for a choice of endpoints with the same comparison row. [The resulting test](ReturnPhaseLabRead.lean#L38) has one varying pair, and the same P is used throughout.

[The marked theorem](ReturnPhaseLabDatum.lean#L46) proves that this condition is equivalent to the full recurring datum at every eligible choice of P. [The equation](ReturnPhaseLabDatum.lean#L75) keeps the mark e and both kernel faces fixed. The reduction retains a universal condition on paired motions. The recurring base alone has yet to be shown to imply that condition.

## Why the reduction works

The [separated chart](ReturnPhaseLabChart.lean#L58) already supplies a square root of −1. It differs from its adjoint because otherwise −1 would be a squared norm, contradicting anisotropy. The marked argument works for any scalar i distinct from its adjoint. In this chart the reversed mate acts by the adjoint scalar, so the test reads

    x (i x*) = (i x*) x     for every x.

Test this at 1 + x and subtract the identity at x. The remaining equation gives x i = i x. Cancel the nonzero central factor i in the original identity to obtain x x* = x* x. The existing proofs normal_mixed, mixed_norms and centre_abelian turn these conclusions into commutativity of all scalar products. The converse follows directly from commutativity. For the particular root of −1 supplied by the chart, successful return also proves that the root is a skew unit.

## Verification

The five modules contain 17 theorems and two definitions. Every declaration has a `#print axioms` request and an empty axiom list in its local log. No independent empty-environment replay was run in this lab. To rebuild in order, run the following from this directory.

```sh
set -e
ulimit -s 65520
for name in Cycle Chart Read Pair Datum
do
  stem="ReturnPhaseLab${name}"
  sh lean.sh -s 131072 -o "$stem.olean" "$stem.lean" > "$stem.log" 2>&1
  cat "$stem.log"
done
```
