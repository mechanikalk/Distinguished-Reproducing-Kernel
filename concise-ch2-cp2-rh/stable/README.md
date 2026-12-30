# What was settled on December 17?

**Kernel selection still holds under the same formal criterion.** The [current return test](../pencil/README.md#the-test-used-for-selection) and the [December 17 local tests](../recovery/RHRecoveryTests.lean#L65) accept [exactly the same tables](RHStableReturn.lean#L133). This comparison concerns an arbitrary relation $Q$. A solution on one example would not suffice for it.

## Where the three statements enter

At commit `a8c003292` the [motion theorem](../recovery/RHRecoveryTests.lean#L42) used a step test and a shared output test. Set the two input points equal. A point agrees with itself, so each test has to supply an output. Lean also proves that the step test is [equivalent to total displacement together with preservation and reflection of directional agreement](../checkpoint/RHCheckpoint.lean#L15). The [shared output test supplies a perpendicular output](../checkpoint/RHCheckpoint.lean#L51).

The [current proof](RHStableReturn.lean#L106) recovers those local tests. It uses the same input as [cubic selection](../pencil/RHPencilSelection.lean#L57). For every unit $e$ it gives **one** $f$ that works for all three conclusions.

| Conclusion | Lean statement in the result |
| --- | --- |
| Each point has a unit displacement | For every $x$, there is a $u$ with `LocalStep Q e f x u`. |
| Each point has a perpendicular output | For that same $x$ there is a $v$ with `PathTurn Q f e x v`. |
| Displacement preserves and reflects agreement | For every direction $k$, $x\equiv_k y$ if and only if their respective displacements agree there, for every choice of those outputs. |

The forward proof goes through [extension to all rows](../pencil/RHPencilReturn.lean#L106), [return of each direction](../overlap/RHOverlapLocal.lean#L88), and [joint recovery](../checkpoint/RHBeforeSelection.lean#L40). It does not call the selected solution, its converse or the rule recording propositions in the solution. The separate historical equivalence uses the converse.

## What changed in the later question?

The full directional test returns a whole reading at once. One table $T$ works on both sides of every comparison and on every column of that direction. An empty reading is allowed. In the [weaker test](../pencil/README.md#what-the-entry-equations-already-give) the second equation only returns individual entries at points on the reference direction. The projection equality and a positive entry are retained.

Write $P_e(k)$ for the existence of an admissible comparison table containing the pair $(k,e)$. [Lean proves](RHStableReturn.lean#L80)

$$
\text{full return test}\iff
\text{weaker entry equations with a contact}
\ \land\
\exists e,\ Q(e,e)\land
\forall k,\ Q(k,k)\Rightarrow(P_e(k)\lor\neg P_e(k)).
$$

In the forward direction [the comparison is settled for every unit](RHStableReturn.lean#L57) before deriving motion. In the reverse direction settling it for one reference suffices. This equivalence does not establish that the disjunction is independent of the weaker equations. Removing it in constructive Lean remains an open question.

There is a further distinction. Equations (4) and (5) define direction and agreement. The boxed point law asks whether these recognize a whole row. [A four-point table](../checkpoint/RHMotionComparison.lean#L60) has a contact, recognizes rows and repeats that recognition exactly, yet fails the full return test. The question of what fixes the evaluation in the English statement of exact reproduction was already open on December 17.

Take $o=\varnothing$, $e=\{1\}$, $f=\{2\}$ and $d=\{1,2\}$. Contact means nonempty intersection. Every nonempty set contacts itself. Recognition therefore works, including for the blank. But the same pair $(d,f)$ [projects both to $(e,o)$ and to $(e,e)$](../checkpoint/RHBeforeSelection.lean#L127). That [link](../profiles/RHActiveLink.lean#L24) would force $o$ and $e$ to have identical rows by [cancellation under the first equality](../directional/RHBareProjection.lean#L27). They disagree at $e$. The example already fails the projection equality, so it cannot decide whether the two weaker equations together force full return.

## Geometry from the weaker equations

[The entry theorem](RHStableReturn.lean#L21) keeps the original contact table and addition graph. No comparison decision is supplied.

* [Whole row equality is stable](RHStableRows.lean#L23) under the first equality alone. A contact at either row gives a difference ending at a blank. Equality of the rows means this difference has no contact, which is a negative statement. Thus $\neg\neg(x\sim y)$ gives $x\sim y$.
* [Two transverse readings suffice](RHStableRows.lean#L47). Matching absences of contact on those two directions determines equality of the full positive rows.
* [A common increment preserves and reflects agreement of absences](RHStableRead.lean#L65). The [proof](RHStableSides.lean#L43) projects the two pairs with one common first image. Cancellation identifies the other images. The argument applies wherever the addition graph has outputs.
* On a single direction, [agreement of absences](RHStableRead.lean#L47) means $\neg\neg(x\equiv_k y)$. The proof does not convert that into positive directional agreement in general. The full theorem above gives positive agreement and total motion.

## Verification

The [checker](replay_stable.py) compares the input of the forward proof against the existing motion and selection theorems. It pins the December 17 test source to the file at commit `a8c003292` on `codex/kernel-selection`. The comparison uses the formula in that file verbatim. The checks also compare the weaker input and the addition graph to their previous versions.

All 19 new statements have empty Lean axiom lists. No source definition was added. The [replay](../verification/stable/replay.txt) checked 17,066 declarations plus 95 generated recursors in an empty kernel and rejected a corrupted forward proof. The [inventory](../verification/stable/inventory.json) includes the hypotheses of each new theorem. The [complete inventory](../verification/stable/theorems.tsv.gz) retains all 13,599 earlier statements and dependencies among 13,618 recorded theorem statements. A conditional statement is recorded with its hypotheses intact. This check gives no general rule for deleting hypotheses.

[Separate dependency checks](../verification/stable/totals.json) cover each new theorem and the existing selection and motion proofs. The proof of motion together with the December tests uses 930 theorems. The weaker geometric result uses 83. [Thirteen negative tests](test_evidence.py) check that the audit detects changes such as using the selected solution to prove motion or adding a decision to the weaker input.

Run from the package root to verify saved evidence.

```sh
python3 -B stable/replay_stable.py --inventory
python3 -B stable/test_evidence.py
```

A fresh replay uses the [audited base](../directional/README.md#verification) and a single guarded worker at 9,536 MiB. With the base already checked, run

```sh
python3 -B stable/replay_stable.py
python3 -B stable/replay_stable.py --compare
```
