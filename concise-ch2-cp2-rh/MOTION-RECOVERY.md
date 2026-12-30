# What has to be supplied for kernel selection?

The [archived Lean input](../concise-ch2-cp2-modular/Datum.lean#L5) explicitly requires a frame. In the [equivalent formulation](recovery/RHRecoveryDatum.lean#L22), the global frame, displacement and turn are conclusions. The local consistency tests still carry mathematical content.

## What the archived input says

* A **motion** is a relation with an output for every input and an input for every output. Each input and its output belong to the same directions. A pair of motions must also carry contacts forward when applied to the two slots. Two cells read alike when every such test gives the same answer.
* A **frame** witnesses a way of reading the whole relation from a mark $e$. The relation is symmetric. A shift takes $o$ to $e$ and preserves directional agreement at every live direction. Each name on the marked axis is $o$ or is singled out by a paired test. The [unique blank property of $o$](RHFrameOrigin.lean) follows.
* The frame also supplies a point $f$ with no contacts on the marked axis and an onto, everywhere-defined turn carrying $f$ to $e$. The turn preserves and reflects contacts and keeps the marked readings. Each shifted output must be visible on the first axis, meet the unit exception, or meet the second-axis and turn test. The [exact alternatives](../concise-ch2-cp2-modular/Datum.lean#L29) matter. The definition of a turn specifies no order.
* Finally, using the same motion in both slots of any admissible pair must preserve every reading in the marked row.

## What the new proof uses

[Equations (4) and (5)](Directions.lean) define directions and agreement from $Q$. At a reference point $e$, [`recovery_tests`](recovery/RHRecoveryTests.lean#L65) characterizes a normalized solution by the following joint conditions.

1. Each cell can be reproduced from two opposite [readings](RHReadingRaw.lean#L18), with the original contact and every comparison at $e$ recovered.
2. There exists a self-contacting $f$ such that agreement in every direction is reproduced by the [local construction](RHLocalUnit.lean#L53). Precisely, the two inputs agree if and only if some output of the first agrees with every output of the second.
3. At the **same** $f$, lying in the direction of $k$ and agreeing there with $k$ is equivalent to sharing a [perpendicular test output](RHBlankTest.lean#L23) with $k$.

Paired motions still occur as [comparison tests](RHRepeatReading.lean#L10). A live reading requires a successful test. No particular shift or turn is passed in. [`recovery_motion`](recovery/RHRecoveryTests.lean#L42) proves that the perpendicular test itself is an onto contact symmetry, with three forward steps giving its inverse. It also proves the boxed point-recognition law.

[`recovery_select`](recovery/RHRecoverySelection.lean#L23) obtains the cubic graphs at every diagonal contact. The exponent is the row of the threefold sum of the unit. This conclusion works with equal rows even when names repeat. To recover the literal archived input for either presentation, [`recovery_frame`](recovery/RHRecoveryClosure.lean#L25) retains the presentation check on [`ContactLevel`](RHBareInput.lean#L22) and the requirement that equal rows on the selected axis have equal names. It produces a unique blank and the [canonical shift](RHFrameShift.lean#L18). At the recovered mark every admissible shift agrees with it on output rows.

## Why the consistency question remains

The [four-coordinate example](recovery/RHRecoveryBoundary.lean#L47) preserves every Hermitian value under the paired tests. It satisfies cell return, the boxed law, a four-cycle and a perpendicular motion simultaneously. Yet no mark yields a normalized solution. At the [blank input](RHSelfFour.lean#L106) the construction allows both $e$ and $e+e_3$. A directional reading separates them. This is a concrete obstruction to deducing the local laws from that combination alone.

A [separate example](recovery/RHRecoveryBoundary.lean#L24) satisfies the archived requirement on simultaneous motions, has a single-valued table invariant under all archived paired tests, and grows by restriction of one ambient table. It admits no frame. The archived paired test requires forward preservation of contacts. The four-coordinate example uses the newer paired test, which requires preservation in both directions.

The [existence theorem](recovery/RHRecoveryClosure.lean#L55) supplies a model and records its local laws by membership. Existence for one relation does not establish these laws for every relation satisfying the shorter principle.

## Verification

Run `python3 -B audit/check_recovery.py --inventory` from this directory to check the saved evidence, or omit `--inventory` to repeat the serial kernel replay. The [inventory](verification/recovery/inventory.tsv) lists the proof arguments. The five files add ten theorems and no user-written definitions. The inventory lists Lean's generated pattern match for `recovery_axis` separately.
