# Did the selection criterion change?

The [table formulation](../profiles/README.md) now derives the paired changes of names from agreement of complete directional readings. [Its two equalities](../profiles/RHViewsProduct.lean#L134) and the [earlier comparison](../profiles/RHViewsForward.lean#L75) accept exactly the same nonempty tables.

**The three motion laws are conclusions of the current return equation.** At a given unit the equation is [equivalent to the December 17 tests](RHBeforeSelection.lean#L162). A proof that starts by taking those tests as arguments is an intermediate step. To check the inputs, start at [the return equation](RHBeforeSelection.lean#L14).

| Claim | Where it is proved |
|---|---|
| A unit exists as soon as the table has a positive entry | [`before_selection_point`](RHBeforeSelection.lean#L22) |
| Every point has a unit displacement and a perpendicular output | [The same two marks work for all points](RHBeforeSelection.lean#L49) |
| Displacement preserves and reflects directional agreement | [The equivalence holds for every direction and every pair of outputs](RHBeforeSelection.lean#L50) |
| The same input selects both cubic graphs | [`opposed_select`](../opposed/RHOpposed.lean#L344) |

One name can cause confusion. [`Contact.Motion`](../RHRepeatReading.lean#L10) describes a change of names that covers every input and output and preserves membership in each direction. Even the identity qualifies. The return equation tests paired changes of names. The [unit displacement](../RHLocalUnit.lean#L53) and [perpendicular output](../incidence/RHIncidenceTests.lean#L30) are different relations whose existence at every point requires proof.

## What follows before selection

The [current rule](RHBeforeSelection.lean#L14) tests each entry of $Q$ by following links between ordered pairs and comparing two opposite changes of names. It uses only $Q$. It specifies **how to evaluate** the table. Equality by itself does not specify that operation.

* [The point law](RHBeforeSelection.lean#L22) follows even for an empty table. A positive entry anywhere is equivalent to the existence of a unit.
* [At each unit](RHBeforeSelection.lean#L40), one and the same second mark works for the December 17 tests, a displacement and perpendicular output at every point, and preservation **and reflection** of agreement in every direction. Three turns give the inverse of one turn.
* [The projection to the December 17 tests](RHBeforeSelection.lean#L71) concludes exactly the right side of [the historical theorem](../recovery/RHRecoveryTests.lean#L65). The forward proof never invokes a selected solution or proposition recording. [The reverse implication](RHBeforeSelection.lean#L162) separately uses the historical solution characterization. The two criteria accept the same normalized table at the same unit.

The existence of an example, selection for a given evaluation, and justification of the evaluation from the English principle are separate questions. Only the last of these remains open here.

## Earlier formulations

**For the same normalized table and the same unit, the December 17 criterion and the single-probe criterion are equivalent.** [Lean proves this in both directions](RHCheckpoint.lean#L61). It compares the tests through their common characterization of a solution. It does not presume that the second mark or the witnesses for each test are identical.

| Stage | What it requires | What follows |
|---|---|---|
| December 16 archived input in `Datum.lean` in the base archive | A shift preserving agreement, a turn and further frame conditions | Selection for that input |
| [December 17 local comparisons](../recovery/RHRecoveryTests.lean#L42) | Returned readings, a second self-contact, a comparison of steps and a shared-output test | Global perpendicular motion and its inverse |
| [Single-probe evaluation](../axisread/RHAxisReadMotion.lean#L20) | Equality under the [specified evaluation](../SINGLE-PROBE.md#the-short-equation) and one positive entry anywhere | A unit, a second reference, both outputs at every point and the agreement needed for selection |
| [Current return equation](RHBeforeSelection.lean#L14) | Equality under the [paired comparison](../OPPOSED.md#the-equation-in-english) and one positive entry anywhere | A unit, all the December 17 tests and all three motion laws before selection |

## Where the outputs used to come from

In the December 17 step test, compare a point with itself. It agrees with itself on every direction, so the other side of the equivalence supplies a step output. [The entire test](RHCheckpoint.lean#L15) is equivalent to existence of a step everywhere together with preservation and reflection of agreement for all step outputs. Comparing a point with itself in the [shared-output test](RHCheckpoint.lean#L51) also supplies a perpendicular comparison. The earlier proof that these comparisons form a global motion remains valid.

The single-probe forward proof constructs the three properties before selecting either graph. [Full agreement in both directions](../axisread/RHAxisReadMotion.lean#L56) and [selection by the cubic equation](../axisread/RHAxisReadSelection.lean#L38) follow. A positive entry excludes the [empty table](../axisread/RHAxisReadContacts.lean#L52).

## What the boxed law alone gives

The boxed law checks whether a proposed point agrees with a reference in its direction. The [four-point theorem](RHCheckpoint.lean#L84) satisfies it, its exact iteration, symmetry, a blank, a self-contact and the normalization rule. **No choice of the two self-contacting marks makes the three motion requirements hold together.** In the [concrete example](../normalize/RHNormalizeFour.lean#L20) the points are the four subsets of a two-element set. Contact means nonempty intersection. With the two singletons as marks the union has no perpendicular output.

Consequently a derivation from the intended reproduction principle must identify what its evaluation does beyond point recognition. Requiring equality for an unspecified transformation permits the identity on every table.

## Where the two evaluations disagree

Take $o=\varnothing$, $e=\{1\}$, $f=\{2\}$ and $d=\{1,2\}$. Let $Q(x,y)$ mean that $x$ and $y$ intersect. [Every live row contacts itself](RHBeforeSelection.lean#L87), which suffices for the boxed law and its iteration. The [same input pair](RHBeforeSelection.lean#L127) has two joint projections.

| Input | Reference for the comparison | Output on the direction of $e$ |
|---|---|---|
| $(d,f)$ | $e$ | $(e,o)$ |
| $(d,f)$ | $d$ | $(e,e)$ |

Both $d$ and $f$ contact $f$, so they agree in that direction. Reading them at $e$ distinguishes them. Reading them at $d$ gives a positive answer for both. If the comparison returned exactly through these projections, fixing the first output at $e$ would require $o$ and $e$ to have identical rows. But $Q(o,e)$ is false and $Q(e,e)$ is true. [Lean proves the contradiction](RHBeforeSelection.lean#L104) for every possible last test on the returned row and probe. The disagreement is already in the projections.

## Verification

The [forward replay](replay_before.py) compares the equation and the historical tests with their sources, compiles the three modules serially and replays the forward argument and the four-point calculation separately in empty kernels. It rejects any dependency on the solution predicate, selection, membership or the old comparison theorem in either argument. The [saved run](before-selection.txt) checked 1,009 declarations for the direct derivation, 76 for the example and all seven new axiom reports. A final replay includes the converse and checks recording with the hypotheses retained. Run `python3 -B checkpoint/replay_before.py` after the main build.

The [December 17 source](../recovery/RHRecoveryTests.lean) matches commit `a8c003292` byte for byte. The [separate replay](replay.py) checks its hash and runs a single guarded Lean worker on the four proofs. [The result](verified.txt) includes 4,840 declarations and 35 additional generated recursors in an initially empty kernel. All four theorem axiom lists are empty.

The combined [replay](../OPPOSED.md#checks) also includes these proofs. After the main build, run `python3 -B checkpoint/replay.py` from the separate copy.
