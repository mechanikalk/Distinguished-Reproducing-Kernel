# Selection from a table of comparisons

[Readings.selection](ReadingSelection.lean#L41) works over **any type X and
any ternary relation K**. It does not enumerate symmetric spaces or invoke
an exhaustiveness theorem. Here K x y z says that the comparison of x and y
can have output z.

```lean
theorem selection (K : X → X → X → Prop) :
    Selected K ↔ Flow.ClosedTable K ∧ WholeComparison K
```

[ClosedTable](../work-native-intrinsic-limits/NativeFlowDual.lean#L23)
includes population, a common unit for constant rows, readiness with
relation-valued limits, and exact agreement with recomputation.
[WholeComparison](../work-native-total-comparison/NativeTotalCompare.lean#L46)
requires agreement with all full replies. These are the internal criteria
for the compact member. The conclusion concerns this formalization. Identifying
the result with the classical analytic CH²/CP² pair requires a further theorem.

## What must hold simultaneously

[Selected](ReadingSelection.lean#L35) looks for **one frame** e, f, o.
The relation P is Links K. Its projective geometry supplies the quadrance
table M. The last four tests use only that incidence,
the marks indicated in their signatures and the derived measurements.

| Test | Required evidence |
| --- | --- |
| [OrbitSource](../work-native-orbit-return/NativeOrbitReturnRebuild.lean#L18) | Contrast, axial coverage, orientation and swap tests, orbit separation, thin incidence rows and a solution to the path equation |
| [HasReturn](../work-native-role-return/NativeRoleDiagonal.lean#L34) | A value at (e,e) has the prescribed return into the unit row |
| One output at (e,e) | Any two outputs there agree. This follows by equality for [function tables](ReadingSelection.lean#L57) |
| [MovesFrame](ReadingFixed.lean) | Some incidence bijection fixes e and f and moves at least one point |
| [Distinguishes](ReadingFixed.lean) | For each incident pair of self-readings, the signed rational balls containing one end uniquely determine it among axial points |
| [Recurrent](ReadingProjection.lean) | For each generator and each fast printed stream there is a single scalar approached by its readings arbitrarily late at every positive rational tolerance |
| [Contacts](ReadingContact.lean) | At one end of each axial incidence there is a live printed fast stream whose observations exclude every point known to be outside that incidence column |

These are substantial hypotheses. In particular, recurrence quantifies over
entire streams. [Source](../work-native-projective-continuity/NativeContinuitySource.lean#L33)
in Contacts entails a generator, a printed expression stream with a speed
bound and an actual point stream for it. No endpoint is part of Source.
[Observed](ReadingObservation.lean) uses two recurrent scalar readings,
one after a turn. The test permits different times for the two readings.

The [definition traces](probes/Inputs.json) contain **147 declarations**
in the ancestry of Selected versus 316 for the
[earlier functional criterion](../work-intrinsic-probes/probes/Inputs.json).
These numbers count all reachable declarations including logical primitives.
They do not count independent premises. There is no grid restoration, point
test package, named family, prescribed cubic, complex field, selected imaginary
mark, representative of conjugation or endpoint predicate in the new input
trace. The proof uses earlier geometric results to establish the equivalence.

## How the constraints interact

1. [Reading](ReadingChannel.lean) is obtained from the comparisons of the
   origin with x and of x with the unit. If the corresponding decoded labels
   are t and r, solve k+k=1 and k+a·t=r. The result a is the half-trace,
   so a+a=x+x†. Either quadrance or spread can supply the readings.
2. A unit-fixing incidence bijection [preserves rational balls](ReadingMotion.lean).
   Distinguish one end of each real polar pair. [Polar uniqueness](ReadingFixed.lean)
   fixes its partner. Every self-reading is therefore fixed. A motion
   fixing the other mark as well and moving some point supplies the
   conjugation representative needed for the geometry.
3. [Rotating the printed expressions](ReadingSpin.lean) preserves the speed
   bound. Apply the same scalar test to the original and rotated streams.
   [Assembly](ReadingTurn.lean) constructs a full endpoint, without choosing
   sample points for all indices. [Contacts](ReadingContact.lean) then
   yields coverage and a unique live intersection. Together these imply
   [separation, stability, an orientation and full recovery for every
   generator](ReadingRecovery.lean). The [converse](ReadingFixed.lean#L84)
   supplies the original four tests from full recovery.
4. [Before return](ReadingPair.lean) the incidence already gives a canonical
   pair. Return and uniqueness at the diagonal determine whether K is
   its compact member. [selected_pair](ReadingPair.lean#L48) recovers both
   signed graphs, addition and multiplication, quadrance and spread.
   Both graphs are closed. Only the compact one passes WholeComparison.
   [selected_unique](ReadingPair.lean#L67) relates any two selected tables by
   a correspondence total in both directions preserving every comparison.
   It does not assert literal equality of carriers or a chosen bijection.

## Which symmetries preserve K

For incidence bijections fixing e and f there are
[exactly two actions on rows](ReadingActions.lean#L53) under the geometry,
motion and rational separation hypotheses. The second iterate fixes the
axis pointwise and every incidence row. Equality elsewhere is stated at
the level of rows. With a generator, its image determines the row action
and [the order of arguments for both signs](ReadingRigidity.lean).

[ordered_actions](ReadingOrdered.lean#L57) distinguishes the actions on K
itself. For each such bijection u the following equivalences hold.

- K(x,y,z) iff K(u(x),u(y),z) for all x,y,z exactly when u fixes each row.
- K(x,y,z) iff K(u(y),u(x),z) for all x,y,z exactly when u moves some point.

The output label z is held fixed. This describes the stabilizer of the two
marks. The theorem makes no classification claim about the unrestricted
symmetry group.

## An explicit failure and an open existence question

The [constructed functions](ReadingBoundary.lean#L20) give a compact cubic
and a reciprocal partner, whole comparison, central roots, marked return
and a periodic frame motion. For the displayed marks there is a
[self-reading x](ReadingGap.lean#L52) with x²=1+1 and x≠0. Comparing x to
zero in the norm order would produce a fourth root of two in a ground
field [proved to lack one](../work-intrinsic-completion/GapTower.lean).
[Every rational ball](ReadingObstruction.lean) containing x also contains
zero. Distinguishes fails, as does the conjunction of recurrence and
contacts. This proof does not decide which of the latter two fails.
No choice of marks makes this particular table selected.

[Selected implies WLPO](ReadingSelection.lean) for arbitrary Boolean streams.
One gets the disjunction that all entries are false or that this is impossible.
There is no assertion of an index in the second case. Existence of a selected
table from nonemptiness alone remains open here.

[Readback](ReadingEntry.lean) records selection, closure, grid restoration,
the recovered basis, truth at every address and the rules at every finite
level. The recording rules preserve every hypothesis in a proved implication.
They cannot discharge those hypotheses or justify the kernel itself.

## Audit and inspection

Two strict builds produced identical audit data and standalone proof
files. There are **107 local theorems and 18 local definitions** in 29
mathematical modules. The [theorem statements](theorems.json) and
[combined audit](readings-audit.json) retain all local declarations.

| Replay | Submitted declarations | Theorem proofs |
| --- | ---: | ---: |
| Main selection | 10,878 | 7,916 |
| Recovery from readings | 2,225 | 1,632 |
| Explicit boundary and recording | 11,914 | 8,621 |
| Combined mathematics | 12,117 | 8,792 |

Counts overlap. The kernel generated a further 230 recursors for selection
and 243 for the combined run. [Selection alone](proofs/Selection.log)
checks 11,108 declarations in the empty environment. It does not use
the explicit field model, the previous functional criterion or a proof
from the crossing modules. The [combined file](proofs/Readings.log)
contains two additional proofs for each of the 8,792 theorem statements,
one in the explicit incomplete model and one conditional on a whole
realization. This gives 26,376 proofs among 29,944 declarations.

The source compilation sees 37 [historical family modules](forbidden.txt)
through earlier imports. The [replay program](ReadingReplay.lean) checks
the owner of every declaration and rejects every module on this list.
None occur in the four dependency sets. The [historical controls](probes/Scope.log)
still use propext, Classical.choice and Quot.sound. The new replays start
with zero imports at trust level zero. No axioms, quotient primitives,
unsafe declarations or partial definitions are accepted. The proof reader
uses Lean as a program to invoke the kernel. No Mathlib or Drk module is
imported. Lean's rules and the checker are still part of the trusted base.

The [declaration inventory](probes/declarations.jsonl) gives the module,
type and direct references for each submitted declaration. The checker
compares reachability against all 13 input traces and all proof inventories.
For a single type, a path through the proof or a list of direct references,
run the following in this folder.

```sh
python3 -B probes/query.py Readings.selection
python3 -B probes/query.py Readings.selection --to Readings.assemble
python3 -B probes/query.py Readings.Selected --list
```

The first command below needs only the proofs folder and the pinned Lean
4.29.1 toolchain. Set READINGS_LEAN_ROOT to the matching toolchain directory
if necessary. The second verifies the [checkpoint](checkpoint.json), the
[progress report](foundation-progress.json), both clean builds and the
inherited inputs. The last also regenerates the inventory, repeats the
standalone replays and performs another clean build.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```
