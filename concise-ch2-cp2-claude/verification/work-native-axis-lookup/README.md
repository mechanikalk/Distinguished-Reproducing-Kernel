# Recovering the conditions for recovery

[The main theorem](NativeLookupSolution.lean) starts with the original table
drawn as a point. Three backward implications on that drawing suffice to
recover the original twenty readings, the nonempty supported assignment and
an accepted verification script at every later address. Each new address
also asserts the validity of the recovery argument and the fact that the
three conditions hold.

The previous [point fold](../work-native-axis-script/NativeAxisSolution.lean)
took a separate geometric premise called `Bare` and the truth of the input
word. This proof obtains both of those premises. The remaining assumption
is the realization of the drawn table with its three backward implications.
[conditional_iff](NativeLookupReturn.lean) proves this requirement is exactly
as strong as the earlier joint geometric conditions called `Pressure`.

## Reading the table before proving the equality test

A drawn rule has an input word and an output address. A backward implication
says that if a reading of its output is true, every reading of each located
input must be true. The requirement covers **every** matching decomposition,
including any that could arise from two addresses sharing a point.

The earlier equality signal needs geometric justification. We can already
locate a cell by using the origin as a key and following a unit step for
every skipped cell. In this particular table, each output label equals its
row number. Its own drawing is therefore a key for the row. Each required
input position uses a shorter part of the same drawing.

[ThreeBack.pressure](NativeLookupRows.lean) applies that observation to the
following three outputs. The numbers start at zero.

| Output | If this holds | What the rule recovers |
| --- | --- | --- |
| 15 | A fork exists | Input 1 supplies the pencil grid. |
| 1 | The grid exists | Input 16 supplies point ground, including exclusion of a box and the point tests. |
| 14 | There is no box | Inputs 1 through 6 give the grid, transversal, rise, shear, reflection and projection. |

A box would give a fork and hence its own exclusion by the first two
implications. The third now supplies the geometric moves. Those moves give
the grid, making the second implication applicable again. No separately
assumed true entry starts the argument. The three implications operate
together. There is no claim that three is a minimal number.

The converse uses the frame derived from the joint conditions to justify
equality, then recovers the full row equation for every matching decoding.
Thus for any given initial drawing, the three backward checks are equivalent
to all the row equations. They are also equivalent to the [previous solution](../work-native-axis-script/NativeAxisMeaning.lean).

## Returning the proof to the solution

[Positions](NativeLookupPosition.lean) also give access to every earlier
address in the packed verification input. [Six positional tests](NativeLookupSix.lean)
at addresses 2 through 6 and 16 supply the earlier geometric and input
hypotheses. Their sufficiency holds on any such prefix of length at least 17.

[Verification](NativeLookupReturn.lean) proves the implications and equivalences
for any relation with the specified marks. `Returned` includes their actual
realization. It entails a drawn initial table satisfying the three conditions
and gives the equations on every initial drawing. The new reading
`Strengthened` asks for `Returned` at each verification address.

The earlier certificate already asserts the joint original condition.
Using that fact, `strengthened_iff` proves agreement on arbitrary marked
relations, even before any solution is given. The strengthening preserves
the meaning of a true certificate. A drawing of a key alone gives no proof
of the certificate.

[fold_by_location](NativeLookupSolution.lean) verifies the script against
the strengthened interpretation and obtains the returned claims by applying
soundness to the actual script. Its output is absent from its input word.
The theorem `recovered_support` gives truth exactly when a repair exists and
proves pointwise uniqueness among inhabited supports. An arbitrary empty
predicate still solves the bare support equation on a frame. These are
results about a fixed marked relation. They do not establish that a marked
geometry satisfying the assumptions exists or that all such geometries
are isomorphic.

## Verification

* [All 34 written theorems](theorems.json) and [all 58 owned declarations](core-owners.json)
  have empty Lean axiom reports. The native import closure contains neither
  Mathlib nor Drk.
* The [dependency checks](boundary.json) isolate ten positional proofs,
  including the two forward implications from the three checks and from
  the six readings. Their combined 405 declarations contain no equality
  signal, frame, prior checker, theorem about Pressure or solution. These
  proofs use the numbered language of the earlier readings.
* [Kernel replay](kernel-replay.json) starts from zero declarations and
  imports at trust level zero. The ten proofs replay with 27 additional
  kernel-generated recursors. The full set of 34 public proofs replays
  with 1,731 submitted declarations and 47 additional recursors.
* [The scope report](foundation-progress.json) records the outstanding
  assumptions. Lean's kernel rules remain external. The four earlier
  global results using `propext`, `Classical.choice` and `Quot.sound`
  are identified in the [predecessor report](../work-native-axis-script/foundation-progress.json).

Run these checks in this directory with the recorded Lean installation.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The rebuild uses a fresh directory for the five new modules and checks
the recorded dependencies on earlier modules. It repeats both inventories
and both kernel runs.
