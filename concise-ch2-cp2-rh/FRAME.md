# When do two directions suffice?

Begin with [the relation and its directions](Directions.lean). Write \(x\sim y\) when the two names have exactly the same contacts. Equation (4) defines a direction and equation (5) defines agreement in that direction.

For any relation, agreement in every direction recovers row equality. Indeed, to test the contact at \(t\), read in direction \(t\) itself. This proof uses no symmetry, distinguished points, field or geometric condition. It recovers equality of rows. It does not reconstruct contact values from equality alone.

## The first distinction

Does agreement in **two nonblank directions** already recover the entire row? A blank reference would include every point by (4), so it would read the whole table by itself.

[The two-direction theorem](RHFrameDirection.lean#L46) answers yes for relations satisfying the earlier geometric condition. It also shows that each nonblank direction on its own misses a distinction. [The shift theorem](RHFrameDirection.lean#L66) compares all directions before evaluation with two directions afterward. Both theorems explicitly take the longer condition as a premise. Neither follows for an arbitrary relation.

The earlier paper introduces (4) and (5) before specifying its admissible changes and joint conditions. In the pinned Lean package, see `Datum.lean` lines 5–33 for the geometric predicate and lines 42–46 for the row-based reading. [Equation (4)](RHFrameDirection.lean#L23) agrees with the implementation's direction including all names of the same row. [Equation (5)](RHFrameDirection.lean#L33) agrees with the implementation's test on representatives when contact is symmetric.

## What the longer condition supplies

* [The origin](RHFrameOrigin.lean#L17) is the unique blank row. [The displacement](RHFrameShift.lean#L91) agrees up to row equality with the relation obtained by testing compatible ternary relations. Those tests include totality, identity on blank rows and compatibility. They do not supply a field.
* [Local overlaps](RHFrameLocal.lean#L19) propagate to all entries of the transverse turn under the listed shift and contact tests. [One asymmetric cell](RHFrameProbe.lean#L36) then suffices to test return across all admissible pairs.
* [Exact agreement of table values](RHFrameUnit.lean#L64) together with [the geometric conditions](RHFrameSeed.lean#L24) is equivalent to the old predicate. [The two readings](RHFrameReading.lean#L25) can replace the transverse step test with the other displayed conditions retained. This is an equivalence, so using the right side as an input still requires justification.
* [One successful reconstruction](RHFrameRebuild.lean#L55) is equivalent to geometric access under the stated contact, unit, separation and return conditions. The old reconstruction rule explicitly requests a marked configuration in `Reconstruction.lean` lines 3621–3625.
* [The recovery proof](RHFrameClosure.lean#L24) works at the original mark. [The closed example](RHFrameClosure.lean#L67) supplies a relation satisfying the conditions. An example proves existence. It cannot establish a universal implication from the shorter definitions.

## Why preservation needs a precise meaning

In [the three-coordinate example](RHFrameObstruction.lean#L30), each pair of nonblank directions misses a point with a genuine contact. Both directions read it like the blank row. The example has a unique unit, a nontrivial interchange and exact agreement of the shifted table under every paired motion. It allows increasing finite restrictions of a single ambient table. The proof makes no claim that each restriction regenerates its own geometry. The table here is a shifted comparison, before the compact cubic construction.

[The converse example](RHFrameGrowth.lean#L60) has the geometric conditions and a growing sequence of restrictions but fails the full return test. These results separate the tested requirements. A rule requiring a state to generate its own evaluation needs its own argument.

## Dependency audit

The standalone opening imports only Lean Init. The [checker](audit/check_frame.py) reads its declarations downstream. The [inventory](verification/frame/inventory.tsv) separates the opening, the conditional results, the constructed example and the two omission tests. [Totals](verification/frame/totals.json) list the dependencies of the alternative local tests. [Historical evidence](audit/extract_frame.py) is pinned to the earlier one-contact package. Its extraction is optional.

Run `python3 -B audit/check_frame.py --inventory` to validate the saved evidence without Lean. Running `python3 -B audit/check_frame.py` rechecks the proof terms with the pinned compiler, one guarded process at a time. The driver replays reachable terms in an empty kernel and rejects a deliberately corrupted proof. The absence of imported axioms in a proof of an implication leaves its premise visible.
