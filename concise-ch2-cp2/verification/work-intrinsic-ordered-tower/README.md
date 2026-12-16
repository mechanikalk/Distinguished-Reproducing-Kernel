# Copying can hold while a common centre fails

[Main theorem](OrderEntry.lean#L29) · [Proof inventory](Declarations.md) · [Exact joint test](proofs/Datum.lean) · [Standalone checker](proofs/recheck.py)

The compact table on this particular plane is
`G(x,y) = ((1 + x₁ȳ₁ + x₂ȳ₂)³, 0)`.
Its [reciprocal partner](OrderEntry.lean#L23) uses the opposite sign and the reciprocal cube, with the project's convention at zero. The construction starts from a countable ordered field. It tests the strength of the selection rules. It does not derive that field from an unspecified bare relation.

## Simultaneous result

[Euclid.copies_without_centres](OrderEntry.lean#L60) has no hypotheses. It proves the following facts on **one table and the same marks**.

* Local return, copying, whole comparison, dual partnership, the intrinsic chart, point logic, phase roots, invariance at the unit, and both orders of symmetry hold. Every column passes its test. Every axial point occurs as a meeting of a generated run. The averaging formula holds on arbitrary homogeneous endpoints with a positive average on affine intermediates.
* [A generated readout](OrderGap.lean#L49) reproduces the whole table at each finite cutoff. Its persistent recomputation loses the entry at the unit against itself. Every persistent comparison has both inputs at the origin.
* [A real printer](OrderCut.lean#L27) is fast and compatible. Its actual sample at each cutoff is a valid centre through that cutoff. Every proposed centre fails from some cutoff onward. These two existential statements need not use the same run.
* Consequently the table fails FiniteCentres, Stationary, every Extends test and ClosedTable. It admits no RealizesKernel presentation, even at different marks.

The [previous conditional theorem](../work-intrinsic-finite-centres/FiniteSelection.lean#L65) remains valid. This example separates the third condition of [FiniteTest](../work-intrinsic-finite-centres/Inputs.md) from the conjunction of the first two, even with positive homogeneous reproduction. It does not settle whether a stronger invariant forces the third condition. Neither the example nor the conditional theorem identifies a completed analytic CH²/CP² pair.

## How it works

1. [Rational order](OrderRational.lean), [quadratic extension](OrderExtension.lean), [square decisions](OrderRoots.lean), [ordered tower](OrderTower.lean) and [limit](OrderUnion.lean) supply a scalar line. The step processes both a scheduled nonnegative scalar and one plus its square. The sign on an extension is decided by the two coefficients and the quadratic norm. The field remains explicitly enumerable. The [line](OrderLine.lean) has a square root for every nonnegative scalar and a natural number above every element. Its complexification carries conjugation.
2. [Rational approximations](OrderFloor.lean) to both coordinates supply a [generated run](OrderDraw.lean) for each point of the complex axis. [The reciprocal bound](OrderAnchor.lean) isolates the unit. [Copying](OrderCopy.lean) follows by combining coverage and uniqueness. This argument uses no enumeration of the line.
3. Given any sequence of scalars, [choose digits](OrderDigits.lean) in nested intervals to produce a [run](OrderLost.lean) whose possible meetings all avoid the sequence in their first real coordinate. The construction works without the bound used for copying. [Mesh.escapes_every_list](OrderGap.lean#L41) proves that every such field plane passing FiniteTest has a scalar outside each sequence. The hypotheses here include a self-adjoint base field with decidable squares. The constructed line has an explicit listing, so one such run misses every point.

## Audit

Run from this directory with the pinned Lean 4.29.1 toolchain.

```sh
python3 -B check_entrypoint.py
python3 -B proofs/recheck.py
python3 -B probes/query.py Euclid.copies_without_centres --to Mesh.all_hits
python3 -B check_entrypoint.py --rebuild
```

The first command checks the sealed builds and inherited compiler inputs. The second checks only the proof exports, the independent expression of FiniteTest and the Lean toolchain. The third traces direct references. The last performs another clean compilation and replay.

* [28 source modules](modules.txt) contain 124 explicit theorems, 76 generated proofs and 157 other declarations. The audit covers all 357. The [source guide](Declarations.md) lists the explicit definitions, structures, instances, abbreviations and theorems. [Every proof type](theorems.json) and the [full dependency graph](probes/declarations.jsonl) are available for inspection.
* The direct replay checks 12,893 declarations including 9,181 proofs. The combined replay checks 9,250 proofs and two sets of 9,250 membership proofs, giving 31,590 declarations including generated recursors. Each proof is recorded in the earlier constructed table and conditionally in every full realization. [The main theorem is also recorded in this example](OrderEntry.lean#L72). Membership uses the already checked proof. It supplies no proof of an unproved premise.
* Both exports have no imports and replay at trust level zero. [The standalone checker](proofs/Check.lean) compares the 122 declarations reachable from the independently written joint test, including 108 project declarations. The source build loads earlier work transitively. None of the [37 excluded modules](forbidden.txt), including the family search, contributes a declaration to these proofs. The source import path has no Mathlib or Drk. Four [historical controls](probes/Scope.log) still use Lean's standard axioms. None is used in the exported proofs.

The verification assumes the Lean kernel and its rules. It shows a specific separation inside that logic. It does not derive the logic of Lean itself.
