# Recovering the two orientations from quadrance or spread

This separate Lean extension builds on the [incidence construction](../work-native-intrinsic-tests/README.md). The entry point is [NativeAxialSelectionDual.lean](NativeAxialSelectionDual.lean).

## Main results

* [phase_bootstrap](NativeAxialSelectionBootstrap.lean#L38) recovers the arithmetic, both projection graphs, both signed kernels and the two orientation points from binary incidence and the joint geometric tests.
* [phase_exists](NativeAxialSelectionBootstrap.lean#L27) proves the exact existence criterion. A phase datum is the earlier formal datum admitting at least one quarter-turn image. Its kernel is unique for fixed incidence and unit.
* [TablePhase](NativeAxialSelectionUnmarked.lean#L28) detects the orientations directly from a comparison graph. It first identifies the origin and unit. Then it finds the points on the unit ray whose triangle with these two points has three equal readings.
* [AxialSelection](NativeAxialSelectionSelection.lean#L27) proves that a single reflection preserves both readings and exchanges the two orientations. A symmetry fixing the unit acts on the entire scalar ray by identity or adjoint. The action off the ray can be richer.
* [bounded_datum](NativeAxialSelectionReading.lean) covers all earlier formal data, including cases without a quarter-turn image. [phase_projects and phase_fold](NativeAxialSelectionDatum.lean) recover and repeat the stronger selection in the phase sector.
* [axial_closed](NativeAxialSelectionDual.lean#L34) identifies the points read from either graph with the supported generators of a closed drawing.

See the [argument and assumptions](selection.md), [proposition inventory](theorems.json) and [open work](foundation-progress.json). The formal tests do not yet follow from primitive invariance alone. The existence criterion does not establish that the resulting scalars form the full complex field.

## Local verification

Run these commands in this directory with the pinned earlier artifacts available.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The extension has 32 mathematical modules, 115 explicitly named theorems and 178 owned declarations. All have empty named-axiom reports. The native import audit excludes Mathlib and Drk. Of the public theorems, 105 avoid Lean natural numbers and 39 also avoid Bool, Int and List. The ten indexing and closed-drawing theorems include earlier natural-number machinery.

The fresh build reuses pinned predecessor artifacts and recompiles the new sources in an empty directory. [Seven kernel replays](kernel-replay.json) start with zero imports and trust level zero. [Dependency checks](check_boundary.py) test both the content of the input definitions and the dependencies of individual proofs. These checks retain the Lean kernel and the rules of its type theory.
