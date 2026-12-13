# Scalar coordinates from compact projective measurements

Work in this directory is confined to the independent concise copy. The predecessor is [axial selection](../work-native-axial-selection/README.md). The entry point is [NativeTriangleDual.lean](NativeTriangleDual.lean).

## Main results

* [symmetry_existence](NativeTriangleReturn.lean#L75) proves that the seven plane conditions together with radial invariance are equivalent to existence of a formal datum on that incidence and marked frame. The symmetry condition itself uses only incidence. It has no reference to arithmetic, a comparison graph or a chosen direction.
* [signed_invariance](NativeTriangleKernel.lean#L91) proves that preservation of the actual signed kernel by every radial incidence motion is equivalent to commutativity of the recovered multiplication. The equivalence holds for either sign. The proof works without injectivity of cubing.
* [coordinate_bootstrap](NativeTriangleBootstrap.lean#L43) starts with the plane tests and one quarter-turn image satisfying a two-point agreement condition. It recovers the measurement graphs, their arithmetic and both kernels. [coordinate_pair](NativeTriangleBootstrap.lean#L59) identifies exactly two opposite frames.
* [coordinate_plane](NativeTrianglePlane.lean#L54) proves that the scalars are in bijection with pairs of coefficients. Both sets are defined by symmetries of the whole comparison graph. [table_coordinates](NativeTriangleDecode.lean#L69) calculates the pair from three comparisons once the graph has supplied the unit, origin and arithmetic.
* [coordinate_fold](NativeTriangleFeedback.lean#L61) shows that repeating the construction with either derived graph recovers the same coefficients in the same orientation. [triangle_support](NativeTriangleLevels.lean) states exactly which other hypotheses enter the connection with earlier proof membership.

See the [proof guide](coordinates.md), [statement index](theorems.json) and [assumptions and outstanding work](foundation-progress.json).

## Verification

Run in this directory with the pinned predecessor artifacts and local Lean toolchain available.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

There are 41 mathematical modules, 165 explicitly named theorems and 283 owned declarations including generated ones. All have empty named-axiom reports. The import inventory excludes Mathlib and Drk. Of the 165 public theorem proofs, 152 avoid Lean natural numbers and 59 also avoid Bool, Int and List. The other 13 concern the supported levels or their comparison with closed drawings.

The rebuild starts in a fresh directory, recompiles the 41 modules against pinned earlier imports and repeats the two inventories. Seven kernel checks start from empty environments with trust level zero. The largest replays all 165 proofs and checks 9,404 submitted declarations plus 214 generated recursors. See [kernel replay](kernel-replay.json), [boundary checks](check_boundary.py) and [independent review](reviews/checkpoint-review.json). These claims cover this extension and the recorded dependency paths. Lean's type theory, kernel implementation and their interpretation remain external.
