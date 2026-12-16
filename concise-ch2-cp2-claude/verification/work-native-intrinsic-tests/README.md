# Quadrance, spread and arithmetic from incidence

This independent extension builds on [the previous graph reconstruction](../work-native-graph-bootstrap/README.md). Its entry point is [NativeIntrinsicTestDual.lean](NativeIntrinsicTestDual.lean). The build uses the reviewed native chain in the separate concise copy. It has no Mathlib or Drk dependency.

## Start with the geometry

Let `Q` be binary incidence on a carrier and let `e, f, o` be a candidate frame.

1. [PlaneTests](NativeIntrinsicTestPlane.lean#L31) gives seven joint conditions on this marked relation. No input names a scalar operation, a numerical label or a measurement.
2. [plane_recovery](NativeIntrinsicTestConstruction.lean#L37) constructs both compact readings. Either reading recovers the same incidence, quadrance, spread, opposite measurements and arithmetic. [plane_inverses](NativeIntrinsicTestConstruction.lean#L62) allows the two readings to use different valid second axes.
3. [marked_symmetry](NativeIntrinsicTestSymmetry.lean) characterizes symmetry of an entire compact reading by incidence and the labels on the origin row. The same correspondence preserves both signed metric graphs.
4. [projective_bootstrap](NativeIntrinsicTestReturn.lean) adds one simultaneous incidence condition on triples cut out by a dilation. It gives both signed kernels, both measured solutions and uniqueness of the compact kernel for fixed incidence and unit. [tests_exist](NativeIntrinsicTestPair.lean#L66) proves the converse existence criterion.
5. [intrinsic_projects and intrinsic_fold](NativeIntrinsicTestState.lean) take the original formal datum back to both readings and repeat the construction. The recovered implications are carried through the supported levels.

See [the hypotheses and derivation](tests.md), [the proposition index](theorems.json) and [the open questions](foundation-progress.json). These are conditional reconstruction results. The selection of the complex plane and a non-null model from primitive invariance remains open.

## Verify

Run these commands in this directory with the pinned local Lean toolchain and predecessor artifacts available.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command compiles the 28 new mathematical modules in an empty build directory using the recorded earlier inputs. It compares the new declaration inventory and seven kernel replays to the saved ones. The [boundary inventory](boundary.json) checks the raw tests and proof paths. The [checkpoint](checkpoint.json) pins sources, build results and predecessor evidence.

All 128 named proofs and all 196 owned declarations have empty axiom lists. The 118 direct proofs avoid Lean natural numbers. The ten support and closed-drawing proofs include earlier machinery with natural-number indices. The empty-environment replay rechecks the transitive dependencies of all 128 public proofs with trust level zero. Lean's logical rules and kernel remain in use.
