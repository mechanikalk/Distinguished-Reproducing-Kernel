# Arithmetic from projective quadrance or spread

This extension of the [triangle calculations](../work-native-triangle-coordinates/README.md) lives in the independent concise copy. It starts from a relation on points and studies when the table of comparisons can be recovered exactly.

The main result is [joint_spread_recovery](NativeHomogeneousBootstrap.lean). For the joint geometric test, either full compact comparison graph recovers the same seven arithmetic operations and both signed metric relations. Repeating the construction returns the original comparison graph, and the compact kernel agrees label by label with the input. [joint_datum](NativeHomogeneousJoint.lean) proves equivalence with the earlier formal datum.

The [proof guide](shears.md) explains the inputs and the order of the proof. [Theorem statements](theorems.json), [dependency checks](boundary.json) and the [assumptions and open problems](foundation-progress.json) record the scope. The entry point is [NativeHomogeneousDual.lean](NativeHomogeneousDual.lean).

## Where to start

| Question | Lean source |
| --- | --- |
| What are the two geometric measurements? | [ShearBalance and its projections](NativeHomogeneousMeasure.lean) |
| Which relations play the role of arithmetic? | [Strip operations](NativeHomogeneousArithmetic.lean) |
| Where is commutativity proved? | [Panel loop](NativeHomogeneousOrbit.lean) and [joint test](NativeHomogeneousSingle.lean) |
| Why does the clock select three? | [Two transfers](NativeHomogeneousStop.lean), [width](NativeHomogeneousWidth.lean) and [unique index](NativeHomogeneousIndex.lean) |
| Can one measurement table recover the operations? | [Decoder](NativeHomogeneousDecode.lean) |
| Which conditions remain for proof membership? | [Support equivalence](NativeHomogeneousLevels.lean) |

## Verification

Run in this directory with the pinned Lean 4.29.1 executable and earlier artifacts available.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command compiles the 33 new mathematical modules with warnings as errors in a fresh directory and compares both inventories. It reuses the earlier checked artifacts. Independently, [KernelReplay.lean](KernelReplay.lean) resubmits the dependency closures to seven empty environments at trust level zero. All 142 named theorems together use 9,604 declarations plus 221 regenerated recursors. All 287 declarations owned by this stage have empty axiom reports. The native audit imports neither Mathlib nor Drk.

Of the 142 proofs, 130 avoid Lean's `Nat` entirely, including the arithmetic decoder and the selected exponent. The other 12 integrate the earlier indexed proofs and closed-drawing statements. The [ownership inventory](core-owners.json) includes generated declarations and the list of dependencies for each theorem. Empty axiom reports characterize the checked terms. Lean's typing rules and the hypotheses in the statements remain essential.
