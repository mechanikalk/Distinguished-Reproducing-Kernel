# Projective return, quadrance and arithmetic

This independent extension of the [shear construction](../work-native-homogeneous-shears/README.md) replaces two chosen reference comparisons with a walk that stops when every remaining direction has an empty incidence row. The geometry forces two projections out and back. The resulting return condition selects a **cubic** comparison table from all positive generated powers.

The central theorem is [echo_decode](NativeCompleteSolution.lean#L66). From an occupied fixed point on a marked incidence site, it constructs the arithmetic and proves that **either complete compact measurement graph** suffices to read it back. The two graphs are the value returned by projection and the difference from the unit. They agree with the project's complementary spread and quadrance.

[Read the proof and assumptions](fixed-point.md) or open the [Lean entry point](NativeCompleteBook.lean). The [proposition index](theorems.json) lists each explicit statement and its axiom report. The [scope inventory](foundation-progress.json) distinguishes the chosen update and outstanding geometry from the recovered laws.

| Question | Result |
| --- | --- |
| How does the comparison arise? | [Row projection](NativeCompleteProjection.lean) and [both measurement graphs](NativeCompleteCompare.lean) |
| What is forced by all the labels together? | [Exact transport of normal points and pairs](NativeCompleteFreedom.lean) |
| Why two steps? | [Exhaustion of directions](NativeCompleteSpan.lean) and [independence of the chosen pair](NativeCompleteStop.lean) |
| Why the third power? | [Candidate family](NativeCompleteIndex.lean) and [the return criterion](NativeCompleteDegree.lean) |
| Which constraints enter the update? | [Site](NativeCompleteSite.lean), [entry](NativeCompleteEntry.lean), [evolution](NativeCompleteLive.lean) and [copying rule](NativeCompleteEcho.lean) |
| What does exact reproduction establish? | [Equivalence to the earlier datum](NativeCompleteFixed.lean#L60), [relative uniqueness and selection](NativeCompleteSolution.lean#L42) |
| Where do the recovery proofs enter the solution? | [Proof levels](NativeCompleteLevels.lean), [fixed-point report](NativeCompleteBook.lean) and [both signs](NativeCompleteDual.lean) |

## Reproduce the checks

Run from this directory with the pinned Lean 4.29.1 and the recorded predecessor artifacts available.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command builds all 40 new mathematical modules with warnings as errors, reruns the collectors, and compares both inventories. Earlier artifacts are checked against their hashes and reused. The [kernel replay](KernelReplay.lean) separately rechecks all 186 explicit theorems with their 9,824 declarations, starting with zero imports, zero declarations and trust level zero. The kernel generates 223 additional recursors. The [ownership audit](CompleteAxioms.lean) finds no Mathlib or Drk imports and empty axiom lists for all 264 local declarations, including 200 elaborated theorems.

[Dependency checks](boundary.json) isolate 170 explicit proofs with no dependency on Lean's natural numbers or on the later coverage and settling conditions. The other 16 integrate the indexed proof levels, support or closed drawings. Lean's type theory and the stated hypotheses are still used. The choice of site and update remains a selection problem.
