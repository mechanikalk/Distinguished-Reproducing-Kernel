# Recovering projective arithmetic from paired symmetries

Start with a ternary relation K on a type X. The two input positions represent points. The third position records the comparison label. The main hypothesis is that a specified procedure for reading the relation reproduces it, cell by cell, for some admissible trial. [One successful return](NativeTotalReverse.lean#L57) forces every productive trial on K to reproduce K with the same origin and unit.

[WholeComparison.arithmetic](NativeTotalArithmetic.lean#L56) obtains two values for each pair by projection and a shift. Either complete measurement graph reconstructs incidence, the original comparison table and arithmetic. The multiplication and inverse read from the measurements agree with the ones read directly from paired motions of the table.

The [derivation and remaining hypotheses](total-comparison.md) describe the return condition and the limits on selection. Existence of a successful trial is open.

| Question | Sources |
| --- | --- |
| Which motions preserve the labels? | [Pairs](NativeTotalPairs.lean), [composition](NativeTotalTransfer.lean), [action](NativeTotalAction.lean) |
| How do they give a product and a reciprocal? | [Product](NativeTotalProduct.lean), [opposite image](NativeTotalInverse.lean) |
| What does a trial require? | [Geometric conditions](NativeTotalBasis.lean), [paths](NativeTotalTrack.lean), [projections](NativeTotalTrip.lean), [reading](NativeTotalCompare.lean) |
| How is the earlier datum recovered? | [Site](NativeTotalSite.lean), [calibration](NativeTotalForward.lean), [equivalence and closure](NativeTotalReverse.lean) |
| Where are quadrance and complementary spread? | [Value graphs](NativeTotalValues.lean#L35), [laws and reconstruction](NativeTotalArithmetic.lean) |
| What reaches the supported solution? | [Support conditions](NativeTotalSupport.lean), [report](NativeTotalReport.lean), [entry point](NativeTotalBook.lean) |

## Recheck this extension

The [predecessor](../work-native-internal-observation/README.md) supplies the previously verified artifacts. Use the pinned compiler and run these commands here.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B checkpoint.py --dry-run
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command recompiles 27 local modules with warnings treated as errors in a temporary directory and reruns the declaration inventory and seven kernel replays. Each [replay](KernelReplay.lean) starts with no declarations or imports and trust level zero. The public proof replay submits 10,382 declarations and the kernel generates 230 additional recursors.

The [theorem index](theorems.json) lists 141 named theorems. The [ownership audit](core-owners.json) counts 209 local declarations, including 154 theorem declarations after elaboration. Every owned declaration has an empty axiom list. The audited entry point imports neither Mathlib nor Drk. Among the named proofs, 126 avoid Nat, 125 of those also avoid the audited coverage and settling conditions, and 76 avoid Nat, Bool, Int and List together. The other 15 use Nat for the report and its connection to indexed levels.

See the [dependency audit](boundary.json) and [scope record](foundation-progress.json) for the exact boundaries. All results use Lean's kernel rules. The hypotheses of conditional theorems are recorded separately from Lean axioms.
