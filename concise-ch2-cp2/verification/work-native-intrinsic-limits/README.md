# Arithmetic from a single measurement table

This is a separate extension of the [projective closure copy](../work-native-projective-closure/README.md).
Start with the [mathematical note](intrinsic-limits.md). The entry point is
[NativeFlowDual.lean](NativeFlowDual.lean). The Lean namespace is
`Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow`.

A table records one value per observed pair, on the same carrier as the points.
The value may be compact quadrance or spread. For a full table in the proved
class, the one attained label absent from some row detects incidence. The
diagonal distinguishes the two channels. [The decoder](NativeFlowChannel.lean)
takes the relation alone. Its correctness has explicit hypotheses.

| Question | Proof |
| --- | --- |
| What if observations are missing? | [Fragment.clean and from_channel](NativeFlowFragment.lean), [Fragment.unique](NativeFlowCompletion.lean) |
| How do we get addition, subtraction, multiplication, powers, AND, OR and inversion? | [Evaluate, Invert and bootstrap](NativeFlowArithmetic.lean) |
| Why does the missing label work? | [repeatable](NativeFlowRange.lean) and [decode](NativeFlowRead.lean) |
| How is the square root constructed? | [graph_square](NativeFlowRootGraph.lean) and [square_step](NativeFlowNorm.lean) |
| What is the extra limit requirement? | [TableLimits](NativeFlowSlice.lean), [table_iff](NativeFlowSliceBack.lean) and [graph_iff](NativeFlowBridge.lean) |
| What if only sampled representatives exist? | [Sample](NativeFlowSampleBase.lean) and [sample_reached](NativeFlowSample.lean) |
| Which rules return after recovery? | [one_table](NativeFlowReturn.lean), [FlowReport](NativeFlowReport.lean), [supported_flows](NativeFlowSolution.lean) and [ClosedTable.solution](NativeFlowDual.lean) |

## Audit

All 212 explicit theorems, including 22 private ones, are indexed with their
elaborated types and empty axiom lists in [theorems.json](theorems.json).
[boundary.json](boundary.json) records exact dependency tests.
[foundation-progress.json](foundation-progress.json) records the inputs and open work.
The 39 mathematical source files build with warnings treated as errors using
the recorded Lean 4.29.1 toolchain. Neither Mathlib nor Drk is imported.
The separate inspection programs import Lean. The kernel replay starts with
an empty environment and trust level zero.

Run from this directory on the recorded host, keeping the earlier copies available.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The final command also recompiles all 39 new modules into an empty temporary
directory and compares both fresh inventories, using the pinned earlier
artifacts. The ordinary check verifies the source, artifact and evidence hashes
before elaborating the entry point. The evidence is local to this checkout.
