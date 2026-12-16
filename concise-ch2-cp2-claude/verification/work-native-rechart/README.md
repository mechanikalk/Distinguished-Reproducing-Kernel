# Arithmetic from shifted projective rows

This independent extension builds on the [reviewed transposition proofs](../work-native-transpose/README.md). The entry point is [NativeRechartDual.lean](NativeRechartDual.lean). See [the derivation and remaining conditions](rechart.md).

**A single construction gives both measurement and arithmetic.** Shift an incidence row and compare its new position with its original position by central scaling. The label of that scaling is the row factor. Four such factors give quadrance and spread. Comparing factors at two probes gives multiplication, and a change of scale turns the unit step into addition.

| Question | Lean entry point |
| --- | --- |
| What is assumed about incidence and the origin row? | [ChartSample and ChartTest](NativeRechartOrigin.lean) |
| What can be measured on each sign? | [row_values](NativeRechartGeometry.lean) and [opposite_values](NativeRechartOpposite.lean) |
| How does a row factor give scalar operations? | [Product](NativeRechartScalar.lean), [sum](NativeRechartSum.lean), [other operations](NativeRechartOps.lean) |
| How does the cubic label arise? | [Exterior law](NativeRechartExterior.lean), [chart vectors](NativeRechartAtlas.lean) and [chart_dual](NativeRechartKernel.lean) |
| How does either entire graph recover arithmetic? | [RowArithmetic](NativeRechartReturn.lean) and [row_bootstrap](NativeRechartBootstrap.lean) |
| When is the table unique? | [row_unique](NativeRechartBootstrap.lean), [ChartStrip.unique_pivot](NativeRechartLocal.lean) and [RechartState](NativeRechartState.lean) |
| What is carried by accepted propositions? | [RechartReport](NativeRechartReport.lean) and [supported_rechart](NativeRechartSolution.lean) |

## Verification

The [proposition inventory](theorems.json) includes each of the 171 explicit statements and its axiom list. The [dependency audit](boundary.json) records the 160 proofs independent of Lean natural numbers and the 46 independent of all four of Bool, Nat, Int and List. See [scope](foundation-progress.json) and [kernel replay](kernel-replay.json).

Run these checks from this directory with the recorded Lean 4.29.1 toolchain and the reviewed parent chain in place.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py --rebuild
```

The mathematics imports no Mathlib. The proofs use Lean's type theory, inductive declarations and kernel. The replay uses Lean's metaprogramming tools to check the recorded declarations in empty environments at trust level zero. The open questions concern the premises of the theorems and the foundation used to check them.
