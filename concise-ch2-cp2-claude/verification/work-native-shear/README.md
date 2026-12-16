# From projective comparisons to arithmetic

This is an independent extension of [work-native-polar-return](../work-native-polar-return/README.md) in the separate concise development. The entry point is [NativeShearDual.lean](NativeShearDual.lean). All new work stays in this directory. Earlier native modules are read as pinned dependencies.

[Mathematical argument](shear.md) · [Statement inventory](theorems.json) · [Hypotheses and open work](foundation-progress.json) · [Dependency checks](boundary.json)

## Main result

A marked incidence relation satisfying `Replays` determines an oriented area comparison and a compact table. The resulting plane gives both quadrance and spread. Either **complete compact graph** alone recovers seven operation graphs, both signed readings on their domains, the table and its partner, and the return graph. Geometric assumptions and the precise response rule remain visible in the hypothesis.

| Question | Lean entry |
| --- | --- |
| What is specified? | [StablePair and GeneratedPair](NativeShearBase.lean), [Replays](NativeShearFeedback.lean), [Reconstructs](NativeShearState.lean) |
| How can local consistency force commutation? | [seed_iff](NativeShearSeed.lean), [pin_seed](NativeShearPin.lean) |
| How are scalar and metric operations read? | [column_arithmetic](NativeShearArithmetic.lean), [column_metric](NativeShearMetric.lean) |
| What is recovered from one graph? | [column_recovery and column_domains](NativeShearReading.lean) |
| How strong is table uniqueness? | [independent_pair](NativeShearExact.lean), [Reconstructs.unique](NativeShearDirect.lean), [missing_condition](NativeShearClosure.lean) |
| What survives repetition? | [restart_columns](NativeShearIteration.lean), [shear_repeat](NativeShearReturn.lean) |
| Where do the propositions enter the solution? | [ShearReport](NativeShearReport.lean), [supported_shear](NativeShearSolution.lean), [shear_closed](NativeShearDual.lean) |

## Recheck on the recorded host

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command recompiles the 33 new mathematical modules into a temporary directory, uses the earlier pinned artifacts and compares freshly generated inventories and seven kernel replays. The stored receipts use absolute paths and Lean 4.29.1. No Mathlib or Drk module occurs in the native audit.

| Scope | Count |
| --- | ---: |
| Owned declarations with no axiom dependencies | 235 |
| Theorems including compiler-generated ones | 169 |
| Explicit theorems, all public, all with no axiom dependencies | 144 |
| Geometry proofs independent of Nat, Int, List, Cover and Settled | 133 |
| Proofs also independent of Bool | 60 |
| Raw definitions replayed without Bool, Nat, Int or List | 33 |

The full replay resubmits 7,526 declarations. The kernel generates 166 extra recursors. Each run starts at trust level zero with no imports or declarations. The replay still uses Lean's type theory, inductive declarations and kernel rules. Empty axiom reports apply to the stated implications, including their hypotheses. No claim of a foundation independent of those inference rules or proof of primitive CH²/CP² selection follows.
