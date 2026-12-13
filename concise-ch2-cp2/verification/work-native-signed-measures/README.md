# Signed projective measurements and arithmetic

A separate extension of [state symmetry](../work-native-state-symmetry/README.md). Start with [joint_recovery](NativeSignedMeasuresRecovery.lean) and the [mathematical guide](signed-measures.md). The construction begins with binary incidence and motion tests. One complete compact quadrance graph or one complete compact spread graph suffices to recover the arithmetic, table, both signed measurements and excluded locus.

* [Joint and alternative starting tests](NativeSignedMeasuresTests.lean), [single coincidence](NativeSignedMeasuresCoincidence.lean) and [origin calibration](NativeSignedMeasuresFixed.lean)
* [Hyperbolic domain](NativeSignedMeasuresBoundary.lean), [single graph decoder](NativeSignedMeasuresReadings.lean) and [iteration](NativeSignedMeasuresReturn.lean)
* [Conditional report](NativeSignedMeasuresReport.lean), [supported solution](NativeSignedMeasuresSolution.lean) and [entry point](NativeSignedMeasuresDual.lean)
* [Status and open questions](foundation-progress.json), [all named theorems](theorems.json), [dependency checks](boundary.json), [replay](kernel-replay.json) and [checkpoint](checkpoint.json)

## Verification

On the recorded host, run from this directory with Lean 4.29.1. The final command builds the 16 modules afresh, checks imports and compares the two regenerated inventories. It uses the earlier pinned modules in the independent copy.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

All 108 owned declarations have empty axiom lists. There are 70 theorem declarations including 55 explicitly named source theorems. No Mathlib or Drk imports appear. Each replay begins with trust level zero and an empty environment with no imports.

| Family | Roots | Submitted declarations | Additional kernel recursors |
| --- | ---: | ---: | ---: |
| Meeting tests | 3 | 23 | 7 |
| Contact and diagonal predicates | 3 | 25 | 7 |
| Decoder definitions | 3 | 67 | 8 |
| Motion and contact proofs | 6 | 468 | 17 |
| Joint predicate | 1 | 39 | 10 |
| Geometric proofs | 44 | 2,817 | 61 |
| All public theorems | 55 | 7,136 | 157 |

The joint predicate uses neither supplied operations nor measurement graphs. The decoder uses the projective metric definition at the recovered incidence and unit. The 44 geometric theorems avoid natural numbers, coverage and settling. Twelve also avoid `Bool`, `Int` and `List`. A Boolean indexes the two signs. The supporting book uses natural indices. The audit checks proof terms within Lean's logic.
