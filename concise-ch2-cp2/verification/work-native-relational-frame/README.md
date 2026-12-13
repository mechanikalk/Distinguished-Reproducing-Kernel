# Relational recovery of the projective measurements

This independent directory builds on [projective balance](../work-native-projective-balance/README.md). The earlier snapshot and original research tree are unchanged.

* [Mathematical guide](relational-frame.md) explains the joint tests, the arithmetic reconstruction, a competing table, and the exact limits of selection.
* [Pointed.bootstrap](NativeRelationalFramePointed.lean) derives both compact measurement graphs, all seven operation graphs and the full table from one complete graph on qualifying pointed incidence. [Responds.measures](NativeRelationalFrameDecoder.lean) supplies existence and uniqueness of the readings.
* [Report](NativeRelationalFrameReport.lean), [supported levels](NativeRelationalFrameSolution.lean) and [entry point](NativeRelationalFrameDual.lean) connect the conditional results to the previous supported solution.
* [Progress and open conditions](foundation-progress.json), [theorem inventory](theorems.json), [dependency checks](boundary.json), [replay](kernel-replay.json) and [checkpoint](checkpoint.json) record the verification scope.

## Recheck

Run these commands from this directory on the recorded host with Lean 4.29.1. The first three check the inventory, dependency paths, recorded files and entry point. The last one recompiles the 38 new modules in a fresh directory and compares the regenerated inventories. The earlier modules are reused from the pinned separate development.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The 38 modules contain 239 named source theorems. All 308 owned declarations, including generated declarations, have empty axiom lists. The import audit excludes Mathlib and Drk. The replay checks types and proof terms at trust level zero, with an empty initial environment, no imports and no quotient primitives in the submitted declarations.

| Replay family | Roots | Submitted declarations | Additional kernel recursors |
| --- | ---: | ---: | ---: |
| Input tests | 8 | 51 | 10 |
| Pointed presentation and restoration | 4 | 56 | 10 |
| Partial and extreme tables | 5 | 61 | 10 |
| Early geometric proofs | 10 | 181 | 7 |
| Mask and response tests | 8 | 55 | 10 |
| Geometric theorems | 228 | 2463 | 51 |
| All public theorems | 239 | 6868 | 153 |

The 25 selected definitions use no supplied field operations, projective measurement graphs, prior paired frame, or scalar type. The geometric proofs avoid `Nat`, coverage and settling. Of the 239 theorems, 109 also avoid `Bool`, `Int` and `List`. The complete supported solution uses natural numbers to index levels. The replay checks the declarations in Lean's logic. It does not derive the kernel rules from geometry.
