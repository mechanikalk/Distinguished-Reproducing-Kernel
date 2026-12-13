# From unmarked incidence to projective arithmetic

This separate Lean development extends [unit selection](../work-native-unit-selection/README.md). Builds and audits write locally. Earlier recorded modules are reused.

The input is a binary relation on a type. The [joint geometric tests](NativeStateSymmetryTests.lean) contain no marked unit, labelled table, field operations or measurement graphs. Once these tests hold, the construction gives both compact readings. Either complete graph by itself recovers the arithmetic and the table. On that incidence, the resulting tables form one class under simultaneous correspondence. Opposite units give distinct labelled representatives.

* [Mathematical guide](state-symmetry.md) gives the hypotheses, proof route, normalization, arithmetic domains, uniqueness statement and open questions.
* [Reconstruction](NativeStateSymmetryRecovery.lean), [decoding](NativeStateSymmetryDecoder.lean), [uniqueness](NativeStateSymmetryUniqueness.lean) and [symmetries](NativeStateSymmetryEquivalence.lean) state the main results.
* [Returned laws](NativeStateSymmetryLaws.lean), [iteration](NativeStateSymmetryRepeat.lean), [report](NativeStateSymmetryReport.lean), [supported levels](NativeStateSymmetrySolution.lean) and [entry point](NativeStateSymmetryDual.lean) connect the statements to the earlier solution.
* [Scope](foundation-progress.json), [proposition inventory](theorems.json), [dependency paths](boundary.json), [kernel replay](kernel-replay.json) and [checkpoint](checkpoint.json) record the evidence and limitations.

## Verification

Run from this directory on the recorded host with Lean 4.29.1. The last command builds these 39 modules again in an empty directory, checks direct imports and compares the regenerated inventories against the recorded ones. It uses pinned earlier modules.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

All 344 declarations owned by these modules have empty axiom lists. The 266 theorem declarations include 225 explicitly named source theorems. The import inventory excludes Mathlib and Drk. Each replay starts with zero imported modules, an empty environment and trust level zero.

| Replayed family | Roots | Submitted declarations | Extra kernel recursors |
| --- | ---: | ---: | ---: |
| Incidence tests on the pivot | 4 | 23 | 7 |
| Simultaneous correspondence | 7 | 16 | 4 |
| Reading and return tests | 2 | 63 | 11 |
| Geometric proofs about incidence | 6 | 231 | 8 |
| Unmarked and marked starting tests | 7 | 40 | 10 |
| Geometric proofs | 214 | 2,868 | 61 |
| All public theorems | 225 | 7,146 | 156 |

The 214 geometric theorems avoid `Nat`, coverage and settling. Of these, 136 also avoid `Bool`, `Int` and `List`. Signs appear in later measurements, and supported levels use natural indices. The [boundary checker](check_boundary.py) tests the starting predicates independently of the two richer reading and return tests. The latter contain the specified response construction. Kernel replay checks derivability using Lean's rules, including type formation and inductive declarations. Those rules remain external to the geometric argument.
