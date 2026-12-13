# Recovering arithmetic and the two signed tables

This directory is a separate Lean development on top of the
[earlier frame proofs](../work-native-frame-recovery/README.md).
Start with the [mathematical note](projective-closure.md) or the
[entry point](NativeSeedFeedback.lean). The two inputs are a ternary
kernel table and a table with two output labels for each measured pair.
Both are relations on an arbitrary Lean type.

The most direct result is [from_measures](NativeSeedFeedback.lean).
A table of quadrance and spread supplies incidence by equality of output
labels. If that incidence passes the geometric tests and all recorded
entries agree with the compact formula, the table determines its unit,
arithmetic, unique marked powers and a unique total completion preserving
that incidence. The proof uses neither external natural-number indices
nor any hypothesis of measurement totality.

## Where to look

| Question | Lean result |
| --- | --- |
| Which input conditions give the earlier joint constraints? | [InitialRows.constraints and InitialTable.completed](NativeSeedInitial.lean) |
| Can one replay a whole table from its own comparisons? | [fixed_iff and closed_values](NativeSeedFixed.lean) |
| Which arithmetic follows before completion? | [ReciprocalPanel.ring](NativeSeedArithmetic.lean) and [recover](NativeSeedReturn.lean) |
| What makes marked exponentiation unique? | [return_iff_grids](NativeSeedIterationLoop.lean) and [return_iff_values](NativeSeedIteration.lean) |
| What follows from a partial table? | [PartialReadings.no_loop and unique](NativeSeedMeasured.lean) |
| How are quadrance and spread read? | [measurements](NativeSeedMetric.lean) |
| How does the sign emerge? | [table_edges](NativeSeedCubeRecovery.lean), [calibrated](NativeSeedCubeCalibration.lean) and [complete_output](NativeSeedComplete.lean) |
| When does equal length extend to an isometry? | [alignment](NativeSeedAlign.lean) and [exact_orbits](NativeSeedOrbits.lean) |
| Which propositions return to the supported family? | [SeedReport](NativeSeedReport.lean) and [supported_dual](NativeSeedSolution.lean) |
| What is unique? | [determined](NativeSeedInitial.lean) characterizes equality on one carrier by incidence, unit and pole status. |

## Audit

The 55 mathematical files contain **505 explicit theorem declarations**,
including 17 private ones. The collector also checks generated declarations.
All 942 locally owned declarations have empty Lean axiom lists.
The entry point imports neither Mathlib nor Drk. It uses earlier native
modules and Lean's core. The two audit modules import Lean for inspection.

| Empty kernel replay | Roots | Submitted declarations |
| --- | ---: | ---: |
| Initial table predicate | 1 | 314 |
| Unnumbered definitions | 35 | 92 |
| Selected geometric proofs | 36 | 750 |
| All public proof roots | 488 | 3,874 |

The two middle passes exclude `Nat`. The first and last passes include
indexed syntax. All four start at trust level zero, with an empty
environment and no imports. The kernel regenerates additional recursors.
Each explicit private theorem occurs in a public proof path. The audit
rejects axioms, quotient primitives, unsafe and partial declarations in
each submitted family.

The [theorem list](theorems.json) gives locations, statements and axiom
lists. The [boundary checks](boundary.json) record required proof paths
and exclusions. [Scope and open questions](foundation-progress.json) are
separate from the compiler and hash evidence in [checkpoint.json](checkpoint.json).

## Recheck

Run these commands from this directory on the recorded host.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command compiles all 55 modules in a fresh directory with the
recorded external artifacts and repeats the two collectors. It compares
the regenerated inventories to the saved JSON. Paths, compiler and inputs
are pinned to this workspace. The checks do not claim a rebuild of the
Lean compiler or all preceding native modules from source.
