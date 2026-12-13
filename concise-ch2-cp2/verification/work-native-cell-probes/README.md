# Testing a table by its own incidence relation

This extension in the independent concise copy reads the sealed [column construction](../work-native-shear/README.md). New files are local to this directory. The entry point is [NativeCellDual.lean](NativeCellDual.lean).

[Argument and open questions](probes.md) · [Quadrance, spread and arithmetic](../work-native-shear/shear.md) · [Statements](theorems.json) · [Foundational assumptions](foundation-progress.json) · [Dependency inventory](boundary.json)

The main theorem [cell_bootstrap](NativeCellReturn.lean) is an equivalence. A marked table passes [TestsItself](NativeCellProfiles.lean) exactly when its own incidence supports the recovered state. That state includes both compact projective graphs, both signed readings on their domains, and the seven arithmetic relations. Each complete compact graph decodes to a table satisfying the same tests. [tests_datum](NativeCellProfiles.lean) identifies the test with the development's marked `Datum`.

| Input | Checked result |
| --- | --- |
| Incidence and marks | [origin_test](NativeCellOrigin.lean) and [cell_from_origin](NativeCellReturn.lean) recover the generated table |
| A relation of candidate values | [tests_iff](NativeCellProfiles.lean) forces exact labels from probe agreement |
| A function of two points | [function_test](NativeCellFunction.lean) reduces the value test to inclusion of generated labels |
| One pencil of probes | [failure_at_one](NativeCellOrigin.lean) exhibits a spurious label at one cell |
| Both pencils | [extends_iff](NativeCellExact.lean) recovers feedback, separation and reconstruction |
| Accepted levels | [CellReport](NativeCellReport.lean) and [supported_cell](NativeCellSolution.lean) place the conditional propositions in the solution |

## Audit

The 11 mathematical modules contain 49 explicit theorems and 103 owned declarations, including 67 theorems after elaboration. All 103 have empty axiom inventories. All 49 named proofs replay from an empty kernel environment at trust level zero, with 7,594 submitted declarations and 168 additional generated recursors. The 38 direct proofs avoid Nat, Int, List, Cover and Settled. Ten proofs and all 17 audited starting definitions also avoid Bool. Neither Mathlib nor Drk appears in the native import inventory.

Run the following from this directory on the recorded host.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The final command recompiles the 11 modules in a fresh directory using the pinned earlier native artifacts, then compares regenerated inventories including all seven kernel runs. Build receipts use absolute paths and the recorded Lean 4.29.1 installation. The two extensions together add 193 explicit theorems. These counts describe the separate development and do not certify all other Lean sources in the project.
