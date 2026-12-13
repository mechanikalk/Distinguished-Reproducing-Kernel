# Arithmetic from the two projective measurements

[NativeRoleArithmetic.lean](NativeRoleArithmetic.lean) gives the main theorem. For a marked comparison relation satisfying `Founded`, project the unit from the first point to the second and back. The return value and its incidence complement are unique. In this project's notation they are the complementary spread and quadrance. Their sum is the unit. The complete graph of **either** measurement suffices to read the arithmetic and reconstruct the signed kernels.

- [The mathematical argument and limits](role-return.md) explain which geometric operations precede arithmetic.
- [The starting predicate](NativeRoleInference.lean) uses [incidence from label profiles](NativeRoleSupport.lean) and [a marked pencil](NativeRoleReturn.lean). It supplies no field operations, quadrance, spread, prescribed power or commutativity.
- [The intersection proof](NativeRoleIntersection.lean) and [one-witness variant](NativeRoleObligations.lean) identify the entries that every admissible alternative shares. [A strict extension](NativeRoleContrast.lean) shows why one successful return alone allows extra labels.
- [The report](NativeRoleReport.lean) and [entry point](NativeRoleBook.lean) attach the new statements to the prior family of accepted proof levels. [The proposition inventory](theorems.json) records every explicit type and axiom list. [The scope inventory](foundation-progress.json) separates inputs, results and open problems.

## Verification

Run these commands in this directory with the recorded compiler and the separate predecessor artifacts available.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B checkpoint.py --dry-run
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command builds the 46 new mathematical modules in a temporary directory, recreates both inventories and compares all seven kernel replays. It reuses the pinned predecessor artifacts. [KernelReplay.lean](KernelReplay.lean) separately submits the transitive proof declarations to an empty Lean kernel environment with trust level zero.

There are 253 explicit theorems in this extension and 348 owned declarations including generated ones. All have empty axiom lists. The [boundary check](check_boundary.py) verifies 236 theorems independent of Lean's natural numbers, including all the new geometric and arithmetic results. The 17 remaining statements use the proof-level machinery. The [prior checkpoint](../work-native-whole-return/README.md) remains separate. The entry point has no Mathlib or Drk imports. The inference rules and typing judgments of Lean remain external to the object-level recovery.
