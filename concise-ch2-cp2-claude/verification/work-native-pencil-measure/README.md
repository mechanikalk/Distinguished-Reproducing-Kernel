# Arithmetic from a single projective measurement graph

[The main proof](NativePencilSolution.lean#L53) starts with an occupied comparison table that exactly reproduces its geometric consequences. Lean derives two measurement graphs. Either whole graph, read without labels identifying the origin, unit or transverse axis, determines the scalar operations and reconstructs every entry of the original comparison table.

[The argument](pencil-measure.md) explains what is assumed and where the earlier arithmetic appears in verification. See also the [theorem inventory](theorems.json), [assumptions and open problems](foundation-progress.json), and [preceding selection argument](../work-native-role-return/role-return.md).

| Question | Lean source |
| --- | --- |
| What is assumed about the table? | [Motions](NativePencilMotions.lean), [PencilFixed](NativePencilPanels.lean), [equivalence to Datum](NativePencilSource.lean) |
| How are quadrance and spread derived? | [Measurement](NativePencilMeasure.lean) |
| Can either graph recover the original table? | [Reconstruction](NativePencilRecover.lean) |
| How are operations drawn? | [Axis](NativePencilAxis.lean), [reading without marks](NativePencilRead.lean), [comparison](NativePencilDecode.lean) |
| Do the operations satisfy the laws? | [Field identities](NativePencilLaws.lean), [totality and inverses](NativePencilTotal.lean), [truth tables](NativePencilTruth.lean), [units](NativePencilUnits.lean) |
| Which alternatives share these conclusions? | [Candidates](NativePencilCandidates.lean), [their intersection](NativePencilSolution.lean#L62) |
| Where does the recovery reappear? | [Report](NativePencilReport.lean), [entry point](NativePencilBook.lean) |

## Checking the result

Run in this directory with the pinned compiler and predecessor artifacts.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B checkpoint.py --dry-run
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The final command recompiles this extension and reproduces the inventories and all seven kernel replays in a temporary directory. The prior artifacts are pinned. [KernelReplay.lean](KernelReplay.lean) submits the transitive dependencies to a new empty kernel environment for each run. The starting import count, declaration count and trust level are zero.

There are 68 explicit theorems across these 16 sources. All 133 owned declarations, including generated ones, have empty Lean axiom lists. No Mathlib or Drk imports occur. The 55 geometric and arithmetic theorems are independent of Lean's natural numbers. The remaining 13 attach the report to indexed proof levels. The four definition replays cover 33 selected roots. [The boundary audit](check_boundary.py) checks their transitive dependencies, including the absence of `IntrinsicSum`, `ProbeSum`, `ProjectiveScale`, the prior arithmetic operations, `Nat` and `Bool`.
