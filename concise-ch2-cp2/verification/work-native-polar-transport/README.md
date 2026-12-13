# From projective comparisons to quadrance, spread and arithmetic

This is a separate extension of [the projective orbit checkpoint](../work-native-pencil-orbits/README.md). [The proof guide](polar-transport.md) explains the constructions. The [Lean entry point](NativePolarTransportDual.lean) imports the full extension.

## Main results

* [Scalars and Normalized](NativePolarTransportScalars.lean) separate the incidence argument from the one normalization needed for the compact measurement. A projected point supplies the adjoint. Ordered Gram areas determine the two readings. Marks generated on the axis supply exponents, and the two idempotents supply the bit values.
* [Datum and Tests](NativePolarTransportDatum.lean) use a candidate table and three marks. The local motion conditions and the area responses on its own incidence relation imply normalization and commutativity. [Uniformity](NativePolarTransportUniform.lean) then holds at every entry for every unit area.
* [Partners.read and Partners.determined](NativePolarTransportSingle.lean) show that either compact measurement on the same points determines the origin, unit and both signed tables among admissible pairs. Each measured table alone recovers addition, subtraction, multiplication, marked powers, both Boolean gates and inversion. All these statements refer to graphs of operations.
* [Bootstrap and symmetry](NativePolarTransportClosure.lean) prove that the reconstructed pair satisfies the tests again. The partner is unique up to agreement at every entry. Both tables have identical transports, while the pole distinguishes the signs.

The local geometry and response requirements remain hypotheses. Their derivation from primitive reproduction and the existence and uniqueness of a full CH²/CP² realization remain open. The supported result on flags also requires coverage and settling. The [scope inventory](foundation-progress.json) records the boundaries.

## Verification

All 258 [explicit theorems](theorems.json) and all 400 [owned declarations](core-owners.json), including generated declarations, have empty axiom lists. The import audit excludes Mathlib and Drk. Of the 258 proofs, [247 avoid Nat](boundary.json) and 161 also avoid Bool, Int and List. The 11 remaining proofs connect to the inherited numbered solution. The [seven kernel checks](kernel-replay.json) start with no imports, no declarations and trust level zero. The full replay submits 5,913 declarations and the kernel generates 145 additional recursors. This checks proofs in Lean's type theory.

Use the recorded Lean installation and pinned earlier artifacts from this directory.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The rebuild compiles all 47 new mathematical modules in a temporary directory and independently regenerates the declaration and replay inventories. It reuses pinned earlier artifacts. [Reviews](reviews) cover the 47 modules in five disjoint groups.
