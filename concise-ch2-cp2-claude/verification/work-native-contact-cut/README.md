# Recovering arithmetic from one measurement graph

This is an independent Lean extension of the
[projective factor construction](../work-native-factors/README.md).
The key result is [cut_arithmetic](NativeContactArithmetic.lean).
Either complete compact measurement graph, together with one known
contact, recovers all incidence, both scalar endpoints, both compact
readings, the opposite measurement relation, the six arithmetic and
bit operations, and unique two-sided inverses on nonzero scalars.
The argument uses the joint geometric hypotheses in
[FactorGeometry](../work-native-factors/NativeFactorsGeometry.lean).
It precedes the selection of commutative multiplication.

[OneState](NativeContactSolution.lean) proves that a full solution
supplies the condition that lets the graph find a contact internally.
The [short proof guide](contact.md) explains how this works.
[NativeContactDual.lean](NativeContactDual.lean) is the entry point.

## Verification

Run from this directory with the pinned sibling builds and Lean 4.29.1.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The fresh build compiles all 11 new mathematical modules, then compares
the declaration inventory and seven kernel replays. The replays begin
at trust level zero with no imports. The largest submits 8,723 declarations
and generates another 198 recursors. All 38 explicitly stated theorems
and all 120 owned declarations have empty named-axiom lists. The native
entry point has no Mathlib or Drk imports.

The [theorem index](theorems.json) records every explicit theorem in this
extension. The [dependency checker](check_boundary.py) separates the first
21 proofs from six subsequent geometric proofs and eleven supporting proofs.
All 27 geometric proofs avoid Lean's natural numbers. The proof closures
use Lean's Bool for earlier definitions such as the two signs.
The four families of raw relations avoid Bool and Nat.
The [progress record](foundation-progress.json) lists assumptions and
open obligations. The audit retains Lean's type theory and kernel.
