# Arithmetic from either compact measurement graph

This independent extension of the [contact construction](../work-native-contact-cut/README.md)
removes the supplied contact pair and the unique missing label hypothesis
from the direct recovery theorem.

For any presentation satisfying [FactorGeometry](../work-native-factors/factors.md)
and a complete graph of either compact quadrance or compact spread,
[antipode_decoder](NativeAntipodeDecoder.lean) identifies incidence, zero
and one and reconstructs both projective readings and the operation graphs.
[projection_fold](NativeAntipodeReturn.lean) repeats the calculation starting
from either output. [geometry_unique](NativeAntipodeTest.lean) compares two
admissible presentations of the same graph. They agree on incidence, origin
and unit. A separate [criterion](NativeAntipodeCriterion.lean) identifies
exactly when the earlier missing-label method also works.

The [proof guide](antipode.md) gives the geometry and the remaining hypotheses.
[AntipodeState](NativeAntipodeState.lean) records the results in the existing
solution. [NativeAntipodeDual.lean](NativeAntipodeDual.lean) is the entry point.
See the [proposition index](theorems.json), [dependency checks](boundary.json)
and [scope inventory](foundation-progress.json).

## Verification

Run these checks in this directory with the pinned sibling builds and Lean 4.29.1.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command recompiles 26 modules in an empty build directory and
compares the declaration inventory and seven kernel replays. The 93 explicit
theorems and all 164 owned declarations have empty axiom lists. No Mathlib or
Drk module is imported by the native entry point. The largest replay submits
8,853 declarations and generates 201 additional recursors at trust level zero,
starting with no imported declarations. These results concern these proofs
in Lean's type theory. Geometric hypotheses, type formation, inference and
the checking kernel still have distinct roles.
