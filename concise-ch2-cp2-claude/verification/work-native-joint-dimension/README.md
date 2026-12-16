# Which conditions force dimension two?

[NativeJointObservation.lean](NativeJointObservation.lean) imports the [joint geometric recovery](../work-native-geometric-recovery/README.md) and the other two modules of this addendum. The namespace is `Concise.NativeJointDimension`.

For the signed kernel of degree m + 1 and the same trace-shifted pair generator as in the earlier search, the following results hold over the constructed Gaussian Cauchy scalar field.

* [`return_search` and `dual_search`](NativeJointDimension.lean) show that the possible dimensions under zero trace and exact return are **0 and 2**. One face suffices for necessity. The same ordered pair admits both signs in each surviving dimension.
* [`selection_by_one_test`](NativeJointObservation.lean) leaves **exactly 2** if there is a probe y for which the proposition K(x,y) = 1 holds at one chart point and fails at another. The probe may be taken on either sign. [`dimension_from_samples`](NativeJointDimension.lean) also works with two unequal readings from a single admitted state's carried kernel.
* [`independent_constraints`](NativeJointCounterexamples.lean) gives counterexamples in this same search. These test the conditions one at a time while holding the other tests fixed.

| Omitted condition | Explicit witness | What survives |
| --- | --- | --- |
| Zero trace | m = 1, u = 1, v = −i/4 | The generator is multiplication by i. Both charts admit it and have varying kernels. |
| Exact return | m = 1, u = v = 1 | Trace vanishes. Both kernels vary. The generator is zero and neither sign admits the pair. |
| Variation | m = 0, the empty pair | Both signs admit it and the trace vanishes. The singleton chart has kernel constantly one. |

The dimension proof uses neither a unit anchor nor a supplied isometry. In dimension one trace zero makes the entire generator vanish. Above dimension two, a nonzero vector can be chosen in the common null space of the two linear functionals, and the trace shift vanishes. In both cases a valid chart probe contradicts exact return. The pair (2e₁, e₂/2) in dimension two has the same generator as (e₁, e₂). This shows that normalization of the incoming anchor does not follow from these tests. The older identification with normalized frames retains its stated hypotheses.

## Existence and expressibility

`distinguishing_proposition` proves that some proposition distinguishes two chart points exactly when the kernel varies. `distinguishing_reading` turns that fact into one kernel test. The zero-dimensional branch has a **nonzero constant** kernel. It differs from the zero-output family ruled out by the [event equations](../work-native-geometric-recovery/phase-recovery/NativeReproduction.lean).

`zero_storage` exhibits an injective family of numeral-valued singleton rows even in dimension zero. The labels and coefficients come from the existing arithmetic. Storage alone therefore does not force variation in the points. This example does not construct a checker in the zero-dimensional chart or address which propositions can be expressed without the underlying scalar model.

These are relative selection theorems. The same generator, trace condition, kernel profiles, charts and completed scalar model still enter the question. The [earlier four-family result](../../Concise/FourFamilySelection.lean) supplies the other family exclusions within its original hypotheses.

## Verification

Run `python3 -B verification/work-native-joint-dimension/check_entrypoint.py` from the concise project root. The check verifies the preceding geometric checkpoint, rechecks the addendum pins, rebuilds the three modules and repeats the axiom inventory in a temporary directory.

[Independent review](reviews/independent.json) covers all 28 named theorems. [Ownership inventory](core-owners.json) includes generated declarations. The native module closure has no Mathlib or Drk. The main results depend on Lean's `propext`, `Quot.sound` and `Classical.choice`.
