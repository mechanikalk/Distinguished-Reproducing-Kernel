# Premises of the mixed observation test

[Derivation](README.md) · [Public proof](HAReturn.lean#L32) · [Closed example](HAReturn.lean#L112)

## Starting point

The proof applies the unchanged [selection](../polarization/RHPolarSelection.lean#L46) at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69` to the positive entry and both return clauses. The recovered solution and criterion supply the origin, plane and two faces. A turn exists and all comparisons work for every such turn. The final recording uses the proved result.

The [sequence construction](../hp-aggregate/HYChoose.lean#L47) supplies the literal empty order or a constructed copy with active table selection. The [twin construction](../hp-source/HQTwin.lean#L43) supplies both slots and the midpoint. The theorem tests any such copy. The pointwise table construction is needed for the [remaining family](../hp-residual/HZProject.lean#L57). The comparison of a shared value only needs a mode, its component and the original order data.

## What is actually compared

[HASite](HASite.lean#L33) retains the prime, count, endpoint, signed value, midpoint reading and the two-reading relation of a particular component. It requires a copy of an order ending at an associate of the power, a witnessed eigenstate on the midpoint family and its tested projection. It contains no arithmetic weight formula, equality between orders or prescribed mixed reading. [HARead](HARead.lean#L24) requires one observer for both tests.

[HACommon](HACommon.lean#L33) asks whether the two observers, each given the other component's initial reading, can produce outputs that reverse under the recovered adjoint. It assumes no equality of the observers, their outputs, their units or their repetition counts. The interpretation as a test for an ambient operator is conditional on representing its two restricted readings this way. The Lean theorem concludes an equivalence for the mixed test alone.

| Question | Discharge and alternatives |
|---|---|
| Can an observer start with a prescribed reading? | [Scale both existing weights](HASignal.lean#L45) using the live value from [midpoint detection](../hp-midpoint/HMSignal.lean). [The step law](HASignal.lean#L29) follows from symmetry of the action and commutation of the two factors. Zero initial readings are allowed. |
| What must all such observers do? | [Compare with the original mode](HASignal.lean#L65) and propagate the ratio from the unit. Apply the defining property of the original midpoint family. This works even for an observer outside it. |
| Where does agreement hold? | [The projected component](HARead.lean#L28) belongs to the family by scaling and agrees with the midpoint on its mode. This forces agreement for the observer. [Removing that value](HARead.lean#L58) forces a zero reading on the entire remaining family by the earlier orbit comparison. |
| Is the observer result independent of arithmetic? | [The two-reading criterion](HARead.lean#L44) needs no prime walk, coefficient or count. The [measurement of the weight](HASite.lean#L69) uses the original arithmetic comparison and the same projection. The two arguments meet only in the [mixed comparison](HACommon.lean#L69). |
| How do the original weights enter? | Test the component against the midpoint and itself. Their agreement gives a self-conjugate mass. At a positive count the [individual signed weight](../hp-aggregate/HYPower.lean#L31) applies to every representative. [Cancellation](HACommon.lean#L51) follows from the live unit products. |
| Does the comparison have witnesses? | [Form a site](HASite.lean#L51) for any actual mode of a specified prime power. [The odd-power proof](HAPowers.lean#L44) constructs an order and component at every doubled count plus one from a prime observation. [The example](HAExample.lean#L44) realizes the same sign at one and seven. It supplies the two individual trials, both self-comparisons and a changed initial reading that passes reversal. |
| What is closed? | [The closed theorem](HAReturn.lean#L112) obtains the original solution, recovers the datum and instantiates the public result. No independent prime, mode, operator or family is supplied. |

## Dependency audit

The [kernel ledger](../verification/hp-common/kernel.json.gz) traces 4,089 declarations from the public proof. The [residual ledger](../verification/hp-residual/kernel.json.gz) supplies 4,064. Four more come from the [earlier pair and example](../verification/hp-aggregate/kernel.json.gz). The remaining 21 are local. The 22nd local declaration is the closed example. The [inventory](../verification/hp-common/summary.json) records 82 host declarations, 14 project primitives and 13 additional generated recursors inherited from selection by the general proof.

The [replay](../verification/hp-common/replay.txt) counts 430 theorems under observer existence, 423 under necessity, 435 under the two-reading criterion, 953 under the independent weight calculation and 964 under their joint comparison. These sets overlap. The general odd-power existence argument uses the original trace comparison and avoids the norm-two example.

The sole direct mathematical import from outside this package is [HZReturn](../hp-residual/HZReturn.lean). The [checker](check_common.py) pins the [314 previous sources](../verification/hp-residual/summary.json), compiler, predecessor proof archive and direct-cycle patch. It compares the inherited kernel declarations and recorded statements. The [negative controls](test_common.py) change the orbit, step, component, cross readings, reversal and example. The [rational alternatives](test_coordinates.py) use no external data and supply no Lean evidence.

The original [Directions](../Directions.lean#L1) imports Lean's `Init`. The project retains the original host logic, functions, predicates, products, equality, binding and eliminators. Propagation uses the recovered orbit predicate. The general proof has no dependency on native natural numbers. The separate field model uses native arithmetic. Full independence from the host logic remains an additional goal.
