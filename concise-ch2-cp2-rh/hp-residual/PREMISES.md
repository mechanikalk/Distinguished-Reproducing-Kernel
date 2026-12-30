# Premises for the remaining family

[Derivation](README.md) · [Public statement](HZReturn.lean#L31) · [Closed witness](HZReturn.lean#L90)

## Input and existence

The [public proof](HZReturn.lean#L69) applies [polar_select](../polarization/RHPolarSelection.lean#L46) at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69` to one positive entry and both returns. It obtains the origin, marked plane and the two faces through the recovered solution and criterion. It constructs a turn and proves the result for each turn. Recording follows the construction.

The order is any sequence already defined by the finite walks. The [old construction](../hp-aggregate/HYChoose.lean#L47) supplies either the literal empty order or a copy with table selection on its active indices. For any such copy the [doubled construction](../hp-source/HQTwin.lean#L43) supplies the midpoint and both slots before any family is tested. [Totality](HZPower.lean#L31) follows from readiness of both copies at their join. Nothing here requires that every possible presentation of a graph support arbitrary choice of functions.

A family has a finite enumeration, distinct values by measured rows and a witnessed mode in the original midpoint family at each value. The public proof does not demand a complete family. The [seventh-power construction](HZExample.lean#L54) exhibits two actual values and a nonzero remaining state on one graph. It uses the shifted trace to find the old pair. The operator construction accepts no zeros as input.

## What each comparison supplies

| Claim | Suppliers and alternatives |
|---|---|
| A component can be removed from any observer | [Project against a representative](../hp-weight/HWPart.lean#L30). Its diagonal is live by the definition of a mode. The observer can be orthogonal to it already. [Scale the two entries](HZDifference.lean#L42) using the additive inverse of the recovered unit. Add the resulting column on the same positions. The difference agrees with the original on every perpendicular test. |
| The answer is independent of representatives | [Remove one value](HZRemove.lean#L44) using the earlier scale comparison of two eigenstates at one value. The projection agrees on every representative by testing the scale on both columns. [Induction](HZBuild.lean#L23) uses orthogonality at distinct values. Every resulting column passes the same two tests, which mention neither the enumeration order nor a representative. |
| Unique projection and compatibility | [Two self-tests](HZCut.lean#L34) force equality on the weighted positions. The [adjoint comparison](HZCut.lean#L51) tests each candidate against the other. Reapplying the two tests gives idempotence. A [step](HZCut.lean#L69) preserves both tests by the mode signal and symmetry. [Membership](HZProject.lean#L24) in the original family transfers by equality of weighted rows among observed columns. |
| The orbit generates the whole complement | [Inclusion](HZOrbit.lean#L34) tests against each selected mode with zero factor. [The converse](HZOrbit.lean#L62) projects arbitrary observers and invokes the [earlier characterization by equality of readings](../hp-midpoint/HMAgree.lean#L54). The proof uses existence for each required observer. It does not select a map on all observers at once. |
| Totality, adjoint equality and exact mode comparison | Apply the [action on an invariant family](../hp-midpoint/HMRestrict.lean#L46) to the new seed. In [both directions](HZModes.lean#L23) extend an eigenpair by the two tests and narrow it back to the required family. A repeated value would force the original diagonal to vanish. No assumption about the number or existence of further modes enters. |
| The same state realizes the previously measured gap | [The sum](HZGap.lean#L23) vanishes on perpendicular columns and agrees with the unit on selected modes. Subtracting it from the unit therefore satisfies the defining tests. [Uniqueness](HZGap.lean#L62) transfers both the decomposition and the square to every candidate. This calculation does not require an eigenbasis. |
| When the count matters | [The prime-power comparison](HZPower.lean#L41) supplies the individual weights and sum. If the remaining state is a mode, its own inclusion is a [projection of the original unit](HZMass.lean#L23). The measured weight of that projection forces one remaining count. |
| Concrete distinction | [Recovered counts](HZSeventh.lean#L23) exclude three equaling fourteen. The [successor test](HZSeventh.lean#L56) uses that exclusion to rule out every scalar on the residual family. The [model](HZReturn.lean#L90) uses the original closed solution, recovers the datum and instantiates the public proof. |

The two tests defining [HZCut](HZCut.lean#L29) make no assumption of idempotence, symmetry, commutation, a remaining cyclic family or a particular square. [HZProject](HZProject.lean#L42), [HZCycle](HZModes.lean#L52) and [HZMass](HZMass.lean#L39) collect conclusions after the comparisons. The last one only applies at positive prime powers. The action and projection statements apply more generally.

## Dependency audit

The [kernel ledger](../verification/hp-residual/kernel.json.gz) traces 4,077 declarations from the public proof. The [preceding ledger](../verification/hp-aggregate/kernel.json.gz) supplies 4,042. Its wrapper and the four declarations about the old pair and example drop out. The remaining 35 declarations are local. The 36th is the separate closed witness. The [replay](../verification/hp-residual/replay.txt) counts 482 theorems under the projection law, 453 under the orbit and action result, 460 under the comparison with the arithmetic gap and 1,152 under the example. These counts overlap.

The [inventory](../verification/hp-residual/summary.json) records 82 host declarations, 14 project primitives and 13 additional generated recursors inherited by the general proof from the locked selection.

The only direct mathematical import outside this package is [HYReturn](../hp-aggregate/HYReturn.lean). The [checker](check_residual.py) pins the [301 previous sources](../verification/hp-aggregate/summary.json), their declarations and recordings, the prepared compiler and proof archive, and the direct-cycle patch. It checks that the general projection theorem does not depend on prime arithmetic, the trace or the sum formula. The two orbit inclusions are checked separately. The action comparison has no dependency on the arithmetic identification of zeros or the earlier critical-line conclusion.

The [controls](test_residual.py) change the zero test, the observer space, the two pairing slots, commutation, the adjoint equivalence, spectral exclusion, counts, seventh power and the successor claim. The [coordinate calculations](test_coordinates.py) supply no proof terms.

The [starting file](../Directions.lean#L1) imports Lean's `Init`. The logic of functions, predicates, products, equality, propositions and their elimination remains inherited. The orbit and enumeration inductions apply the recovered relations to predicates. The general derivation uses no native naturals. The separate closed field construction does. Replacing the host inference rules would require deriving them and replaying after removal of the original suppliers.
