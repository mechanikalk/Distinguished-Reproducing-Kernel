# Premises of the measured variation

[Argument](README.md) · [Public input](HRReturn.lean#L33) · [Return and recovery](HRReturn.lean#L71)

## What is given

The three binder domains agree with [polar_select](../polarization/RHPolarSelection.lean#L46) at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. The table has a positive entry and the two exact return laws. The proof takes the unit supplied by selection and works at every unit, recovering a marked geometry and the kernel pair there. It supplies a turn and works for each turn. Membership records a result already proved. [Directions](../Directions.lean) and [views](../profiles/RHViews.lean) retain their original meanings.

## What is varied

The earlier [pair of boundary comparisons](../hp-source/README.md) fixes a jump for each displacement on a given order. With the orders, graph and boundary input fixed, what happens when the squared shift in the measured equation changes at every position? The source is chosen to be the previous position at each cell. This is the unit first-order experiment suggested by the product of shift and position. The theorem supplies the trial and forces the changing jump for this experiment. Neither the ordering of covers nor a preferred way to compare all orders has been selected.

| Requirement | Supplier |
| --- | --- |
| Realization before evaluating the trace | [Induction on the order](HRBuild.lean#L22) strengthens the [earlier construction](../hp-return/HNCopy.lean#L51). The [cell](HRCell.lean#L19) uses the nonzero quotient from the cover and the old adjoint pairing. [Joining](HRJoin.lean#L50) feeds both outputs of the first graph to the second. |
| Source on the original graph | [HRSide](HRSide.lean#L46) quantifies over every graph test. A source adds a pairing to the original response and shifted position terms. [Both directions](HRBase.lean#L25) with blank source use the earlier decomposition of the paired faces. [The stopping test](HRLink.lean#L28) remains exactly the original one. |
| Realizing the change | [HRDrive](HRSide.lean#L56) requires existence for all aligned incoming pairs, shifts and source tables. Every order has such a graph. On every such graph [the run](HRRun.lean#L61) exists at any aligned jump. The original positions are [admissible](HRRun.lean#L72). |
| Common measurement | The earlier [twin](../hp-source/HQTwin.lean#L43) supplies the index sum, splitting and observation. [Joining the tests](HRField.lean#L48) leaves the jump and final reading. [Reversal](HRPairing.lean#L39) uses the old sum on the same inputs with the adjoint shift. |
| Mass and reality | The endpoint is live by the order. [Nonvanishing](HRMass.lean#L28) uses a self-test and a trial starting at the unit. [Positivity](HRLink.lean#L65) uses the zero criterion for a sum of squares. [Reality](HRMixed.lean#L51) uses the mixed relation with the same trial twice. This precedes comparison with columns and eigenvalues. |
| Division | At a zero [the original first traversal](HRLink.lean#L43) identifies the midpoint with the second column. [That column is live](../incidence-line/RHWeakColumns.lean#L119) by the positive area and the energy test. [The final boundary reading](HRScalar.lean#L51) is live by the old endpoint condition. |
| Necessity and sufficiency | [The return equivalence](HRCompare.lean#L65) holds for every driven run. [All aligned sources](HRSlope.lean#L61) are tested first. [The slope proof](HRSlope.lean#L96) solves the mass equation, constructs a run, and covers all representatives of the solution row. [Comparing two solutions](HRSlope.lean#L116) allows different original trials on that graph with the same measured sum. |
| Arithmetic | [The endpoint proof](HREndpoint.lean#L47) uses the independent walk and column equivalence at the same squared shift. In one direction it forgets the change. In the other it excludes an empty traversal, builds the driven graph, obtains the old return and then supplies its change. |
| Inhabitation | [The prime example](HREndpoint.lean#L80) uses the earlier example with a prime of norm two. [The separate closed theorem](HRReturn.lean#L71) recovers the datum from the old model and invokes the general theorem. |

## Remaining dependencies

The [kernel inventory](../verification/hp-variation/kernel.json.gz) gives an exact account of the increment. Of the 3,847 declarations reachable from the public theorem, 3,795 already occur in the [preceding proof](../verification/hp-source/kernel.json.gz). They are precisely that public proof's dependencies apart from `hq_return` itself. The other 52 are local. The general proof uses 82 inherited host declarations, 14 project primitives and 13 additional generated recursors, with no new host declaration. The extra local theorem `hr_model` belongs to the separate replay with the closed example.

The [replay](../verification/hp-variation/replay.txt) counted 377 theorems in the response argument, 422 in the specialization to the original state, and 891 in the endpoint comparison. The first two proofs do not call the spectral or arithmetic comparison. They take intermediate premises. The public construction supplies those premises, including the existence of the measured graph and a live midpoint when the old trace vanishes.

The only direct import from outside this package is the local `HQReturn`. The [checker](check_variation.py) pins the [previous 222 sources](../verification/hp-source/summary.json), retains the prepared base archive and direct-cycle patch checks, and compares inherited declarations and proof recordings. It checks the dependency paths of the mixed comparison and the driven comparison separately. The general proof is replayed without the model. The [negative controls](test_variation.py) change the datum, add premises, weaken conclusions, remove suppliers, insert forbidden dependencies, and test failed or interrupted builds.

The locked proof uses Lean's propositions, connectives, equality, products, elimination rules, binding, reduction and quantification over predicates. It inherits Lean's prelude through the original sources. The general mathematical proof introduces no new host declarations. Natural numbers enter through the separate closed field model. Deriving all the logical rules internally, replacing their suppliers and eliminating reliance on Lean remain open. The [rational calculations](test_coordinates.py) are separate controls.
