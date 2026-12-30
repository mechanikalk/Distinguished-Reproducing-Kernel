# Premises of the finite coefficient theorem

[Argument](README.md) · [Public proof](HVReturn.lean#L35) · [Closed example](HVReturn.lean#L87)

## Input and recovery

The given table has one positive entry and the two return laws of [polar_select](../polarization/RHPolarSelection.lean#L46) at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. All three binder domains are checked in the kernel. [Directions](../Directions.lean) and [views](../profiles/RHViews.lean) are unchanged. The proof obtains a unit, works at every unit, recovers the marked geometry and the same pair of kernels, obtains a turn and works at every turn. [Recovery](../polarization/RHPolarSelection.lean#L34) uses the pair and its unit. [Recording](../polarization/RHPolarSelection.lean#L90) uses the result after it has been proved.

## Why these comparisons

The [previous test](../hp-variation/HRSlope.lean#L96) forces a change at the join when each old position is used as a source. Does the arithmetic walk supply exactly that source, and will its change also return the outgoing reading? Carry the product of shift and position through one step at two shifts. On the diagonal the extra summand in that product is precisely the old position. Propagating the two changes now gives a candidate. Testing against the same graph checks its boundary readings and its necessity.

| Requirement | Supplier and scope |
| --- | --- |
| Original two faces | [Projection and extension](HVProbe.lean#L18) use frame completeness and the old equivalence for a step. Forgetting the change recovers the walk. Conversely every old walk with the indicated square admits changed columns from two blank inputs. [Projection of the trace](HVProbe.lean#L58) is proved before the graph test. |
| Fix an order | [Sequence](HVSequence.lean#L47) starts at the two unit inputs and appends one prime at a time, using its old norm at both shifts. [Passage in both directions](HVSequence.lean#L54) relates its diagonal to the one-shift recursion. No ordering of all covers is assumed. |
| Existence and uniqueness | [Totality](HVSingle.lean#L19) supplies all eight readings. [Agreement](HVSingle.lean#L52) follows by induction and uniqueness of each step. [All representatives of both sums](HVArithmetic.lean#L53) are included. |
| Unequal and equal shifts | The [product comparison](HVSecant.lean#L34) propagates the gap along the same order. [Cancellation](HVArithmetic.lean#L76) requires a live gap. At coincidence uniqueness comes from the common step rule. The gap equation alone would permit any answer there. |
| One graph for every shift | [Induction](HVCopy.lean#L46) supplies either the empty sequence or a realization using the old cover, edge and join constructions. The [cell](HVCell.lean#L18) and [join](HVJoin.lean#L41) test the changed trial on the original graph. [Combination of the two columns](HVMix.lean#L49) and [extension at every step](HVPort.lean#L74) cover all aligned incoming readings, including changes of input. |
| Boundary cancellation | [Old and mixed areas](HVArea.lean#L29) use the same norm at each step. [The final comparison](HVEnd.lean#L36) then cancels the outgoing change. [Both runs](HVReturnPair.lean#L73) use the very same order, shift, initial pair and join. |
| Positive mass | [Mixed comparison](HVReturnPair.lean#L118) uses positivity and the earlier two-trial identity. The endpoint is live from the area argument. There is no division by a midpoint. [At a zero](HVRealize.lean#L51) reality follows from the old self-test. The returned change and the positive mass force both the midpoint and the coefficient to be live. Only then is the earlier uniqueness rule applied. |
| All choices of trial | [The general law](HVLaw.lean#L86) applies to every realization specified above and every allowed sum on its double. For a square $z=d^2$ the old comparison of solutions extends the coefficient identification to every accepted original trial at a zero. [Nonvanishing alone](HVRealize.lean#L79) requires only alignment of $z$ and the arithmetic zero. |
| Signed identification | [Forgetting the change](HVLaw.lean#L41) recovers the earlier measurement on this graph. For $d=ih$ the [two directions](HVFound.lean#L56) use the same sequence, return, pairing, coefficient and observed action. The empty sequence has live trace two and is excluded at a zero. |
| Inhabitation | [One prime](HVProbe.lean#L72) has unit coefficient at the designated zero. [The example](HVFound.lean#L82) obtains the prime $1+i$ and $h^2=3$ from the previously derived norm and signed roots. [The closed witness](HVReturn.lean#L87) uses the existing model, recovery and the public proof. |

## Dependency audit

The only direct mathematical import across the package boundary is [HRReturn](../hp-variation/HRReturn.lean). The [checker](check_coefficient.py) pins the [239 preceding sources](../verification/hp-variation/summary.json), verifies the prepared base and direct-cycle patch, and compares common declarations and recorded proofs. It tests the arithmetic recursion independently of the graph construction. It also checks that the graph construction, the mass identity and the nonvanishing proof are independent of the spectral test, the earlier midpoint nonvanishing result and any zeta identification.

The [kernel inventory](../verification/hp-coefficient/kernel.json.gz) traces 3,887 declarations from `hv_return`. Of these, 3,823 already occur in the [previous inventory](../verification/hp-variation/kernel.json.gz). The two further older declarations are [alignment of step outputs](../hp-prime/HJStep.lean#L23) and [uniqueness of a step](../hp-prime/HJUnique.lean#L22). The 62 remaining declarations are local. The separate `hv_model` supplies the closed example. The general replay retains the 82 host declarations, 14 project primitives and 13 additional generated recursors of the locked selection. No new host declaration enters the general proof.

The [replay](../verification/hp-coefficient/replay.txt) checks 359 theorems in the arithmetic comparison, 565 in the construction of the graph, 451 in the proof of both returns, 473 in the positive mass identity and 629 in the proof of nonvanishing. These counts overlap. The public result discharges the intermediate hypotheses and supplies a realization of the zero case.

The [negative controls](test_coefficient.py) alter premises, conclusions, dependencies, sources and kernel records. The [coordinate checks](test_coordinates.py) are independent diagnostics.

The original [Directions](../Directions.lean#L1) imports Lean's `Init`. Quantification over predicates in the walk and sequence uses the host's binding and reduction. The comparisons use propositions, logical connectives, equality and their elimination rules. The graph uses products and projections. Recovering these rules internally and disabling their original suppliers remain open. The field construction for the separate closed example uses native natural numbers.
