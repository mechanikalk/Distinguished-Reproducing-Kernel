# Premises of the boundary comparison

[Public statement](HQReturn.lean#L31) · [Proof and reproduction](README.md) · Working copy guide `DATUM-DRIVEN-LEAN-DEVELOPMENT.md`

## What was selected?

[The public input](HQReturn.lean#L31) is the type, table and exact conjunction of a positive entry and both return equalities from [polar_select](../polarization/RHPolarSelection.lean#L46) at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. [Directions](../Directions.lean) and [views](../profiles/RHViews.lean) are unchanged. The proof recovers a unit, a solution at every unit and the marked geometry at that solution. The comparisons work for every turn of that geometry. Recording through `hs_member_rule` follows the proof.

The [old doubled action](../hp-return/README.md) gives a reason to examine the failure of the two boundary readings to agree at the join. The input $q$ is the endpoint of the order, which already clears the factors in one traversal. We ask for return to the initial blank position with the negative adjoint of this input as outgoing reading. We also measure both slots individually at the recovered unit and compare their scaled sum.

The chosen tests are explicit. The theorem proves they agree and that their common answer is forced at each order and displacement. It supplies no uniqueness theorem for the choice of experiment, selection of the order or preferred graph across orders. In particular the closed action alone has not been shown to recover the two free boundary readings.

## Which hypotheses are supplied?

| Step | Evidence and scope |
| --- | --- |
| Graph | [Construction](../hp-return/HNCopy.lean#L51) supplies a graph with both ends free for every nonempty word. [HNCopy](../hp-return/HNCopy.lean#L40) includes comparison of its scalar trials with the original testing relation at every displacement with a square. This graph is fixed before specifying the displacement. |
| Trial | [HQTrial](HQTrial.lean#L22) tests against all graph inputs. It requires scalar trial positions and boundary readings. [The earlier comparison](HQTrial.lean#L32) transfers these readings both ways. [Existence](HQTrial.lean#L46) uses `string_realize`. [Two trials](HQValue.lean#L30) exist for every aligned source. |
| Fixed input | [HQRun](HQRead.lean#L30) holds the middle position fixed and compares the two readings at that same place. [HQEnd](HQRead.lean#L35) tests both final readings. [Clearing the endpoint](HQStop.lean#L48) uses its norm and nonvanishing from `string_mark`. |
| Area | [The induction](HQArea.lean#L19) uses `gap_count`, `norm_mul` and `area_step` on the same covers. It obtains one witness for both the norm and the positive area. [The two output equations](HQArea.lean#L46) use `double_column` in one direction. In reverse, the product-zero comparisons would force both companion entries blank if the sum survived. This would contradict the live area. |
| Return | [The first pass](HQStop.lean#L66) uses `weak_second` and cancels the live endpoint. The second uses `RepresentsForm` on the same order. [Addition](HQStop.lean#L32) gives the original diagonal relation for the admitted change. This works on every run. [Existence](HQValue.lean#L43) derives alignment of the change from the columns. [Uniqueness](HQValue.lean#L63) is by rows, with arbitrary representatives allowed. |
| Unit inputs | [HQUnits](HQUnits.lean#L30) uses two independent trials. [Each pair of trials](HQUnits.lean#L34) gives the same diagonal comparison. [Both trials exist](HQUnits.lean#L67) on that graph. The argument uses no double pass, stopping rule, determinant or eigenvalue. |
| Same action | [Existence](HQTwin.lean#L43) supplies the combined index sum and unit test on two copies of the specified graph. [Every such sum and probe](HQTwin.lean#L55) yields `HNBuilt` on that actual double. [The law](HQLaw.lean#L60) supplies columns at every square, then uses `hn_diagonal` for the eigenvalue test. The paired action and its observation are fixed throughout. |
| Endpoint | [The idle relation](HQEmpty.lean#L16) uses equality by rows on both slots. The no-step case is at the starting name $e$ as in the arithmetic walk. [The endpoint equivalence](HQEndpoint.lean#L39) uses `probe_trace_iff` and both directions between strings and columns. Existence of an order is quantified on both sides. |
| Witness | The [first prime and its square](HQExample.lean#L38) use `first_atom`, `ho_roots` and `hj_double`. A blank second-column position at the square gives [a blank final position](HQBlind.lean#L30) on every run. [A single graph](HQBlind.lean#L63) permits every aligned source and accepts exactly the specified live row when both outputs are tested. The [closed example](HQReturn.lean#L70) obtains `polar_closed`, recovers the input through `polar_recover` and applies `hq_return`. |

## Dependency checks

The only import crossing this package boundary is `HNReturn`. The [checker](check_source.py) pins [the previous ledger](../verification/hp-return/summary.json) and its 209 sources. It inherits the checks of the prepared 24 modules and direct-cycle patch. It compares the declarations and theorem recordings shared with older packages. The two experiments have separate dependency checks. The graph and the definitions of the experiments cannot depend on the diagonal answer. The comparison with the arithmetic walk cannot use the spectral result.

The [controls](test_source.py) alter the datum, its support, recorded types and definitions, required paths and closed model. They check failed builds, queue conditions, both signs of the final reading and the role of the adjoint. Calculations on coordinates are separate from the proof. The general proof and the model have separate kernel checks.

The unchanged [prelude](../Directions.lean#L1) supplies Lean logic. The proof still uses connectives, equality and elimination of witnesses, product types, application, binding, reduction and quantification over predicates. Tests quantify over all admissible graph inputs. The idle and nonempty cases use a disjunction. Natural numbers enter the separate field model through `polar_closed`. No inherited logical dependency has been removed. For each rule an internal derivation, replacement of its supplier and a new replay remain necessary. The kernel remains trusted.

[The inventory](../verification/hp-source/summary.json) contains 3,796 declarations in the public proof. Of these, 3,763 occur in the [finite converse ledger](../verification/hp-return/kernel.json.gz) and 32 are local. The remaining one is [double_column](../RHDoublePass.lean#L42) from a source already pinned among the 209 predecessors. It derives the two outgoing equalities from a zero sum and an area witness. The reverse implication is proved here. The adjacent energy theorem requiring `DistinctAxis` is absent from the proof. All 3,266 declarations of the original selection match the locked inventory.

[The new ledger](../verification/hp-source/kernel.json.gz) and [guarded replay](../verification/hp-source/replay.txt) cover the closed witness separately. The actual paths use 82 host declarations, 14 project primitives and 13 additional generated recursors in the general proof. These counts match the inherited foundation.
