# Reading the proof from the datum

The only mathematical premise of [complexity_return](SectorReturn.lean#L19)
is the conjunction called `given` in [polar_select](../polarization/RHPolarSelection.lean#L46).
The carrier and relation are parameters. A positive entry and both return
laws are taken together, in their original order. The result contains
both the existence of a unit and a proof for every unit. The exact
[statements and dependencies](../verification/complexity/premises.md)
include the implications under those outer binders.

## Where the arguments come from

| Argument in a helper | Supplier in the derivation |
| --- | --- |
| Unit, selected faces and agreement with the contact table | `polar_select given` yields a unit and a proof at each unit. Applying that proof yields `sol` and `back`. |
| Marked frame `w`, origin and scalar laws | `au_criterion.mp (rax_solution_iff.mp sol)` supplies the frame. `ra_origin w` proves the zero row is blank. Every count operation uses this frame. |
| Positive and negative output names | `onBit` uses the unit self-contact. `offBit` follows from the origin property for every possible contact. |
| Link between proof and observation | `back` transfers each contact in either direction, giving `link`. This yields the positive and negative cases `live` and `blank` on the partner. |
| Probe disjunction `read` | `(polar_local given).2` decides row inhabitation for the same input. Transport by `link` gives both branches of the probe. This is the only disjunction needed for arbitrary data rows. |
| Existence of sums, products and count successors | The group supplied by `w` gives total addition. Recovered counts lie on the axis by `rc_self` and `am_star_axis`, so `am_total` gives multiplication. `sector_scale` proves totality and row uniqueness by induction over the generating clauses. |
| Common budget and child computations | `SectorTree` is a least family. Proofs use its leaf and branch eliminator. Each recursive use receives the two smaller derivations and the actual successor equation from the branch. `sector_count` recovers count membership from any such tree. |
| Witness invariance used by `sector_two_slices` | `sector_certify` proves it for the constructed relation by transporting the reading along `link`. For an arbitrary single-row test, `sector_fibre` proves invariance by induction on the test. |
| Difference of the two witness answers | The pruning theorem retains only inputs where the answers differ. `sector_opposite` proves this for every input of every prescribed graph. `sector_exact` applies it to discharge the restriction. |
| Product cost for several witness rows | `sector_column_cost` starts from the empty support at zero cost. Adjoining one column uses `sector_word_slice` and `sector_union`. Distributivity proves the next product. |
| Finite column coverage | For `SectorP → SectorWordNP`, `sector_words` constructs one covering word because its verifier ignores the word. For the reverse implication, the class witness includes the actual generated cover. In the switch example `sector_switch_cover` constructs all four representatives from the unit and origin. |
| A nonempty class and sharp costs | `sector_example` gives the size-indexed coordinate family. Two constant inputs rule out zero probes. `sector_exact` rules out a one-probe graph verifier. `sector_switch_escape` separately defeats any proposed two representatives. |
| Recording the result | `out` is proved in full before `hs_member_rule sol` is applied. The proof of `out` does not read a proposed complexity result from the recording. |
| Existence of an actual model | `complexity_model` uses `polar_closed` and `polar_recover` to instantiate the general theorem. No path from the general theorem enters this example. |

## Which quantifiers remain

The equivalences quantify over coordinate types and problem families.
Neither side is a premise of the entry theorem. The statements about
individual diagrams range over derivations of those diagrams, and the exact
shift ranges over a count and its successor. These are domain restrictions
on the conclusions. The example gives actual members of those domains.

The polynomial column condition belongs to the **definition of the
restricted class**. The proof never infers that every admissible verifier
has such a cover. The switch theorem shows why fixing two representatives
in advance is insufficient. It gives no asymptotic separation.

## Reading against the paper

| Passage in the guide | Checked internal content | Remaining identification |
| --- | --- | --- |
| [Support and transitions](../../papers/determining-algorithmic-complexity/tex/main.tex#L113) | Selected contact readings and finite branching diagrams | Whether these observations exhaust the relevant closure-stable supports |
| [Cost and minimization](../../papers/determining-algorithmic-complexity/tex/main.tex#L230) | Count-valued budgets, composition and exact shifts of attainable budgets | Which cost is intrinsic across the full atlas |
| [Verification and construction](../../papers/determining-algorithmic-complexity/tex/main.tex#L291) | Checking all names, selecting on yes instances and deciding existence | Selection for unrestricted word witnesses |
| [Sectoral classes](../../papers/determining-algorithmic-complexity/tex/main.tex#L361) | Family equivalences at polynomial probe depth in the stated classes | The general internal question |
| [Presentations](../../papers/determining-algorithmic-complexity/tex/main.tex#L419) | No external presentation is used | Any correspondence with ordinary computation |
