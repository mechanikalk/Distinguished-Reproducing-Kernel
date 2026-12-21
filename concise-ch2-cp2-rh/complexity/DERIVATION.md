# Premises and the path from the datum

## Why these questions arise

The [complexity paper](../../papers/determining-algorithmic-complexity/tex/main.tex#L291)
distinguishes checking a supplied witness from producing it. The precise
internal questions here come from three different witnesses already
present in the [datum](../polarization/RHPolarSelection.lean#L46).

* [Direction](../Directions.lean#L8) tests whether two rows share a
  contact. When the two rows give the same value on a test, can one
  row reproduce all such values? Can that row supply a common contact?
* [Composition](../profiles/RHViews.lean#L31) uses a name matching an
  **entire** row. How much of the row fixes this name up to agreement?
  Does it matter which representative is used later?
* [Local return](../polarization/RHPolarSelection.lean#L49) uses one
  table on both sides of every intervening comparison. Which tables
  actually work? Do alternatives agree only on the axis being tested?

The answer to each question uses the same selected solution at the same
unit. In particular a choice allowed by a single comparison may cease
to work under the other comparisons. No family of programs, transition
graph, external logic of search, time unit or input-size law is supplied.

## Ledger of discharges

The [machine-generated inventory](../verification/complexity/premises.md)
gives the complete statement of every new theorem, including proposition
arguments and intermediate implications. Each path leads back to the
public theorem or its closed instance.

### How to check the internal separation

1. [The public theorem](BranchReturn.lean#L19) calls
   [`polar_select given`](BranchReturn.lean#L7231) and
   [supplies the double of the unit](BranchReturn.lean#L6272).
   For the comparison table one can always take the original relation
   by [`views_self`](../profiles/RHViewsFixed.lean#L13).
2. [The scale](BranchReturn.lean#L4283) starts with one and the
   recovered width and permits sums, products and smaller allowances.
   [`atScale`](BranchReturn.lean#L4676) places the bound outside the
   [quantifier over requests and depths](BranchReturn.lean#L4239).
   Each request can have its own route. A route must work across its
   [entire input domain](BranchReturn.lean#L4598).
3. [The task formulas](BranchReturn.lean#L7181) identify exact raw
   bounds by counting marks that change an answer. The
   [family equivalences](BranchReturn.lean#L7189) allow arbitrary
   definite questions respecting agreement when both depth and
   the contacts fixing each question at the blank are bounded.
4. [The family](BranchFootFamily.lean#L147) uses only the verification
   condition. [The proof against each proposed bound](BranchFootFamily.lean#L152)
   supplies a legal marked-parent request and its check. The resulting
   obstruction rules out every polynomial construction bound and
   every polynomial existence test under this measure.
5. [One conjunction](BranchReturn.lean#L7193) gives all three conclusions
   for that same family and compares them with access to every square.
   [The proof](BranchReturn.lean#L8142) supplies the inputs to
   `branch_foot_return` from the same selected pair. The class
   names in the README abbreviate these predicates. No premise
   chooses a preferred route or identifies the branch count with an
   external quantity.

### Derivation by step

| Step | Supplier and use |
| --- | --- |
| [Datum entry](BranchReturn.lean#L19) | The parameters are the carrier and relation. The only proposition input is the original conjunction of a positive entry and the two return requirements. Its three binder domains are compared with the original kernel expression. |
| Unit and common frame | `polar_select given` supplies a unit and the two faces at every unit. `au_criterion.mp (rax_solution_iff.mp sol)` supplies the origin, companion, marked frame and both face identifications together. The premise `ee` inside the proof is the defining property of a unit, whose existence was just obtained. |
| [Contact](BranchContact.lean) | `ap_total` gives a pairing value. A contact pins this value to the unit row through the original direction test. `hs_row_cases` gives the comparison used in `branch_cases`. No decision rule on names is assumed. `rd_common` rules out two distinct common contacts unless the original rows agree. |
| [Common reading](BranchPin.lean) | Addition and inverse come from `an_group w`. Splitting off the difference with `hs_ray_split` supplies a point where both inputs agree. `branch_difference` proves it reproduces every shared reading. Testing two candidate points against one another supplies all four readings for `hs_probe_identify`. |
| [Normalization](BranchNormal.lean) | `ro_cases` and `ah_anisotropic` detect the blank case via the self-reading. Only after obtaining a nonzero reading does `ap_divide` supply an inverse. Multiplication constructs an actual witness. Cancellation proves uniqueness for the normalization equation. |
| [Transfer](BranchFaces.lean) | `hs_face_order sol` resolves the order in `au_pair`. The group inverse supplies an opposite column for every column. Conversely all comparisons determine this opposite by cancellation and equality of rows. |
| [Further tests](BranchCommon.lean) | The common reading and normalization supply both witnesses or eliminate both. In the distinct-row case `branch_unique` allows every further collection of required rows to be checked on those same witnesses. No such uniqueness for unrestricted contacts is used on the diagonal. |
| [Realizations](BranchCoordinates.lean) | The two readings come from `ah_coordinates`. Multiplication and addition realize any transverse value at a unit contact. Opposite live rows, a transverse pair and a repeated row demonstrate zero, one and several witness rows in each realization. |
| [Whole-row matching](BranchThrough.lean) | `views_row` supplies the matching row. `views_through` gives independence of names. `views_inverse` and `views_product` supply a single inverse and closure of composition, respectively. Both directions use the same two tables. |
| [Positive entries](BranchMatch.lean) | The nonzero self-reading needed by `frame_complete` follows from the contact itself. Its perpendicular companion yields a second contact and a competing row for a one-entry comparison. For any two distinct contacts the matching row already witnesses consistency. The normalized point reconstructed from those two contacts supplies that same match and all its later readings. |
| [Global action](BranchScale.lean) | `views_paired` uses both view conditions. `am_of` turns the paired action into multiplication by the row at the unit. Transposed row coverage supplies a positive entry at the unit. At any positive entry the pairing determines the inverse action. No prescribed scale or nonzero denominator is assumed. |
| [Double use](BranchSquare.lean) | The actions on the three intermediate rows come from the same table on the outside and the given intervening table. `raq_cross` and `am_compose` yield the square. `views_self Q` permits testing the required local comparison at the original table. Axis separation forces the square to equal the input. `ra_axis` and `views_table` realize the opposite sign. |
| [Alternatives](BranchAlternatives.lean) | For every axis input the literal final clause of `given` supplies exactly the existence argument to `branch_alternatives`. The empty case is equivalent to a blank input. For a live input `rr_square_split` exhausts the possibilities. Distinct signs cannot agree at the unit row. The output row for an arbitrary input precedes the quantifiers over all eligible tables. |
| [Unit identification](BranchUnit.lean) | A negative unit action constructed by `branch_other` realizes the compact contact relation by `branch_faces`. The two actual faces pass the original return test. The square restriction excludes every other table up to entrywise equivalence. |
| [Intervals](BranchInterval.lean) | `rc_induct` gives closure under addition. `rc_distance` compares counts. `roc_gap` supplies a positive count difference precisely when the lower index is strictly smaller. Translation preserves that cut by cancellation. `branch_first` identifies every index below the unit with the origin. No separation of names is used. |
| [Joining the two halves](BranchJoin.lean) | The two input indexings are supplied at the preceding depth. The first interval stays fixed and the translated second lies outside it. `branch_cut` covers every index. Disjointness of the two sets of rows supplies both mixed cases in the proof of equivalence of equalities. |
| [Counting](BranchCount.lean) | At the given live input, `rr_root` and `branch_other` construct two opposite rows. `rr_square_split` proves coverage and `rpow_congr` excludes intersections. `rpow_induct` starts with one row. Its step is multiplication by the sum of the two units, which `ad_right` identifies with doubling. Positivity gives a nonzero interval. The order of the two index blocks is a witness to the count and carries no uniqueness claim. |
| [Diagonal](BranchDiagonal.lean) | `am_star_total` supplies the conjugate and `aq_norm` twice gives the diagonal of the square. `ro_diag` and `ro_proper` eliminate unequal opposite diagonal values. The same induction on powers then compares **two** terminal rows, even when their starting rows differ. |
| [Feedback](BranchFeedback.lean) | `views_through` gives the product action. A live input excludes the empty table. `branch_square` makes equality of the product row equivalent to the original simultaneous test. `rpow_product` and `rpow_add_iff` give the transition at every double in both directions. |
| [Table witnesses](BranchTables.lean) | A nonblank output and a nonzero exponent exclude a blank base by `rpow_cases`. `ra_axis` and `views_table` realize each counted row. `branch_same_scale` transfers the indexing to whole tables. Comparing with powers of the unit and using `branch_entry` gives the self-contact test. |
| [One witness](BranchMixed.lean#L83) | At zero depth, `ra_axis` and `views_table` realize the input row. For each passing table, `branch_lift` recovers the next live axis input. The supplier is exactly `given.2.2 e x ee`. `branch_feedback` verifies the extension and its converse. `rpow_induct` propagates existence. The checker excludes the partition, other-sign and enumeration proofs from this path and tests the exclusion with altered inventories. |
| [Growth](BranchGrowth.lean) | The sum of the unit with itself exists by the group law. The proof supplies zero depth, the next depth, the power and its strict increase. The witness comes from `branch_path` while `branch_tables` supplies the indexing independently. The unit is an example of a live input because of `ee`. |
| [Mixed product](BranchMixed.lean) | A positive entry from `branch_identify` makes the unit-row input live for every same-view table. `branch_lift` gives the complete equivalence between a local return and a square. Cancellation detects equal choices. Opposite choices act by the other face, using `ad_right` on the same sum. |
| [Composition](BranchComposition.lean) | The original return clause of `given` supplies each witness to `branch_alternatives`. The comparison now uses any two such witnesses. `branch_obstruction` tests a proposed product-preserving choice on two actual products. `branch_faces` supplies the compact square, `branch_compact` its views and `hs_face_order` the separating entry. The assignment is under a negation and never an input. |
| [Reflection](BranchMirror.lean) | The frame comes from the same marked solution. The two conjugate coordinates and `ap_formula` give the reversed scalar pairing. `av_coordinates`, `am_star_total` and the sum law supply a reflection for every point. The reverse relation, the unit and the frame are exhibited. Transporting the pairing through `ac_compact` and `ac_partner` reverses both face cells and `branch_level` gives the law for every table with the original views. |
| [Row and column tests](BranchTranspose.lean) | `views_transpose` and symmetry of the original relation transport the views. The recovered adjoint action on the unit row is computed by `am_adjoint`. A diagonal contact gives a nonzero inverse level and `ro_quot` proves that the action is a square of a fixed row. Conversely, nonvanishing of the action permits inversion of a fixed root and constructs a contact. |
| [Fixed rows](BranchReal.lean) | The group inverse and `ac_star_product` show that both signs are fixed together. `rr_sign` and the square of the negative unit give a root that can be used again. Power induction constructs such a root at every depth. For any two fixed terminal actions the common diagonal equals each ordinary square, so `rr_square_split` excludes a third sign. |
| [Fixed witnesses](BranchFixed.lean) | At a doubled exponent, `branch_even` realizes the opposite table with the same power. An actual symmetric terminal gives a fixed square root of the input by restricting to the preceding depth. `branch_real_depth` and `branch_realize` supply the two alternatives with their actual views. `ro_proper` precludes a diagonal contact in both. |
| [Repetition](BranchReflection.lean) | `branch_star_power` transports a power to its adjoint. All powers and the live unit row of the input table are supplied. The unrestricted witness is obtained by `branch_path` before any symmetry is tested. At a positive depth `branch_fixed` supplies necessity and existence of symmetric witnesses. Transposition of a passing table is used to test every candidate invariant predicate at that depth. |
| [Continuing one step](BranchSupport.lean) | An observed product forces the square relation and conversely. `branch_next_symmetry` proves that a root is symmetric exactly when its input has a diagonal contact. `branch_continue` constructs a root with a contact directly from the input and excludes the other sign by positivity. The checker rules out enumeration and `branch_path` in this construction. |
| [Largest and least families](BranchFamily.lean) | For any proposed continuing symmetric family, the next member forces a diagonal contact in the current member. `branch_support` proves the converse using all tables with a diagonal contact. `branch_family` iterates the extension property in each proposed family. `branch_minimal` takes exactly the verified tables with diagonal contact at all depths and proves initial membership, continuation and inclusion up to agreement in every competitor. |
| [Products](BranchPositiveProduct.lean) | Two actual diagonal contacts give the product contact by `ro_product` and `branch_hit`. `rr_square_product` gives the product of the verified squares. The uniqueness part of `branch_continue` therefore forces the compatible choice on this domain. |
| [Separation](BranchSeparation.lean) | A symmetric input accepts the transpose of any verified root. A predicate invariant under transpose must accept the transposed witness if it accepts the first one. Uniqueness forces that witness to be symmetric. The converse supplies the predicate, witness and uniqueness proof using the contact test. |
| [Both faces](BranchTurn.lean) | `branch_compact` realizes the other contact table. Its opposite unit action is fixed and cannot be a square of a fixed row by `ro_proper`. The original supply gives a root anyway. `hs_selected_iff` and `hs_selected_both` test the very same row-match graph on both faces. The quarter-turn relation `an_skew` exhausts the alternatives by transposition. A positive entry distinguishes them using `branch_identify`. |
| [Normalization identities](BranchBalance.lean) | The adjoint is supplied by `am_star_total`. The scalar diagonal is identified by `aq_norm`. Both distributive laws on that very row give the square and diagonal identities. Positive division uses the live first root. `aq_null` then rules out a zero denominator on a nonblank sum. |
| [Two branches](BranchNormalize.lean) | The input row is live by `branch_action`. Its diagonal is live by `aq_null`. `branch_positive_root` is proved via `branch_real_root`. Apply `ro_cases` to the sum. A zero sum gives the negative input, with no division. Otherwise use `branch_balance` before `ap_divide` and `am_cancel`. The turn equation comes from squaring the compact witness. Both branches reproduce the input and give a regular output. |
| [Changing names and turns](BranchDirection.lean) | The first positive roots agree by `branch_positive_eq`. The sums then agree by the derived sum laws. The nonblank case fixes the second positive root and the output. In the blank case cancel the nonzero second root to recover exactly agreement of the turns. At the negative unit the two positive roots can both be the unit. |
| [Writing the table](BranchBuild.lean) | `branch_build` reads the two unit rows. The supplied turn squares to the compact contact table by the preceding face proof. The other table is an arbitrary input with the original views. `branch_normalize` supplies a row. Its nonvanishing follows from its square. `ra_axis` and `views_table` give a comparison table, identified entrywise with the explicit formula. `branch_agree` transfers the two-sided test to equivalent inputs. |
| [Removing the turn](BranchDirect.lean) | Put the actual origin in the turn slot. In the exceptional case its product forces the zero row, contradicting any positive cell. In the regular case the formula ignores that slot. `branch_turn_normal` tests the full construction back at the compact input. |
| [Next input](BranchSuccessor.lean) | The turn exists by `branch_turn`. `branch_direct` and `branch_build` give a new root with regular output. Matching roots have matching parents by `branch_parent`, and `branch_agree` supplies the converse. |
| [Repeated construction](BranchIterate.lean) | Induction on the recovered power starts with the identity on all tables. Postcomposition by the same operation on every input propagates every certified property at the successor count. `branch_add` supplies the count at each doubling. `branch_advance` discharges the stage test independently of the count of witnesses. |
| [All positive depths](BranchRoute.lean) | `rpow_total` supplies the doubling power. Use one initial table from `branch_build`, then apply the common iterate. `rpow_add` matches the endpoint to the input row. Injectivity and `branch_agree` give both directions of the final comparison. |
| [Positive requests and common diagonal](BranchInterface.lean) | `branch_hit`, `branch_action`, `ra_axis` and `views_table` realize precisely the positive arguments. `branch_root_scale` transfers the positive-root test both ways. `branch_diag_square` identifies the first normalized value with the diagonal of every verified witness before any orientation test. |
| [All common contacts](BranchConsensus.lean) | `branch_turn` supplies both a compact root and its transpose with a differing entry. `branch_identify` forces two outputs sharing a positive entry to agree. `branch_agree` then forces regularity, so `branch_direct` applies. |
| [Ordered transport](BranchTransport.lean) | Recover the action from `branch_scale` and its adjoint from `am_star_total`. Apply `ap_linear` and `ah_right` to the same ordered pair. The unit forces the scale, and `branch_same_scale` gives uniqueness. `branch_hit` supplies an actual contact for the product with the transpose. |
| [Composition](BranchDiagonalProduct.lean) | Measure the output row of the first table under the second. `branch_pair_move` and `branch_diag_row` identify the measured product. The positive image is realized by the earlier symmetric continuation. `branch_transport` gives the converse. |
| [Magnitude](BranchMagnitude.lean) | `branch_lift` converts the literal return at the live unit row to a whole-table witness. Its transport is a positive root by the product law. `branch_positive_cancel` proves agreement for every possible witness. The union of their cells thus gives an actual positive table. |
| [Magnitude under products](BranchMagnitudeProduct.lean) | `branch_product_square` and the diagonal product law give a common square. `branch_positive_product` supplies the contact needed for uniqueness. Equal transports and equal magnitudes imply one another. |
| [Factorization](BranchFactor.lean) | For every positive multiplicative reading, compare the squares of its values at a table and at the magnitude. Transpose invariance supplies agreement and positive cancellation fixes the readings. The converse uses actual invariance of the magnitude. Calibration is tested only after constructing a calibrated example. |
| [Arbitrary powers](BranchReadPower.lean) | Cancellation follows by comparing both products at the unit. Applying a reading to the self-product of the identity forces the identity. `rpow_induct` constructs all the intermediate products and their images simultaneously. |
| [Positive powers](BranchPositivePower.lean) | `ro_times` propagates positivity. Power induction carries a count of the exponent using `branch_add`. The sum of two identical exponents supplies a square through `rpow_add_iff`, so `branch_positive_eq` applies at each doubling. |
| [Positive extraction](BranchExtraction.lean) | `branch_path` supplies a deeper return from the original input. For every deeper return, `branch_feedback` moves its square up one level. Apply the magnitude to that square. `branch_read_power` supplies verification and `branch_positive_unique` excludes every other positive output. For positive inputs the magnitude fixes the input. |
| [Transitions](BranchEdge.lean) | Use `views_inverse` for existence, `branch_cancel_table` for uniqueness and `views_associate` to compare with every intermediate table. Returning through the same endpoints in reverse gives the identity in both orders. |
| [Transition readings](BranchEdgeMeasure.lean) | Product and agreement preservation are tested on the actual edge and the same endpoints. Cancellation proves both implications. Opposite transitions at the measured endpoints are reciprocal by `branch_edge`. |
| [Measurements at depth](BranchEdgeDepth.lean) | Apply `branch_read_power` to both verified tables. Equal inputs after measurement force equal outputs by positive uniqueness. The converse follows by raising both to the same power. Count induction supplies the unit case. The edge comparison uses exactly those endpoints. |
| [Unit value on both faces](BranchUnitScale.lean) | `branch_faces` gives the unit table on one face and a square equal to the unit on the other. Positive cancellation, the depth comparison and the edge law propagate this result to all witnesses and both directions. |
| [Reversal](BranchReverseScale.lean) | Reciprocity and cancellation show that equality of opposite readings forces a unit reading. The measured edge equation gives precisely equality of the endpoints after measurement. |
| [Nonconstant example](BranchDifferent.lean) | `an_not_two` excludes the zero row at the doubled unit. Addition gives positivity. `branch_interface` realizes the actual table. Comparing the sum with addition of zero rules out equality with the unit. The magnitude fixes this table and distinguishes the opposite transitions. |
| [First split and final table](BranchLeaf.lean) | The row interval below the sum of two units is exhausted by the origin and unit. Power one gives the terminal case. Power uniqueness fixes the ancestor. Power addition and the construction of a table from a live scale give the first root in both directions. |
| [Actual subtrees](BranchSubtree.lean) | `branch_lift` obtains the live input. The original local return at that input supplies the two alternatives. The literal return path inhabits each subtree at every remaining depth. Ancestor uniqueness makes them disjoint. `finds` ranges over tests without assuming that all tests have a decision rule. Agreement of a test is required only to descend through a change of leaf representative. An entry respects agreement by evaluation. |
| [Terminal comparison](BranchCompare.lean) | Multiplication of powers gives the product of the first branches. Associativity and cancellation recover the unique table carrying one first branch to the other. |
| [Unit observation](BranchSwitch.lean) and [composition](BranchRelative.lean) | The two possible square roots and their mixed product give agreement or exchange. The recovered faces and the missing compact unit contact come from the same selected solution. The bit tests that actual contact. Edge composition through a third terminal proves the law for comparisons. No labeling of siblings is a parameter. |
| [Candidate from an entry](BranchCell.lean) | Total pairing, the origin test, the inverse at a live row and realization as a table cover both cases. Linearity supplies the entry and `branch_identify` gives uniqueness. Transport of powers handles a change of representatives. Row agreement is tested by adding the inverse and testing the origin. |
| [Existence of the two-valued reading](BranchWeights.lean) | Power totality and uniqueness compare the candidate with the parent at every count. The origin test resolves the alternatives. `branch_binary` supplies the bounds on the rows. Power transport extends the leaf test to all representatives of the unit. |
| [Additivity](BranchAdditive.lean) | Square splitting and cancellation prove coverage for any distinct pair of roots. A shared entry would identify two terminals and hence their first branches. The zero law for the recovered sum gives the parent value in each of the three remaining cases. |
| [Recursive evaluation](BranchFold.lean) | Induction through the generating clauses proves that every generated value answers the entry test. For the converse, power induction, two actual roots, totality at both children and the sum law build the value from the leaves. The proof uses the literal local return supplied by `given.2.2 e x ee`. |
| [Both patterns at each depth](BranchExamplesTree.lean) | Take a terminal on each side. Each has a contact in the unit row. Disjointness gives the opposite misses. Pairing compatibility separates the two columns up to rows. These witnesses may depend on the depth. |
| [Witness reconstruction](BranchWitness.lean) | The pairing of a proposed entry is total. For every representative of this pairing the fold is positive exactly when its pairing level set is a terminal. Every terminal has a contact in its unit row. This gives unconditional coverage up to agreement. Transporting a further test to the displayed representative requires that it respect agreement, as every entry does. |
| [Terminal changes](BranchProjection.lean) and [displacement](BranchDisplacement.lean) | The unit returns at every count by count induction. The last split is the existing feedback law. Commutation follows from the action on the unit. Power multiplication and cancellation characterize the transitions between terminals as all and only the returns to the unit. The earlier edge proof supplies each transition. |
| [Involution](BranchInvolution.lean) and [comparisons](BranchContext.lean) | The unit and compact table exhaust the roots of the unit. Induction on doubling puts the compact table in every agreement-stable, square-closed family containing a nonidentity return to the unit. The application uses the family of test-preserving transitions returning to the unit. Transitivity, associativity and cancellation prove the required closure. |
| [Test of existence](BranchDecision.lean) and [distinguishing witnesses](BranchDistinguish.lean) | A test with an answer at each terminal can be checked on the two actual subtrees. Power induction gives an accepted terminal or rejection everywhere. Applying this to disagreement gives explicit witnesses to failed comparisons, including exchange. No decision on arbitrary propositions is used. |
| [Exchange](BranchExchange.lean) and [descent](BranchDescent.lean) | The compact square and cancellation provide the other root. The two faces govern every pair of sibling roots. A test ignoring the exchange has its original answer on each root of an earlier table. Descent of comparisons in both directions uses square multiplication and a lift for every earlier context. The literal return supplies the lift. |
| [Separation](BranchFaithful.lean), [extension](BranchCutStep.lean) and [depth](BranchCutoff.lean) | A failed exchange forces full separation by the involution result and the recovered row test. If the exchange is invisible, descend and apply the power induction hypothesis. The retained and discarded counts sum to the initial count by the recovered successor law. |
| [Distinction count and witnesses](BranchClassCount.lean) | Every accepted prefix has a continuation by the unrestricted return path. All continuations pass by the cut theorem. The existing index of earlier tables, pulled back to terminal tables, identifies row agreement of indices with equality of all contextual answers. The enumeration enters here, after the split has been derived. |
| [Two-coordinate match](BranchTwoCoordinates.lean) | Negating the two coordinates identifies the opposite row by coordinate uniqueness. The selected face equations give the whole-row match. Totality and reciprocal duality supply both kernel values. The zero law and the inverse action at a live value give both directions of the contact exception. |
| [Crossing](BranchCrossing.lean) and [mixed reading](BranchPairedReading.lean) | Whole-row reading through the compact face is equivalent to substituting the opposite coordinates. Associativity and the compact square recover the input. The other-root calculation and coverage by two distinct roots give the exact ambiguity of the mixed reading. |
| [Factorization criterion](BranchFactorTest.lean) | Every test of the mixed reading is constant on exchanged terminals. Conversely cross the mixed reading back and apply the existential test on roots. The erasure theorem shows that this returns the answer at every root. No supplied decoder is used. |
| [Literal return](BranchDirectReturn.lean) | Commuting and composing the two crossed arguments gives the same table as reading the test through the parent. Every preceding terminal lifts. For this operation the factorizing test is an explicit whole-row product on the crossed tables. |
| [Obstruction](BranchObstruction.lean) | The direct pairing test gives a definite answer for each entry. The unit-row contact of a terminal cannot belong to its opposite. The factorization criterion and the distinguishing-context proof turn that failure into a separation result on the whole family. |
| [Unique acceptance](BranchSingle.lean) and [exact loss of one split](BranchExactReturn.lean) | For each comparison table and terminal take a contact of their literal return. A hit identifies the product with the parent, and cancellation fixes the parent. Transitivity sends any candidate to that hit. The full earlier decomposition therefore extends by exactly the final split. |
| [Split a depth](BranchNested.lean) | Induct on the remaining power. The leaf case uses the recovered zero. The successor case projects the full and remaining trees by the same square. Both count representatives can change by row agreement. |
| [Lift at fixed depth](BranchSection.lean) | The two faces and the original return supply a root of the compact face through `branch_turn`. A single such root and the rule in `branch_route` give a lift for every table. The rule respects agreement. Uniqueness of the parent reflects agreement. Zero remaining depth uses the table itself. |
| [Solve for a transition](BranchSolve.lean) | The unique edge between two tables gives its entries by existential reading. The return from the source to the unit and the product law place the solution at the required depth. No inverse function or choice principle is an input. |
| [Fill a subtree](BranchFill.lean) | The forward construction takes one continuation and moves its product to a specified output by transitivity. Commutation keeps the candidate fixed. The converse uses the product law. The local requirement of an inhabited subtree is supplied by the same lift in each application. |
| [Common choice](BranchCommonWitness.lean) | An earlier context with one successful candidate forces a fully passing subtree by coverage. A fully passing subtree supplies the target for the unique transition, then the lift. The same rule works for all earlier contexts. |
| [All submitted candidates](BranchCheckSupport.lean) | Replacing a parent by an agreeing table preserves each continuation. Apply coverage at the unit context to prove necessity of uniformity in every subtree. Products of continuations prove sufficiency. Any passing candidate then supplies a whole passing subtree. |
| [Existence in each context](BranchContextChoice.lean) | The product of a context and a candidate is another candidate at the same depth. Solve for a preimage of one passing output to get witnesses for all contexts. Reversing a definite predicate preserves both definiteness and agreement. |
| [Decision for common choice](BranchChoiceDecision.lean) | Use the finite decision twice, first on rejections in a subtree and then on fully passing subtrees. Nested membership restricts the original definite test. If every subtree fails, coverage turns the failing terminal into a rejecting continuation for each proposed choice. |
| [Entry and its reversal](BranchChoicePin.lean) | Each terminal supplies a unit-row contact by `branch_identify`. Both answers are definite by the entry proof. A common hit forces agreement of the contexts by cancellation. Transitivity rules out a constant witness for the reversed answer. The opposite first child passes throughout by disjointness. |
| [One accepted subtree](BranchSingleBlock.lean) | Agreement of parents is necessary by the product law and cancellation, and sufficient by uniformity and common choice. The single-subtree condition is established in the next row. |
| [Shared witnesses for the literal return](BranchReturnChoice.lean) | The contact is taken on the product of the comparison table and the square of a terminal. The crossed product gives the literal return. Entry identification and cancellation force exactly the two roots of the square to pass. The paired reading detects precisely agreement of the two context parents. |
| [Requested parent](BranchQuery.lean) | Whole-row return supplies a moved row. The recovered pairing exists for that row and the requested column. Pairing compatibility makes the target independent of all names. The crossed product and the entry level law force precisely this square. The direct occurrence test decides eligibility, including the zero case. |
| [Uniform lift for requests](BranchQueryChoice.lean) | The recovered sum of two units and the section at depth one give a single lift before any comparison table, depth or question is supplied. Projection and the root law prove necessity and sufficiency. Equality of targets transfers every other literal answer to the reconstructed witness. |
| [Coverage and exclusions](BranchExclusions.lean) | Each parent supplies a positive unit-row contact. The target calculation places every such column at that same parent. The direct entry test and definiteness of the parent predicate decide each prohibition. The section at the doubled unit supplies the common orientation. |
| [Choice at a split](BranchRootChoice.lean) | The literal disjunction defining the output reads the oriented root on acceptance and its opposite otherwise. The two-coordinate comparison exhausts the roots. This proves that existence under a parent is definite and that the chosen root passes whenever some root does. |
| [Single-column check](BranchSingleAnswer.lean) and [negative representation](BranchNegativeForm.lean) | An actual contact always exists. For a prohibition derived from a parent test, each contact gives the same answer. The factorization theorem supplies the earlier test for any definite test descending through the pair. Choice at a split proves its definiteness. Conversely every literal unit question is invariant under exchange. |
| [Choice for all tests](BranchUniformChoice.lean) | Power induction constructs one operation at the given depth, simultaneously for all parents and definite predicates. At the leaf use the parent. At a split apply the earlier operation to the existence test and then the two-root rule. Both stages transport agreement. No function choosing a witness separately for each input is supplied. |
| [Earlier answers](BranchEarlierAnswers.lean) | For any collection of columns the prohibition on children reduces to absence of the corresponding contacts in the parent. The section proves the reverse implication for existence and definiteness. Agreement of the visible prohibitions preserves this test on the corresponding parents. |
| [One survivor](BranchOneSurvivor.lean) | Use the negative representation of the always-failing question and of agreement with any given parent. The known unit contact rejects the first. Literal entry definiteness decides the second. Each input has a definite single-column verification. Outside the released parent even the supplied prohibitions coincide. |
| [Checking and deciding](BranchAnswerSupport.lean) | Apply the two inputs above to each omitted parent. Its child changes answer and existence changes. The converse uses preservation at each retained parent. This proves the decision threshold even for single-column verification. |
| [Restricted choice](BranchRestrictedChoice.lean) | Apply the uniform operation to the conjunction with the retained set and separately to its complement. The complement supplies the fallback. Agreement after restriction and the gate prove that output tables only depend on retained answers. If a passing parent was omitted it must agree with the fallback. |
| [Choice threshold](BranchChoiceSupport.lean) | Two distinct omitted parents give two positive inputs with disjoint sets of witnesses and agreeing visible prohibitions. Even pairwise compatibility excludes this. Conversely the restricted operation followed by a lift supplies one rule for all inputs with a definite combined answer. |
| [Deletion](BranchDeletion.lean) | Count successors split the initial interval into the preceding interval and its last row. Reassign that last row to the deleted row when needed. Saturation of the original index relation is unnecessary. The resulting index relation is total, onto and faithful for the complement. |
| [Minimal supports](BranchSharpSupport.lean) | Test the complement of a proposed support by the uniform operation. If it is inhabited the operation returns a missing parent. If it is empty every parent is retained. The numerical count of the resulting complement enters only after the two support criteria are proved. |
| [Other parents](BranchSpareParents.lean) and [strict gap](BranchSupportGap.lean) | At the next two splits, exchange a parent and separately exchange its predecessor and lift. Distinctness follows from the exchange and uniqueness of the predecessor. The sum of two units, the zero count, higher powers, successors, unit returns and the support tests are all produced in the derivation. |
| [Included rows](BranchJoined.lean) and [two-sided reading](BranchJoinedRead.lean) | Transfer a live contact using the column view. Two distinct contacts of each row then fix its match. A shared contact identifies entire tables. A positive one-sided or two-sided response supplies liveness. The empty family and the blank case are checked separately. |
| [Pool by target](BranchOverlay.lean) | A cell determines the only eligible table that could add that contact, up to agreement. The pool is the least relation covering the reference and all passing terminals. Any passing terminal brings the other root of its square. Earlier-answer invariance makes that root pass too. |
| [Raw response](BranchOverlayReturn.lean) | For every reference and every probe with the original views, a response is possible only under total rejection. In that case the pooled table equals the reference. In the other direction any enlargement of the supplied form forces total rejection. The pooled relation itself is never assumed to have that form. |
| [Positive probes](BranchSharedProbe.lean) and [all replacements](BranchNamedReturn.lean) | A shared positive unit response identifies the square via its target. The paired reading gives precisely the two representatives. A blank replacement agrees just when the absence of witnesses is contradictory. No double negation elimination is used. |
| [Individual cells](BranchOverlaySupport.lean) | Decide level membership of a proposed target by the pairing. An ineligible target contributes nothing. Otherwise its square supplies a single parent and its unit contact supplies a column. Both are fixed independently of the prohibitions. |
| [Read back through the unit](BranchRestored.lean) | Apply the earlier rule to the definite question on parents. Its success equivalence proves the required disjunction. This licenses recovery of an actual witness from blankness on this domain. |
| [Positive products](BranchKeptContact.lean) | A return through two tables of the supplied form with a positive output gives two incoming contacts. Preserving the first identifies the first table. The second then supplies the output. In the two-sided reading a single preserved unit contact of the varying table gives agreement for every fixed probe. |
| [Support at total rejection](BranchReturnSupport.lean) | Construct the all-rejecting input and release one omitted parent. Every matching replacement on the changed input is blank. Each positive contact of any rule therefore requires every parent. The unit reading supplies one such rule and attains this bound. |
| [Repeatable tables](BranchRepeatable.lean) | Cancellation forces a repeatable table with the original views to agree with the unit. The product contact theorem excludes positive products with a blank factor on either side. This determines multiplication of both possibilities. |
| [Binary construction](BranchCombine.lean) and [soundness](BranchCombineSound.lean) | Power induction supplies an operation on all inputs at once. A unit contact reads the prohibition at one split. Each further step uses the two distinct roots of the same parent. The front decomposition and root coverage pass the single-column property down both subtrees. A blank product supplies a blank factor and hence a witness. |
| [Comparison with the whole row](BranchCombineReturn.lean) | For reference $Q$ every generated operation agrees with the reading through the unit. The affirmative witness follows from the product proof. The checker excludes the earlier witness selector, decision proof and restored-table theorem from this derivation. |
| [Live powers](BranchMarks.lean) | Apply the selected sum to the unit twice as summands. The resulting scale has faithful powers. Each acting table admits an inverse and has a diagonal contact. The contact at the unit detects exponent zero, even after squaring. |
| [Exchange](BranchShuffle.lean) and [factorization](BranchFactorization.lean) | Regrouping four factors makes the exchange law necessary. [Cancelling at one parent](BranchNewFactor.lean) gives a factor independent of the other answers. The [chain](BranchInputChain.lean) from the recovered indexing supplies all parents, so count induction gives sufficiency on definite inputs. |
| [Detection](BranchNestedInputs.lean) and [chain of outputs](BranchChainOutputs.lean) | Exchanging and cancelling the common part identifies detection with separation of every nested pair. All prefixes can therefore be distinguished. Incrementing a prefix multiplies its output by the same factor as for the corresponding singleton. |
| [Reversible detector](BranchLiveProduct.lean) | At a single parent choose between the unit and its doubled scale. [Joining subtrees](BranchLiveJoin.lean) uses both distinct roots and the inherited product. [Bounds for the sum](BranchBoundAdd.lean) and the prefix calculation fill exactly the successor interval. No enumeration theorem enters construction of the detector. |
| [Recovery](BranchAnswerRecovery.lean) | Equal products give equal products on the disjoint differences. A common choice and detection force both differences empty. Conversely recover a test on the parents from the output and apply the earlier uniform witness theorem. |
| [All patterns](BranchAllAnswers.lean) | [Set one answer](BranchSetAnswer.lean) without changing the others. [Appending it](BranchAppendBit.lean) shifts or preserves the previous interval. [Both halves occur](BranchDoubleRange.lean) and the two intervals are disjoint. No decoder enters this construction. |
| [Count output tables](BranchOutputCounts.lean) | [Index the outputs](BranchIndexOutput.lean) by their distinct powers up to agreement. The smaller construction attains the chain bound. Transport the indexing of the larger construction to every detector with a witness using agreement of its inputs. |
| [Paired outputs](BranchAcrossProduct.lean) and [ranges](BranchAcrossSize.lean) | Pairing preserves exchange, and agreement after pairing identifies exactly agreement or opposition before pairing. On both constructed ranges a diagonal contact excludes the extra ambiguity. |
| [Return to the terminal](BranchReversible.lean) | [Lift or project](BranchLiftOutput.lean) to equate choice of a parent with choice for the simultaneous prohibitions. Both constructions and the comparison apply at every recovered depth over the same reference. The unit contact of the original return tests total rejection for the smaller product. |
| [Witness without detection](BranchOneBit.lean) | Apply the selector to the empty input and retain its answer as the fallback parent. The two disjoint differences cannot both pass. Any nonempty one must contain this same fallback parent. Within a fixed answer there, all remaining answers are therefore distinguished. |
| [The remaining interval](BranchLocalInterval.lean) and [its lower bound](BranchFixedBit.lean) | Recover an indexing after deletion. Power induction realizes every setting of the retained answers. Fix rejection at the fallback and transfer this indexing to a subfamily of the original output tables. |
| [Opposite outputs](BranchSignOutput.lean) | Encode the omitted answer with a choice of the two faces. The original product distinguishes both orientations by cancellation. The paired product agrees with that of the positive factors alone and therefore distinguishes all the other answers. |
| [A witness after pairing](BranchWitnessReturn.lean) | [Recover the retained test](BranchPartialWitness.lean) and discharge the restricted selector's condition by removing exactly one parent. Lift the answer back to a terminal. Compare the empty and singleton inputs to prove failure of detection after pairing. |
| [Comparing indices](BranchSizeOrder.lean), [insertion](BranchInsert.lean) and [images](BranchDistinctImages.lean) | Delete one table from a pair of indexed families or add one fresh result to the smaller family. Induction gives inclusion monotonicity and a full interval of distinct images under reflection of agreement. Different names need not have the same image. |
| [Binary labels](BranchReport.lean) and [histories](BranchHistory.lean) | The recovered orientation and its opposite give two roots of each table. Squaring and the unit comparison distinguish both the old table and the answer. Apply this to the selected continuation at every split. |
| [Lower bound](BranchQuestionDepth.lean) | The [singleton probes](BranchHistorySize.lean) force distinct histories. The empty input needs a further one when failure is distinguished. Compare the [available tables](BranchIndexLevel.lean) using the [strict order of doubling depths](BranchDepthOrder.lean). No product exchange identity enters. |
| [Actual path](BranchWalk.lean) and [product](BranchWalkProduct.lean) | Recover both roots and the doubled table. The product of local factors on each subtree follows from its actual splits. The [unit entry](BranchReadEmpty.lean) decides emptiness, providing the [control of the next choice](BranchWalkReads.lean). |
| [Following a path](BranchFollow.lean) and [depth](BranchFollowDepth.lean) | The [two halves](BranchTwoHalves.lean) exhaust the same parent family and are disjoint. Restrict the input to both halves. Agreement on the first determines the next answer. One additional answer at the selected parent gives the report. |
| [Read sets](BranchVisited.lean) and [last answer](BranchLastRead.lean) | Agreement on the requested products' parent factors preserves both the result and the set of requested factors. At rejection these omit exactly the selected parent. Deletion indexes that complement. Releasing only that parent changes the final bit. [Necessity](BranchRequiredReads.lean) uses singleton changes for any selector. |
| [Size](BranchReportSize.lean) and [return](BranchReportReturn.lean) | Singleton inputs realize all parents. All failing inputs have the same report. Pairing and crossing back recovers the chosen parent. The terminal condition is checked against the original simultaneous prohibitions. |
| [Exchange boundary](BranchReportExchange.lean) | The all-passing input shares its report with the singleton it chooses. If the exchange law held, separation would force all parents to agree. The converse at depth zero uses one factor, and the level count rules out every positive depth. |
| [Joint result](BranchAdaptiveReturn.lean) | Witness production from any output is transferred to parent choice. The lower bounds apply to all such outputs with the stated observations. One constructed walk supplies both upper bounds, the parent sets, and the reports before and after pairing. |
| [Local answers](BranchFixedCoordinate.lean) and [one supplied table](BranchSuppliedCells.lean) | The two modifications of one answer preserve all other parents. Compare the all-off certificate with a candidate at another input, then pin the supplied table at a positive endpoint contact. Handle two blank endpoints directly. No simultaneous selection of parents is required. |
| [Definite readings](BranchTableRead.lean) and [the unit](BranchUnitBit.lean) | The unit and the first doubling mark are recovered live tables with opposite answers under the literal unit query. Prove both realization and the necessary dependence on a single parent. |
| [The paired comparison](BranchPairedUnit.lean) and [the two endpoints](BranchTableSwitch.lean) | Crossing back recovers the square. The two endpoint tables are fixed before the variable input. Gating them by one parent reproduces the original table. The unit and crossed readings are checked on that same gate. |
| [Pool entries](BranchOverlayLocal.lean) and [the two constructions](BranchCompareInputs.lean) | The square of each eligible target supplies its parent. The original pool and the live product give the same emptiness answer. The [singleton test](BranchEmptyFixed.lean) and index comparison establish the exact depth-zero boundary. |
| [Successive crossings](BranchScanCross.lean) and [support](BranchScanSupport.lean) | Convert each test in both directions without changing its two continuations. Follow the all-off input. [Add a parent](BranchExtendSupport.lean) only when its agreement class is new. This gives an indexed support within the depth. |
| [Witness bound](BranchCertificateDepth.lean) and [failure bound](BranchScanFailure.lean) | Use a singleton at each unvisited parent. A witness permits at most one omission. Separation from the all-off output requires every parent even in the absence of a decoder. The lower bounds use no premise supplying a scan or a product construction. |
| [Prefixes](BranchScanPrefix.lean), [fallback](BranchScanWitness.lean) and [tagged output](BranchScanReport.lean) | Recover a prefix chain. Use the newly included parent at each step. Stop before the final parent for witness production, or include it and recover the tag by comparing roots. The tagged output is live for both answers. |
| [Exact depths](BranchScanReturn.lean) | Recover the doubled unit, every power, its predecessor and the next doubled family. Apply both depth bounds and both constructions to the same exclusions. The witness theorem uses the previously proved equivalence with parent choice. |
| [Retained readings](BranchReuseBundle.lean) and [binary joins](BranchJoinBundle.lean) | Begin with the output. When undoing a join, replace each use of the new table by one predecessor and add its other predecessor once. The result is a family of at most one more initial readings than joins. |
| [Support](BranchBundleSupport.lean) and [the common bound](BranchJoinSupport.lean) | Collect the parents of the retained readings. The recovered insertion lemma adds only a previously absent agreement class. The same support works for all input pairs. |
| [Sequential composition](BranchJoinAppend.lean), [renaming](BranchJoinRow.lean) and [two sequences](BranchJoinTwo.lean) | Induction keeps earlier results in the extended collection. Changing the name of the final count preserves the construction. The successor of the number of joins after combining both results is the sum of the two successors. |
| [Layer expansion](BranchExpandLayers.lean) and [the walk](BranchWalkLayers.lean) | Recover the doubling power from the layer count. Both children of the walk lie in the same ambient family. The original whole-row product combines them. |
| [Indexing in reverse](BranchIndexBundle.lean) | Delete one member at the predecessor count or fill an unused place with an eligible parent. The proof uses a supplied parent only for an inhabited domain. The final theorem exhibits such a parent above every live base. |
| [Extending a mark](BranchAppendMark.lean), [one further reading](BranchRecordNext.lean) and [the full product](BranchRecordBundle.lean) | The two intervals of marks distinguish the added answer and the previous product. Build the sequence by the unit and actual products of gates. The bound on marks keeps track of the interval occupied at each stage. |
| [Returning through the pair](BranchMarkReturn.lean) | All intermediate products used for the return have the original views. The paired comparison recovers the square, whose agreement detects agreement of marked tables. The same result works for both implications. |
| [Counting factors](BranchFactorCount.lean), [unary readings](BranchJoinRead.lean) and [equivalence](BranchJoinExact.lean) | The first factor already gives a one-parent result. Count every further binary product. The output may be any reading respecting agreement of the final carrier. No work bound is supplied for that reading. |
| [Counting support](BranchSupportCount.lean), [its bound](BranchCoverLower.lean) and [shorter layers](BranchShortLayer.lean) | The all-off input compared to singleton inputs gives the two lower bounds, including separation alone without a selector. Compare the doubling powers at the proposed and actual depths. A saving of a layer for witness production forces two parents. |
| [All outputs at full depth](BranchFullLayers.lean) and [the three descriptions](BranchFullCapacity.lean) | Apply the previous encoding of all answers to each child. Their agreement jointly determines every output depending on the parent family. The reverse implications use layer expansion and support extraction. |
| [The omitted parent](BranchOmittedSupport.lean) and [the paired report](BranchAfterPair.lean) | Delete any chosen parent from the indexing. When the remainder has zero or one member its reading already depends on at most one parent. Otherwise the shorter product carries every required answer. |
| [Lower bounds](BranchJoinLower.lean) and [attainment](BranchSharedReturn.lean) | Recover the counts, a live unit case, a parent for each live base, a walk and a witness report. The walk product distinguishes failure. The report before and after pairing supplies both witness bounds for the same family of prohibitions. |
| [Recovery of an operation](BranchPairedSection.lean) | The section applies the previously derived orientation to the opposite of the received table. It returns one of the two preimages. Recovery for every representative forces agreement preservation and invariance. The square and identity give the positive and negative cases. |
| [Supplied terminal](BranchUniformCheck.lean) and [both outcomes](BranchKnownCheck.lean) | The same two live tables work for all counts and bases. The gate uses the parent obtained by squaring the terminal. Constant yes and no inputs realize both outcomes. No test, gate or choice of child is supplied as data. |
| [Later terminal](BranchCommonCheck.lean) and [pairing](BranchCheckOpposite.lean) | Testing an oriented child recovers each parent answer. The converse tests for a compatible input, with agreement forced on eligible parents. The paired criterion follows from the classification of the two preimages. |
| [Distinct images](BranchImageRelation.lean) and [full subset](BranchFullSubset.lean) | Induction uses one witnessed image and deletion at each step. Coverage of an equally indexed subfamily uses the decidable comparison of the eligible tables. Neither step needs a choice function or equality of predicates. |
| [Patterns](BranchAnswerImage.lean) and [capacity](BranchAnswerCapacity.lean) | The all-answer product provides the index. The unrestricted comparison uses every input. For rigidity, if two records carry the same answers, omit one and use the other wherever needed. Full coverage contradicts that omission. |
| [Path length](BranchCheckDepth.lean) and [paired depth](BranchPairedCapacity.lean) | Binary questions may depend on any definite distinction. The first bound uses the history over the unit. At equality the full level is closed under the opposite, which rules out retention by pairing. Neither bound invokes the path or the oriented encoding that attains it. |
| [Prefix](BranchSupportPrefix.lean) and [construction](BranchCheckPath.lean) | The two possible restrictions at the newest parent are stable and definite. Induction gives both paths for the same result. Apply this to the paired output of the all-answer product, which also supplies a terminal. |
| [Opposite records](BranchFullOpposite.lean), [disagreement](BranchCheckDifference.lean) and [loss](BranchCheckRecord.lean) | Positivity of the parent count provides a predecessor even at the first depth. Directed differences supply an actual disputed terminal for every opposite pair. All-off has no passing terminal and its opposite does. |
| [Oriented child](BranchProtectRecord.lean) and [joint result](BranchVerificationReturn.lean) | Construct the doubled count and successor depth, a live unit and a path attaining the bound. Every shortest path preserving the checks has a record to which the loss and recovery statements apply. The child uses the old record alone. |
| [Two allowances](BranchRunBound.lean) and [the chosen path](BranchRunBundle.lean) | Both upper bounds may have slack at a constant leaf. Repeat a definite constant answer for the question history and an available table for unused places in the support comparison. Substitution handles any number of uses of a combined result. |
| [From tables to parents](BranchRunSupport.lean) and [joint lower bounds](BranchRunLower.lean) | A parent obtained from the level indexing makes the initial family inhabited. The earlier certificate at total rejection and the history comparison bound the two counts separately. To keep all later checks use the larger history bound. No attaining walk is needed. |
| [Changing count representatives](BranchRunRow.lean), [prepending products](BranchRunAppend.lean) and [choosing a continuation](BranchRunSplit.lean) | Join sequences may extend the available family while preserving earlier results. Sum the length of the sequence and the length of one continuation with its question by the recovered successor law. |
| [Products of subtrees](BranchWalkJoins.lean) and [their returned entries](BranchRunGate.lean) | Restrict the ambient input to the two halves. The first product is built from its own parents and its paired unit entry agrees with the actual question. |
| [The final answer](BranchRunLeaf.lean), [its transport](BranchReportFork.lean) and [the walk](BranchRunWalk.lean) | The same guiding answer leads to both the chosen parent and the report. The second uses a single additional question at the leaf. The report rule is supplied by the selected orientation. |
| [Nonconstant answers](BranchRunNonconstant.lean), [one question](BranchRunOne.lean), [a supplied terminal](BranchRunCheck.lean) and [existence](BranchRunDecision.lean) | The unit and a live mark carry a definite answer. Constant and singleton inputs realize the two outcomes. For existence the whole product precedes its one question. |
| [Equality of the exact counts](BranchRunEqual.lean), [scans](BranchRunScan.lean) and [later checks](BranchRunAll.lean) | With equal exact counts a combination is impossible. Conversely the live table of a scan is determined by one parent. Apply this to the earlier construction retaining every check. |
| [Mixed paths](BranchInterleavedReturn.lean) and [paired questions](BranchRunRoute.lean) | Construct the counts and a live case from the original unit. The walk produces the terminal itself. For arbitrary questions, availability is closed under readings of a single available table. The resulting recoding preserves both counts without proving that evaluating the reading is cheap. |
| [Local paths](BranchLocalAgreement.lean), [relaxation](BranchLocalRelax.lean) and [history](BranchLocalHistory.lean) | Start with all binary inputs. Each question is definite on the reached set and splits that set into two. Agreement of available tables on two reached inputs suffices for the same result. For the separate history comparison the initial membership test is always positive on binary inputs. Its successor tests follow from the probe, and unused depth repeats a definite answer. |
| [Parent restriction](BranchFixParent.lean) and [single steps](BranchDirectStep.lean) | Table comparison is definite on the level by `branch_table_test`. The positive diagonal and its negation supply both values. [Fixing a parent](BranchLocalFix.lean) preserves all earlier readings on inputs that already have that value. |
| [Combination](BranchLocalCombine.lean), [question](BranchLocalQuestion.lean) and [reduction](BranchLocalReduce.lean) | At the first step the input map is the identity and each table has a controlling parent by the initial clause. A restriction preserves this invariant. The all-negative input mapped through the restriction supplies the sample for a question. [Direct questions](BranchDirectPair.lean) use the existing unit test. [The converse](BranchLocalScan.lean) uses the earlier scan theorem at a live parent supplied by the uniform rule. |
| [All answers](BranchLocalArchive.lean) and [definite existence](BranchLocalResolve.lean) | The input chain and prefix scan record every answer. History puts the record in a level of size $2^d$. The answer capacity theorem forces reflection and full coverage. The uniform rule applied there decides existence for any definite test stable on the parent answers. No representative function or unrestricted decision rule is assumed. |
| [Restriction of a record](BranchLocalStore.lean), [initial readings](BranchLocalStart.lean) and [union](BranchLocalJoin.lean) | Conjoining with a definite mask preserves stability and definiteness. Equality to an eligible parent gives the first mask. Union tracks both prior records. Agreement on them suffices for every newly available local table and old tables stay available. |
| [Extension of a question](BranchLocalProbe.lean), [both sides](BranchLocalSides.lean) and [joining outputs](BranchLocalRoute.lean) | Apply the derived existence test to reached inputs with an agreeing record and a positive answer. Equality of records is definite on the common level. Agreement of the parents implies agreement of the record and, on the reached set, of the question. These facts supply the premises for repeated extension even on an empty side. |
| [One orientation](BranchLocalLift.lean) and [extension](BranchLocalExtend.lean) | The original orientation theorem gives one lift before the depths, records and tests are chosen. The paired reading theorem recovers each entry and both directions of agreement. Induction preserves the two allowances. At a leaf both counts permit unused steps. At the root every binary input is reached, so the exact requested output is available. |
| [Forgetting protection](BranchLocalForget.lean), [equivalence](BranchLocalExact.lean) and [attainment](BranchLocalReturn.lean) | Agreement passes through protected records. The initial context is definite and stable on binary inputs. Powers and doubling supply the two record levels at every recovered depth. The earlier interleaved witnesses realize the bounds after transfer. The converse sends every local path back to the earlier lower bounds on that same output. |
| [Initial supply](BranchFreshStock.lean) and [pulling back a new table](BranchFreshPull.lean) | The two live tables of `branch_unit_bit` give the converse to supplied-table rigidity. After restricting inputs, each new entry has a controlling parent because its source does. The supplied form then forces a common parent on that restriction. No parent function on the original context is assumed. |
| [Entrywise agreement](BranchFreshAgreement.lean), [reduction](BranchFreshReduce.lean), [inclusion](BranchFreshInclude.lean) and [total allowance](BranchFreshTotal.lean) | Every extra table preserves agreement of old readings. It can be inserted without changing the restriction map, so the direct reduction spends neither allowance there. The original paths embed using the converse for the initial supply. The fixed-total equivalence allows the number of questions to change. |
| [History](BranchFreshHistory.lean), [depth](BranchFreshDepth.lean), [constant output](BranchFreshStop.lean) and [minima](BranchFreshReturn.lean) | Forget which tables were consulted to obtain a history. The question bounds use this history on every binary input, transporting the actual checks or witness along agreement. The total bounds use the independent reduction. The earlier protected constructions embed with both allowances simultaneously. No assumption equates either count with the work of making a supplied table. |
| Recover the last choice | [The bit](BranchWireBit.lean) compares a root with the oriented child of the same square. [Induction on the power](BranchWireDigits.lean) builds a fixed separating sequence. [The history](BranchWireHistory.lean) and [the runnable readings](BranchWireRun.lean) give both directions of [the history criterion](BranchWireCapacity.lean). The orientation comes from `branch_orientation`. |
| Agreement and simultaneous limits | [Finite selection](BranchWireSelect.lean) uses count induction and deletion, applied to [the archive](BranchLocalArchive.lean) with the level agreement test. [Restriction to the prepared support](BranchWireMask.lean) preserves the required output. [A common record](BranchWireJoint.lean) attains the preparation and answer bounds together. [Necessity](BranchWireNecessary.lean) includes the extra supplied operations. [Sufficiency](BranchWireExact.lean) uses the full parent support with its predecessor and an actual run. |
| Signal representation | [Index matching](BranchWireRecode.lean) preserves and reflects agreement. [Any representative](BranchWireRecover.lean) of the signal admits the same decoder. [One crossing](BranchWireRelay.lean) carries the signal on any large enough indexed collection with a run of the stated length. The level over the unit supplies such a collection. |
| Exact signal counts | [The lower bounds](BranchWireLower.lean) use agreement closure, single successes, failure and all parent patterns. [Attainment](BranchWireUpper.lean) uses the uniform choice, its tagged report and the archive. [Both binary tasks](BranchWireBinary.lean) take both values. [Transfer to each collection](BranchWirePrice.lean) uses [decoder composition](BranchWireInherit.lean) for the five concrete tasks in [the comparison](BranchWireCost.lean). |
| Existence at every depth | [The next level](BranchWireGap.lean) supplies a witness task beyond each prescribed answer bound and a path using one more answer. [The full conclusion](BranchWireReturn.lean) constructs the orientation, double, powers, predecessor, child and indexed levels. All use the same marked unit. No supplied collection, scale, decoder, orientation, answer predicate or count is a new argument to `complexity_return`. |
| Candidate eligibility and presentation | [Verification](BranchFiberVerify.lean) gives definiteness on eligible candidates, invariance under agreement and preservation of all checks by the signal. [Restriction](BranchFiberRestrict.lean) allows unconstrained values elsewhere. [The common selector](BranchUniformChoice.lean) and [the archive](BranchLocalArchive.lean) supply the two independent levels used by [the general comparison](BranchFiberAll.lean). |
| Common allowed candidates | [Test a conflict](BranchFiberMember.lean) using `branch_local_resolve` and [definite existence](BranchFiberBoolean.lean). [Choice from the intersection](BranchFiberCommon.lean) uses the same derived selector on each signal. [Index comparison](BranchCarrierTest.lean) suffices on any indexed carrier. [A common verifier](BranchFiberUniform.lean) needs no comparison on record values. |
| Pairing and opposition | [Both comparisons](BranchFiberCompare.lean) come from the doubled level, projection and the opposite. [Resolving the opposite](BranchFiberOpposite.lean) supplies the successful input test required in [the two-sided case](BranchFiberPair.lean). [The two duties](BranchFiberCross.lean) are checked for one signal that supports all candidate checks before pairing. |
| Fixed allowances | [Relabel leaves](BranchFiberPost.lean), [extend to unreached values](BranchFiberExtend.lean), [record the split](BranchFiberSplit.lean) and [induct on the path](BranchFiberTrace.lean). [The lifted signal](BranchFiberProtect.lean) crosses intact. [Record exactness](BranchFiberExact.lean), [witness paths](BranchFiberPath.lean) and [common checks](BranchFiberCheck.lean) preserve both allowances, even with extra supplies. |
| Attainment and limits | [The flexible paths](BranchFreshReturn.lean) supply [actual candidate returns](BranchFiberRates.lean). [One complete record](BranchFiberBook.lean) realizes [all eligible relations](BranchFiberUniversal.lean) with relation-specific leaf assignments. [Pinning the entire record](BranchFiberSharp.lean) attains both bounds. [Exclusions](BranchFiberSeparation.lean), [the two opposite values](BranchFiberCollision.lean) and [the deleted restrictions](BranchOverlapExample.lean) test three different implications. [The conclusion](BranchFiberReturn.lean) supplies the levels, orientation, archive and selection rules. |
| [Candidate sets](BranchSlotSet.lean) | [Count the image](BranchSlotImage.lean) by adding only new agreement classes. [Index in the other direction](BranchSlotList.lean) using the same row comparison and any eligible default. No decision about equality of arbitrary functions enters. |
| [Question criterion](BranchSlotDepth.lean) | [Necessity](BranchSlotNecessary.lean) uses a history and [unused places](BranchSlotFill.lean). [Sufficiency](BranchSlotChoose.lean) uses the recovered choice on [tests at these places](BranchSlotRead.lean) and the earlier execution theorem. Both refer to the same relation. |
| [Direct witness](BranchSlotDirect.lean) | A [one-step path](BranchSlotParent.lean) localizes [each check](BranchSlotSingle.lean). [Substitute](BranchSlotPlace.lean) in the recovered walk by [composition](BranchSlotCompose.lean) and [pullback](BranchSlotPull.lean). [Change the leaves](BranchSlotApply.lean). The [two constructions](BranchSlotExact.lean) share the same bound on alternatives. |
| [Final alternatives](BranchSlotMinimum.lean) | Singleton inputs force different parent squares. A single recovered orientation realizes the bound. For the [archive task](BranchSlotPinned.lean), the range of the archive supplies the lower and upper bounds. Neither proof uses a length estimate. |
| [Threshold](BranchSlotThreshold.lean) | [Pad unused steps](BranchSlotPad.lean). At [zero](BranchSlotZero.lean) use [constancy](BranchSlotConstant.lean) and select on the all-off input. For [supplied checks](BranchSlotSupplied.lean) assemble [one test](BranchSlotCheck.lean) from the full indexed support. The [joint conclusion](BranchSlotReturn.lean) supplies the archive, the forced output relation, its checks and its lower bound, and the construction at each candidate depth. |
| [Last orientation](BranchSpanBit.lean) | The original pair determines the square. The [tag](BranchSpanTag.lean) separates the two lifts of that square. [One step](BranchSpanStep.lean) moves this tag across a product, giving [packing and both projections](BranchSpanProduct.lean) by induction on the second depth. [Agreement](BranchSpanCompare.lean) holds both ways. |
| [Cover and reading](BranchSpanCapacity.lean) | The recovered finite selector picks a passing place when one exists. In the reverse direction, take one common candidate per value and count only distinct candidates. An eligible default comes from the candidate level. |
| [Second reading](BranchSpanConditional.lean) | [Restricting](BranchSpanMask.lean) to the first value preserves definiteness and agreement. [Restrict a joint choice](BranchSpanSlice.lean) for necessity. [Finite selection](BranchSpanSelect.lean) by deletion gives compatible [lists at every value](BranchSpanRows.lean). [Assemble](BranchSpanPatch.lean) a single second reading, using the input again. |
| [Joint capacity](BranchSpanJoint.lean) | [The sum of depths](BranchSpanParallel.lean) uses both directions of the recovered product. For a [serial passage](BranchSpanSerial.lean), [recode](BranchSpanRecode.lean) the narrower level in the wider one. The later value is determined by the first. |
| [Existence of a minimum](BranchSpanMinimum.lean) | [Index a subset](BranchSpanSubset.lean) and [decide the count bound](BranchSpanCount.lean). [Close membership under agreement](BranchSpanMembers.lean) and [test coverage](BranchSpanHit.lean). [Decidability](BranchSpanDecision.lean), monotonicity and the full candidate level supply the three requirements for the [least count](BranchSpanLeast.lean). [The least depth](BranchSpanDepth.lean) uses the same argument for powers. |
| [Loss under the pair](BranchSpanLoss.lean) | [Zero extra depth](BranchSpanZero.lean) means a common answer at the first value. A collision of opposite lifts rules this out for the pinned archive. [One common repair](BranchSpanRepair.lean) separates all the original distinctions. Allowing the unit instead supplies a common answer. |
| [Interface laws](BranchSpanInterfaces.lean) | [Index input patterns directly](BranchSpanArchive.lean) to bound the minimum by the number of patterns. [The two minima](BranchSpanValue.lean) are attained and unique up to row agreement. [A minimum that is a power](BranchSpanExact.lean) and [the exclusions](BranchSpanChoice.lean) supply exact thresholds. |
| [Supplied answer](BranchSpanSupplied.lean) | The reading uses the definite answer on the input and supplied candidate. [Transfer](BranchSpanTransfer.lean) uses the full archive task in the intermediate range. [The combined theorem](BranchSpanReturn.lean) supplies that task, the orientation, levels, powers, selection and all bounds from the same solution. |
| [Loss at a fixed minimum](BranchPrefixLoss.lean) | [Cancel the same initial depth](BranchPrefixOrder.lean) by transporting the positive gap. The joint lower bound applies to any second reading. Recoding the given one proves sufficiency at larger levels. |
| [Paired reading](BranchPrefixPair.lean) | At depth zero all values agree. Otherwise take the predecessor, use the comparison of pair and square and apply the least depth. The existing repair supplies the missing orientation without assuming success of the paired reading. |
| [Every ancestral cut](BranchPrefixCuts.lean) | The product induction supplies the ancestor itself. Terminal agreement forces its uniqueness. [Both projections](BranchPrefixComplete.lean) preserve the common answer together. [The final statement](BranchPrefixReturn.lean) supplies the minimum and the examples without a hypothesis of optimality on the datum. |
| [Remaining depth](BranchResidualValue.lean) | The [test over first values](BranchResidualTest.lean) uses the candidate and input resolutions, invariance under agreement and two recovered selectors. The original task depth is an upper bound. Monotonicity and finite resolution give the [least supplementary depth](BranchResidualMinimum.lean). |
| [Replacement](BranchResidualReplace.lean) | [Pin the next reading](BranchResidualPin.lean) to obtain a legal task with no need for a supplement there. [Compose two supplements](BranchResidualCompose.lean) using the recovered product to get the converse for every task. |
| [Routes](BranchResidualRoutes.lean) | [Compose the comparisons](BranchResidualTrans.lean) using associativity of the recovered sum. The [closure](BranchResidualChain.lean) is tested on the comparison itself. [Packing](BranchResidualPack.lean) constructs an actual visible endpoint and one change even under the stronger requirement. |
| [Effect of pairing](BranchResidualStep.lean) | [The pair and square](BranchResidualPair.lean) give the same equivalence on inputs. Transfer the same supplement between them. The original reading determines its square. Appending the orientation gives the other inequality. The recovered successor cut leaves just two cases. |
| [Thresholds](BranchResidualReturn.lean) | The [unit start](BranchResidualStart.lean) needs the original task depth. [Uniqueness and attainment](BranchResidualOutcome.lean) hold at every available reading. [The full pattern task](BranchResidualAll.lean) supplies the comparison over all candidate levels and relations after that reading. |
| [Path composition](BranchExecuteGraft.lean) | [Restrict inputs and extend the collection](BranchExecuteMono.lean) in the induction over the first path. Addition, padding and final labels give both allowances. [Agreement](BranchExecuteChange.lean) transports eligibility and success. [Composition](BranchExecuteCombine.lean) uses any path realizing the first reading. |
| [Fixed reading test](BranchExecuteDirect.lean) | [Decode a pair](BranchExecuteDecode.lean) using finite input resolution, selection, comparison and the common answer test. [Extend the rule](BranchExecuteExtend.lean) by entrywise agreement. The converse uses eligibility and agreement on candidates. No branch trace enters this test. |
| [Supplementary path](BranchExecuteSuffices.lean) | [Read at a given level](BranchExecuteLevel.lean) and use padding for sufficiency. The [trace](BranchExecuteTrace.lean) gives necessity at every total allowance. For [separate first values](BranchExecuteRestricted.lean) the mask and the single task theorem give the same total allowance. |
| [Same supplement](BranchExecuteNormal.lean) | The protected paired return realizes the traced supplement. Composition charges the given first path. [A joint path](BranchExecuteJoint.lean) uses one preparation, the product and the same two readings. |
| [Attainment](BranchExecuteReturn.lean) | The earlier remaining depth theorem supplies the threshold. [Compare four tests](BranchExecuteExact.lean) at every depth. Specialize at the recovered minimum and use the joint test to bound the original depth. The first reading also gets an actual path. |
| [One selector](BranchRateSelector.lean) | Start from the root choice and close under advancing by the recovered unit. Operations generated at agreeing depths give agreeing tables on valid inputs, so the entrywise union gives a single selector. The root choice is fixed before quantifying over depths. |
| [Two sides](BranchRateSides.lean) | [Two tests per side](BranchRateCorners.lean) suffice by dependence on one parent. [Agreement](BranchRateCompare.lean) transfers the side predicates between parent representatives. [Decide simultaneous availability](BranchRateSplit.lean) by applying selectors on the candidate and input levels. |
| [One-step reduction](BranchRateReduce.lean) | A parent with both sides gives a [single question](BranchRateTwo.lean). Otherwise [one representative per parent](BranchRateCover.lean) covers every success. The [image](BranchRateImage.lean) is indexed within the same bound. |
| [Sharp simultaneous counts](BranchRateSharp.lean) | [Padding](BranchRatePad.lean) interprets an arbitrary collection of pairs. The [direct upper bound](BranchRateUpper.lean) uses the parent walk. The exclusion task supplies the lower bounds. |
| [Earlier patterns](BranchRateSection.lean) | [Select a child and square it](BranchRateHalf.lean) to recover the earlier parent. [Substitute both ways](BranchRatePull.lean) in paths for the [complete pattern task](BranchRatePattern.lean). The result preserves the checking upper bound and the construction lower bounds on both axes. |
| [Complete scale](BranchRateFull.lean) | [Move a complete record](BranchRateMove.lean) between agreeing counts. The archive task forces the two lower bounds and the universal construction supplies the converse. |
| [Two transfers](BranchRateNext.lean) | [The first](BranchRateFirst.lean) admits the exclusions and also handles depth zero. The second takes a task on one chosen child per earlier parent. [Adding the counts](BranchRateSum.lean) then gives room for the full level. |
| [Family criterion](BranchRateCriterion.lean) | [Group all tasks checked at one schedule](BranchRateFamilies.lean) to compare allowances for whole families. The two transfers force the complete scale. A schedule covering the full pattern works for all tasks. |
| [Class comparison](BranchRateReturn.lean) | [Agreement in both directions](BranchRateEquality.lean) follows by also constructing the supplied checks. [Fixed bounds](BranchRateFixed.lean) fail at the next depth. Including the complete schedule supplies the positive example. |
| [Binary names](BranchScaleEncode.lean) | Index the alternatives and transfer to another level. [The full pattern](BranchScaleMarks.lean) uses the existing archive and the lower bound on distinct returns. [Uniqueness](BranchScaleUnique.lean) tests both proposed depths on actual levels. |
| [Two widths](BranchScaleMeasure.lean) | Apply the same capacity condition to one parent and the whole assignment. [One further split](BranchScaleStep.lean) changes the widths by successor and doubling respectively. |
| [Late choice](BranchScaleLater.lean) | Transfer [complete records](BranchScaleRecord.lean) along agreeing rows and enlarge allowances. One return supports every subsequent parent question exactly when it distinguishes the full pattern. |
| [Test depths](BranchScaleTower.lean) | Take two successive binary levels. The order reflects twice. [One more index](BranchScaleSquare.lean) squares the result and covers its double. [Products](BranchScaleProduct.lean) use dilation and the zero case. [Both operations](BranchScalePair.lean) fit the next level by [enlarging a bound](BranchScaleWiden.lean). |
| [Fixed offsets](BranchScaleBound.lean) | [Start](BranchScaleStart.lean) with the unit and the width of one parent. [Increase](BranchScalePromote.lean) two offsets to a common sum and [combine](BranchScaleCombine.lean) the schedules. The same estimate holds under restriction. |
| [Strict gap](BranchScaleGap.lean) | A level [exceeds its depth](BranchScaleRise.lean). Three successors above the offset give an intermediate index before the next binary level. This leaves a strict gap even to the predecessor of the parent count. |
| [One family](BranchScaleSeparate.lean) | Transfer the [unit checks](BranchScaleCheck.lean) across equivalent level presentations. At the depth from the gap, exhibit the legal exclusions and apply their total-step lower bound. |
| [Same test on both objects](BranchScaleReturn.lean) | [Full input width](BranchScaleWhole.lean) covers the parent pattern directly. Apply the family criterion on the same binary base as the separation and the late-choice comparison. |
| [Existence reading](BranchScaleReading.lean) | [Index the prefix](BranchScalePrefix.lean) from the parent level. [Join](BranchScaleFold.lean) one additional mark at a time. A single final question returns just the requested bit, with no assumption of a cheap implementation of the probe. |
| [Decision threshold](BranchScaleDecisions.lean) | [Restrict to the candidate level](BranchScaleVerdict.lean) to establish a definite existence question. The reverse bound [uses the exclusion task](BranchScaleNeed.lean) at every depth and transfers between representatives of the binary base. |
| [Three returns](BranchScaleDecision.lean) | [One question](BranchScaleContrast.lean) separates the two thresholds even after closing under fixed sums. [Apply the two widths](BranchScaleWidths.lean) to the total allowance for decision as well as the earlier paired allowances. |
| [First split](BranchHeightTop.lean) | Recover a leaf at height zero and both continuations at a successor. Transport between agreeing counts during the induction. [Zero](BranchHeightZero.lean) handles empty contexts. [One step](BranchHeightStep.lean) transports candidate agreement in both directions. |
| [Local determination](BranchHeightLaw.lean) | [Both restricted contexts](BranchHeightSides.lean) are definite and respect agreement. The two equations hold for parent paths. Induction on the recovered count determines the test on every such context. |
| [Definiteness](BranchHeightTest.lean) | At zero, [test one common candidate](BranchHeightCommon.lean) by excluding counterexamples on successful inputs. At a successor the selector tests the conjunction of both continuations on a single parent. |
| [Height comparison](BranchHeightNormalize.lean) | Use the existing reduction to a single-parent question and the paired realization. [Restrict the requirement](BranchHeightPaths.lean) to a context without changing the input of the path. Enlarge both allowances together. |
| [Least height](BranchHeightMinimum.lean) | The full record supplies an upper bound. The earlier finite minimum theorem uses the definite upward cut. A paired path attains the result. [Uniqueness](BranchHeightUnique.lean) compares the two proposed cuts. |
| [Two branches](BranchHeightBalance.lean) | The [predecessor cut](BranchHeightCut.lean) applies to the same first parent on both sides. Compare the two actual least counts. [The task theorem](BranchHeightTask.lean) supplies both restricted minima for every parent. |
| [Bit representation](BranchHeightReport.lean) | Obtain [two different first children](BranchHeightTags.lean) from the level index. [The corresponding task](BranchHeightBit.lean) is legal and always has an answer. An agreeing change of the returned reading gives the same tag at no extra height. |
| [Three heights](BranchHeightThree.lean) | [Every definite bit](BranchHeightQuestion.lean) has an upward cut. [Existence and supplied checks](BranchHeightDefinite.lean) are definite. [Test all supplied candidates](BranchHeightAll.lean) using the selector on counterexamples and [take the least count](BranchHeightLeast.lean). |
| [Expanded family comparison](BranchHeightFamilies.lean) | [Translate all three tasks](BranchHeightEqual.lean) by the same path equivalence. [The exclusions](BranchHeightRequire.lean) supply necessity and [one schedule](BranchHeightSupply.lean) supplies sufficiency. [Test the measured width](BranchHeightCover.lean) and [compare both readings](BranchHeightReturn.lean) of the allowances. |
| [Parent of a requested entry](BranchSparseTarget.lean) | Identify the target by the recovered pairing and square it. The [cell proof](BranchSparseCells.lean) decides eligibility with the query test and uses the recovered index for an irrelevant position when the target is absent. No selector on marks is used. |
| [Obstruction for a verdict](BranchSparseBlock.lean) | A positive entry at the empty input propagates to every singleton except possibly its controlling parent. If the output is blank there, distinct live singleton entries propagate from their own parents. Two distinct marks cannot coexist. |
| [Obstruction for a child](BranchSparseOmit.lean) | Distinct singleton outputs suffice. A live output at the empty input fixes an exceptional parent. Otherwise at most one singleton is blank. Its test respects agreement and is definite, so the recovered selector supplies a fallback even when no singleton is blank. |
| [Contacts and marks](BranchSparseNative.lean) | The empty and singleton cases are decided on the level. The positive-contact identification proves necessity for every table, and the union of the marked parents realizes every such input. |
| [Collision](BranchSparseCollision.lean) | A positive entry after pairing makes the matched row live. The included-row theorem pins every lifted parent, so the [returned entries](BranchSparseRead.lean) agree with the marked union precisely as stated. [The supplied form](BranchSparseForm.lean) is checked before using the passage. |
| [Verdict](BranchSparseDecision.lean) | The obstruction applies already to separation of empty and singleton inputs. The direct cell construction gives the reverse implication and answers every later mark query. |
| [Omitting a parent](BranchSparseSkip.lean) | Agreement and definiteness survive omission. The [fallback rule](BranchSparseDefault.lean) treats a blank table and a live table separately, allowing every agreeing representative. |
| [Actual child](BranchSparseChild.lean) | The fixed orientation, root level and exclusion equivalence produce a passing child. Conversely the [witness test](BranchSparseWitness.lean) forces separation of every two singleton inputs, using the square of the same returned child. |
| [Cardinality test](BranchSparseIndex.lean) | The first two recovered positions decide whether all members agree. The [constructed domains](BranchSparseDomain.lean) contain all the required tests. The index and the index after omission give the two [full-domain thresholds](BranchSparseLimits.lean). |
| [Cost of the answer](BranchSparseBound.lean) | Follow the empty scan and select a missing parent if one exists. Separation alone forces all other parents into the retained set. Use [both attained scan bounds](BranchSparseSharp.lean) and the direct comparison for the [cost of the returned value](BranchSparsePrice.lean). |
| [Simultaneous return](BranchSparseTogether.lean) | The same table provides the answer and the accepted child on contact inputs. [The joint result](BranchSparseReturn.lean) supplies a single orientation and both counts over every recovered power, with no domain given as a premise. |
| [Literal readings](BranchSparseAxis.lean) | Transport the inverse scale to the original unit axis by adjunction. A [free probe](BranchSparseProbe.lean) fixes its target. The [axis equivalence](BranchSparseLiteral.lean) includes both orientations and the [target calculation](BranchSparsePin.lean) distinguishes an ineligible target from one returning its original table. |
| [All probes](BranchSparseInput.lean) | Target equality is definite even outside the level. [The exact criteria](BranchSparseCriteria.lean) use the literal return query. [The combined result](BranchSparseCrossing.lean) supplies the input and orientation for every probe and every unit-axis column. |
| Count from one group of inputs | [Doubling and exchange](BranchRepeatProduct.lean), [two-sided step](BranchRepeatStep.lean), [normal form](BranchRepeatNormal.lean) and [unit probes](BranchRepeatCanonical.lean) reduce all the indicated compositions to one common live factor and a power. Unit probes attain the power itself. The induction uses the counts and doubling recovered at the same unit. |
| What an output determines | [Evaluation and agreement](BranchRepeatRead.lean) and [one positive entry](BranchRepeatFiber.lean) identify all named inputs giving a common live output. The [opposite reading](BranchRepeatCross.lean) gives the same two-sided operation. [Indexing one group](BranchRepeatIndex.lean) and [comparing two groups](BranchRepeatIntrinsic.lean) recover the count up to row agreement. [Reading a question](BranchRepeatForget.lean) requires precisely agreement on each power fiber of live inputs. |
| Fixed positive cell | [Distinct singleton inputs](BranchRepeatPoints.lean) and [the available size](BranchRepeatBound.lean) give the obstruction. [A common positive entry](BranchRepeatPositive.lean) identifies all positive outputs. [Necessity](BranchRepeatNecessary.lean) uses these on one domain and one preparation, including the earlier sparse marking obstruction. [A live unmarked input](BranchRepeatReverse.lean) and [the opposite signal](BranchRepeatNegative.lean) force at most one parent. |
| Same contact input | [A unit-axis contact](BranchRepeatAxis.lean) exists for each live table. [Entry dependence](BranchRepeatRaw.lean) identifies the union of marked parents with the earlier return for every orientation. [A row](BranchRepeatRow.lean) detects existence throughout. [The full output](BranchRepeatOutput.lean) gives one fixed entry at the recovered depth. [The sharp criterion](BranchRepeatSharp.lean), [parent recovery](BranchRepeatWitness.lean) and [the combined construction](BranchRepeatReturn.lean) compare the three readings. |
| Both product orders | [One positive table](BranchTraceCommon.lean) is shared by every parent at the level. [Locality under transposition](BranchTraceFlip.lean), [reversal of order](BranchTraceReverse.lean) and [the marked product](BranchTraceDiagonal.lean) give a common fixed entry in [both orders](BranchTraceSharp.lean). [At the unit](BranchTraceUnit.lean) both coordinates can be fixed independently of depth. |
| Middle row | [Entry dependence](BranchTraceLocal.lean), [the two factors](BranchTraceFactors.lean) and [control by a singleton](BranchTraceControl.lean) distinguish the [singleton preparations](BranchTracePoints.lean) and force [at most one mark](BranchTraceSparse.lean). [Matching](BranchTraceMatch.lean) identifies row agreement exactly with parent agreement. [Indexing](BranchTraceCount.lean) and [decoding](BranchTraceRecover.lean) give the [whole product comparison](BranchTraceLoss.lean). A [direct cell](BranchTraceZero.lean) works only for a single parent. |
| A positive entry on pairs | [The fourth corner](BranchTraceCorner.lean) and the [local product identity](BranchTracePair.lean) compare the empty marking, both singletons and their pair. [Liveness](BranchTraceNamed.lean) and [composition](BranchTraceJoin.lean) propagate the identity up the [whole tree](BranchTraceTree.lean). This [excludes a positive entry](BranchTraceObstruction.lean) whenever the domain contains such a pair. |
| Either sign of the answer | [The walk](BranchTraceWalk.lean) supplies [an emptiness test](BranchTraceDual.lean). [Product heights](BranchTraceHeight.lean) exist by recovered counting. [Control of live leaves](BranchTraceShadow.lean) gives the [height requirement on an initially live output](BranchTraceEmpty.lean). [Definite entries](BranchTraceDefinite.lean) force [one sign](BranchTraceSign.lean). [Presence](BranchTracePresence.lean) and [height zero](BranchTraceStart.lean) restrict [every shorter reading](BranchTraceShort.lean). [The exact bound](BranchTraceDecision.lean), [the full domain](BranchTraceFull.lean) and [the combined result](BranchTraceReturn.lean) use the same recovered count. |
| Proposed row and incoming cells | [Control](BranchInquiryControl.lean) finds a required contact absent on the empty input. [A singleton](BranchInquiryLiteral.lean) decides if that parent can supply the proposed match. [Parent marks](BranchInquiryParents.lean), [middle names](BranchInquiryRows.lean) and [cells of either factor](BranchInquiryCells.lean) each give all the individual splits. |
| Adaptive readings | [Supply](BranchInquirySupply.lean) removes one parent at a time from an indexed set and carries the same fallback. [Agreement](BranchInquiryAgreement.lean) respects a change of input representative. [Support](BranchInquirySupport.lean) follows the empty input. [Equivalence](BranchInquiryExact.lean) holds for every requested relation on inputs and final tables, with answers tested up to agreement. |
| Sharp requirements | [Definiteness of the parent sets](BranchInquiryLevel.lean), [all parents](BranchInquiryFull.lean), [one omission](BranchInquiryOmit.lean) and [incompatible answers](BranchInquiryLower.lean) compare the sizes of the possible supports. [The matching row](BranchInquiryMiddle.lean) and [the verdict](BranchInquiryBit.lean) give the [three exact requirements](BranchInquiryPrices.lean). |
| From a supplied check to construction | [Labels](BranchInquiryLabels.lean) transfer from the empty marking and the singletons. [Eligible answers](BranchInquiryAnswers.lean) use the earlier selection on the candidate level. [Width](BranchInquiryUniversal.lean) suffices for all three requests. [Verification at the empty input](BranchInquiryDefault.lean) supplies the set for a fallback. [Transfer](BranchInquiryTransfer.lean) handles the remaining case with one omitted parent. |
| Comparing both directions | [Zero](BranchInquiryZero.lean) forces constant verdicts. [The mark task](BranchInquiryIdentity.lean) and [a second candidate](BranchInquiryExtra.lean) distinguish the [forward](BranchInquiryForward.lean) and [reverse](BranchInquiryReverse.lean) requirements. [Joint comparison](BranchInquiryJoint.lean) specializes each to one and the same product. |
| All depths together | [Variable products](BranchInquiryRange.lean) still give precisely the parent splits. [The predecessor](BranchInquiryPredecessor.lean) exists at every level. [One covering schedule](BranchInquiryWidth.lean) suffices for every family. [The unit schedule](BranchInquiryUnit.lean) places all eligible small tests in a single family. [Necessity](BranchInquiryNecessary.lean), [the family criterion](BranchInquiryFamilies.lean) and [the return theorem](BranchInquiryReturn.lean) compare that criterion with independent markings. |
| Contact records | [The union of marked parents](BranchInquiryRecords.lean) agrees for two contact inputs exactly when all their marks agree. Its range consists of the $d$ parent tables and the blank table, up to agreement. |
| Successor comparison | [The recovered order](BranchInquiryNext.lean) gives $c \ge a+1$ exactly when $a<c$ for recovered counts. |
| Contact input width | [The least binary depth](BranchInquirySize.lean) that distinguishes the $2^n+1$ contact records while preserving agreement is $n+1$. |
| Allowances from the measured width | [Adding the unit](BranchInquiryPolynomial.lean) to the parent width supplies the contact width. Every schedule generated from the contact width by sums, products and smaller allowances can thus be generated from the parent width. |
| A level for each schedule | [The mark task](BranchInquiryGap.lean) admits a single inquiry for each supplied parent. For every such schedule there is a level where every offered inquiry depth falls below $d-1$ and suffices for neither construction nor decision. |
| One family across levels | [The family of tasks with unit checks](BranchInquirySeparation.lean) admits a common verification schedule. For the permitted row and cell inquiries, no schedule generated from the contact width covers construction for this family, and none covers decision. |
| Measured comparison | [The combined theorem](BranchInquiryMeasured.lean) uses the same recovered doubling for every base with the original views. It derives widths $n$ and $n+1$ for parents and contact inputs and separates verification from construction at the contact width for these inquiries. |
| A product on part of the level | [Restriction](BranchInquiryFilter.lean) preserves the one-parent property at each entry and gives one definite question in both orders. [The halves](BranchInquiryHalves.lean) inherit definite membership. [The split](BranchInquiryJoin.lean) requires correct answers only on the corresponding side. |
| One path on all representatives | [Descent](BranchInquiryDescend.lean) uses the actual pair of roots at each stage. [An initial test](BranchInquiryComplete.lean) adds the empty case. [The three requests](BranchInquiryProducts.lean) use the established candidate and bit labels. [The common comparison](BranchInquiryChoice.lean) keeps the contact measurement fixed across both kinds of questions. |
| Contacts of distinct rows | [A triangle](BranchInquiryEncounter.lean) uses the doubled unit and its inverse, a transverse reading and the complement of a pairing. [Uniqueness of a common contact](BranchInquiryTriangle.lean) excludes a fourth row. Alternating a binary answer on the three pairs gives a contradiction. |
| Original source | [Record](BranchSourceRecord.lean) derives definiteness and the contact criterion for every live or blank input. [Read](BranchSourceRead.lean) and [normalization](BranchSourceNormal.lean) identify the ancestor relation with an actual sequence of returns. [Chain](BranchSourceChain.lean) gives the initial and successor equations. |
| Which entry | [Axis](BranchSourceAxis.lean) chooses a target column before the input or stage. [Probe](BranchSourceProbe.lean) treats arbitrary fixed live probes and left factors. [Part](BranchSourcePart.lean) translates level membership into contact marks. [Entry](BranchSourceEntry.lean) and [definiteness](BranchSourceCertain.lean) recover the two conditions required of a binary reading. |
| Which part | [Outside](BranchSourceOutside.lean) compares live nonmembers with blank. [Classification](BranchSourceClassify.lean) proves containment and the depth bound. [Realization](BranchSourceLift.lean) supplies every contained level. [Equivalence](BranchSourceEquivalence.lean) eliminates extra fixed probes at the same count. |
| Descending observations | [Path](BranchSourcePath.lean) embeds the fixed order into the earlier paths. [Join](BranchSourceJoin.lean) and [descent](BranchSourceDescend.lean) use only the preceding stage for each split. [Labels](BranchSourceLabels.lean) and [supply](BranchSourceSupply.lean) handle the empty and singleton inputs together. |
| Exact binary bound | [Capacity](BranchSourceCapacity.lean) codes observations by the recovered halves. [Necessity](BranchSourceNeed.lean) and the [equivalence](BranchSourceExact.lean) compare all definite paths respecting input agreement. [Reflection](BranchSourceReflect.lean), the [lower bound](BranchSourceLower.lean) and [attainment](BranchSourceWidth.lean) identify the minimum for retaining every mark. |
| A single presence test | [Sign](BranchSourceSign.lean) uses the blank input and a recovered member. [Height](BranchSourceHeight.lean) compares the entire positive level in both directions to force the exact return count. |
| Families of contact tasks | [The three requests](BranchSourceTasks.lean) use candidate labels from the same solution. [Families](BranchSourceFamilies.lean) gives the one measured schedule. [Return](BranchSourceReturn.lean) compares both kinds of observation, the exact counts and the original chain at one recovered doubling. |
| Original parent union | [Cell](BranchPoolCell.lean) uses occurrence and table identification. [Shift](BranchPoolShift.lean), [transpose](BranchPoolFlip.lean), [live middle row](BranchPoolRow.lean) and [collision](BranchPoolCollision.lean) give [product closure](BranchPoolProduct.lean) and the [three forms](BranchPoolNormal.lean) by induction over expressions. |
| Empty route | [Definiteness](BranchPoolCount.lean) omits one chosen parent on a second search. [The diagonal](BranchPoolSignal.lean) gives the singleton signal. [Available tests](BranchPoolTests.lean), [the alternatives](BranchPoolSplit.lean) and [support](BranchPoolSupport.lean) separate individual observations from tests missing every multiple marking. |
| Presence bound | [Full markings](BranchPoolFull.lean) use the complement of a support. [Necessity](BranchPoolNeed.lean) uses the empty route. [Inclusion](BranchPoolInclude.lean) embeds the individual tests. [Sufficiency](BranchPoolSupply.lean) joins a diagonal test to a scan. [Equivalence](BranchPoolExact.lean) includes the independent input width. |
| Copying the marks | [Both children](BranchPoolChildren.lean) come from the orientation and compact exchange. [Unit indices](BranchPoolIndex.lean) give [preservation](BranchPoolPreserve.lean). [Every expression cell](BranchPoolLiteral.lean) is constant or one mark. [All parent questions](BranchPoolParents.lean) occur. |
| Individual and simultaneous return | [Reassignment](BranchPoolReindex.lean) works for each entry in both directions. [Any live output](BranchPoolLive.lean) is fixed. [The impossibility proof](BranchPoolObstruction.lean) tests the empty and singleton inputs on the same expression. |
| Common requests | [Fixed cycles](BranchPoolCycle.lean) provide the [stage observation](BranchPoolStage.lean) and [adaptive path](BranchPoolPath.lean) on the parent union. [Comparison](BranchPoolCompare.lean) supplies both directions on the children. [Tasks](BranchPoolTasks.lean), [families](BranchPoolFamilies.lean) and the [joint statement](BranchPoolReturn.lean) keep the input measurement and units common. |
| Returning each member | [The common operation](BranchPoolUnion.lean) agrees with squaring on live tables and commutes with unions. [Lowering](BranchPoolLower.lean) recovers the existential return. [Undoing the copy](BranchPoolUndo.lean) and [the reverse trip](BranchPoolSymmetry.lean) compare exactly the same marks using the compact exchange. |
| Two child questions | [Two unit entries](BranchPoolEntry.lean) supply a parent answer. [One product cell](BranchPoolTwo.lean) fails on the empty, singleton and pair tests. |
| Repetition | [The witnessing chain](BranchPoolIterate.lean) uses power induction on unmodified pools. [Live ancestry](BranchPoolFollow.lean) and [the lower bound](BranchPoolMinimum.lean) apply to every common operation. [The combined proof](BranchPoolExtension.lean) exhibits the operation and a positive unit cell. |
| Reading the match | [Factorization](BranchMatchGraph.lean) recovers the actual middle relation. [The test at Q](BranchMatchProbe.lean) determines its probe up to row saturation. [Two origin entries](BranchMatchSignal.lean) test absence and failure of sparsity. [An arbitrary continuation](BranchMatchWindow.lean) sees only origins on the empty copied input. |
| Fixed relations | [Origin preservation](BranchMatchKind.lean) and [two representatives](BranchMatchThin.lean) control rows. [Row agreement and direction](BranchMatchBase.lean) have no matching rows or columns. [Transport](BranchMatchShift.lean), [the two origin classes](BranchMatchTransport.lean) and [reversal](BranchMatchFlip.lean) preserve the alternatives. |
| Entire expressions | [A transported union](BranchMatchImage.lean) with multiple marks can only match at origins. The [left factor](BranchMatchLeft.lean) and [right factor](BranchMatchRight.lean) yield the [product rule](BranchMatchProduct.lean) and [closure](BranchMatchForm.lean). [Cells on positive markings](BranchMatchLiteral.lean) are determined without searching for a mark. |
| Presence and support | [Both signs of presence](BranchMatchPresence.lean) use the same probes. [Earlier paths](BranchMatchInclude.lean) remain available. [A common leaf](BranchMatchSupport.lean) yields [a common answer on missed singletons](BranchMatchHidden.lean). |
| Requests on a contained level | [Membership](BranchMatchHalf.lean) is definite. [Two halves](BranchMatchDivide.lean) come from the first two roots. [Reading a parent](BranchMatchMark.lean), [one question](BranchMatchUnit.lean) and [checking](BranchMatchCheck.lean) use the actual input. [Executing the plan](BranchMatchPlan.lean) supplies [upper bounds](BranchMatchUpper.lean). |
| Decision and construction | [Returning a marked parent](BranchMatchMake.lean) can omit exactly one in the part. [Deciding for half the parents](BranchMatchDecide.lean) needs the full half. [The common comparison](BranchMatchLaw.lean) includes deciding unrestricted presence. |
| All schedules | [Order under doubling](BranchMatchDouble.lean) and [the enlarged schedule](BranchMatchOffer.lean) reduce the [half-level obstruction](BranchMatchGap.lean) to the earlier bound. [The same family](BranchMatchFamilies.lean) enters [both presentations](BranchMatchReturn.lean). |
| Both selected faces | [Three contacts](BranchTwinTriple.lean) and [uniqueness on one face](BranchTwinForce.lean) constrain [inclusion](BranchTwinInclude.lean). This gives [exact row agreement](BranchTwinRows.lean), [every direction](BranchTwinAxis.lean) and [symmetry](BranchTwinSymmetry.lean). |
| Positive certificates | [Disjointness](BranchTwinApart.lean) and [a change of column name](BranchTwinAlign.lean) establish [three-column sufficiency](BranchTwinThree.lean) and [two-column ambiguity](BranchTwinPair.lean). [Existence at every active row](BranchTwinExtend.lean) yields the [entry test](BranchTwinWitness.lean). |
| Matching reference | [Row transport](BranchTwinTransport.lean) and the paired motion give [both views](BranchTwinViews.lean). [Uniqueness](BranchTwinReference.lean) additionally compares inclusion of the original contacts. [The product](BranchTwinProduct.lean) respects these views. |
| Represented tables | [Products with blank cases](BranchTwinMultiply.lean) and [transpose](BranchTwinFlip.lean) preserve the correspondence. [All roots](BranchTwinMembers.lean) give the [actual copied input](BranchTwinInput.lean). [One positive contact](BranchTwinPin.lean) gives [fixed cell translations](BranchTwinCells.lean) and [existence and uniqueness](BranchTwinTotal.lean). |
| Repeated squares | [Realizable counts](BranchTwinSteps.lean), [change of names](BranchTwinChange.lean) and [the chain](BranchTwinChain.lean) give [one cell per stage](BranchTwinStage.lean) and [route transfer](BranchTwinPath.lean). [Height](BranchTwinHeight.lean) is exact on all represented sources. |
| Contact requests | [Definite answers](BranchTwinCertain.lean) and [forgetting stage order](BranchTwinForget.lean) yield [the sharp record bound](BranchTwinExact.lean). [Contained levels](BranchTwinPart.lean) include the [specified half](BranchTwinHalf.lean). [All requests](BranchTwinTasks.lean) and [all families](BranchTwinFamilies.lean) enter the [common comparison](BranchTwinReturn.lean). |
| Available stages | [Distance](BranchReachDistance.lean) recovers the complementary count. The [projection](BranchReachProjection.lean), [readable parts](BranchReachMark.lean) and [converse](BranchReachCell.lean) force the interpretation of each cell. [Inhabitation](BranchReachInhabited.lean) handles silent cells in the [locality bound](BranchReachLocal.lean). |
| A negative prefix | [Padding](BranchReachPad.lean) keeps outputs unchanged. [Definiteness](BranchReachCertain.lean) uses contact records. A [residual path](BranchReachResidual.lean) and [an untouched part](BranchReachAvoid.lean) give a [shared continuation](BranchReachLate.lean). [Constancy at zero](BranchReachConstant.lean) forces the [presence bound](BranchReachNeed.lean). Counting records in the part gives the [full lower bound](BranchReachLower.lean). |
| Attainment | A [definite question](BranchReachJoin.lean) combines paths. [Scanning](BranchReachScan.lean) and [descent](BranchReachUpper.lean) attain [presence](BranchReachPresence.lean) and [record recovery](BranchReachExact.lean). [A single parent](BranchReachSingle.lean) can be [checked](BranchReachCheck.lean) on the input. [All tasks](BranchReachTasks.lean) use existing answer suppliers. |
| A default candidate | [One extra observation](BranchReachExtra.lean) suffices for full recovery. [Picking within a part](BranchReachPick.lean) yields a live table even for a blank. [Omitting a part](BranchReachMake.lean) then attains [all three minima](BranchReachSharp.lean). [The reverse transfer](BranchReachDual.lean) tests a second candidate on the earlier request with a fixed answer. |
| Varying the cut | [Each cut](BranchReachCut.lean) is recovered at the given input count. [One-question checks](BranchReachUnit.lean) force [necessary room](BranchReachNecessary.lean). Adding the [input width](BranchReachAllowance.lean) supplies the converse for [all families](BranchReachFamilies.lean). The [first half](BranchReachHalf.lean) and [full height](BranchReachFull.lean) instantiate the comparison with [opposite results](BranchReachReturn.lean). |
| A possible middle row | A [represented hit](BranchRelayCell.lean) pins the original up to entrywise agreement. [Agreement transfers both ways](BranchRelaySame.lean). Changing the [middle](BranchRelayShift.lean) or [initial](BranchRelayRows.lean) row name preserves the possibilities. For a possible middle row, [one right contact](BranchRelayTest.lean) certifies the full match and forces [three fixed left contacts](BranchRelayTriple.lean). |
| One square | At an active cell the [possible rows correspond to roots](BranchRelayStep.lean). There are [two classes](BranchRelayTwo.lean), and [any distinct pair](BranchRelayPair.lean) gives mutually exclusive tests. [Taking another root](BranchRelayRoot.lean) supplies the rows. [Preparation](BranchRelayPrepare.lean) derives an orientation and works for every orientation. A silent cell has no possible middle row. |
| Repeated squares | Each live original has an [active unit-row cell](BranchRelayActive.lean). [Walks exist](BranchRelaySteps.lean) at exactly the recovered counts. At an active cell the [endpoints](BranchRelayWalk.lean) and [stage reading](BranchRelayRead.lean) give the same level. [Unfolding](BranchRelayUnfold.lean) tests the original column on the represented input. All successful endpoints agree as joint rows. |
| Rows and readings | At height `n` the [endpoint count](BranchRelayCount.lean) is `d = 2^n` and the [width of a lossless row description](BranchRelayWidth.lean) is `n`. A [raw cell](BranchRelayLiteral.lean) and a [finite list of slots](BranchRelayDefinite.lean) have definite answers. [Covering all positive readings](BranchRelayCover.lean) needs at least `d` slots. The [endpoint list](BranchRelaySupply.lean) attains this with no false positives. |
| Fixing an answer | For a live original, [one positive contact](BranchRelayStable.lean) chosen for that input fixes every stage. At the [blank](BranchRelayBlank.lean), fixing an answer means that missing all listed cells rules out success. This [forces the full count](BranchRelaySilent.lean) for an active cell. [One fixed list](BranchRelayExact.lean) of `d` raw slots fixes that cell on every represented input. The comparison counts slots, without pricing the preparation of a stage. |
| Support at the blank | On contact records, a [shared positive cell](BranchFootShared.lean) forces agreement on every mark. [One raw slot](BranchFootInput.lean) suffices to fix a parent test at the blank. For a [reading after `h` squares](BranchFootStage.lean), `2^h` slots suffice. |
| A fixed list and a route | A [list before a continuation](BranchFootPrefix.lean) and the [list recovered from a raw route](BranchFootReverse.lean) give the [exact criterion for a prescribed output](BranchFootValue.lean). The output must respect mark agreement and the list must fix its value at the blank. For a [reported bit](BranchFootBit.lean), [the corresponding criterion](BranchFootReading.lean) includes definiteness on the records. |
| Following the blank | [Continuation](BranchFootContinue.lean) needs a raw route matching the requested output wherever the question gives its blank answer. On the other side only stability of that output under mark agreement is required. The [recovered product](BranchFootProduct.lean) bounds [simulation](BranchFootSimulate.lean) by `k × b` raw readings for depth `k` and `b` slots per question. [Transfer](BranchFootTransfer.lean) preserves arbitrary answer relations. For the identity task the [product must cover](BranchFootNeed.lean) at least `d − 1` parents for construction and `d` for presence. |
| Counting changes | [Raw readings and parent tests](BranchFootParents.lean) give the same plans. For a definite question respecting mark agreement, [index the parents](BranchFootChanges.lean) whose individual marks change the blank answer. [Their count](BranchFootScore.lean) gives the [exact threshold](BranchFootLimit.lean) both for raw depth and for support at the blank. |
| Every legal task | [Definiteness and invariance](BranchFootValid.lean) give [three exact raw thresholds](BranchFootTasks.lean). Verification bounds changes separately for each proposed answer. Construction needs one [default candidate valid at the blank](BranchFootDefault.lean) and counts individual marks where an answer exists but that candidate fails. Decision counts changes in existence itself. |
| Families | [Embedding](BranchFootEmbed.lean) preserves raw depth. [Closure under squaring](BranchFootBudget.lean) gives the [converse comparison](BranchFootCompare.lean) when one allowance bounds depth and slots per question. For any size relation the [change counts characterize all three family bounds](BranchFootIntrinsic.lean) under the generated polynomial rules. At contact width [one family](BranchFootFamily.lean) admits verification alone under these bounds. [The same family](BranchFootReturn.lean) admits all three when every stage is available. These comparisons leave the cost of preparing stages open. |
| Recording and model | The proof of the full conjunction precedes the application of `hs_member_rule sol`. The argument-free [closed example](BranchReturn.lean#L8147) uses `polar_closed`, recovers the original input with `polar_recover` and enters the same general theorem. |

## Logical boundary

The files import only the local selection and earlier files of this
package. No new mathematical definitions or axioms are introduced. The
local abbreviation `returns` expands to the last test in the original
input. The local expression `shared` contains agreement at the proposed
point and reproduction at every equal reading. Its existence, uniqueness
and normalization are separate proofs. The local expressions `root`
and `stage` are respectively a square under the existing composition
and a power of the observed unit row. Their relationship with the
original return is proved in both directions. The expression `indexed`
in the counting proof demands coverage in both directions and reflection
of row equality. The proof constructs each such relation.

The later terms in the public statement are also local abbreviations.
`fixed` compares a table with its transpose. `hit` asks for an entry
on the table's diagonal and `Dg` combines that test with the two views.
`closed` asks for symmetry, the same views and at least one further
root within the family. It does not demand a diagonal contact or a
preferred choice. The proof shows `closed Dg` and constructs the least
such family through each of its inputs. `separates` quantifies over
predicates unchanged by transposed agreement, requiring an accepted
witness and uniqueness up to agreement among the verified witnesses.
The two faces supply a positive and a negative instance.

The normalization in the [public theorem](BranchReturn.lean#L199)
is a proposed way to obtain a witness. The local expressions
`compute`, `run` and `build` give its equations, table readings and
dependence on the compact turn. `good` means that symmetry implies
a diagonal contact. `safe` includes the original view tests.
`next` is the same reading with the origin replacing the turn.
`trace` tests every family of properties propagated from the input
by that single operation. Its witness is built by induction, using
the identity and postcomposition. No iteration or choice operator
is supplied. Both turns and the turn comparison are projections of
the face proof in this same derivation.

The [transport comparison](BranchReturn.lean#L258) quantifies over
candidate operations on the original tables. `equal` is pointwise
equivalence. `move` matches an entire row. `diag` composes a
table with its transpose. `pos` means the original views together
with a diagonal contact. `magnitude` collects the diagonal products
of the roots of a single input. `level` uses the same power test
as `stage`, with the input table supplying the initial row.
`carries` tests the transport of all ordered pairings, and `edge`
asks for an exact product with the specified starting table.

The three clauses in `respects` delimit the comparison of readings.
Each reading takes positive values, respects pointwise agreement and
preserves products. These clauses apply to the reading under test.
The theorem constructs both the diagonal product and the magnitude
and proves all three clauses for each. Transpose invariance and fixing
positive tables enter the characterization by equivalence. Neither is
an input to the general power, edge or face comparison. The proof
does not assert that every cost must obey any of these restrictions.

The [binary comparison and recursive reading](BranchReturn.lean#L336)
also use only local expressions. `compare` tests a product at the
remaining depth. `bit` reports its comparison table's unit contact.
`occurs` asks for a terminal containing one specified entry. `weight`
reports presence or absence using the unit or origin row. These names
specify the questions. They do not establish that an answer exists,
that it is unique, or that it is additive.

`fold` uses the same predicate-closure method as the recovered counts.
It quantifies over relations containing the literal leaf values and
closed under adding child values at distinct roots. Membership means
membership in every such relation. The clauses do not constrain the
result to be binary. The proof applies them to the entry test for
soundness and constructs membership by power induction for completeness.
The predicate quantification is inherited. No predicate or proof of
its closure is supplied as a new input to the public theorem.

The checker excludes the unrestricted path, enumeration and orientation
construction from `branch_cell`, `branch_occurs`, `branch_additive`
and `branch_fold_sound`. It also excludes the first split and sum
law from the direct entry test. The converse direction of the fold
does use actual subtrees. The bound on the answer uses the count
interval at the doubled unit.

The [comparison theorem](BranchReturn.lean#L432) uses a local
predicate `binary` for tests respecting agreement and returning either
acceptance or rejection on each terminal under consideration. This
restricts the domain of the finite search and depth statements. It
does not imply a decision rule for every predicate. The entry and
literal return tests meet both requirements by proofs in this tree.
The factorization criterion only needs agreement stability.

`same` compares all answers after the same unit return. The unit
itself is one of those returns. The local expression `cut` states
what a successful decomposition must exhibit. Its existence follows
from the recovered power induction, the two actual alternatives and
the exchange test. The separate indexing theorem uses such a cut,
supplied by `branch_cutoff` and, for the actual return example, by
`branch_exact_return`. The checker excludes enumeration from both
proofs. The earlier decision on the two subtrees may inspect both of
them. No efficiency follows from the depth theorem alone.

`opposite` compares the two recovered coordinates. `cross` substitutes
that relation in the first argument of a table. `paired` reads through
the opposite table. `factors` asks for an agreement-stable test of that
mixed reading. These are operations and comparisons on the selected
tables. A shorter description is tested against the original answer
and against every lift to the original family. No identification of a
coordinate, a face or an operation with an external space or a
complexity class is in the proof.

The [common witness clauses](BranchReturn.lean#L569) vary a context
over the unit returns of a fixed depth. They use the same product,
tables and agreement as the earlier comparison. `serves` asks for one
candidate working throughout a particular subtree of contexts. `picks`
requires a single rule for all earlier contexts that respects agreement.
`checks` quantifies over every submitted candidate. `whole` and
`uniform` only mention the output subtrees. Their equivalence to the
corresponding context conditions is proved. No successful subtree
or rule is assumed for the dichotomy.

The quantifiers over tests have an explicit scope. Stability is needed
to transfer answers across table names. Definiteness is additionally
needed for the constructive failure alternative. Neither property is
assumed of all predicates. Both are discharged for the contact, its
reversal and the two-sided return. The depth parameters are related by
the recovered sum and power, with zero and successor treated separately.
The public theorem takes no test, depth, orientation, comparison table
or witness as an additional argument. The example statements apply to
each terminal of each same-view parent. The lift proves existence at
every such depth, and the unit itself supplies a parent.

The checker excludes the two decision proofs, the fold and the
enumeration from the common choice criterion and both contact examples.
The reversed contact uses the actual two children. The proof for the
literal return excludes even that subtree construction. Solving for an
edge and moving between contexts do not use the orientation construction.
These are statements about dependencies. In particular the existential
reading of the unique transition has no proved evaluation cost.

In the [request clauses](BranchReturn.lean#L675), `target` is a pairing
level set. It is defined even when it is ineligible as a parent.
Membership in the preceding level is proved equivalent to success and
decided by `branch_occurs`. No accepted witness is supplied to decide it.
The last implication compares other answers on any successful witness.
Its success condition is discharged in the positive alternative.
The decision excludes the lift construction. The witness proof uses
the lift and excludes the subtree search. Neither imports the earlier
finite count of all terminal tables.

The [simultaneous comparison](BranchReturn.lean#L696) introduces
no proposition argument on the input side of the theorem. Its local
predicates distinguish three levels of information.

* `avoids B` and `free B` are the negative requirements on a child
  and its parent. Binary means a definite combined answer at the
  level being considered, together with invariance under agreement.
  There is no inference from pointwise decidability of arbitrary
  columns to decidability of a universal quantifier.
* `single` includes a definite answer at each column, a contact for
  each submitted candidate, and reduction of its entire check to
  any contact. This is proved for every `forbid` used to show
  necessity. The arbitrary parent test in the representation
  theorem can be difficult to evaluate. Representability gives no
  bound on evaluation of the prohibitions.
* `seen` compares the column answers over a retained collection of
  parents. `verifies`, `decides` and `constructs` ask what that
  comparison entails. The domain of `decidesOne` and `compatible`
  uses only the single-column inputs. The latter compares two
  positive inputs and asks for one common witness. `thin` means that
  all omitted parents agree. Its necessity is proved by actual
  exclusions. Its sufficiency is proved by a rule which also returns
  a terminal on negative inputs without promising success there.

[The support gap clauses](BranchReturn.lean#L836) require no arbitrary
predicate or retained collection to produce the gap. For every
submitted candidate the singleton containing its square and the
complement of that singleton are both definite. The proof constructs
the depths and a unit example, including at the origin. The checker
excludes terminal indexing and the earlier two-subtree decision
theorem from both support criteria. The uniform selection operation
uses its own power induction and may still inspect both children.
Indexing occurs in the separate quantitative step.

The [whole-row comparison](BranchReturn.lean#L850) reuses exactly the
two alternatives of the locked input in `named`. It also considers
arbitrary relations as arguments to `ReadThrough`. Writing that
expression is permitted by its type. Treating an arbitrary relation
as a reversible table would need a further proof.

* `joined` pools positive contacts. `overlay` uses the pairing at
  the requested cell. Their agreement is proved. Neither the
  definition of `overlay` nor the test of a cell quantifies over
  passing terminals.
* `records` requires the supplied form and agreement with the unit
  responses. It contains no existential answer or chosen orientation.
  The proof determines exactly when the replacement must be blank
  and how the two orientations arise when it is live.
* `keeps` asks about preserving one contact under changes to the
  prohibitions relative to one specified input. The retained parents
  need not be chosen uniformly. `available` limits the composition
  statement to maps of the supplied form on single-column inputs.
* `repeats` asks for agreement after self-composition.
  [The generation rule](BranchReturn.lean#L891) for `combines` uses
  the inherited quantification over predicates. Its two clauses
  contain a literal column reading and the original row product on
  a genuine split. They contain no decision or witness. Power
  induction supplies a generated operation. Induction on these
  clauses proves the answer and constructs a terminal from blankness.
  This tests one construction. There is no assumption that all
  algorithms follow these clauses.

* [`built`](BranchReturn.lean#L1004) uses the inherited quantification
  over predicates. Its clauses allow live constants, a choice between
  two live factors at a single parent, and row composition. No clause
  performs a search. [`balanced`](BranchReturn.lean#L1012) checks a
  different property of a map on definite inputs. It tests the views
  of its values and one identity between products. Both implications
  relating these properties are proved up to agreement on that domain.
  Neither property is assumed for all operations of the datum.
* `detects` compares an output to that for the constantly false test.
  `selects` and `produces` ask for one function of the returned table
  working on every representative. The witness condition applies only
  on positive inputs. Its combination with detection is essential to
  the proof of `reflects`. The converse uses existential quantification
  over possible original tests. It supplies no bound on decoding.
* `indexed` compares recovered count rows with whole output tables
  entry by entry. `fills` requires every exponent in the interval to
  occur. Both existence and uniqueness up to the stated agreements
  are proved. The powers mark distinctions using a scale already
  selected by doubling. No uniqueness of the labelling is claimed.
* [The comparison with detection](BranchReturn.lean#L1186) supplies the scales,
  the intervals, an inhabited level, and both operations. The
  simultaneous prohibitions are constructed from each test. The
  conclusions for arbitrary maps are implications with precisely the
  exchange and readout conditions shown there. No such map or
  hypothesis is passed into `complexity_return`.

* [Witness recovery alone](BranchReturn.lean#L1226) leaves the
  answer on the empty input unconstrained apart from eligibility.
  The lower bound uses that actual answer. It does not require an
  external choice of fallback. For the converse every possible
  fallback is covered. The proof recovers the predecessor $p$ with
  $p+1=d$ and the resulting $2^p$ indices even when $p=0$.
  A single extra answer suffices to recover distinctions in the
  sense of agreement of two inputs. This result has no general
  decoder cost claim.

* [`asks`](BranchReturn.lean#L1287) is generated by constants
  at zero and two continuations at a successor. The test at a fork
  can be any predicate on inputs giving definite answers. Both
  continuation rules are defined on the whole input family.
  Agreement with the continuation on the selected side suffices.
  This models binary answer depth. No bound on computing a test
  is built into the statement. The height proof uses no decision
  procedure for arbitrary propositions.
* [`walk`](BranchReturn.lean#L1256) generates a product, a chosen
  parent and the set of parent factors of requested products.
  Its fork uses the literal `query Q e e` of the first product.
  It records the two children from the same parent and a choice
  of their order. Their order can affect which witness is returned.
  [`driven`](BranchReturn.lean#L1351) describes the resulting rule
  after replacing the query by its proved meaning. No empty-subtree
  test is supplied to construct the walk.
* `covers` here describes path dependence. The set includes each
  parent used by a queried product, regardless of multiple uses.
  A different operation might obtain a product entry from a shared
  comparison. `branch_required_reads` quantifies over definite
  supports that fix the result at rejection and proves necessity
  under this precise test. It does not assume a representation of
  every operation as a path of individual reads.
* `separates` requires only that a positive input cannot have the
  empty input's output. The constructed report satisfies the stronger
  `detects` from the product comparison. A report records the selected
  parent and the final answer, and nothing else up to agreement.
  The same predicate `produces` is used before and after pairing.
  [The joint theorem](BranchReturn.lean#L1439) supplies the labels,
  both depth scales, the walk and all its outputs from the one datum.

The [entry condition](BranchReturn.lean#L1478) is a test of a map, with
the parent quantified **after** the input and the entry. `fixedAt`
and `localAt` compare whole outputs for all inputs and for one
input respectively. `supplied` asks for the disjunction from the
original return. `viaTable` asks if a definite answer factors through
agreement of a supplied table satisfying the entry condition.
`usesOne`, `viaUnit`, `viaPair` and `viaGate` test, respectively,
a common parent, a live table read at the unit, a live table read
after crossing back and the explicit choice between two fixed live
tables. The proof relates the tests in both directions for definite
answers. The [comparison](BranchCompareInputs.lean) constructs the
relevant definite answer and the two competing representations.
For verification of an eligible terminal, [projection](BranchProjection.lean#L50)
supplies its parent. The [exclusions](BranchExclusions.lean#L91)
identify passing with the parent's answer. Its definiteness follows
from the input test. The [single-parent case](BranchScanPrefix.lean#L89)
then applies to this parent. The eligibility of a proposed witness
is a domain restriction in this application.

`scans` and `returnsViaPair` close constant results under successive
binary comparisons of the indicated kind. The depth is a bound, so
a constant result needs no further comparison at any remaining depth.
The closure uses the same inherited quantification over predicates
as the earlier branch arguments. A depth bound does not enter the
datum. The [joint theorem](BranchReturn.lean#L1643) constructs routes
attaining both bounds and compares every route of these forms with
them. It includes the zero depth, the live unit input and every live
base table. The entry condition has not been imposed on arbitrary
operations in the solution.

The [comparison with reuse](BranchReturn.lean#L1674) uses local
predicates in the proposition. `initial` asks for dependence on one
parent. `derives` and `combines` compare inputs under which one or
two available tables agree. `put` retains the previous tables and
every reading determined by the new one. `joins` counts successive
binary combinations and `layers` compares simultaneous formation.
`bundle` records a finite conjunction of agreements on available
tables. An indexing and an explicit support are proved from this
conjunction. No outside graph, arithmetic or independence premise
enters the proof.

`factors` starts at the unit and appends conditional live factors
by the original return product. `small` bounds the indices of the
resulting marks. `records` asks this product to distinguish the
required readings, and `carries` asks for the same information
after crossing on the same table. The [equivalence](BranchReturn.lean#L1853)
proves necessity and constructs a product without requiring any of
these tests as an extra input to the datum. The [joint result](BranchReturn.lean#L1881)
supplies all count and domain conditions in the witness application.
The upper and lower bounds refer to the dependence of two inputs
at a time. They leave arbitrary processing of a single available
reading unmeasured.

The [earlier iteration](../RHRepeatBranches.lean) and
[axis count arithmetic](../RHWhole.lean) guided the comparison.
Their extra imports and definitions are absent from this package.
The interval proof recovers only the sum and order facts needed here
from the selection closure. There is no `DistinctAxis` requirement.
The general proof uses the selection's `rc_induct` and `rpow_induct`
with quantification over predicates. It does not claim to recover
that quantification.

The [checker](check_complexity.py) uses the shared [lock](../audit/datum_lock.py).
It requires exact agreement with all 3,266 declarations of the selection
closure, including the definitions of directions and views. Outside this
closure it allows only the new named general theorems. It checks both
complete root statements and rejects hidden changes to the conclusion.
The reporting driver enables full printing for both roots and the
longer support and composition statements. It rejects any local statement containing an omission
marker. The selection keeps its original printing settings.
The model cannot introduce a path into the general proof.

[The inventory](../verification/complexity/summary.json) names inherited
host declarations and lists their direct local consumers under
`inherited_host`. The underlying input uses Lean types, propositions,
quantification, application and binding. The local proofs use inherited
rules for conjunction, disjunction, existence, equivalence, negation and
contradiction. The original [Directions](../Directions.lean) imports
`Init`. The sole path to built-in natural numbers in the closed example
goes through the existing field model in `polar_closed`. The general
theorem replays separately without that model or built-in naturals.

The new proof terms directly reference 26 of the 82 inherited host
declarations. The checker compares the direct list against the one at
`0d0c87f54`. An earlier draft used the selected `hs_mirror` and
`hs_whole_mirror` directly. That introduced direct references to
`Prod` and `Bool`. The current proof expands the coordinate relations
and uses the same output on each face. The tests inject those direct
dependencies and require their rejection. Their original uses in
the locked selection remain. The following are the roles that would need replacing.
The inventory lists the individual names and every direct consumer.

| Inherited rules | Role | What needs independent recovery |
| --- | --- | --- |
| `And` and its constructors, projections and case rule | Use the same frame and the same witness for all comparisons | Forming and reading a joint requirement without assuming its projections |
| `Exists` and its introduction and elimination rules | Extract the solution, representatives and intermediate actions | Constructing and using representatives with proofs that their names do not affect the result |
| `Or` and its introductions, elimination and resolution rules | Distinguish blank and live rows and resolve the two signs | A recovered alternative operation with justified case elimination |
| `Iff` and its introduction, directions, reflexivity, symmetry and transitivity | Transport comparisons, including row equality | Composition and reversal of judgments inside the recovered system |
| `Not`, `False` and elimination of contradiction | Exclude a contact at the origin and rule out a third distinct table | Justification of rejection and of the consequences drawn from an impossible case |

No replacement of those inherited logical rules is claimed. Deriving
their introduction and elimination operations internally, disabling the
old suppliers and checking the resulting proofs independently of Lean
remain open. The proof loader and packed predecessor terms remain part
of the audited build inputs. The empty-kernel check verifies proof
terms and does not count as the independent replacement.

## Boundary of the complexity result

There are two distinct table witnesses for each nonblank return and
one induced action. If the witness is itself the next input, the count
of tables doubles at each step. The pairing of each terminal action with itself agrees across all
alternatives over a given row at a fixed depth. The table's own
diagonal contact tests a different condition. Mixed composition detects a sign
change, even though completing the original return erases it.

There is a separate issue about which observations are supplied. The
[exceptional pair](../joint-reflection/EXCEPTION.md) concerns both labels
of one cell. A positive entry of a same-view table, the diagonal of
its action and the two labels at one cell are different tests. The
identification proof starts with a positive entry. It gives no procedure
for obtaining that entry from a pair of cell labels. The comparison
after doubling an input in `hs_match_twice` also differs from squaring
a table by whole-row composition. No cost is transferred between these
operations.

The symmetric family comparison answers a restricted support question.
It makes no assertion that all constructions preserve transposition.
The original return clause admits witnesses even on the compact contact
table. The failure of invariant separation on that input does not rule
out oriented information, multiple representatives or other ways of
constructing a witness.

A common formula now reduces the selection at any depth to positive
continuations, the original row operations and at most one orientation.
The checker excludes the local enumeration and unrestricted witness
path from the construction and iteration proofs. The inherited order
and diagonal theory still reach `rr_root` and, in parts, `an_quarter`.
Their role in establishing the identities must be distinguished from
the explicit arguments of the formula. There is no independent proof
that those operations are cheap or available at zero cost.

The magnitude theorem now obtains the positive solution from *any*
verified return one level deeper. Verification of this reduction uses
the literal path for existence. The depth and factorization proofs have
no such path dependency. All three exclude the orientation construction
and enumeration. Even at the two distinct contact faces, all positive
multiplicative readings of the entire transition give the unit.
No entropy or access charge has been identified by that calculation.

For each fixed entry the direct test of the inverse pairing and the
relation generated by adding leaf values agree. The pairing level set
recovers a whole witness from a positive answer. Every witness occurs
in this way using the unit row alone. A predicate respecting entrywise
agreement may be tested on that representative. This last equivalence
is a statement about that family of tests. It does not assert that
every predicate respects agreement. A literal entry test has this
property by evaluation.

For a general question that respects agreement, it remains to find a
column that gives a positive answer and whose recovered table satisfies
the question. Counting branches and adding entry values already give
different readings on the same tree. Neither reading by itself
establishes which branches must be examined. No cost law or
classification of questions as P or NP is supplied as a premise.

The distinction count quantifies over every common return to the
unit. A task that only asks for a single answer need not preserve all
of these comparisons. Even when a projection preserves every answer,
the existence of a descended test does not supply an inexpensive way
to obtain it. For the literal return there is a direct product on the
preceding tables. For general tests the proof may use both subtrees.

For the particular variation by context, the existence answer is
constant and the rule for finding a witness can need all, some or
none of the context distinctions. Reversing a contact test separates
the information needed for choosing one witness from the information
needed to check every submitted candidate. The two-sided return
provides an example where those requirements agree exactly.

For the variable family of simultaneous exclusions, the number
of retained parents necessary for a single supplied candidate differs
from the number necessary for a common construction rule. This is a
statement about changing the input outside a fixed support.

For the particular operation pooling passing contacts, the global
comparison fails to give an intermediate of the supplied form on
every positive input. The binary product construction gives the same
response for reference $Q$ using only tables of that form. Its blank
factors are irreversible. At total rejection even a single positive
contact of any matching replacement requires all parents. These
results leave open which other representations and operations can
combine the same information and how much intrinsic branching they
require. No step identifies support cardinality with computational
cost or an external complexity bound.

Requiring each table to have an inverse still permits both decision
and witness recovery. For a single product of local factors the
distinctions required of its output are now determined. Allowing a
binary reading to choose a continuation now gives exact bounds on
the number of guiding answers and on which parent answers must
remain fixed on the rejecting path. A single supplied table whose
individual entries only need one parent cannot combine several
answers even through the two-coordinate crossing. With both requirements
on each comparison, the exact depths are $d-1$ for a witness and $d$
for failure or a joint report. The live product violates the entry
condition once the family splits. For arbitrary reuse by binary combinations, the
proof now determines the least number of combinations and the least
depth for the same presentation. The common support comparison is
exact even with arbitrary readings of individual available tables.
A bound on such combinations does not bound the work inside a
reading. It remains to determine which ways of joining and reading
tables are forced and what they require together. No premise equates
these counts with the paper's sectoral cost.

For candidate verification the new distinction is when the candidate
is given. With the candidate present, the same pair of tables conveys
a single parent answer. Requiring one record before the candidate is
given forces preservation of all answers. The latter requirement is
a separate question. It cannot be imposed on every decision or
witness construction. The one extra level before pairing is a
geometric condition on records over the unit. No comparison here
charges for the work inside an arbitrary binary question or for
computing a recovery predicate.

The mixed path comparison counts combinations together with guiding
questions, and counts the questions separately. The lower bounds
allow early termination. The upper bounds use one path construction
per task for both counts, including the joint report whose actual
terminal passes on every positive input. Three features of the
comparison remain relevant to any broader claim. Initial tables
depend on one parent each, individual combinations and readings
respect agreement on the entire family, and path selection ends at
a constant table. These are the scope of the comparison. No premise
says that every sectoral route must have this form, that a reading
takes one unit of work, or that these two counts determine entropy.

The local comparison removes the requirement that a question or
combination behave correctly on unreachable inputs. Its two
equivalences concern the outputs possible under the stated path
rules. They do not require a bound on the work of the full-level
selection used to extend a test. They also do not provide one.
The first open inference is from exact return to a necessary
decomposition and a bound on the work inside the operations and
their interfaces. No equivalence with an external complexity
class occurs among the assumptions or the conclusions.

A further comparison admits any number of extra operations of the
supplied form with each entry fixed by an available table. Assigning
them zero steps is a relaxation for the lower bounds. The comparison
does not assume that the geometry makes these operations free. The
total allowance alone still has the direct description. For the five
specified tasks both minima still hold. [Recording at both fixed
allowances](BranchFiberTrace.lean) keeps the extra supplies in the
path. It does not remove them or assign them an intrinsic expense.

## What the signal counts measure

[The common conclusion](BranchWireReturn.lean) quantifies over tables
and predicates. Its carrier comparison applies to indexed collections.
The conclusion also constructs one at every required binary depth,
including the single value at depth zero. At a live input, the reached
child comes from the predecessor index and the selected orientation.
The two definite answers for a supplied check are witnessed separately
for every child. For existence, the everywhere true and everywhere
false predicates supply both possibilities.

The abstract transfer lemma requires that a task survives decoding
and has a least attainable size. Both statements are discharged for
each reported size. Neither condition is imposed on the original
datum. The comparison is about the information that must be carried.
Arbitrary questions in a history and a table decoder have no derived
unit expense. For paths with extra supplied tables the simultaneous
comparison bounds the answer count and gives a total length of
$d-1+h$. The preparation theorem concerns paths that prepare a
record before questioning it. A lower bound on all intrinsic work,
a general internal complexity classification and external
identifications remain open.

## Which verifier is being compared?

The [general statement](BranchFiberReturn.lean) permits independent
candidate and parent depths. Its relation laws are conclusions about
what a computed verifier can check, with a converse construction.
The hypothesis of having a common verifier record is used only when
that record is under examination. One such record is constructed for
every eligible relation. A record with the bounds of the supplied
checks is **not** assumed. The exclusion family shows why the two
requirements differ.

The intersection test concerns simultaneous recovery at every actual
record value. Equality means agreement at each entry. A selection
on a finite level comes from the same marked solution. No comparison
of arbitrary functions by Lean equality and no choice principle is
used. The path proof preserves the two numerical allowances, with
different constant values permitted at different leaves. It does not
supply a uniform bound on preparing those leaves or on the complete
transition cost. The first open step for the paper is to justify a
general admissible scale and show which such preparations and
readings can be realized within it, including the interfaces.

## Which information must survive a shortcut?

The [new comparison](BranchSlotReturn.lean) starts at the same marked
unit. All input levels, candidate levels, the doubling row, powers,
predecessors, orientations and finite selections are supplied on
the proof side. Parameters of helper lemmas describe the object
being compared. The final theorem provides the levels and witnesses
used to establish both directions. Neither a small set of candidates
nor an ability to recover a witness is asserted by the datum.

The quantified condition on a candidate set only asks whether it
intersects each nonempty set of answers. It asks for no assignment to
inputs. The necessity argument may construct a record to prove the
count. The direct construction for one-step checks uses no such
argument. The checker audits these dependencies separately. It
allows a fixed labelling of the leaves and does not claim free
physical storage, free preparation or an invertible route.

The implication between supplied checks and construction is settled
for the question allowance alone, and at a common total of at least
the number of parents. There is no general threshold here for smaller
positive totals. Choosing these paths and counting only joins and
binary questions remain restrictions of the comparison. The argument
has no implication identifying those counts with the intrinsic cost
of arbitrary sectoral diagrams. No such identification has been
entered as a hypothesis.

## What can be proved without choosing a path measure?

The [comparison](BranchReturn.lean#L3934) starts with agreement of
inputs, the two lifts of one square and the condition for a common
candidate. It quantifies over readings of those inputs. A reading
may consult the whole input unless the statement says that a prior
reading determines it. In the latter case agreement of the first
values must imply agreement of the second ones. No first or second
reading, list of candidates, decoder, covering bound or path cost
is added to the input of the general theorem.

The hypotheses on a relation describe the tests being compared. On
eligible inputs and candidates, those tests respect agreement and
give definite answers. The [last theorem](BranchSpanReturn.lean)
proves these requirements for the exclusion and pinned examples.
It proves the bounds for every relation with those properties. In
particular, the statement does not infer that every predicate on
arbitrary tables is definite. Deciding a covering test requires
finite resolution on both levels. The proof supplies both resolutions
and the upper bounds needed for least counts. An empty set can meet
every success when there are none. The proof still supplies eligible
values for unused places.

The [audit](check_complexity.py) excludes the earlier history
construction and the path thresholds from the dependencies of the
new comparison. The full product and the binary repair are independent
of the minimum and the choice of witness task. The one repair is
uniform across tasks for a fixed original reading. A supplied-answer
reading is uniform over input and candidate pairs for a fixed
relation. It may use the value of that relation. Neither uniformity
claim provides one implementation for a family of depths.

The counts constrain what reaches the final choice. They leave
open the work of forming a reading, transporting it and recovering
the common answer. Equating these counts with admissible interface
entropy, assuming that evaluation is free, or choosing a family
scale would each require further justification. None is used in
the proof. The later [separation by branch count](BranchReturn.lean#L7193)
uses the recovered contact width and counts the original distinctions
that can change an answer.

## Where does minimality enter the pairing argument?

In the [general result](BranchPrefixReturn.lean), the same datum
supplies a minimum depth, a sufficient reading at that depth and a
product for each way of splitting the depth. The universal clause
about a reading at the minimum therefore has instances. The two
explicit tasks have their answer conditions and depths proved
inside the result. The choice of an orientation can change the
second projection. The first projection is determined up to table
agreement by the relation between a terminal and its ancestor.

The [loss comparison](BranchPrefixLoss.lean) allows a fresh second
reading to depend on the entire input. It does not require recording
the lost choices or reconstructing the original value. The proof of
sufficiency constructs a reading that can do more. The lower bound
uses only common acceptance. It applies to the stated geometric
projection of an already minimal reading. Redundant readings and
other ways of obtaining the answer need separate analysis.

## Does the route comparison assume a cost?

The [general theorem](BranchReturn.lean#L19) obtains the marked unit
from the datum. The [route proof](BranchResidualReturn.lean) uses
that solution to supply input levels, candidate levels, witnesses,
selectors and finite resolutions. For each eligible relation it
supplies a depth at the constant start and a least supplementary
depth after any visible reading on a recovered level. A relation
must have definite answers and respect agreement on the levels being
tested. The theorem constructs the archive relation and proves those
properties for it. No assumption of a minimum, replacement, route,
entropy or transition law is added to the datum.

The local term `offsets` compares what can be finished at every
additional depth. `replaces` quantifies that test over every eligible
relation. `chain` closes changes under addition of their allowances
by quantification over predicates, using the same inherited logic as
the count construction. A single change of allowance zero is allowed.
For the lower bound, even the intermediate readings need no finite
level or visibility condition. For attainment, the proof constructs
a visible endpoint on a finite level. An available starting reading
is supplied by the constant unit. The two route tests agree on the
minimum when the endpoint is allowed to vary.

The choice to measure a change by its effect on possible completions
is explicit. The two comparisons follow from the same input marks,
the common answer test and the product of levels. They quantify
distinctions, with no charge for preparing a reading or consulting
the input again. The route proof does not establish a physical
conservation law, equality for every route or a bound on transition
entropy in the full paper. It leaves the internal class question
open.

## From a remaining depth to paths

The new proof uses the existing path rules, admissible input marks,
eligibility and levels. A fixed pair of visible readings can be used
directly exactly when it has the common answer property. The output
rule must respect agreement. The proof constructs that rule using
the finite product and selector, including for tasks with no successful
inputs. The decoder and the way the two paths are combined depend on
the task. No map, decoder, supply of candidates, resolution principle,
path, first reading or threshold enters the datum.

The lower bound on questions tests every supplemental path. Its proof
uses the trace. Normalization may replace the path by a different one
with the same allowances. In contrast, the direct test works on the
original two readings and its dependency check excludes history
construction. In both cases the supplementary path may consult the
input again. The paths count joins and binary questions and permit
entrywise local supply, reuse and relabeling of final branches under
the previously stated rules.

The recovered minimum is a minimum of additional questions with the
total free to vary. The total including parent preparation is sufficient.
No minimum total, storage cost, cost of specifying the decoder or
intrinsic count of crossings follows. The inherited proof rules and
the unresolved passage to families remain as before.

## Comparing the same collection of schedules on both sides

The local variables `P` in `works` and `L` in `generated` range over
all predicates of the indicated types. The former specifies which
legal tasks belong to a family. The latter ranges over collections
of allowable pairs as functions of the input depth. No task predicate,
scale, supplied proof of closure, or preferred growth rate is inserted
in the datum. The comparison forms the least closure of the unit
schedule and the given collection under coordinatewise addition.
Every summand must be a recovered count. Finite addition is motivated
by the earlier path composition theorem. Whether these schedules
define the relevant physical cost is a separate question.

The quantifiers matter. To admit a family on one side, one generated
schedule has to work throughout that family. At each task the total
and question allowances have to be realized together. A checking
path may depend on its supplied candidate. A witness path must
work without that candidate. The two operations may use different
schedules from the same collection. The selector is supplied once
before all levels. It has no additional bound on the work of
evaluating it.

The public `rates` and `selects` clauses are provided by proofs.
The family equivalence tests every initial collection and produces
examples giving each answer. It establishes the exact threshold for
this comparison and leaves the choice of low cost open. It neither
assumes nor derives an identification with an external class. The
proof uses the same inherited quantification over predicates and
logical rules as the locked development.

## Which choice was made at the size comparison?

The proof tests two different objects using the same relation `width`.
An encoding must respect and reflect agreement. The existential encoding
can vary with the target level. No canonical code or inverse is assumed.
The marking family is exactly `binary` from the earlier path theorems,
including stability and a definite answer at every parent. No input
compression law is added. The local predicate `laterAt` puts the path
before the choice of parent. The test for a supplied candidate puts
that candidate first.

The comparison `computed` asks what follows under fixed uses of the
unit, the measured size, sums, products and weakening. Its least-closure
form quantifies over predicates. A smaller schedule may choose any
pairs bounded in both coordinates by an available pair at the same
depth. Membership is needed for **one** schedule across all depths.
The displacement in `bounded` serves only as a proof of a growth
estimate on a subsequence. Existence of this displacement is proved
for every generated schedule using the parent width. Neither a growth
bound nor a preferred scale is a hypothesis of the public return.

The rates used in the late-choice, checking and separation proofs
come from `branch_rate_return`. The exclusion family is specified
by the doubled level, agreement on the candidate level and agreement
of the task with the original exclusions there. No assumption about
the cost of a test occurs in this specification. The separation
uses a legal instance of this very family for each proposed schedule.
The positive result uses the existing family comparison after proving
that the measured input supplies its threshold.

The remaining choice concerns what varies freely, which operations
are charged and what the output must determine. The two derived
sizes have different meanings and give opposite answers for these
paths. No premise identifies either size or the comparison of witness
production with supplied checks with an external complexity class.
The arguments retain the locked logical substrate, including predicate
quantification, and introduce no independent law of logic.

## Does existence need the full return?

The predicate `verdictAt` requires a definite yes or no to whether
there is an eligible candidate. It asks that this bit agree whenever
two inputs give the same final result. It does not require a record
from which every later check can be read. The proof uses `positions`
from the existing index of the parent level. Agreement on an initial
part of that index is maintained through joins. The last probe is
permitted because the recovered selector decides the question on
the restricted candidate level. This probe can depend on the whole
intermediate table. Only its bit needs to leave the path.

For every collection of schedules, the implication from supplied
checking to deciding existence holds for all families exactly when
one generated schedule can cover the pair consisting of the parent
count and the unit, at all depths. The lower bound uses the exclusion
family with its supplied checks already proved. Its proof comes
from `branch_fresh_return`, independently of the upper construction.
The comparison `passesDecisions` concerns this implication. Testing
a given relation on a supplied candidate is a different demand from
testing nonemptiness, so there is no assumed converse on the same
relation. The depth of an admissible candidate set is allowed to
vary independently of input depth.

The exact counts leave open the internal work of probing a table,
the uniform realization of these path rules, and the identification
of the intended input and verifier. The example with one question
does not equate the existence of a definite probe with an efficient
implementation of that probe.

## Primitive height and the cost boundary

The new question comes from a discrepancy in the earlier path counts.
A single question can be asked of a table formed by many joins. Does
expanding a route into the original binary choices change the least
total required by its output? The answer uses the exact equivalences
for `direct`, `returnsViaPair` and `pathAt`. The last class permits
the free reconstruction of a supplied table subject to the existing
entry condition. The equivalence quantifies over the same final map.
It is an existence statement and does not give a bound on building
the replacement tree.

The local equations in `branchLaw` only mention inputs, their marks,
eligible candidates, agreement and the two child tests. Neither a
cost functional nor a solution of these equations occurs in the
datum. The proof supplies `canGive` and shows agreement of every
solution with it on definite contexts. The height bound is a separate
argument. It uses the full pattern construction and finite selection
to prove that the cut is definite and inhabited. `clear` on the
initial context is proved, as is closure under either answer at a
parent. Empty contexts and tasks with no successful inputs are
included. Correctness on a context restricts what has to be answered.
It does not add knowledge of the input to the path.

The three minima in `triple` are witnessed separately on the same
legal task. For the first, the path can be chosen after the candidate
is given. A verification relation accepting every supplied candidate
for the same input would make a different demand. For existence the
answer distinguishes the two cases of having and lacking an eligible
candidate. For construction only success on solvable inputs is
required. A single path answering every later request is compared
separately.

`byDepth` uses the total coordinate of an available schedule. It
does not independently bound the number of questions in the expanded
tree. For every collection of schedules the implication from checking
to construction with this reading is equivalent to the implication
from checking to existence with the earlier two allowances. For the
schedule offering the full total and one question, equality holds
after expansion and fails with the original two allowances. These
results use the same datum and the same exclusion family. The
alternative measurements of the input still give opposite answers.
The proof does not assume that one of these measures of work is
selected, or that every admissible sector has the local path
description. Those are the remaining identifications. The inherited
logical rules and the external proof-data boundary are unchanged.

## One literal reading and independent marks

The source of the next question is the simultaneous quantification
over the probe and the column in the datum. The probe is live. Its
two occurrences of the return table are tied together. At a fixed
entry, that constraint identifies a single square. There is no
premise that every input is given this way. The proof constructs
the marking for every such query, determines the full domain they
describe and compares that domain with the free markings at exactly
the same level.

For a table of the supplied form, a shared positive entry marks
an eligible parent. The comparison uses agreement of tables,
including every name for an eligible parent. The empty marking is
realized at the origin. The target, its square, the crossing and
the test of an entry all precede the comparison with any cost.
The proof of the direct entry law is checked independently of the
selector on markings. Where the proof needs a definite decision
about all marks or the choice of a fallback, it uses the earlier
finite selector. The direct formula does not turn this selector
into a unit-cost operation.

The one-table criteria quantify over domains containing the empty
input and every singleton. This scope is needed for the necessity
arguments. It is proved for the contact inputs, the inputs allowing
one additional fixed parent and the full independent family. On
such a domain the entry rule is local to that domain. In contrast,
the earlier path tests start from the independent inputs and use
the restrictions reached by their questions. An input supplied
from the outset with a correlation can therefore permit a table
that cannot be extended to the full domain. The lower bound on
direct questions only asks for agreement on the contact inputs.
It does not charge the preparation of a record or require a record
of the path.

The verdict predicate tests whether agreement of returned tables
preserves existence. A definite existence test on the eligible
level was already proved. The construction returns more, including
every individual mark. The child predicate uses the original
simultaneous prohibitions and is required on every agreeing version
of the returned table. No explanation of failure is included in
that task. These are two different uses of a shortcut.

The first open implication is whether every admissible transition
makes the same collective information available as its entry
formula, at a branch height controlled independently of the
number of requested entries. The present proof supplies exact
single-query and one-table statements. It leaves open the rules
for obtaining whole tables and for measuring arbitrary compositions
across families. The logical and proof-data boundary is unchanged.

## Repetition of the same return

The initial expression is the two-sided reading in the last clause
of `polar_select`. The varying table appears twice. A fixed live
probe may change at every step. The test also allows intervening
products on the left by any fixed live table. The local predicate
`cycles` describes exactly the sequences being compared by closure
under these operations. Its index counts only the two-sided steps.
This is a question about those expressions. No premise says that
all operations have this form, that a product costs nothing, or
that every two-sided expression is a required physical traversal.

`normalized` records the common live factor, the blank case and the
description at every live input. It is proved for every sequence.
The same positive output of one live input identifies a group of
inputs, counted up to entrywise agreement. Its size recovers the
sequence index. The recipient of a decision need only be given the
final value when the question is constant on these groups. The
factorization in `survives` supplies a predicate by existence. It
carries no estimate for evaluating that predicate.

The second comparison uses the same entry dependence and named
table condition as the preceding section. The necessity statements
range over every domain of definite markings containing the empty
marking and all singletons. The contact inputs are proved to have
these properties. In the combined construction the parameter two,
the route at every depth, the table preparation, the positive column
and the decoder of the original marked parent are all supplied by
the proof. `getMarked` asks only for a marked parent on successful
inputs, and permits any representative of the final table. Even
that request fails after a fixed cell reports existence when there
is more than one eligible parent.

The proof compares what a whole row and a single fixed cell
determine. It leaves open the branch requirements for obtaining
a whole row and the range of operations on arbitrary inputs.
It adds no cost axiom, external identification or premise about
which of these readings a problem must use.

## What needs to be kept after a product?

The original selection still supplies `w`, `ee`, the two faces,
their order and the first turn. The doubling element is the sum
of the recovered unit with itself. A base, a depth, a product and an
input family are variables of the comparison. The combined theorem
instantiates the comparisons on the actual contact family and on all
definite markings. It constructs the positive column, the two factors
and the walk. There is no supplied cost order, decoder, separator,
choice of sign or list of matches.

The relation `takes` permits any preparation that is live or blank
and for which the value of each entry at an input is fixed by one
parent's mark there. The controlling parent can vary with the input
and the entry. The conclusions quantify over these preparations.
We have no derivation restricting every way of reading a table to
such a preparation. The requirement that the domain contain the empty
marking and the singletons is checked for both concrete families.

The height comparison uses `productLayers`. A supplied table starts
at zero, transposition leaves the bound unchanged, and two equal
bounds yield a successor bound on the product. Padding allows the
two sides to have different depths. Every finite product has a bound.
The necessity proof uses the selected unit for all the counts. It
does not consult the walk or take a successful construction as input.
The sign follows from definiteness of a cell, proved by the recovered
pairing and row tests. The upper construction produces a cell of
the opposite sign on the full domain. Its separate parent selector
can use intermediate readings.

A matching row is an existential witness inside `ReadThrough`.
`recoverAt` concerns what can be recovered if that row is supplied.
The existence test itself outputs a truth value and retains no map.
The proof counts distinct possible matching rows up to agreement
across successful inputs. It leaves the work to obtain a matching
row or evaluate the decoder open. Counting products and counting
two-sided returns answer different questions. Neither count is
assumed to measure every allowable derivation.

The same restrictions on inherited host logic apply here. In
particular the universal predicates used to express closure under
products are stated in the host language. These results do not
recover that language from the datum.

The 35 product and matching proofs directly reference 24 host
declarations already present in the selection. The [inventory](../verification/complexity/summary.json)
gives their consumers under `inherited_host`.

| Operation in the proof language | Direct dependencies of the new proofs |
| --- | --- |
| Joint statements | `And`, `And.casesOn`, `And.intro`, `And.left`, `And.right` |
| Exhibiting a witness and using it | `Exists`, `Exists.casesOn`, `Exists.intro` |
| Negation and contradiction | `Not`, `False`, `False.elim` |
| Equivalence of readings | `Iff`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans` |
| Alternatives | `Or`, `Or.casesOn`, `Or.inl`, `Or.inr`, `Or.resolve_left`, `Or.resolve_right` |

## Reading the middle of a product

The product law fixes which inputs can occur in this comparison.
At each depth the proof produces actual factors on the contact
domain and a single column that works in both orders. In the other
direction any two allowed factors giving the specified positive
test already force each admitted marking to contain at most one
parent up to agreement. The comparison uses the empty and singleton
inputs, supplied for the contact domain by `branch_sparse_domain`.

The predicate `readsParents` expresses two facts about a collection
of questions. Each is definite on the domain and determined by one
parent. Every mark can actually be asked. Both facts are proved for
each of four collections. They are the marks themselves, the two
incoming tables' cells, tests of proposed middle names, and the
union of such cell and name tests across all successful products.
A different product may be used at each node. The proof of these
facts and of the exact support criterion precedes the selection of
a successful witness or a family schedule.

The output relation `L` ranges over arbitrary requests. The proof
tests it on every representative agreeing with the delivered table.
A support consists of definite parent membership, a recovered
indexing within the allowance, one answer on the remaining inputs
and an answer for each tested parent on inputs marking that parent.
No external order, enumeration, fallback, cost schedule or map of
middle names is required. The converse proof constructs the path
by deletion from the indexing. In the application to a legal task
the witness labels use the existing selection with the candidate
predicate restricted to its own level. A failure still requires an
eligible candidate in the construction comparison.

The family comparison uses `works`, `byDepth` and `generated` from
the earlier development. It quantifies over every starting collection
of schedules. The threshold has opposite outcomes on two existing
collections, so neither outcome is assumed for the paper's scale.
The new comparisons count yes or no answers to the specified tests.
They do not assert that every permissible operation decomposes into
such tests or that one test carries a fixed entropy charge.

As throughout the module, the host provides propositions, predicates,
binding and logical rules for the proofs. In particular the universal
predicate in `inquiries` is how this Lean statement describes the
closure under splits. The [inventory](../verification/complexity/summary.json)
records the direct dependencies for each theorem under `inherited_host`.
The original three binder domains remain fixed.

### Holding the record fixed

`contactSize` is the least width for an agreement-preserving and
agreement-reflecting representation of the whole contact record
family. The existence and lower bound use the earlier indexing
and recoding theorems. The expression `computed` specifies the
comparison with polynomial allowances. The theorem quantifies over
all schedules generated by that expression. It proves neither
that the datum chooses this comparison nor that the width of a
name is the effort needed to obtain it.

`productTests` requires definite agreement in both orders at the
specified entry and the earlier restrictions on the factors.
`branch_inquiry_filter` supplies the factors and definiteness for
each part used by the path. The proof of descent uses the already
derived disjoint halves of the level. The shared bound in
`branch_inquiry_choice` holds for every task family under the same
eligibility conditions as the individual test bound. A path can
depend on the level and the task. The proof supplies no cost for
preparing different questions, selecting their descriptions or
performing the internal match. It assumes no oracle as a premise
of the datum. It compares two specified collections of observations.

The contact triple uses only the original relation, row agreement
and the selected arithmetic. Its construction is independent of the
schedule comparison. No planar embedding, adjacency map, coloring
rule or correspondence with an external decision class enters the
proof. A global assignment of three labels does not follow from
the local obstruction to a fourth contact.

## Reading an unmodified source

`atStage` describes the ancestor by the level relation. It does not
assume access to a stage as an input. `branch_source_chain` proves
the starting and successor equations. `observes` requires one entry
to agree with the question for every representative of a marking,
including all live tables representing absence. `downward` uses the
recovered predecessor count for each reading. It is a specification of
the paths exhibited by the proof. The lower bound uses the larger
collection `inquiries` with arbitrary `respectsMarks` tests. This
includes every definite question preserving agreement on the eligible
parents. `labelsHere` is proved equivalent to attainability. It is
discharged for each of the three requests by `branch_source_tasks`.

The lower bound for retaining all marks does not require witnesses
for an arbitrary class of searches. It applies to the original
`appears` relation. The upper bound permits any final answer label
that works on the remaining input class. The proof of the fixed stage
order supplies the observations and a finite path at each level. It
gives no general bound on the number of labels in the entire path
description or on the cost of each whole-table composition.

The source tests are independent of the earlier preparation that
restricted the union to a selected set. The dependency audit checks
this for the initial table, stages, entries, fixed-probe classification,
descent and the two lower-bound ingredients. No new carrier or
primitive logical rule enters the general proof.

## Products on the same unchanged union

`poolTerm` quantifies over closure under the given pool, fixed live
or blank tables, reversal and the original product. The three forms
are derived in `branch_pool_normal`. The input may itself have many
distinct members and lack the supplied form. There is no premise
that a member has been chosen or that all members agree. The support
proof needs the empty answer to be definite. `branch_pool_split`
derives it before any selection on the markings. `branch_pool_count`
uses the existing selector solely for definiteness of the finite
alternatives, without assigning a price to that selection.

`poolBound` is an independently stated test on sets of parents.
The necessity proof uses the empty marking and each singleton in
the specified domain. The sufficiency proof works without those
inclusions. The full domain is exhibited by `branch_sparse_domain`.
No input width for arbitrary subcollections is assumed.

`siblings` copies the answer through the original square. The two
distinct roots exist and the inherited marks are binary. The literal
cell result covers all independent marks. The comparison of families
then uses the earlier contact domain, with `contactSize` unchanged
because the two unions distinguish precisely the same records. The
cost counted is the number of answers along one path. The proofs
neither account for all paths at once nor charge one answer for
building a whole relation. The first unresolved step for this
comparison is whether an entrywise reassignment can itself be
supplied to a whole-row match at the required intrinsic bound.

`respectsPools` compares a proposed operation with the original
square on every live table and with unions of live tables. These
are tests on a candidate. `branch_pool_union` constructs the
candidate `memberSquare` from common entries and the original
product, proves both properties, and proves uniqueness on pools.
The statement does not promote every table to a live one or
require the original square to distribute over a union.

`branch_pool_extension` supplies this candidate in the same proof
as the repeated calculation and the sharp lower bound. Its
`memberSteps` count is the number of compositions on tables.
Each parent question is given by two child questions, with both
columns independent of the marks. The comparison between a fixed
cell of a product and a cell of this operation uses independent
child marks, including the pair. Symmetry is needed for the reverse
trip to restore every mark. It is a conclusion in the equivalence,
and is not required for the test of existence.

## Exposing the middle row

The proposed probe is checked against the matching operation
already in the datum. The comparison at Q is an equivalence.
Independence of row names is required only for pointwise uniqueness
of an arbitrary probe. The exhibited probe is row agreement.
The presence calculation reads column $o$, whose $Q$ row is blank,
at the live unit $e$.

The closure in `matchTerm` is a comparison of observations. It
contains the two fixed relations on the original Q, and does not
grant the ability to form arbitrary tests on intermediate tables.
The `blocked` and `flat` properties occur on the conclusion side
of the classification. No requirement to have either property is
placed on the input. The two collections in `batch` suffice because
a nonempty copied marking has distinct positive children. The
answers need only be constant separately on each collection.
The proof of `branch_match_literal` uses no selection on the input.
Passing from failure of sparsity to an affirmative existential
reading in `branch_match_presence` uses the earlier derived
selector to establish definiteness. That selector is absent from
the expression whose cell is read.

The first split supplies an actual request with a definite check,
without presupposing a count for any route. The support lemma
selects a path in an existing tree for the lower bound. It does
not require the input to follow that path. The upper bounds build
trees on the whole copied input. The auxiliary schedule is derived
from the two sum generators in the original comparison. The
zero-depth case is covered even for schedules with no offer there.

The positive and negative results concern the same domain of
records and the same family, with different operations made
available. The theorem does not infer the cost of exposing a
matching relation, or that these operations exhaust the diagrams
obtainable from the datum. No internal or external class equality
is assumed.

## Using the selected faces together

The additional conclusions use the same $Q,e,o,K$ already supplied
by the common selection. The reference $G$ is a local expression
for the union of $Q$ with the incidence of $K$. No new return
datum is applied to $G$. Preservation of directions, both sets
of views, the exact product and the criterion for uniqueness
are proved from the original data. The positive-column test
quantifies over supplied witnesses. Its converse constructs such
witnesses from a positive match.

The variable parent and its partner union are compared in a local
relation. The proof identifies all members of the latter, proves
its existence and uniqueness, and establishes that the supplied
copied input has this relation to the parent union. The earlier
selector is used in proving the description of contact records.
It does not occur in the chain of self-compositions. Neither the
separate member operation nor a prepared restriction is used to
evaluate a stage.

The stage index, the count of binary observations and the work of
implementing a full-row comparison are distinct. The chain starts
at the supplied table, and the only successor is its square relative
to $G$. A descending path of height $n+1$ reads at most one cell
at each of the first $n+1$ stages. Necessity for record recovery
allows any stage order. The request comparison reuses the existing
legal requests, the same copied records and the earlier family.
It leaves the cost of realizing these matches and the completeness
of the request domain open.

## What remains when only some squares are available?

The source restriction, the two selected faces and the binary observations
are the same as in the preceding comparison. The additional variable is
the height through which a route can read. The input is always available.
All heights, widths, path lengths and the split of the depth use the
existing relational counts. The part sizes follow from nesting and the
two-way cell description. The proof derives both the lower bounds and
the routes attaining them from this description.

The blank is included in the record count. A candidate is required to be
eligible on every input and marked whenever a mark exists. The extra
observation argument uses the answer on the blank input and disjointness
of distinct live tables. It requires neither a predetermined choice of a
marked parent nor an oracle deciding which candidate leaves are reachable.

The stage relation is quantified in the conclusion. The comparison
specializes it to the first half and to every stage. Both cases use the
same datum, input size, polynomial operations and meanings of verification,
construction and decision. No access relation, budget bound, selector or
request family is supplied as a new argument to the root. The cost of
implementing a full-row match and the identification of a universal
computation model remain open. The finite enumeration in the regression
tests checks the illustration independently and supplies no proof data.

## What fixes a single answer after repeated squares?

The starting relation is the union of the two faces already selected
at the same unit. Both factors in each square are the same represented
input. Possibility of a middle name is quantified over all such inputs.
The proof derives the two possible rows before taking a particular
input. It derives existence of an orientation and allows any orientation.
No map choosing preferred representatives is an argument to the root.

The level, count of rows and minimum width use the earlier internal
power and counting laws. Replacing a row by a name with the same
contacts preserves the comparison. The proof of the lower bound
allows different columns and repetitions. It uses neither the
endpoint list constructed for the upper bound nor a premise asserting
the existence of a shortest list.

For a fixed active output, the lower bound is for lists whose agreement
with the blank fixes that output. The upper bound supplies one list
working on every represented input. The positive contact preserving
all stages on a live input may depend on that input. The result does
not identify preparing a reading with a single primitive operation,
or show that every possible computation must present its input in
this form.

A finite illustration in the tests uses sixteen row names in opposite
pairs and eight translations, plus a blank. It compares entire rows,
groups identical raw readings across columns and tries all subsets of
these readings. This illustration supplies no proof data and makes no
claim that a finite cycle models the full datum.

## When does the answer on the blank determine the cost?

The input domain remains the blank and the records of one marked
parent at the recovered level. No observer or assignment of costs is
an argument to the general root. The proof compares raw contacts,
arbitrary definite questions respecting mark agreement and the
previously derived square readings. The size of a fixing list is an
internal count, with the earlier equivalence on names of a slot.

For a prescribed output the proof distinguishes agreement on marks
from dependence on a fixed list at the blank. Both are necessary and
together suffice for a raw route. In particular, the proof of the
converse for a bit does not extract a decision rule for an arbitrary
proposition stored in a leaf table. Each legal check supplies the
required definiteness. For existence the proof uses the recovered
choice on the answer level. These supplies also decide the validity
of a proposed default.

Membership in the set of changed parents is invariant under changing
a name, and definite on the level. The earlier subset theorem supplies
its count. The count comparison for construction quantifies over all
valid blank answers. No rule choosing a distinguished answer or a
distinguished route across depths is assumed.

At each generated scale a shared allowance for depth and list size
can be squared in the same family of allowances. Neither the count
criterion nor the simulation uses the later separation between
families. The width used for that separation is the recovered contact
width. The different comparison with unrestricted access to square
readings changes what one observation can reveal.

The independent finite test enumerates all 1,024 assignments of
accepted answers to the blank and four single marks when two candidates
are available. It minimizes depth directly over raw tests. It supplies
no data to the Lean proofs.
