# Which hypotheses are already supplied?

**The named Lean datum already implies the four-step cycle.** It also supplies the ingredients for the joint placements. The old proof supplies the negative unit and its square root together. No extra choice of an imaginary unit is needed.

The [selection and assumption report](SELECTION.md) covers uniqueness of the actual kernel equation, the power calculation and the role of the observation rule.

## How does the admission proof use its inputs?

The [criterion on the original points](../fold/FoldAdmission.lean#L106), [recorded equivalence](../fold/FoldClosure.lean#L74) and [iteration criterion](../fold/FoldHistory.lean#L71) each quantify only a type and a relation outside the equivalence. The [transition proof](../fold/FoldAdmitted.lean#L76) takes exactly admission and a full reply as proposition inputs. It derives the named datum, then proves that agreement of contacts and exact agreement of entries are equivalent in this setting. The [closed instance](../fold/FoldClosure.lean#L108) constructs a table and an actual reply with no outer parameters.

The [audit](reflection.py) checks the argument types, proof dependencies and independence from the arithmetic search proofs. It also rejects a dependency on the existence construction in the general equivalences. [Regression tests](test_audit.py) substitute the datum for admission and insert a model dependency to check that these changes are detected.

## What has to be assumed before geometry?

The [column reduction](../fold/FoldColumn.lean#L111) has only a type, three points and a table as parameters. It is an equivalence about the equation. The contact and label conditions on the right still need to be proved for a proposed table. The audit excludes the geometric frame, whole comparison, a prior return and the named datum from this proof.

The [matching example](../fold/FoldMatching.lean#L31) is a closed theorem. It proves exact preservation under a nonidentity symmetry defined by readings of the table, a fixed unit, and expansion of every nonempty finite record. It disproves whole comparison and the named datum for that table. It tests specific consequences of the [short proposal](../DATUM-IN-ENGLISH.md#the-short-version). The example supplies the comparison function directly. [It fails admission](../fold/FoldHistory.lean#L96) and has no predecessor under reconstruction.

## How much symmetry does reproduction require?

The [unmarked criterion](../fold/FoldRecorded.lean#L31) and [two-face criterion](../fold/FoldReproduce.lean#L32) each have just one proposition input, whole comparison. Each concludes an equivalence with the datum on the contact relation. The [column criterion](../fold/FoldEcho.lean#L75) takes a return at specified marks. The [closed model](../fold/FoldReproduce.lean#L108) has no binders. The [arbitrary-relation criterion](../fold/FoldReproduce.lean#L57) uses a contact correspondence and explicitly retains the distinction of scalar names.

The [change of center and composition test](../fold/FoldTwice.lean#L124) takes the carrier, relation, reference and blank as parameters. Its 186 declarations use no marked chart. The [two-entry implication](../fold/FoldSparse.lean#L25) uses 102 declarations, and [exchange from two entries and the remaining motion tests](../fold/FoldSparse.lean#L76) uses 240. Neither requires a full table return, a trial or a spine. The [inventory](reflection.tsv) lists the binder types and proof dependencies.

## Does keeping earlier relationships force a second direction?

The [finite extension criterion](../fold/FoldBatch.lean#L117) is a theorem with only the carrier and relation as parameters. Its [construction](../fold/FoldBatch.lean#L77) has one proof argument, the named datum. The [closed instance](../fold/FoldBatch.lean#L143) and [decision equivalence](../fold/FoldGrowth.lean#L163) have no outer binders. The [report](reflection.tsv) records both this input difference and the suppliers used by each argument. The [guide](../fold/README.md#what-a-growing-record-has-to-reproduce) distinguishes adding scalar answers from adding rows that reproduce earlier comparisons while giving new readings.

## What selects the two contact values?

The [local pairing](../fold/FoldPairing.lean#L120) and [length theorem](../fold/FoldAdjoint.lean#L87) each have one proposition argument, the local test. The [two-row criterion](../fold/FoldLevels.lean#L20) quantifies over the carrier and relation and takes no proposition arguments. The [contact values theorem](../fold/FoldLevels.lean#L34) takes the named datum alone. The [existence theorem](../fold/FoldLevels.lean#L87) has no parameters and uses the constructed model. See the [proof guide](../fold/README.md#one-pairing-and-two-contact-values).

## Which unit comparison suffices?

The [one-entry criterion](../fold/FoldUnit.lean#L51) has two parameters, the carrier and the contact relation. It has zero proposition arguments. Its proof uses 3,211 declarations, including itself. The [one-entry proof](../fold/FoldUnit.lean#L21) identifies the reconstructed table as a member of the unique ordered pair at the recovered unit. It uses the geometric tests built into reconstruction.

The [current replay](reflection-totals.tsv) checked 17,000 input declarations and generated another 122 recursors. Of the 13,312 theorems, 224 have no outer binders, 1,584 have no proposition arguments and 11,728 have one or more. The 37,357 proposition arguments count repeated occurrences. The [additional inventory](reflection.tsv) lists all 196 additions to the previous replay. It includes 162 more theorems, 115 of them in the 29 [new modules](../fold/README.md). The comparison excerpt is [available separately](../logic/ComparisonCore.txt). The line numbers for ComparisonCore refer to that assembled source. The [status by source line](logic-status.tsv) matches the original 26 local logic declarations against this replay and identifies the two exclusions.

Run `python3 -B paths/reflection.py` to check the current and preceding receipts, compare all previously reported edges and classified binders, and verify the input boundaries. The [constructed model](../fold/FoldUnitSearch.lean#L67) has zero parameters and hypotheses. It records a criterion for arithmetic completeness. The unrestricted implication remains open.

## Is the sentence itself recovered?

[The proof for the datum](DATUM.md) separates existence, recovery from geometry and verification of a recorded theorem. The [dependency table](datum.tsv) checks all three paths. The saved kernel replay applied the recording and two-face verification rules to every theorem in this table. The definitions and proofs listed here use zero declarations from the arithmetic search and probe inputs. Run `python3 -B paths/combined.py` to check the table against the receipt.

[Returning from either face](DATUM.md#returning-from-either-face) explains the two entry proofs and the scale equation. The [expanded replay](expanded-totals.tsv) checked 16,804 input declarations. Of 13,150 theorems, 212 have no outer binders, 1,550 have no proposition arguments and 11,600 have at least one. Counting repeated occurrences gives 36,897 proposition arguments. This count measures the inputs of individual proofs, including intermediate lemmas.

The [new inventory](sentence.tsv) covers 22 return and scale theorems. The [complete list of additions](extensions.tsv) also includes 50 arithmetic declarations and 24 generated declarations. Run `python3 -B paths/sentence.py` to compare both receipts, check every prior dependency and classified binder, and verify that the 22 theorems use none of the arithmetic search or probe declarations.

## Original combined premise inventory

The [combined counts](combined.tsv) add 1,464 signed theorems, 248 probe and arithmetic theorems and 98 helpers to the earlier archive, with no duplication. The [source crosswalk](signed-coverage.tsv) maps each of the 1,464 signed theorems and 126 definitions to its module and line. The [second crosswalk](search-coverage.tsv) gives the source and replay names of the 355 declarations from the nine probe and twelve core modules. All these declarations passed the standalone check. Verification in each original module context is still pending. The [geometry index](geometry.tsv) lists all 125 outer clauses of the recorded geometry, each with its statement and proof lines. The [readback audit](SELECTION.md) describes the separate kernel tests.

For the original 13,088 checked theorems together, 207 have no outer binders, 1,542 have no proposition arguments and 11,546 have at least one. There are 36,743 proposition arguments counted with repetition. This number includes routine local conditions such as the inputs of a multiplication. It does not count independent mathematical assumptions. The [selection](../signed/SignedExactPowers.lean#L156), [arithmetic](../signed/SignedExactBits.lean#L204) and [geometry](../signed/SignedExactGeometry.lean#L158) results each take one proposition argument, the same named datum. All three proofs are independent of the existence model. The [geometry model](../signed/SignedExactGeometry.lean#L218) then instantiates the theorem on a constructed relation with no hypotheses.

The [common model](../signed/SignedExactCommon.lean#L33) has zero outer binders. It uses one pair throughout equation selection, arithmetic, measurement and recording. Its dependency graph contains 11,450 declarations including the theorem itself. The audit checks the presence of the recovery proofs in this graph and rejects a proposed extra input even if it is a data parameter.

The [new test](../signed/SignedExactScan.lean#L10) imports only Init. Its dependencies are exactly thirteen logical names, including constructors. The [frame proof](../signed/SignedExactProbes.lean#L71) uses 437 declarations, excluding the named datum, scalar sum, product and pairing. The [forward recovery](../signed/SignedExactProbes.lean#L121) uses 2,139 declarations. The [combined report](combined.tsv) counts these sets separately. The [equivalence with the named datum](../signed/SignedExactProbes.lean#L211) quantifies only the type and relation as parameters. Noncollapse is explicit inside the equivalence. The [recording equivalence](../signed/SignedExactNull.lean#L105) takes the test at two supplied names, then compares existence of a true reading with existence of a record. Its closure contains 4,197 declarations and excludes the constructed existence proof. The [audit](combined.py) checks these binder shapes and verifies the closed separation examples.

The [one-direction argument](../signed/SignedExactTableDirection.lean#L23) uses 131 declarations, including 71 theorems. It takes local exchange, a live point and a ray missing its column. The audit excludes the named datum, full exchange, the existence model, returned solutions and the double-negation argument from this proof. [Restoring the table](../signed/SignedExactTableDirection.lean#L110) uses two proposition arguments, local exchange on its links and whole comparison. The [strength of the general ray rule](../signed/SignedExactTableSlice.lean#L170) has no parameters or hypotheses.

### Tracing a single proof

The [declaration inventory](declarations.tsv) gives one row for each of the 16,708 replay inputs. It covers the 13,088 theorems and every definition, constructor, inductive and recursor included as an input. The 121 additional recursors generated during replay are counted separately. IDs are local to this version.

Search the name column for `hs_exact_action_algebra`. Its five proposition arguments are shown as triples of binder position, binder name and head. A numeric head refers to another declaration ID. The labels `forall` and `other` follow Lean’s classifier. The direct dependencies column contains the IDs used in the type and proof or defining term. A dash in the binder columns means the declaration is outside the theorem inventory. A theorem with zero proposition arguments can still have data parameters.

Filtering the `action_algebra` column to 1 gives the entire 90-declaration multiplication proof. The other flags trace the two-order comparison, the frame, the equivalence with the named datum, and the return on every admitted middle point. These sets overlap. The [stage totals](combined.tsv) include the theorem at the head of each proof.

A [separate scalar proof](../signed/standalone/Actions.lean#L133) reuses eight definitions and eight theorems from that column. The [five scalar theorems](../signed/SignedExactActions.lean#L21) also enter the replay. Filter `scalar_laws` for the 61 inputs used by the general law, including 22 theorems. The [verifier](../signed/verify_actions.py) checks the shared source blocks and the [saved axiom lists](../signed/standalone/actions-check.txt). The final theorem takes three propositions. They assert a blank row, single placements and order agreement. See the [proof guide](SELECTION.md#the-scalar-line-alone).

The [outside point comparison](SELECTION.md#what-an-outside-point-supplies) has four more filters. `local_possible` yields double-negated exchange from the shorter test. `local_selection` constructs a candidate and proves the condition for a solution there. `slice_choice` varies the carrier inside any given full model. `local_rule` uses one actual model to prove the equivalence with excluded middle. The first three closures exclude the archived existence theorem. The [regression tests](test_audit.py) reject an extra premise in any of the key steps.

## Starting at the named datum

[ReturnInput.datum and ContactInput.datum](../../work-intrinsic-return-one-contact/ReturnSingleLiteral.lean#L54) are equivalent. The [older existence theorem](../../work-intrinsic-return-one-contact/ReturnSingleLiteral.lean#L62) constructs a carrier and a relation satisfying the latter. For any given relation Q satisfying it, use

```lean
have phase := op_prior.mpr h
have rows := (rw_joint.mp phase).1
obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp rows
```

[op_prior](../../work-intrinsic-return-one-phase/ReturnOneLiteral.lean#L86) keeps Q fixed. [rw_joint](../../work-intrinsic-return-row-datum/ReturnRowJoint.lean#L69) also supplies an older frame, which the first projection discards. [rw_literal](../../work-intrinsic-return-row-datum/ReturnRowLiteral.lean#L73) exposes all witnesses of the [row sentence](../../work-intrinsic-return-row-datum/ReturnRowInput.lean#L8) together. The [archived quarter-turn proof](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticNegation.lean#L412) takes only this row sentence. Its simultaneous motion has square equal to additive reversal and exact period four on each nonblank row.

The following implications use the same witness w. This matters when several conclusions must hold at the same unit.

| Question | Where the proof gets the answer |
|---|---|
| Does the unit have a distinct opposite? | [an_group](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticNegation.lean#L46) supplies d with e + d = o. [an_distinct](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticNegation.lean#L151) separates their rows. |
| Why is d self-inverse? | [an_left](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticNegation.lean#L71) identifies multiplication by d with taking an additive opposite. Since d + e = o, d² = e. This acts inside the geometry. Multiplying every kernel reading by d would change the unit reading. |
| Where do the six placements come from? | [rw_grid](../../work-intrinsic-return-row-datum/ReturnRowBase.lean#L38) gives a two-step path e → u → a for each nonblank axial a. Use it also for b to obtain p. Evaluate u on p to obtain t. [ah_reverse](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticField.lean#L41) gives p acting on u with that very same t. [hs_exact_roots](../signed/standalone/Exact.lean#L2219) converts the two squares and both mixed products into the six placements under its structural hypotheses. |
| Which part is required for the cycle? | [an_quarter](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticNegation.lean#L342) uses the path at d. The [standalone argument](../signed/standalone/Exact.lean#L2285) uses only the equal-target instance of the placement condition. The stronger requirement for arbitrary pairs matters for other conclusions. |
| Is there another route? | [mg_from_input](../../work-intrinsic-return-unit-forms/ReturnUnitSynthesis.lean#L53) obtains a chart satisfying Start, axial roots, both signs, and a bridge preserving the specified marks, possibly with flipped incidence. The chart carrier can differ from the original one. |
| Are the scalars total and invertible? | [am_total](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticAction.lean#L113) applies to every aligned scalar and every input. [am_inverse](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticProduct.lean#L101) gives both inverse laws for nonzero scalars up to row equality. |
| Are orthogonality, blank classification and turning available? | The marked input has a perpendicular pair. [rsl_nf](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticSlides.lean#L38) and [am_one_live](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticAction.lean#L52) give nontriviality. [rs_back](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticShift.lean#L48) reverses the perpendicular comparison. [ag_classify](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticGroup.lean#L94), [ra_local](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticOrigin.lean#L53) and [rw_outside](../../work-intrinsic-return-row-datum/ReturnRowReflect.lean#L136) supply classification, turning and failure of universal alignment with the mark. |
| What is known about dimension? | [rd_three](../../work-intrinsic-return-row-area/RowDepth.lean#L105) constructs three strict intersections with contact rows and [rd_no_four](../../work-intrinsic-return-row-area/RowDepth.lean#L90) excludes four. [rd_from_rows](../../work-intrinsic-return-row-area/RowDepth.lean#L252) already gives the count 1 + 1 + 1. [ah_geometry](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticGeometry.lean#L64) recovers the pairing and two-coordinate description. This does not identify a completed external field. |
| What about the whole tables? | [rax_input](../../work-intrinsic-return-row-area/RowAreaReturn.lean#L68) gives a pair. [ac_total](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticCubic.lean#L121) gives a unique row for each answer. The [proof for the named datum](../signed/SignedExactSelection.lean#L200) uses the recovered axis condition to strengthen this to literal uniqueness of the output point. [Paired preservation](../signed/SignedOrbitTables.lean#L52) and [mutual reconstruction](../signed/SignedMate.lean#L99) passed standalone replay. |
| Does the record have to grow? | The [finite growth theorem](../signed/SignedUnitGrowth.lean#L80) requires a finite earlier record containing the unit and answers to the specified requests in the later record. [Availability on the carrier](../signed/SignedUnitGrowth.lean#L97) does not ensure a given record contains those answers. The [predecessor theorem](../signed/SignedPrior.lean#L56) concerns a fixed comparison, with no earlier physical time implied. |

The new [marked composition](../signed/SignedExactBridge.lean#L143), [row composition](../signed/SignedExactBridge.lean#L178), [named datum composition](../signed/SignedExactBridge.lean#L193) and [existence corollary](../signed/SignedExactBridge.lean#L317) passed the [standalone kernel check](../signed/standalone/bridge-premises.tsv). Their full module imports have not been compiled together. The existence corollary is about some carrier. It cannot select a unique carrier or a unique physical state.

The [single table conditions](SELECTION.md#recovery-from-a-single-table) are each equivalent to the named input on arbitrary $Q$. The [recorded model](../signed/SignedExactSingle.lean#L168) uses 12,329 declarations, including itself, and has no outer binders. The [growth proof](../signed/SignedExactSingle.lean#L127) takes just the named input on $Q$. The audit checks for additional data arguments as well as proposition arguments and verifies that the general proof does not use the constructed model.

## When changing the starting point matters

* The [edge](../../work-intrinsic-return-row-coordinates/CoordLiteral.lean#L86), [transverse](../../work-intrinsic-return-row-interchange/InterSelect.lean#L70) and [unscaled](../../work-intrinsic-return-row-unit/UnitSelect.lean#L83) inputs each imply rows and conversely. With a unit already specified, [un_support](../../work-intrinsic-return-row-unit/UnitReturn.lean#L42) keeps that very mark. With an unmarked input, an existential conclusion only promises some suitable mark.
* The converse from rows to the old named datum fails in general. The [identity action criterion](../signed/SignedExactProbes.lean#L227) gives the exact extra test on a direction. On links of a table satisfying whole comparison, [the converse holds](../signed/SignedExactAdmission.lean#L46). [rax_model](../../work-intrinsic-return-row-area/RowAreaModels.lean#L42) gives rows and a solution with no old frame. Reversing rw_joint would require that frame.
* For Start, [joint_degree_minus](../../work-intrinsic-paired-recovery/JointDegreeOpposite.lean#L44) and [pure_axis_pair](../../work-intrinsic-return-closure/ReturnPureAxis.lean#L77) give the sign in the original product and the paired action. The [checked proof](../signed/SignedExactBridge.lean#L221) transports the sign, identifies the placements with roots on the scalar axis and [applies the cycle theorem](../signed/SignedExactBridge.lean#L299). For ReturnsAt the [joint test](../signed/SignedExactBridge.lean#L288) pairs the intermediate operator condition with a response at (3,2) for every point. The [real](../../work-intrinsic-growth-closure/ClosureLimits.lean#L37) and [skew](../../work-intrinsic-growth-closure/ClosureLimits.lean#L53) examples show why both tests matter. The [table condition](../../work-intrinsic-return-symmetric/ReturnSymTable.lean#L40) also supplies full closure given ReturnsAt.
* A different [incoming-contact walk](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticPeriod.lean#L157) can collapse to period two when Q e e. This does not contradict the simultaneous quarter turn on nonblank rows.
* The [short English principle](../DATUM-IN-ENGLISH.md) describes exact preservation of the rule and its unit. The [named Lean input](../prior/ReturnSingleInput.lean#L8) contains further relational clauses. An implication from mere equality of before and after readings to those clauses has not been established. A failed single-table example cannot rule out the full dual constraint.

## Audit method and limits

The [source census](coverage.tsv) covers 24,707 Lean paths in this copy, with 9,019 distinct bodies by SHA-256, plus 26 fragments. It excludes dependency and build caches, Git data, external symlinks and compressed snapshots. Of the distinct Lean bodies, 3,588 lie outside the 5,431 signed imports. The [source counts](source-counts.tsv) and [mixed occurrences](mixed.tsv) include text in proofs and comments. A location is a lead for inspection. Some paths represent historical versions of the same proof.

The audit verifies the saved manifest hashes for the predecessor's dependency graph, binder data, proof index and replay log. It checks references for 14,313 declarations and inspects all 31,361 outer proposition arguments in 11,278 theorem types. Of these theorems, 9,974 have such an argument. A data argument can also carry mathematical structure. There are 77 earlier project modules outside the signed imports. The [symbol index](symbols.tsv) separates proposition arguments from result occurrences, including occurrences under negations and implications. The [selected dependency closures](proofs.tsv) include both type and proof dependencies. The [earlier replay](../../work-intrinsic-return-row-orbit/independent.log) was run previously. This audit reads the saved data without launching a new Lean process.

The [direct steps](steps.tsv) preserve the same relation Q. They recognize simple implications, both directions of equivalences and forward projections of conjunctions, including some existential statements. The [routes](routes.tsv) give one shortest path per reachable ordered pair. There are 32 distinct starting forms reaching rows in this restricted search. The search leaves out general dependent applications, renaming, conversion and most combinations of several hypotheses. It is a discovery aid. No absence of a path counts as an independence result. To assess an apparent new assumption, check the exact statement, common witnesses, starting input and the direction of each step. Check whether a reconstructed result relies on the very condition being sought.

From the parent directory, run

```sh
python3 -B paths/test_audit.py
python3 -B paths/selection.py
python3 -B paths/audit.py
python3 -B paths/audit.py --find ContactInput.rows am_mul
```

The query reports mentions in saved results, matches split across theorem arguments and results, and textual candidates across the copy. It finds an_from_rows even though rows appears in the premise and am_mul in the conclusion. After reviewing an intentional source change, regenerate the tables with `python3 -B paths/audit.py --refresh`.
