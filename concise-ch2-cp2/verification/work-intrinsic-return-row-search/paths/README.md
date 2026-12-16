# Which hypotheses are already supplied?

**The named Lean datum already implies the four-step cycle.** It also supplies the ingredients for the joint placements. The old proof supplies the negative unit and its square root together. No extra choice of an imaginary unit is needed.

The [selection and assumption report](SELECTION.md) covers uniqueness of the actual kernel equation, the power calculation and the role of the observation rule.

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
| What about the whole tables? | [rax_input](../../work-intrinsic-return-row-area/RowAreaReturn.lean#L68) gives a pair. [ac_total](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticCubic.lean#L121) gives a unique row for each answer. The [draft for the named datum](../signed/SignedExactSelection.lean#L200) uses the recovered axis condition to strengthen this to literal uniqueness of the output point. [Paired preservation](../signed/SignedOrbitTables.lean#L52) and [mutual reconstruction](../signed/SignedMate.lean#L99) are signed drafts. |
| Does the record have to grow? | The [finite growth draft](../signed/SignedUnitGrowth.lean#L80) requires a finite earlier record containing the unit and answers to the specified requests in the later record. [Availability on the carrier](../signed/SignedUnitGrowth.lean#L97) does not ensure a given record contains those answers. The [predecessor draft](../signed/SignedPrior.lean#L56) concerns a fixed comparison, with no earlier physical time implied. |

The new [marked composition](../signed/SignedExactBridge.lean#L143), [row composition](../signed/SignedExactBridge.lean#L178), [named datum composition](../signed/SignedExactBridge.lean#L193) and [existence corollary](../signed/SignedExactBridge.lean#L320) are source drafts. Their imports have not been compiled together. The archived results above and the checked standalone implication provide separate evidence. The existence corollary is about some carrier. It cannot select a unique carrier or a unique physical state.

## When changing the starting point matters

* The [edge](../../work-intrinsic-return-row-coordinates/CoordLiteral.lean#L86), [transverse](../../work-intrinsic-return-row-interchange/InterSelect.lean#L70) and [unscaled](../../work-intrinsic-return-row-unit/UnitSelect.lean#L83) inputs each imply rows and conversely. With a unit already specified, [un_support](../../work-intrinsic-return-row-unit/UnitReturn.lean#L42) keeps that very mark. With an unmarked input, an existential conclusion only promises some suitable mark.
* The converse from rows to the old named datum fails in general. [rax_model](../../work-intrinsic-return-row-area/RowAreaModels.lean#L42) gives rows and a solution with no old frame. Reversing rw_joint would require that frame.
* For Start, [joint_degree_minus](../../work-intrinsic-paired-recovery/JointDegreeOpposite.lean#L44) and [pure_axis_pair](../../work-intrinsic-return-closure/ReturnPureAxis.lean#L77) give the sign in the original product and the paired action. The [new draft](../signed/SignedExactBridge.lean#L224) transports the sign, identifies the placements with roots on the scalar axis and [applies the cycle theorem](../signed/SignedExactBridge.lean#L302). For ReturnsAt the [joint test](../signed/SignedExactBridge.lean#L291) pairs the intermediate operator condition with a response at (3,2) for every point. The [real](../../work-intrinsic-growth-closure/ClosureLimits.lean#L37) and [skew](../../work-intrinsic-growth-closure/ClosureLimits.lean#L53) examples show why both tests matter. The [table condition](../../work-intrinsic-return-symmetric/ReturnSymTable.lean#L40) also supplies full closure given ReturnsAt.
* A different [incoming-contact walk](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticPeriod.lean#L157) can collapse to period two when Q e e. This does not contradict the simultaneous quarter turn on nonblank rows.
* The [short English principle](../DATUM-IN-ENGLISH.md) describes exact preservation of the rule and its unit. The [named Lean input](../prior/ReturnSingleInput.lean#L8) contains further relational clauses. An implication from mere equality of before and after readings to those clauses has not been established. A failed single-table example cannot rule out the full dual constraint.

## Audit method and limits

The [source census](coverage.tsv) covers 24,643 Lean paths in this copy, with 8,955 distinct bodies by SHA-256, plus 26 fragments. It excludes dependency and build caches, Git data, external symlinks and compressed snapshots. Of the distinct Lean bodies, 3,550 lie outside the 5,405 signed imports. The [source counts](source-counts.tsv) and [mixed occurrences](mixed.tsv) include text in proofs and comments. A location is a lead for inspection. Some paths represent historical versions of the same proof.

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
