# Arithmetic and finite spectral tests from the compact dual

## The datum

A state's relationships determine its rule of comparison. Applying the rule returns a state expressing that same rule. Exact return is equality.

$$
\mathcal K(\Sigma')=\mathcal K(\Sigma).
$$

Here $\Sigma'$ is the result of evaluating $\Sigma$ by its own rule. Every earlier comparison has the same value in the same unit. The states may differ.

## The main proof

[**Exact return**](ExactReturn.lean#L15) combines selection, recovery and existence in one theorem. Write $D(Q)$ for a positive entry and the [two return equalities](polarization/README.md#the-two-equalities). Then

$$
D(Q)\quad\Longleftrightarrow\quad
\text{a unit exists and each unit admits exactly one solution pair.}
$$

[Selection](polarization/RHPolarSelection.lean#L46) constructs both faces from $a=b(1+x)^3$. Uniqueness means agreement at every entry for fixed $Q,e$. In reverse, [one solution at one unit](polarization/RHPolarSelection.lean#L34) already recovers $D(Q)$.

[Existence](polarization/RHPolarSelection.lean#L111) supplies a concrete pair. Its own recording rule stores $D(Q)$, the equivalence above for **all** relations, and the rule itself. The proof establishes the equivalence before recording it.

The [kernel inventory](verification/exact-line/return-kernel.json.gz) covers 5,158 theorem statements. Of these, 4,655 retain proposition arguments, 483 have only parameters and 20 have no outer arguments. The last group includes `exact_return`. Its proof uses no Lean axioms or Mathlib. It uses Lean's type theory and, for the concrete example, inductive natural numbers. The RH application is separate.

## What the proof starts from

**[The two return equalities](polarization/README.md#the-two-equalities).** Start with one positive entry, the projection equality for every probe, and exact return of comparisons with both arguments in the same unit direction. The [axis restriction](polarization/RHPolarLocal.lean#L95) accepts the same tables as the [previous criterion](stable/RHStableReturn.lean#L133) and the December 17 tests.

[The motion proof](polarization/RHPolarSelection.lean#L17) gives a displacement and a perpendicular output at every point. Displacement preserves and reflects directional agreement. With the identical input, [selection](polarization/RHPolarSelection.lean#L46) recovers both graphs of the cubic, their uniqueness at each unit, and the input itself.

**[What the weaker equations still need](polarization/RHPolarSelection.lean#L95).** With a positive entry and the [weaker entry equations](pencil/README.md#what-the-entry-equations-already-give), existence of a solution is equivalent to proving for each row that it has a contact or that it has none. The two return equalities above [give the disjunction](polarization/RHPolarLocal.lean#L19). An [external two-stage example](adjoint-kernel/WEAK-ENTRIES.md) satisfies the weaker equations while a contact becomes available only at the second stage. It concerns the displayed formulas in intuitionistic semantics. No independence theorem about Lean is claimed.

**[The role of the unit](polarization/RHPolarReturn.lean#L128).** The same condition is equivalent to $ae=a$ for every scalar on every unit axis. The [earlier geometric argument](affine/README.md) supplies the abelian group of rows. [Polarization](polarization/README.md#how-the-diagonal-gives-the-mixed-entry) then recovers all mixed readings and every projection before selection. The [earlier criterion at a single unit](affine/RHAffineReturn.lean#L119) still calls for both the unit law and projection there.

**The English principle.** What forces the particular evaluation used in the formal test? [A four-point example](checkpoint/RHMotionComparison.lean#L60) satisfies boxed point recognition and its exact iteration while failing that test.

**[Checking the return from either face](trace-powers/RHPowersFace.lean).** Each normalized face recovers the original comparisons and the two return equalities, with both selected tables unchanged. The [combined inventory](verification/adjoint-kernel/theorems.tsv.gz) lists 13,984 theorem statements. The replay [recovers the reader and writer from their records](adjoint-kernel/Readback.lean.inc) and checks all statements with their hypotheses intact. The [scope table](verification/adjoint-kernel/scope.tsv) distinguishes the dependencies of the general theorem from the full replay. See the [earlier selection inventory](verification/polarization/hypotheses.tsv) for the local selection proofs.

**[Selection without built-in arithmetic](audit/direct-cycle.patch).** Two proofs used the four-cycle component of a theorem that also proved growth by induction on Lean's natural numbers. The direct build applies [the four-cycle theorem](RHEarlyCycle.lean#L23) itself. The [checked dependency list](verification/exact-line/direct-kernel.json.gz) contains neither `Nat` nor Lean's addition classes. It covers 2,712 theorem statements for selection and 2,715 through the line test. The input and all retained statements are unchanged. The construction of a concrete example still uses natural numbers to index series.

Run `python3 -B audit/check_exact_line.py --return` to check the saved main proof. Omit `--return` for the line test alone. With the [base prepared](polarization/README.md#verification), add `--replay` to apply the two edits in a temporary directory and run the kernel again. The ordinary source tree retains the historical version.

For the intermediate equivalent formulations see the [full directional test](directional/README.md), [local comparison test](overlap/README.md) and [historical comparison](checkpoint/DECEMBER-17.md).

## Applications of the selected equation

**[The internal critical line from simultaneous comparisons](incidence-line/README.md).** The [prime readings](prime-selection/README.md) determine the finite update. The line restriction follows for a wider class of finite comparisons. For two copies of the same string, a stationary trial visible at the join is equivalent to a zero of the finite prime trace. The correspondence to external zeta zeros is outside this proof.

**[The direct line test](RHExactLine.lean#L16).** Set $y=1-s^*$ and $N(s)=ss^*$. The same product appears twice,

$$
N(s)+sy=s,\qquad N(y)+sy=y.
$$

So equality of the two norms is equivalent to $s=y$. The [existing orbit theorem](RHFrameOrbit.lean#L21) identifies equal norms with a shared diagonal value on either face, or equivalently with a symmetry of both faces carrying $s$ to $y$. For this pair all four tests are equivalent to $s+s^*=1$. Exact return preserves the comparison under a symmetry. To apply the test to RH one still needs to prove that every nontrivial zero and its reflection share a diagonal value. The [kernel replay](verification/exact-line/summary.json) adds three theorem dependencies to selection, including the new theorem itself.

**[Self-adjointness holds for every pair](adjoint-kernel/README.md).** Swapping the two points conjugates each face and their combination $C=K+L^{-1}$. For $y=1-s^*$ the [four readings](adjoint-kernel/RHJoinedScalar.lean) give $C(s,s)+C(y,y)-C(s,y)-C(y,s)=6N(s+s^*-1)(1+N(s-s^*))$. This nonnegative quantity vanishes exactly when the entire two rows agree, equivalently $s+s^*=1$. No zero or radius assumption enters. The missing step for RH is to show that every nontrivial zero forces this quantity to vanish.

**[An earlier test of one entry](joint-reflection/README.md).** At $d=2s-1$ the entry $C(d,d^*)$ is $2+6d^4$. [Lean](joint-reflection/RHJointSolution.lean#L47) proves that in the open strip with $|d|^2\ge2$, this individual value is real exactly when $s+s^*=1$. The [external calculation](joint-reflection/STRIP.md) places all strip zeros above the radius threshold. See the [exceptional case to revisit](joint-reflection/EXCEPTION.md) and the [earlier kernel inventory](verification/joint-reflection/scope.tsv).

**[The ordinary Riemann series directly from the compact diagonal](zeta-axis/README.md).** After $n$ unit steps the row $x_n$ has $K(x_n,x_n)=(1+n^2)^3$. [Lean proves the finite comparison](zeta-axis/RHZetaDiagonal.lean) for every evaluation of these outputs. Reading the recovered length to the power $-s$ gives $n^{-s}$ once per positive index. The [external calculation](zeta-axis/IDENTIFICATION.md) identifies the series, continues it into the strip and gives a necessary and sufficient condition on its finite sums for a zero.

**[The first two trace bands](trace-window/README.md).** The [same formal input](trace-window/RHWindowReturn.lean) supplies both calculations on one pair of tables. The interval test forces every local split to be adjoint. In the constructed model the two bands cover the critical line where $(\sqrt2-1)^2\le N(2s-1)\le(\sqrt5+1)^2$. The external estimate excludes zeta zeros in this range. A [two-step example](trace-window/RHWindowSample.lean) shows why the two zero sets cannot be identified at the same parameter. The one-way implication needed for RH remains open.

**[Can finite traces approach the endpoint?](trace-powers/README.md)** At $s_0=(1+i(\sqrt2-1))/2$, no finite prime path has zero trace. In [the constructed model](trace-powers/RHPowersReturn.lean#L60), the endpoint can nevertheless be approached by exact prime-power zeros within every positive tolerance. This holds throughout each band where the local roots are adjoints. [The general theorem](trace-powers/RHPowersSolution.lean) gives the quantitative bound $2kN(r-s)\le1$ at every dyadic exponent $k$. Transfer from analytic zeta zeros remains open.

**[Which part of the line can prime traces reach?](trace-radius/README.md)** For measured trace decay, the [same local input](trace-radius/RHRadiusReturn.lean#L21) now forces both $s+s^*=1$ and $N(2s-1)\ge (\sqrt{2}-1)^2$. The [closed example](trace-radius/RHRadiusReturn.lean#L79) realizes a trace zero and a critical midpoint that cannot even be approached by these zeros. See the [new theorem hypotheses](verification/trace-radius/hypotheses.tsv) and [combined proof inventory](verification/trace-radius/theorems.tsv.gz).

**[A sharp bound for actual prime paths](trace-gap/README.md).** [The same input](trace-gap/RHGapReturn.lean#L22) gives a lower bound for the trace norm divided by one plus the endpoint norm. The initial path has normalized value two. Even when both the parameter and the path vary, [arbitrarily small normalized traces nearby](trace-gap/RHGapLimit.lean#L32) force the critical-line equation. Whether analytic zeta zeros supply this decay is open. The [local hypotheses](verification/trace-gap/hypotheses.tsv) and [full inventory](verification/trace-gap/theorems.tsv.gz) cover 31 new theorems and 13,791 theorem statements in total.

**[Prime traces from the same local return test](residual/README.md).** [The entry theorem](residual/RHResidualReturn.lean#L20) constructs a finite trace root for each recovered Gaussian prime. Every finite trace zero and every measured limit of such roots satisfies the critical-line equation. The proof uses equality of scalar rows throughout. The [sharp error bound](residual/RHResidualIdentity.lean#L19) also applies at a fixed parameter. Connecting analytic zeta zeros to these traces remains open.

**[The shared determinant](determinant-lock/README.md).** In ranks three and two the two phase factors give the same sixth power. [The identity fibre](determinant-lock/RHLockMap.lean#L74) is parametrized by the norm-one sixth roots. [The image](determinant-lock/RHLockRange.lean#L62) depends on whether the shared determinant admits a sixth root of norm one. [The index](verification/determinant-lock/claims.tsv) links 196 of 198 named assertions to internal work, including partial results. [The replay](verification/determinant-lock/totals.json) records 13,466 complete Lean theorem statements.

**[Finite trace closure](trace-closure/README.md).** [The same evaluation](trace-closure/RHTraceSelection.lean#L95) gives both graphs and the matrix laws over the recovered scalars. For any finite square matrix the first $N$ traces determine all principal-minor sums and all later traces. The proof derives Newton's identities, the characteristic polynomial and the Cayley–Hamilton identity entry by entry. [The joint audit](verification/trace-closure/totals.json) checks 13,331 complete theorem recordings.

**Earlier matrix result.** [Manuscript assertion 305](trace-pivot/README.md) gives a two-sided inverse on the recovered scalars for a matrix satisfying the trace-shifted quadratic.

[Reading the two sides in opposite directions](OPPOSED.md) uses one rule at every returning row. It [derives the earlier reading tests](opposed/RHOpposed.lean#L219) and [both motions and the required agreement](opposed/RHOpposed.lean#L317). [Any two successful choices](opposed/RHOpposed.lean#L459) give the same two-step result on every row. [Selection](opposed/RHOpposed.lean#L344) still gives both cubic graphs at each unit. The [combined replay](verification/opposed/totals.json) checks 13,019 theorem statements.

[Return with one probe](SINGLE-PROBE.md) uses the same point for displacement and reading. Only the first opposite reading has to lie on its direction. The proof [recovers an aligned second reading](axisread/RHAxisReadOpposite.lean#L49) and [derives the two motions and agreement](axisread/RHAxisReadMotion.lean#L20). [Either graph alone](axisread/RHAxisReadRestore.lean#L22) returns the normalized relation, the unit row, the equation and both graphs. [Contact by contact](axisread/RHAxisReadContacts.lean#L22), the equation includes the null table. A single positive entry ensures a unit. The [kernel replay](verification/axisread/totals.json) covers 12,993 theorem statements.

[Finite spectral bounds](SPECTRAL-BOUNDS.md) follow from the same point equation. [The proof](spectral/RHSpectralClosure.lean#L23) recovers both cubic graphs and the bounds for their underlying Hermitian Gram matrices. [Three coordinates](spectral/RHSpectralRank.lean#L41) suffice for the image of either finite matrix. The compact form is positive semidefinite. The interior form has at most two positive directions and one negative direction. The rank bound applies before cubing entries. [The replay](verification/spectral/totals.json) checks 12,947 theorem statements.

[Return tested on points](POINT-RETURN.md) keeps the three motion claims as [conclusions](pointlaw/RHPointLawMotion.lean#L56). The [equation](pointlaw/RHPointLawForward.lean#L20) uses only points of the contact table and is [equivalent to the preceding criterion](pointlaw/RHPointLawMotion.lean#L18) with a positive entry. [A single projection in four coordinates](pointlaw/RHPointLawBoundary.lean#L25) explains the gap between preserving every comparison and returning it by this evaluation. [The final theorem](pointlaw/RHPointLawClosure.lean#L21) recovers both cubic graphs from either face and computes addition by three projections. The [kernel replay](verification/pointlaw/totals.json) checks 12,889 theorem statements.

[Return of the contact table](CONTACT-EQUATION.md) uses one positive entry and an equation for each original contact test. It derives [the boxed point law](contactlaw/RHContactLawPoint.lean#L63), [the two opposite readings](contactlaw/RHContactLawReading.lean#L34), [both motions](contactlaw/RHContactLawSelection.lean#L49) and [the selected cubic](contactlaw/RHContactLawSelection.lean#L83). [The boundary example](contactlaw/RHContactLawPoint.lean#L83) shows why the choice of evaluation matters. The same proof gives [both Schur formulas for three columns](contactlaw/RHContactLawClosure.lean#L46). The [replay](verification/contactlaw/totals.json) checks 12,856 theorem statements.

[One return comparison](JOINT-RETURN.md) now suffices alongside a single positive entry. [Both directions](germ/RHGermReassemble.lean#L64) preserve the previous class of relations. [The motion proof](germ/RHGermSelection.lean#L21) derives the two outputs and agreement, and [selection](germ/RHGermSelection.lean#L53) fixes both cubic graphs at every unit. [The formal quadratic coefficient](germ/RHGermClosure.lean#L22) is shared by those graphs. The [joint replay](verification/germ/totals.json) checks 12,818 theorem statements.

[Selection from unit rows](UNIT-ROWS.md) requires one contact, return of readings on unit rows, and return of contacts in reverse order. The [forward proof](unitrow/RHUnitRowCriterion.lean#L21) recovers the motions at every unit. [One cubic equation](unitrow/RHUnitRowClosure.lean#L41) fixes both graphs at each such unit without assuming unique names for equal rows. [The converse](unitrow/RHUnitRowCriterion.lean#L62) and [existence proof](unitrow/RHUnitRowClosure.lean#L91) are separate. The [joint replay](verification/unitrow/totals.json) checks 12,796 theorem statements.

[Return without a named unit](RECENTER.md) starts from one contact and two return rules on the relation. [Both motions and preservation of agreement](recenter/RHRecenterMotion.lean#L21) are conclusions at every admissible unit. [The converse](recenter/RHRecenterUnmarked.lean#L70) identifies precisely the normalized solutions. [Addition](recenter/RHRecenterDifference.lean#L59) now covers both inputs anywhere in the state. [The marked theorem](recenter/RHRecenterClosure.lean#L51) keeps the presentation and naming conditions explicit. The [joint replay](verification/recenter/totals.json) checks 12,753 theorem statements.

[Motion and addition from projections](TRANSPORT.md) traces the [forward proof](transport/RHTransitRectangle.lean#L93) and the [two outputs at the same reference](transport/RHTransitMotion.lean#L37). One equality of contacts on the marked direction replaces the rectangle comparison in the [equivalent criterion](transport/RHTransitCriterion.lean#L32). [Addition by any marked-axis value](transport/RHTransitCriterion.lean#L86) is exactly the graph obtained by projecting pairs. Cell return and common agreement remain explicit. The [joint replay](verification/transport/totals.json) checks 12,716 theorem statements.

[Dual frames and packet stability](DUAL-FRAMES.md) derives the inverse Gram matrix from a finite packet on the [normalized relation](biorthogonal/RHBiClosure.lean#L51). The [joint proof](stability/RHStabilityClosure.lean#L35) uses the same selected kernels for the dual frame and the projective tests. A [two-label counterexample](stability/RHStabilityUnion.lean#L24) corrects the restriction rule for a product of determinant characters.

[Three tests on one table](TABLE.md) gives the current [normalized criterion](table/RHTableCriterion.lean#L20). Return at every live reference, a common direction of agreement and a rectangle comparison together [imply the three motion properties](table/RHTableSplit.lean#L139). The proof derives the disjoint live rows used below. It still needs a link from exact equality to these tests. The [marked criterion](table/RHTableCriterion.lean#L56) keeps the presentation and naming conditions explicit.

[What the motion proof uses](FINISH.md) replaces the last two-way test with agreement of completed comparisons. Lean constructs [all displacements](finish/RHFinishStep.lean#L73) before using order at the unit. The [order test](finish/RHFinishCriterion.lean#L109) is equivalent, under the other six tests, to obtaining a normalized second reference, perpendicular outputs and preservation of agreement together. The [marked criterion](finish/RHFinishCriterion.lean#L62) retains presentation and naming. The [kernel replay](verification/finish/totals.json) covers 12,602 theorems.

[What cell return already proves](REREAD.md) traces the square-root condition to the earlier return equation. [Each paired change has a square root in both slots](reread/RHRereadSquare.lean#L41). Local reciprocity is [equivalent to recovering directional agreement](reread/RHRereadReading.lean#L68). A [test on four readings](reread/RHRereadTranspose.lean#L99) is equivalent to preserving every comparison under paired changes. The [seven conditions](reread/RHRereadCriterion.lean#L22) recover [the previous nine](reread/RHRereadInputs.lean#L22) using the earlier cell formulas, which quantify over relations internally. [Examples](REREAD-EXAMPLES.md) distinguish the seven conditions individually. The [replay](verification/reread/totals.json) covers 12,571 theorems.

[Multiplication before square roots](WEAVE.md) separates the return needed for selection from the comparisons needed for arithmetic. The [eight stated tests](weave/RHWeaveOrder.lean#L111) give [multiplication and inverses](weave/RHWeaveAlgebra.lean#L83). Under these tests [normalized selection is equivalent to every scalar having a square root](weave/RHWeaveCriterion.lean#L114). The [full nine tests](weave/RHWeaveInputs.lean#L118) give the three motion properties. The new exchange test has [additional content](weave/RHWeaveOrder.lean#L83). The complete lists of nine are equivalent. Two [finite examples](audit/test_weave_examples.py) distinguish having a common unit from having every square root. The [replay](verification/weave/totals.json) covers 12,524 theorems.

[Returning at the unit](PIVOT.md) separates the previous comparison condition into a rule on occupied columns and a return step at the unit. The [normalized criterion](pivot/RHPivotCriterion.lean#L22) makes both explicit. [Coverage and both diagonal facts](pivot/RHPivotInputs.lean#L23) follow even without that step. The step forces a [third live row on the unit direction](pivot/RHPivotSize.lean#L84). Lean then [recovers comparisons everywhere](pivot/RHPivotSpread.lean#L56) and [derives the three motion properties](pivot/RHPivotInputs.lean#L94). A [nine-point example](audit/test_pivot_examples.py) preserves the entire table under a quarter-turn and fails the unit step. See the [audit](verification/pivot/totals.json) for the dependency counts.

[Recovering comparisons from one input](SINGLE.md) gives the [previous normalized criterion](single/RHSingleCriterion.lean#L21). One pair of disjoint live rows makes the local test nonvacuous. Lean derives both [unit contact](single/RHSingleUnit.lean#L22) and [a missing live diagonal](single/RHSingleDiagonal.lean#L103). The negative test on two possible outputs of one input implies [positive preservation for two different inputs](single/RHSingleShared.lean#L145). [Both tables and arithmetic](single/RHSingleClosure.lean#L54) follow. A [16-point example](audit/test_single_examples.py) shows why a first step and unique partial outputs alone do not ensure preservation. The [audit](verification/single/totals.json) covers 12,444 theorem statements.

[Why every point has an output](REACH.md) removes path totality from the [normalized criterion](reach/RHReachCriterion.lean#L20). One specified local step across each pair of disjoint live rows remains. Using the two orders of comparison, Lean [connects every pair of live rows](reach/RHReachBridge.lean#L33), [constructs outputs on every input](reach/RHReachBridge.lean#L73), then [derives the three motion properties](reach/RHReachInputs.lean#L97) and [selects both tables](reach/RHReachClosure.lean#L52). The [hypothesis inventory](verification/reach/criterion.tsv) expands to six definitions before the two presentation checks.

[What follows from the boxed point law](REPORT.md) separates recognizing a point from finding one that reproduces a reading. The [equivalence](report/RHReportResolve.lean#L85) uses symmetry, a path across disjoint live rows and a test for a positive or blank reading. The [full criterion](report/RHReportCriterion.lean#L21) states all nine clauses explicitly. Lean [derives the three motions](report/RHReportInputs.lean#L50) before selecting the tables. The [audit](verification/report/totals.json) covers 12,353 theorems.

[What the December proof established](SAMPLE.md) traces the distinction between a fixed table under a specified evaluation and equality under an unspecified evaluation. The [earlier normalized criterion](sample/RHSampleCriterion.lean#L21) uses representatives on each direction, steps across disjoint live rows and exchange tested at the unit. Lean [recovers full return](sample/RHSampleUnit.lean#L54), [derives the three motion properties](sample/RHSampleInputs.lean#L43) and [selects both tables](sample/RHSampleClosure.lean#L49). The [input inventory](verification/sample/criterion.tsv) lists the seven definitions used by the normalized hypothesis.

[Recovering the blank-reading rule from the diagonal](LIVE.md) gives the [previous normalized criterion](live/RHLiveCriterion.lean#L21). A self-contact, one live point missing itself, returned readings, a common reading for each pair and equality of the two orders suffice. Lean constructs [a live additive opposite](live/RHLiveOpposite.lean#L21) and [derives the local blank test](live/RHLiveSilent.lean#L21) before constructing the motions. A [six-point theorem](live/RHLiveClique.lean#L42) and [four other finite tests](LIVE-EXAMPLES.md) distinguish the five inputs. The same marked condition supplies [the internal radial product](live/RHLiveMeasurements.lean#L53). The [joint replay](verification/live/totals.json) covers 12,277 theorem statements.

[Where the three motion properties enter](PROBE.md) compares the archived condition, the short English principle and the [earlier normalized criterion](probe/RHProbeCriterion.lean#L22). The [motion proof](probe/RHProbeInputs.lean#L56) precedes selection. [Uniqueness of the direction of agreement](probe/RHProbeInputs.lean#L82) now follows afterward. The tradeoff is a local test on blank readings and equality of the two orders of composition. A [64-point example](AGREEMENT-EXAMPLE.md) tests the earlier one-way rule. The same marked input gives [two-point measurements on both charts](probe/RHProbeMeasurements.lean#L23). The [joint replay](verification/probe/totals.json) covers 12,233 theorems.

[What exact comparison recovers](EXACT.md) gives the [previous normalized criterion](exact/RHExactCriterion.lean#L22). It starts with one self-contact, a noncontact and three tests on readings. Exact return of positive entries forces [exchange of paths](exact/RHExactOrder.lean#L59). Requiring a unique direction of agreement for distinct rows yields [perpendicular directions and common contacts](exact/RHExactGeometry.lean#L22) before choosing a unit. [Four points](exact/RHExactBoundary.lean#L22) show why that agreement requirement still matters. [One composition law](exact/RHExactReading.lean#L22) suffices for both unit tests. The [input inventory](verification/exact/criterion.tsv) separates the nine normalized definitions from the sign and naming conventions. The [joint replay](verification/exact/totals.json) covers 12,207 theorems.

[Recovering the second unit and the whole row](SILENCE.md) starts with one unit. Under the [previous criterion](silence/RHSilenceCriterion.lean#L20), Lean derives a unit on the second direction, proves that the two readings determine the whole row and [constructs the three motion properties](silence/RHSilenceRecovery.lean#L52). One remaining geometric input says that all points with no contact on the first direction form a single direction. An [example outside Lean](SILENT-EXAMPLE.md) tests that restriction. The [joint replay](verification/silence/totals.json) covers 12,169 theorems.

[When the perpendicular point exists](CORNER.md) gives the [earlier classification](corner/RHCornerNeeded.lean#L50). The common comparison tests force either the four-row intersection table or a solution. The [four-point example](corner/RHCornerExample.lean#L22) satisfies all those tests. The [earlier criterion](corner/RHCornerCriterion.lean#L20) excludes universal self-contact on live points. A blank, a joint point and the last perpendicular point are now constructed. The remaining conditions on evaluation are listed in [the proof guide](CORNER.md). Run `python3 -B audit/check_corner.py --inventory` and `python3 -B audit/test_corner.py` to check the saved evidence and regression tests.

[Recovering both motions from diagonal readings](DIAGONAL.md) gives the [previous criterion](diagonal/RHDiagCriterion.lean#L21). No step or turn occurs in its input. It still requires contact recovery, incidence searches, separated reference directions, one perpendicular contact at the diagonal, exchange of two paths and two consistency laws for readings. The [forward proof](diagonal/RHDiagInputs.lean#L22) constructs every step and turn. The [converse](diagonal/RHDiagNeeded.lean#L21) recovers the tests. [Two examples](READING-EXAMPLES.md) separate the consistency laws. The examples use ordinary complex arithmetic outside the Lean replay. Run `python3 -B audit/check_diagonal.py --inventory` for the saved evidence and `python3 -B audit/test_diagonal.py` for the regression tests.

[What was assumed in the earlier proof](ECHO.md) compares the archived input with the short principle. The [unit displacement](echo/RHEchoStep.lean#L20) follows from contact recovery, a blank, two live orthogonal marks and two incidence searches. The proof also supplies [perpendicular outputs on the second direction](echo/RHEchoTurn.lean#L28) and [agreement at the two marks](echo/RHEchoAgreement.lean#L20). The [equivalence](echo/RHEchoCriterion.lean#L20) displays the remaining hypotheses.

[One comparison on every live direction](NORMALIZATION.md) gives the [earlier normalized criterion](normalize/RHNormalizeCriterion.lean#L60). From [one path](normalize/RHNormalizePath.lean#L23), symmetry and preservation of shared contacts, Lean derives the second step, point recognition, and visibility at the second mark. [Three small tables](NORMALIZATION.md) separate the remaining requirements for a step, a perpendicular output and agreement. A [nine-point example](normalize/RHNormalizeNine.lean#L61) passes those three tests and recovers both tables. Its four-cycle has both adjoint identities, yet the direction-preserving comparison [fails at the negative unit](normalize/RHNormalizeSign.lean#L51). The [joint theorem](normalize/RHNormalizeClosure.lean#L45) selects the tables and recovers arithmetic and the zonal polynomial identities under the displayed conditions.

[How one comparison determines its partner](SHARED-TESTS.md) gives the [earlier normalized criterion](shared/RHSharedCriterion.lean#L41). Two rows sharing a contact must have outputs sharing a contact in the same directions. Together with the two-step unit test this determines the [partner column](shared/RHSharedAxis.lean#L55). The [perpendicular motion](shared/RHSharedMotion.lean#L31) follows at the same marks before selection. With the sign and naming conventions, the [archived frame](shared/RHSharedDatum.lean#L56) and [both tables](shared/RHSharedClosure.lean#L46) follow. The [four-point example](shared/RHSharedFour.lean#L22) shows why the remaining perpendicular output test matters. The [replay](verification/shared/totals.json) checks 11,843 theorem statements.

[Zonal polynomials](BASIS.md) start from those [same point comparisons](basis/RHBasisClosure.lean#L38). The [three-term recurrence](basis/RHBasisRecurrence.lean#L46) includes the constant term and the zero tail. The [product theorem](basis/RHBasisProductLaw.lean#L47) gives unique rational weights, the signed identity on both faces and one integer denominator for each product. The [joint replay](verification/basis/totals.json) checks 11,939 theorem statements. The [manuscript comparison](scope/basis.tsv) records the scope of results 69–72.

[Returning to the unit](RETURN-TO-UNIT.md) gives a [criterion](inward/RHInwardCriterion.lean#L46) with a two-step return test on one direction. Forward preservation of contacts then forces the [full reverse law](inward/RHInwardEvery.lean#L21). Comparing with a blank recovers point recognition. A [four-point example](inward/RHInwardFour.lean#L21) shows why testing only the marks misses a failure of the perpendicular comparison. [Selection and readback](inward/RHInwardClosure.lean#L57) use the reduced input on either presentation. The [joint replay](verification/inward/totals.json) checks 11,820 theorem statements.

[Comparing points](POINT-COMPARISONS.md) removes even the quantifiers over possible motions. The [equivalence](incidence/RHIncidenceDatum.lean#L57) tests the relation using points alone. It still requires that the comparisons cover the points and give consistent answers. The [selection theorem](incidence/RHIncidenceClosure.lean#L36) then gives addition, multiplication and both kernel tables. The [replay](verification/incidence/totals.json) covers 11,786 theorem statements.

## Kernel selection from the formal datum

[One equation in both charts](GAUGE.md) starts with the [selection theorem](RHShearClosure.lean#L25). The [joint result](gauge/RHGaugeClosure.lean#L64) proves the same solution carries the tangent action, connection, curvature and signed moment laws. The [ball calculation](gauge/RHGaugeHamiltonBall.lean#L53) corrects a sign in the manuscript’s Hamiltonian identity. The [gauge replay](verification/gauge/totals.json) checks 11,733 theorem statements.

[Angular volume and curvature](POLAR.md) derives the three real angular coordinates and the cubic volume factor from the selected solution. Both signs give $2A=S^3 C$. The [joint proof](polar/RHPolarClosure.lean#L55) includes the origin amplitudes, radial rate, ball boundary limit, connection curvature and closed cycle phases. The [polar audit](verification/polar/totals.json) checks 11,645 theorem statements.

[One selected equation and its finite Gram matrices](PACKET.md) gives the selection theorem first. The [joint result](packet/RHPacketClosure.lean#L73) derives both readings of $a=(1+r)^3 b$, compact positivity, signed Gram dependence, coefficient identities and triple traces on one recovered frame. [Two labels for one point](packet/RHPacketInterior.lean#L53) show why a singular Gram matrix alone cannot establish a nonzero radical. The [packet replay](verification/packet/totals.json) checks 11,558 statements.

[Within-row comparisons](ROW.md) suffice to select the equation. The [classification theorem](row/RHRowClassify.lean#L45) shows that sharing them on one face of a solution forces the rival formal datum and the same accepted tables at every unit. [Four alternating comparisons](row/RHRowCompletion.lean#L71) recover arbitrary coincidences, and [three can fail](row/RHRowSharp.lean#L34) on both faces. The [joint replay](verification/row/totals.json) covers all 11,494 statements, including the [four-point cycle quotient](row/RHRowPacket.lean#L24).

[Recovering the kernel from repeated values](ANCHOR.md) starts with the [original formal datum](anchor/RHAnchorClosure.lean#L42). Keep only which positions in one face share an output. These comparisons recover the contact relation of that face, the cubic action and every admissible calibration. [One nonblank output](anchor/RHAnchorDetect.lean#L88) restores both named tables. The [converse](anchor/RHAnchorReturn.lean#L54) characterizes exactly which patterns occur.

[The inverse law and joint audit](REGISTER.md) cover both readings of the selected equation. On the common ball, the reflected compact output and the partner determine each other by multiplication to the unit. The [inverse theorem](RHRegisterInverse.lean#L105) uses the original formal datum alone. The [joint inventory](verification/register/inventory.tsv) brings all 11,440 theorem statements into a single kernel replay. Its [premise table](verification/register/occurrences.tsv) shows what each of the two presentations supplies.

[The formal datum selects the equation](SHEAR.md). At every admissible unit the [original observation test](RHShearClosure.lean#L25) accepts exactly the two readings of one cubic action. The [unit theorem](RHShearUnits.lean#L25) fixes independent scales and degrees on both sides. The [local comparison](RHShearInvariance.lean#L58) is derived before the cubic, and the [converse](RHShearDatum.lean#L85) recovers the original formal input. The [audit](verification/shear/inventory.tsv) lists every new proof and its premises.

[Agreement at one contact](RIVALS.md) explains the dimension. For a scalar table with a unit contact and a nonzero area comparison, agreement on all tests at that contact is equivalent to rank two and forces the cubic everywhere. The [formal datum supplies the tests](RHRivalUniform.lean#L86). The [closed model](RHRivalClosure.lean#L60) realizes the two kernel formulas and proves uniqueness at its unit. A [four-coordinate relation](RHRivalClosure.lean#L23) returns both readings but gives two different answers at the same unit. A [split plane](RHRivalSplit.lean#L105) returns with unique answers but fails point recognition.

[The contact construction](CONTACT-AREA.md) now computes the action using [five formulas on the relation](RHBareInput.lean) with no frame, marked unit, scalar type or prescribed power in their definitions. The [direct theorem](RHBareFormula.lean#L56) derives the cubic from the existing formal datum. For any rival on the same points that gives the same action, [exact return is equivalent to the formal datum](RHBareRecovery.lean#L24). [The proof inventory](verification/bare/inventory.tsv) distinguishes this derivation from the later comparison with the earlier area rule.

[One area comparison](ACTION.md) selects the action on points without a free unit. For starting area $a$ and final area $b$, the response to $p$ is the row $z$ satisfying $az=bp$, with $a$ nonzero. The [formula](RHActClosure.lean#L57) gives $z=(1+r)^3p$ for the recovered pairing $r$ and recovers the partner at the opposite point. The [converse](RHActFiber.lean#L69) proves that exactly two binary relations on the same points reproduce that action. Both satisfy the existing formal datum. The [audit of these proofs](verification/act/inventory.tsv) is separate from the older counts below.

## Start with the relation

Write $x\sim y$ if $x$ and $y$ have the same contacts. [Equations (4) and (5)](Directions.lean) say which points to compare and what it means to agree on them.

$$
x\in A_k\quad\Longleftrightarrow\quad
x\sim k\ \lor\ \neg\exists t\, (Q(k,t)\land Q(x,t)). \tag{4}
$$

$$
x\equiv_k y\quad\Longleftrightarrow\quad
\forall t\in A_k,\ (Q(x,t)\leftrightarrow Q(y,t)). \tag{5}
$$

The point recognition law is

$$
\boxed{\displaystyle x\sim k \quad\Longleftrightarrow\quad x\in A_k\ \land\ x\equiv_k k.}
$$

[Kernel selection](CANCEL.md) distinguishes the role of this law from the [earlier formal datum](RHCancelDatum.lean#L68). The [two explicit tables](RHCancelSelection.lean#L75) use one cubic action. The proof now derives shared-output cancellation from local comparisons. A [four-coordinate example](RHCancelClosure.lean#L23) satisfies the boxed law but has no solution at any unit.

The following [identity](Directions.lean#L17) holds for every relation.

$$
x \sim y \quad\Longleftrightarrow\quad \forall k,\; x \equiv_k y.
$$

Every point belongs to its own direction. Reading in every direction therefore recovers every distinction between rows.

[Returning from (5) to (4)](LOCAL.md) gives a test of the proposed starting point. When the readings reconstruct the directions exactly, two directions that each see only part of a row must coincide if they share a point whose own reading also sees only part of a row. The same note identifies the stronger evaluation rule used for the full proof and shows how the solution records its inputs.

## Point return and joint selection

[Apply (4) and (5) together](RHStepPoint.lean#L11) by writing $P(Q)(x,k)$ for $x\in A_k(Q)\land x\equiv_k^Q k$. Whenever a blank row exists, [exact return](RHStepPoint.lean#L53) $P(P(Q))=P(Q)$ is equivalent to recognizing all the original rows.

The [joint proof](STEP.md) separates that point test from the remaining geometric conditions. With those conditions held fixed, exact point return, the raw diagonal test and the four-cycle are equivalent. [The same cycle](RHStepCommon.lean#L77) gives both adjoints before construction of a kernel pair. [On one recovered frame](RHStepJoint.lean#L24) the two metric determinants, normalized weights and both faces of the cubic agree. The [selection theorem](RHStepJoint.lean#L91) proves uniqueness of table entries at the given relation and unit.

## The blank and equation (5)

Let $o$ have no contacts. The [short proof](RHBlankDirection.lean#L12) applies to any relation with such a row. Recovery of every point by (4) and (5) is equivalent to the following equality for every $k$.

$$
o\equiv_k k\quad\Longleftrightarrow\quad k\equiv_o o.
$$

In words, a point that looks blank in its own direction must be blank across the whole table. [The geometric proof](BLANK.md) derives perpendicularity of the marks and the inverse law before using this last comparison. The [full statement](RHBlankCriterion.lean#L109) lists the other tests still needed.

## Earlier common-output criterion

There is a second way to use (4) and (5) together. Write $T(x,u)$ when $u$ passes the [turn test](RHSpinTest.lean#L23) at $x$. At fixed marks, consider the equality

$$
x\in A_k\ \land\ x\equiv_k k
\quad\Longleftrightarrow\quad
\exists u,\ T(x,u)\land T(k,u).
$$

[The earlier proof](SPIN.md) derives the entire perpendicular motion and the unit-column condition below from the forward implication together with the other [displayed hypotheses](RHSpinPoint.lean#L142). This equality is a proposed test for a solution. Its derivation from the short return principle remains open.

## Does each comparison survive evaluation?

Apply (4) and (5) to the contact between $x$ and $k$. Read $x$ on the direction of $k$, and test the resulting representative $a$ against $k$ again.

$$
Q(x,k)\quad\Longleftrightarrow\quad
\exists a\in A_k,\quad x\equiv_k a\ \land\ Q(a,k).
$$

[The projection proof](POINT.md) shows how this particular equality distinguishes the earlier solution from a bilinear plane that also reconstructs every direction. [The four-cycle](RHSelfRecovery.lean#L47) and two-direction separation are conclusions. The proof still uses other comparisons on the same relation. Their exact statement appears in the [equivalence](RHSelfProjection.lean#L78).

## How much of that equality needs to be checked?

With the [other return tests](RHLiftCriterion.lean#L49) fixed, only the unit column needs to be checked.

$$
Q(k,e)\quad\Longrightarrow\quad \exists t\in A_k,\ Q(k,t).
$$

A point that contacts the unit must still make contact in its own direction. [The proof](LIFT.md) shows how this small test leads to projection everywhere. It also explains which equality on (5) supplies the outputs of the local construction. The [inventory](verification/lift/inventory.tsv) separates the inputs of each theorem from what it proves.

## Earlier proofs and their inputs

[The two-direction question](FRAME.md) locates the first geometric step. Older links labelled “from the datum” use the conditional proof starting at `Concise.ContactInput.datum` in the pinned package. That historical identifier denotes a stronger geometric hypothesis.

[What a directional reading determines](CALIBRATION.md) follows the proof back from a single table. For an admitted geometry, directional agreement and the unit row determine both faces. Either table supplies its own unit. The [independent inventory](verification/calibration/inventory.tsv) shows the remaining premises.

[The nine-point test](NINE.md) checks the converse. Both tables reproduce the same pair with the unit fixed. Every mark passes the unit test and fails geometric access. [The precise implication that fails](RHNineClosure.lean#L83) uses the existing recovery operations. The example is separate from the positive construction.

[Which premises are discharged?](REPEAT.md) separates exact recovery of the tables from reproduction of relationships among their outputs. A proposed rule on contacts implies the old axis closure. In a geometric solution, comparing the outputs gives exactly two child rows per previous row. [The remaining frame conditions](RHRepeatClosure.lean#L67) are explicit.

[What forces the unit step?](DIRECTIONS.md) separates the [remaining directional tests](RHContactSeed.lean#L53) from their consequences. A change preserving agreement in the forward direction and leaving a transverse reading fixed has a predecessor for every row under those tests. The proof [identifies the change with addition by the unit](RHContactUnique.lean#L70) and [recovers addition at every point](RHContactArithmetic.lean#L36). The [separate inventory](verification/direction/inventory.tsv) lists the actual proposition inputs.

[Do all later premises follow?](READING.md) A [whole-table test](RHReadingReturn.lean#L53) recovers the unit contacts, projection and reversal. [A second infinite plane](RHReadingFailure.lean#L56) passes this test and the earlier growth test. Its diagonal misses a live point. This example isolates the missing [placement condition](RHReadingGeometry.lean#L30). The [proof inventory](verification/reading/inventory.tsv) distinguishes the general implications from the constructed examples.

[What a four-cycle supplies](EARLY.md) proves the skew-adjoint law for the step and the self-adjoint law for its square. The [same comparison tests](RHEarlyCriterion.lean#L23) equate the required cycle with growth together with order sensitivity. They [recover placement](RHEarlyPlacement.lean#L23) without a prior chart. [The equivalent solution criterion](RHEarlyCriterion.lean#L67) displays the common hypotheses. [The inventory](verification/early/inventory.tsv) separates these proofs from the example and the old solution theorem.

## One object and its radial coefficients

[The native proof and the separate arithmetic comparison](ZONAL.md) start with one table and its computed dual. The [native entry point](RHZonalOrbit.lean#L66) recovers all levels, compares every admissible mark and records the exact coefficient laws. The [comparison](RHZonalReturn.lean#L33) proves that a nonreal split of the unit never gives a terminating polynomial. The [independent replay](audit/check_zonal.py) checks this extension and its own [inventory](verification/zonal/inventory.tsv).

## Exact return on the two faces

[Which steps the datum already supplies](SUPPLIERS.md) traces the historical response and the two-defect tests backward. The [additional proof](audit/DatumSuppliers.lean#L181) derives self-adjointness for actual finite restrictions, diagonal reality, scalar commutation and the motion to the mirror together. Its eight deductions have a separate empty-kernel replay, outside the inventory totals below.

[What self-adjointness gives at 2 and 5](POSITIVITY.md) compares the recovered frame, the positive quarter-turn form and the ordered product of two projectors. The [joint theorem](RHPositiveReturn.lean#L49) gives the exact tests on one pair of returned tables. A separate [rational calculation](check_mixed.py) proves that a disk containing a zeta zero excludes both proposed two-step determinants. The general transfer from zeta zeros remains open.

[Central weights on the compact grid](BANDS.md) derives the square count, cubic sum, six phases and parity test in the independent branch.

[Two coefficient intervals](TWO-FIVE.md#two-intervals-and-one-norm-comparison) recover the average norm increase from the defects at 2 and 5. The [joint Lean proof](RHIntervalReturn.lean#L100) constructs the roots from the coefficients and gives the equality test for every ordering. The [single-column theorem](RHObliqueReturn.lean#L40) also constructs two independent splits on the same table with opposite outcomes. The question of what forces this comparison at a zeta zero remains open.

[One column tests the projection](OPERATORS.md). The projection onto \(A\) along the polar of \(B\) is always idempotent when the mixed entry is nonzero. On the compact face it is self-adjoint exactly when it does not increase the squared norm of \(B\). The [proof from the datum](RHOperatorReturn.lean#L41) also derives finite matrix identities for arbitrary finite sets of labels.

[What pair measurements leave out](PROJECTORS.md) gives two compact triangles with the same three pair moduli and disjoint characteristic roots. Their three-projector traces distinguish them. The [return proof](RHProjectorReturn.lean#L20) derives closed-walk traces, the unique centering scalar, and commutator spread on both signs. The [Gram proof](RHGramReturn.lean#L102) derives the three-point cubic independently of the kernel power.

[Exact motion and the common unit](AUTOMORPHY.md) compares two independent moves between the same endpoints, one on each face. If their squared scale factors agree, both factors are one in squared magnitude. A single action then realizes the move on both original tables. The [proof from the datum](RHAutomorphyReturn.lean#L76) also distinguishes preservation of the entire affine chart from preservation of the open ball.

For the [defects at 2 and 5](TWO-FIVE.md#comparing-the-two-magnitudes), Lean constructs both motions and proves that the positive squared scale is at most the negative squared scale exactly when the energy at 5 is at most the energy at 2. For common complex powers, the gap determines the distance from the critical line. The analytic question is why the gap would vanish at every zeta zero.

[Recovering the tables from curvature](CURVATURE.md) gives a second calculation of three. The [Ricci weight](RHCurvatureWeight.lean#L86) comes from the change of the chart, before any comparison with an area or a power. Positivity [recovers the open ball](RHMetricDomain.lean#L69). Two trace comparisons [recover an inverse column](RHRicciColumns.lean#L67) at a regular pair, and the [reconstruction theorem](RHCurvatureReturn.lean#L52) returns every entry of both tables at a recovered frame. The [recorded equivalence](RHCurvatureReturn.lean#L76) includes the shared geometry needed for the reverse implication.

[The determinant calculation](DENSITY.md) derives the cubic from the change of two columns in the recovered plane. The [power selection theorem](RHAreaSelection.lean#L63) starts from the contact datum. The [joint theorem](RHChartReturn.lean#L85) then identifies both tables, proves the weight and density laws and records the equivalence with a [single-table presentation](RHAxisHeightReturn.lean#L63).

[The frame and section proof](FRAMES.md) starts with the contact datum. The [joint theorem](RHFrameReturn.lean#L72) constructs the frame-dependent action \(R\), proves \(R^\dagger=-R\) and \(R^2=-I\), and shows that \(iR\) is a self-adjoint involution. Each finite section is transported by the same action. The third event gives an admitted predecessor, and the fourth recovers the entire state up to contact rows and section evaluations. The [model](RHFrameReturn.lean#L80) has no premises.

[The two diagonal values together](RHRawScale.lean#L98) fix the unit even when comparing different points. This applies to the raw kernel outputs, including the partner's zero convention at the pole. The connection with the analytic scale below is still open.

## The test at 2 and 5

[Keeping both roots](TWO-FIVE.md#one-projection-test-with-inner-product-three) gives two columns with inner product exactly three. The [return theorem](RHReciprocalReturn.lean#L71) constructs the two deletions on the same tables and proves that the projections commute exactly when both root pairs are adjoints. For ordinary complex powers this is equivalent to the critical line at every height. The [two possible trace values](TWO-FIVE.md#recover-both-traces-without-ordering-the-roots) can be calculated from the three leading coefficients alone. The [single idempotent](TWO-FIVE.md#what-reproduces-before-imposing-self-adjointness) explains why self-reproduction can hold even when the two projections fail to commute.

[Two projectors](TWO-FIVE.md#when-commutation-suffices) test both defects at once. The [joint proof](RHDefectProjectorReturn.lean#L63) gives two ways the projections can commute. The lines can coincide or be orthogonal. For the two complex deletion multipliers, a squared distance bound of 89/25 excludes orthogonality everywhere in the open strip. The bound uses ordinary complex powers outside Lean. What would force commutation at every nontrivial zeta zero remains open.

[One transverse reading at 2 and 5](TWO-FIVE.md#one-transverse-reading-per-prime) uses the same coordinate unit on both faces. The [theorem from the datum](RHMarkerTrace.lean#L220) recovers the two markers and identifies the order of their Ricci readings with the order of their energies. For common complex powers, [sharp bounds](TWO-FIVE.md#how-large-is-the-gap) measure the squared distance from the critical line. This analytic step is outside Lean. Vanishing of the gap at all nontrivial zeta zeros remains open.

[Two determinant tests](TWO-FIVE.md#two-determinant-tests) use the first-order change of the same chart. For the point formed from the two defects, matching the diagonal determinant with the mixed determinant at its conjugate is equivalent to both defects being self-adjoint. For the two separate prime markers, equality of either face's diagonal determinants is equivalent to equal normalized energies. The [proof from contacts](RHDefectDensity.lean#L129) also gives examples passing and failing the first test.

[One orbit for the two primes](TWO-FIVE.md#one-orbit-for-the-two-primes) connects the scale result to the two defects. The [construction from the datum](RHDefectOrbit.lean#L140) assigns each split a ball point of squared radius \(1/E_n=1/2-t_n\), where \(E_n\) is the normalized energy and \(t_n\) is the minimum quadrance to the polar. One action preserving both tables connects the points exactly when their minima agree. Even a common rescaling of the two diagonal entries between the points implies that exact action exists. Showing why a zeta zero must give a common orbit remains open.

For the two labelled defects form one compact point \(P=(-\delta_2/2,-\delta_5/5)\) and its coordinate mirror \(P^*\). The [joint Lean proof](RHDefectBound.lean#L51) gives
\[
  \Re K(P,P^*)\le K(P,P),\qquad
  \Re K(P,P^*)\ge K(P,P)
    \ \Longleftrightarrow\
    \delta_2=\delta_2^*\ \text{and}\ \delta_5=\delta_5^* .
\]
The first bound comes from [the geometry of the two returned tables](BOUNDS.md). The second comparison forces equality. Both outcomes occur in the [same model](RHDefectBound.lean#L64).

For the analytic specialization \(\delta_n=n^\rho+n^{1-\rho}-(n+1)\), the [two frequencies](TWO-FIVE.md#why-two-reality-tests-also-suffice) give simultaneous reality exactly on the critical line for nonreal \(\rho\). **What remains open is why the reverse inequality must hold at zeta zeros.** The internal result applies to arbitrary admissible coefficients. The analytic specialization is outside Lean.

| Equivalent tests on the recovered coefficient point | Proof |
|---|---|
| [The real part reaches the diagonal](TWO-FIVE.md#the-weak-inequality-in-lean) | [Weak inequality](RHWeakLabel.lean#L54) |
| [The raw entries agree](TWO-FIVE.md#one-raw-kernel-comparison) | [Compact label and closed return](RHCompactLabel.lean#L115) |
| [The quadrance to the mirror vanishes](TWO-FIVE.md#one-point-for-both-defects) | [Both prime routes](RHRayDiamond.lean#L63) and [squared minors](REVERSAL.md) |

[Changing one other prime](TWO-FIVE.md#any-finite-set-of-deletion-tests) can introduce a zero at any prescribed nonreal point in the strip while preserving all the chosen finite deletion ratios, positive Dirichlet coefficients and reflection with a changed scale. [Keeping the original scale](TWO-FIVE.md#exactly-which-scale-a-finite-correction-requires) excludes every nonconstant normalized finite Dirichlet polynomial correction by a direct growth comparison. Whether the datum fixes that analytic scale remains open. The argument uses ordinary complex analysis outside Lean.

## Related tests and prime paths

**[The two product tests at norm 10](TWO-FIVE.md#two-product-tests-at-norm-10)** pair the roots of the two local splits in both orders. For \(uv=2,\ xy=5\), Lean proves \((N(xv)-10)(N(xu)-10)=20N(x)(E_5-E_2)\). Each factor vanishes exactly when a [pencil of four lines](PENCILS.md) returns the paired root. The [joint proof](RHTenPencils.lean#L96) records this on the original tables and the [model](RHTenPencils.lean#L107) has no arguments. Establishing a return at every nontrivial zeta zero remains open.

**[What the defects at 2 and 5 tell us](TWO-FIVE.md#one-match-or-both)** now follows in Lean from the contact datum for arbitrary admissible internal splits. The [signed bisector calculation](TWO-FIVE.md#a-signed-test-at-the-common-pole) reads \(20(E_5-E_2)\) at the common pole in the original representatives. Either of two incidence matches gives equal minimum quadrances. Both matches together give zero minima and exact return on both tables. The [joint proof](RHPrimeBisector.lean#L89) also connects them to one surviving contact at 2, 5 and 10. The [constructed example](RHPrimeBisector.lean#L100) has no arguments. The missing analytic implication is that a nontrivial zeta zero forces at least one match for the common powers.

**[The defects at 2 and 5 as distances to one polar](TWO-FIVE.md#the-two-defects-as-minimum-quadrances-to-one-polar)** gives a geometric formulation of the missing inequality. [The proof from the datum](RHDefectMinimum.lean#L133) constructs both norms on the same frame. [The order theorem](RHDefectOrder.lean#L51) shows that comparing the normalized energies is equivalent to comparing two attained minima of compact quadrance. The remaining question is why the minimum for 5 should be at most the minimum for 2 at every nontrivial zeta zero.

**[One surviving contact](CONTACT.md)** determines the unique reflected coefficient for each deletion. [Lean](RHContactLaws.lean#L45) shows that one pair of points with incident images at 2, 5 and 10 is equivalent to both coefficients being fixed by reflection. The [examples](RHContactExamples.lean#L28) realize both fixed and exchanged coefficients at each prime on the same plane. What selects the fixed case at actual zeta zeros remains open.

**[The joint return at 2, 5 and 10](TEN.md)** constructs the common-multiples coefficient from the two deletions. In [Lean](RHReadLaws.lean#L120), one common compact label for the three readings is equivalent to exact return at both primes. The [cubic proof](RHReadProducts.lean#L83) works with independent multipliers. Equality at the first two positions leaves a reciprocal ambiguity. The analytic question is why the three positions should agree at every zeta zero.

**[One comparison at 2 and 5](TWO-FIVE.md#one-comparison-of-two-paired-defects)** recovers a squared distance from each paired defect. The [geometric identity](RHDeletionSkew.lean#L81) is in Lean. In the ordinary complex calculation the reading at 5 exceeds the reading at 2 at every off-line zero, and the readings agree on the line. Proving the opposite weak inequality for the actual zeta zeros remains open.

**[One prime and exact return](DELETION.md)** keeps the two factors separate and calculates the change of scale when one Euler factor is removed. The [Lean proof](RHDeletionLaws.lean#L60) shows that one unchanged diagonal suffices to extend the measured input and output to a unique central symmetry of both tables. Whether the zeta coefficients at a zero give that diagonal equality remains open.

**[Zeros of the closed transfer](LOOPS.md)** follows a path twice to prove that each trace root has strictly negative shift. [The Lean proof](RHDoublePass.lean#L89) puts the associated nonreal parameter on the internal critical line. [The first example](RHLoopRoots.lean#L33) uses the prime of norm two. A four-step counterexample separates this result from the symmetric core.

**[Prime paths and the symmetric core](DIAMOND.md)** explains why the three-step trace is symmetric, where order dependence first appears, and how to compute one value for each image at every shift. [The arithmetic correspondence](NATIVE.md#from-independently-chosen-counts-back-to-one-image) constructs a denominator for any finite choice of prime counts.

**RH progress.** The [finite prime path calculation](#a-finite-test-on-prime-paths) uses four entries of the two selected tables on each edge. Every path ending at zero amplitude gives a parameter on the internal critical line. The [order test](#why-the-order-matters) also shows why following one path cannot define a value on denominator classes. [The continued Euler product](LOOPS.md#what-a-zeta-zero-gives) can carry zeta zeros. The implication from such a zero to a finite trace root or a limit of trace roots remains open.

## The geometry and arithmetic package

Start with [the independent proof](NATIVE.md). It recovers the Gaussian lattice by iterating two contact motions. One is the frame move. Two steps of the other take the mark to a distinct row with which a paired motion interchanges it. [The orbit theorem](RHOrbit.lean#L125) connects this construction to both tables. [A further symmetry](RHOrbit.lean#L75) sends the mark outside the lattice. The [native entry point](RHNative.lean#L71) has the relational datum as its only premise. The [prime test](NATIVE.md#how-the-reachable-set-recognizes-primes) looks for a proper image of the reachable set with no intermediate paired image. The [point test](RHClearing.lean#L24) recovers a denominator class directly from contact comparisons. Neither the statement nor the proof uses a spectral recurrence or a proposed analytic zero correspondence.

The [number theorem](RHNative.lean#L129) derives the counts, signed integers, Gaussian lattice, division and prime product law from the same frame. The [direct proof](RHMotion.lean#L155) gives two inverse quarter-turns before counting. The [orientation theorem](RHNative.lean#L141) identifies them on both tables. The [factorization theorem](RHNative.lean#L149) proves that both choices give the same prime counts and that these determine each nonzero lattice point up to a unit. Each of these theorems has the datum as its only premise.

The [comparison theorem](RHNative.lean#L171) reads the adjoint, reciprocal and squared norm of each prime step from [four entries of the returned tables](NATIVE.md#what-four-comparisons-determine). For either quarter-turn \(i\), the [first prime](RHDirection.lean#L64) gives a direction \(c=(1+i)/\sqrt{2}\) with \(c^2=i\). This direction preserves both tables and lies outside the Gaussian lattice.

Use `python3 -B verify.py --native --inventory` for this branch alone. The [native verification guide](NATIVE.md#verification) also gives the fresh replay command. The remaining sections describe a separate comparison with the earlier spectral work.

### What one model carries

[One model](RHBook.lean#L169) supports the entire audited theorem inventory on the same two tables. In the [joint certificate](RHBook.lean#L177) the original statements and their applications to the frame are separate conjunctions. The proof reads the originals back unchanged. It also records both the original and current applications after each finite history. An [extended record](RHBookReturn.lean#L30) carries both inputs and the rules for writing and reading the original record. [The independent guide](NATIVE.md#one-model-for-the-theorem-inventory) explains the quantifiers and verification.

The [reverse proof](RHAxis.lean#L65) recovers the contact datum from [four readings](RHProbe.lean#L65) and specified geometric motions preserving the same two sets of labels. It also recovers [exactly two inverse quarter-turns at the supplied unit](RHAxis.lean#L107). The [geometric tests](NATIVE.md#recovering-the-frame-from-the-tables) include two-step access on the axis. The earlier [one-entry proof](RHReenter.lean#L55) uses a reconstructed frame instead.

The [three-point example](RHSmallRecord.lean#L71) has two distinct tables, unique scalar readings, and recording and readback for every proved proposition. Every line motion fixes every point. Thus the recording rule and readings alone leave the geometry undetermined.

### Reapplying the recorded proofs

[The recovery proof](RECOVERY.md) obtains the frame applications from the original theorem conjunction, including the proof of the compact source and the walk identification. The kernel checks the translation with a single variable for that conjunction. A separate construction obtains the model and the reading rules by projection. On a carrier passing the [observations](RHObservedPair.lean#L21), any finite number of enlargements can be read and [reapplied on the same tables](RHRefold.lean#L75).

The [combined projection index](verification/projections.tsv) gives the path to every theorem. It includes the arithmetic and spectral results and the general laws for recording and reading them. This finite retrieval procedure has no claim to decide every true arithmetical statement.

### Scope of the theorem inventory

The [assertion index](scope/claims.tsv) lists the 198 named assertions and the internal comparisons available for 131 of them. The other 67 have no current mapping. The [premise index](scope/premises.tsv) groups the inputs by predicate and counts supplied and remaining uses. Run `python3 -B scope/read.py --premise OrbitSource` to locate those uses in the proved statements.

[The source comparison](SCOPE.md) traces the 7,343 older theorem names, 198 named manuscript assertions and 897 recorded conditions separately. It preserves earlier open classifications. [The lookup tool](scope/read.py) shows each recorded statement, its projection path and its matched and unmatched arguments. Use `--historical` to inspect an earlier theorem, or `--item 303` to see the source conditions, historical references and internal results for exact return side by side.

### Reading the audit

The independent replay records 6,688 theorem statements. Of these, 41 have no arguments, 516 have parameters and no outer proposition binders, and 6,131 have at least one proposition binder. These are syntactic counts of the outer quantifiers in the kernel ledger. They do not classify every condition inside a proposition or count independent axioms. Of the 1,394 new independent theorems, 1,336 have proposition binders. Two especially useful exceptions are [the equivalence](RHNative.lean#L79), parameterized by a type and a relation, and [the constructed example](RHNative.lean#L89) with no arguments.

[The combined register](verification/applications.tsv) lists the arguments actually supplied on the common model. The kernel checked 4,892 applications using 7,266 outer proposition arguments. Of these applications, 1,011 have no outer proposition arguments left and 601 have no outer arguments left at all. The 16,975 remaining proposition arguments count repeated conditions across the inventory. The [walk identification](RHBookReturn.lean#L15) now supplies the lattice premise for both the [local witness](RHLocalDiamond.lean#L84) and the [first zero trace](RHLoopRoots.lean#L33). The matcher is partial and does not claim that an unmatched argument is independent.

All 62 direct occurrences of the contact datum as a theorem input were supplied. The generic matcher fills every argument of fifty-eight applications. For the [four with additional conditions](NATIVE.md#the-four-datum-applications-with-additional-inputs), a [separate proof](RHFeedback.lean#L48) constructs compatible inputs on the compact face and records the four conclusions together. The [direct turn theorem](RHMotion.lean#L155), [arithmetic](RHNative.lean#L71) and [spectral theorem](RHReturn.lean#L127) are all in the first group. The ledger reports the generic matches separately to avoid double counting.

The forward theorem takes only the datum as its premise. The rule for recording a statement works on a proved statement with its original quantifiers intact. The proof of the rule is itself recorded. This does not turn a conditional assertion into an unconditional one or establish completeness for a proof search procedure.

## The compact dual and the critical line

This separate Lean package starts at the relational datum. It recovers a finite critical-line theorem, the Weyl pair of exponents and the two cubic equations for arithmetic nodes using the scalar operations, pairing and comparison tables supplied by the datum. The base is the signed modular proof commit `77923b8e59525c5efb65dda1de41e2c162833c87`. The verifier checks every base file before using its code.

[The two primary papers](PAPERS.md) guide the geometric and arithmetic parts. The note identifies the corresponding Lean results and checks the proposed denominator transfer. The finite radial and prime path tests each force their boundary roots onto the line. **The connection from zeros of the completed Gaussian zeta to this spectral condition remains open.**

## The spectral tests

Write \(e\) for the recovered unit, \(o\) for zero, \(s^*\) for conjugation and \(t=e-s\) for the complementary channel. The internal [critical-line condition](RHCasimir.lean#L19) is

\[
                       s+s^*=e .
\]

[From the literal datum](RHReturn.lean#L127) the following three tests characterize that same condition for every scalar.

* The reflected conjugate \(e-s^*\) equals \(s\).
* The channel weights \(ss^*\) and \(tt^*\) agree.
* The diagonal cells at \(s\) and \(t\) have a common output. One can use either the compact or reciprocal table, including at the exceptional inputs.

In Lean, a table is a ternary relation. The compact test reads \(\exists z,\ K(s,s,z)\land K(t,t,z)\). The reciprocal test uses \(L\) in both positions. The proof [compares the two weights](RHBalance.lean#L39) by adding the same mixed term to each. It [recovers diagonal equality](RHCasimir.lean#L98) from the actual tables without taking cube roots.

The [Casimir](RHCasimir.lean#L74) is computed as \(C(s)=-4s(e-s)\) using the additive inverse and two doublings. Its reality has precisely two branches,

\[
                      C(s)^*=C(s)\quad\Longleftrightarrow\quad
                      s^*=s\ \lor\ s+s^*=e .
\]

The point \(o\) has real Casimir and lies off the line. The [quarter-turn construction](RHModes.lean#L91) supplies nonreal examples both on and off the line. The cancellation proofs do not require a global equality decision on the carrier.

The [exact fibre theorem](RHWeyl.lean#L25) proves that the only parameters with Casimir \(C(s)\) are \(s\) and \(e-s\). [Mellin exponents](RHWeyl.lean#L72) are conjugate precisely on the critical line.

## A finite boundary that forces the line

Consider the projector recurrence chosen in the earlier Hilbert–Pólya work. In conventional notation, \(v_0=1\), \(v_1=(6+\mu)/6\), and

\[
 d(d+2)v_{d-1}-(2d+3)(d+2)v_d+(d+2)(d+3)v_{d+1}=\mu v_d.
\]

Set \(n=d+1\), \(r_d=(d+1)v_d\), \(r_{-1}=0\), \(h_d=(d+2)(r_d-r_{d-1})\), and \(z=\mu+1\). Expanding the difference of consecutive fluxes gives the left side above plus \(v_d\). This explains the [internal recurrence](RHRadial.lean#L21) starting from \((n,r,h)=(1,1,2)\),

\[
       nv=r,\qquad h'=h+zv,\qquad (n+2)g=h',\qquad r'=r+g.
\]

Lean uses the recovered unit for every increment. It proves [existence](RHRadial.lean#L73) and [uniqueness](RHRadial.lean#L114) at every positive internal count. The equation was chosen to study the earlier finite response. The proof does not show that every admissible dynamics must have this recurrence. The change of variables explains the relationship to the prior complex-valued code without importing it.

For \(\mu=C(s)\) the [shifted identity](RHShift.lean#L18) gives \(z=(s-t)^2\). At each step the [pairing calculation](RHEnergy.lean#L19) adds \(z\,n|v|^2+(n+2)|g|^2\) to \(hr^*\). Starting from \(2\), [induction](RHEnergy.lean#L95) gives

\[
        hr^* = W + z M,\qquad W>0,\quad M\ge 0 .
\]

The [boundary condition](RHFirst.lean#L49) asks only that the exterior \(r\) have the zero row. In the old indexing \(v_{N+1}=0\) corresponds to rank \(N+2\). At this boundary positive work excludes zero mass. Conjugating the identity and cancelling the mass [forces \(z\) to be real and outside the real squares](RHEnergy.lean#L113). The [exact shift criterion](RHShift.lean#L71) then yields \(s^*\ne s\) and \(s+s^*=e\). This eliminates the real-axis exception without imposing nonreality on a root.

The [first root](RHFirst.lean#L92) is constructed at rank two. In ordinary notation the construction uses \(s=(1+i\sqrt5)/2\), \(\mu=-6\), \(z=-5\), and final flux \(-3\). Swapping the parameters yields the companion root. The [endpoint theorem](RHEndpoint.lean#L22) passes every boundary root to both comparison tables and the adjoint test.

## Arithmetic nodes and the transfer

For \(qx=p,\ sy=r\), the [off-diagonal equations](RHNodes.lean#L48) clear the denominator \(D=qs^*\) on both faces of the actual returned kernel. The [diagonal gap](RHNodes.lean#L76) is positive for nonzero denominators in the ball. This works before choosing a Gaussian lattice.

For the inverse marks \(x=1/q\), \(y=1/s\) on a prime step \(s=pq\), both mixed entries determine the same pairing. The parent and child compact diagonals then give [two distinct ratios](RHRead.lean#L160), \(p^*\) and \(1/p\). The [joint theorem](RHReturn.lean#L50) puts these readings and the forward transfer on the same walk. The [pairing theorem](RHAdjoint.lean#L21) identifies \(p^*\) as the adjoint multiplier on the original space. Identifying an adjoint on a space of functions on the walk would require a separate argument.

The [forward transfer from the datum](RHTransfer.lean#L82) acts along immediate inclusions of paired images. Its only fixed vector on the nonzero walk is zero, with arbitrary scalar weights on the edges. The [earlier generic argument](RHForward.lean#L37) accepts a supplied grade. The new proof derives the [depth and finite predecessor classes](RHNative.lean#L159) from contact motions, with a separate audit excluding that generic theorem from its dependencies.

For a target \(z\), use one term \(W(x,z)V(x)\) for each distinct incoming image \([x]\). The [exact sum](RHImageSum.lean#L21) permits no omitted or duplicated classes. [Every row exists](RHImageSum.lean#L32). When weights and coefficients respect the predecessor classes at the fixed target, [all enumerations give the same output row](RHImageSum.lean#L135). For arbitrary weights the sum is a relation, so different representatives can yield different values. Even then, [the fixed equation](RHTransfer.lean#L33) has exactly the zero solution up to equality of rows. Indeed a full image has no incoming term, and all predecessors of a deeper image have smaller depth.

The [reference guide](PAPERS.md) explains the implication for the proposed determinant. No analytic family of weights or zeta zeros is supplied by this calculation.

## A finite test on prime paths

Let \(b=pq\) be one prime step. The [edge definition](RHPrimeCells.lean#L22) starts with an immediate inclusion of images. At the reciprocal marks \(x=1/q\), \(y=1/b\), use the compact diagonals \(K(x,x), K(y,y)\) and the mixed readings \(K(x,y), L(x,y)\). The two multipliers are [unique](RHPrimeCells.lean#L65). [Recovering the prime](RHPrimeCells.lean#L42) identifies them as \(t=p^*\) and \(r=1/p\). The [six simultaneous tests](NATIVE.md#the-six-conditions-and-the-cubic) concern the selection of the compact table supplying these readings.

The following [recurrence](RHPrimePacket.lean#L23) is a choice of spectral test. The datum supplies the arithmetic, the prime steps and both multipliers. We have no uniqueness theorem selecting this recurrence, its initial values or its endpoint condition. Write \(z=C(s)+1=(2s-1)^2\). Start with amplitude \(u=1\) and flux \(h=1\). At each edge set

\[
 d=h+zu,\qquad h'=r d,\qquad u'=t u+h'.
\]

The [extension proof](RHPrimePacket.lean#L40) works on every available next edge. The [boundary predicate](RHPrimePacket.lean#L35) asks for zero final amplitude. Its definition contains no restriction to the line. Since \(p h'=d\), moving \(p\) across the pairing gives the [energy identity](RHPrimePacket.lean#L59)

\[
 \langle h',u'\rangle=\langle h,u\rangle+z\langle u,u\rangle+\langle h',h'\rangle .
\]

Thus at the endpoint \(0=W+zM\), where \(W\) starts at one and accumulates flux squares, and \(M\) starts at zero and accumulates amplitude squares. Positive work forces \(M\ne0\). The [common energy argument](RHEnergy.lean#L71) and the shift identity give the [finite line theorem](RHPrimePacket.lean#L92)

\[
 s+s^*=1,\qquad s^*\ne s .
\]

[Swapping \(s\) and \(1-s\)](RHPrimePacket.lean#L107) leaves the path test unchanged. For a single step the [boundary equation](RHPrimeRoot.lean#L19) reduces to \(N(p)+1+z=0\). The [existence proof](RHPrimePacket.lean#L117) constructs a root for every prime edge. The [first interior example](RHPrimePacket.lean#L134) uses \(1+i\) followed by \((1+i)^2\), so \(N(p)=2\), \(z=-3\) and \(C(s)=-4\). In ordinary complex notation the two parameters are \((1\pm i\sqrt3)/2\). Those expressions describe the internal square and complement equations.

## Why the order matters

[Multiply both coordinates by the current denominator](RHPrimeOrder.lean#L35). In these coordinates, \(U=qu\) and \(H=qh\), an edge of norm \(n=N(p)\) acts by

\[
 H'=H+zU,\qquad U'=nU+H'.
\]

Starting at the unit, take two prime steps of norms \(n\) then \(m\). Set \(A=n+z\), \(B=m+z\), \(d=1+z\). The [two-step calculation](RHPrimeOrder.lean#L82) gives the terminal amplitudes, scaled by their common denominator,

\[
 U_{n,m}=BA+B+d,\qquad U_{m,n}=AB+A+d .
\]

Their difference is \(m-n\) for **every** \(z\). The [distinct primes proof](RHPrimeDistinct.lean#L18) uses the prime of norm two and a prime factor of three. If the second had norm two, it would divide both three and two, hence the unit. The [path theorem](RHPrimePaths.lean#L55) constructs both paths from the actual table entries and proves that even the unscaled amplitudes differ at exactly the same mark.

### The part shared by both orders

The [continuant proof](RHChain.lean#L30) changes coordinates on the scaled path. The [two-step comparison](RHDiamond.lean#L71) characterizes equality of path amplitudes. In the amplitude and flux coordinates the step matrix is

\[
 M_n=\begin{pmatrix}n+z&1\\z&1\end{pmatrix}.
\]

Both products have determinant \(nm\) and trace \(T=(n+z)(m+z)+2z+1\). In particular \(U_{n,m}=T+m\) and \(U_{m,n}=T+n\). Subtracting the **last** prime norm from either terminal amplitude leaves the same polynomial. Its linear coefficient minus two gives the sum of the norms and its constant term minus one gives their product. Thus the unordered pair of norms can be recovered from the polynomial. Distinct primes can have equal norm, so this does not in general recover the primes themselves.

The obstruction concerns this update with these initial data. A single value on each denominator would have to agree along both paths. A sum over paths would require its own boundary calculation, including the cross terms in the energy. The [spectral result from the datum](RHReturn.lean#L127) includes the line theorem and this obstruction on the same walk, in either orientation.

[The two-sample proof](RHTraceReturn.lean#L62) recovers the norms up to order from the trace at zero and one nonzero shift. The [cube proof](RHTripleReading.lean#L100) gives the same endpoint and symmetric scalar for all six orders, and the exact correction for any realization. The [calculation on longer paths](DIAMOND.md#why-the-correction-has-this-form) explains the matrix trace and the first loss of full permutation symmetry.

### Two ways to compare all orders

[Following both columns](RHColumns.lean#L64) identifies the earlier three-step value with the [actual trace](RHCubeDiagonal.lean#L20). For four steps the [trace difference](RHFourSwap.lean#L22) is \(z(c-b)(d-a)\) when the middle norms \(b,c\) are interchanged. Two primes of distinct norms suffice to prove that [agreement of all ordered traces](RHMidpoint.lean#L33) holds exactly at \(s+s=1\). This condition excludes every [finite packet root](RHMidpoint.lean#L57). A zero of one ordered trace is a different condition. The [two-pass argument](LOOPS.md#the-square-root-free-proof-in-lean) treats it for every length.

The [normalized action](RHFourCycle.lean#L70) squares to minus the identity exactly when the trace vanishes. Under this condition every nonzero scalar pair returns for the first time on the fourth application.

[Allowing one shift per prime](LOOPS.md#one-global-parameter-and-two-local-shifts) preserves both two-step offsets. If the roots at the two edges are \(a,a^*\) and \(b,b^*\), the [difference](RHMixedGap.lean#L63) between the sum of corresponding products and the companion trace is \(N(a-b)\). The [joint local theorem](RHLocalLaws.lean#L55) supplies a positive-gap example from recovered primes. It does not identify the roots with analytic powers.

The [symmetric core](RHCoreReading.lean#L41) uses a separate commuting update on the same cells. Lean proves its [three-channel identity](RHCoreReading.lean#L83) and [recurrence for every final divisor](RHCoreReading.lean#L112) including at \(z=-1\). The [polynomial argument](DIAMOND.md#a-characterization-of-the-symmetric-polynomial) shows how its coefficients are recovered from cyclic orders before specializing the norm labels. Choosing that coefficient order and connecting these evaluations with analytic zeros remain separate issues.

## Comparing two returns

For a nonreal parameter both channels are nonzero. [The ratio](RHModes.lean#L29) \(c=s/t\) is the unique scalar with \(ct=s\). It gives an algebraic comparison using the two existing channels. This is a new choice of scalar for the comparison. It makes no identification with the analytic exponential character of the earlier work.

The [pairing calculation](RHAdjoint.lean#L21) determines the adjoint of multiplication by \(c\) as multiplication by \(c^*\). Take a mode \(x\) whose row differs from zero and form \(y=cx\). Its inverse return \(c^{-1}y\) always has the original row. [Agreement with the adjoint return](RHModes.lean#L70) \(c^*y\) on this one mode is equivalent to the critical-line condition. It is also equivalent to the action being central on both actual tables. Here central means that the action preserves the table and its graph is invariant under every table symmetry. Modes can be off the scalar axis. Equality of their rows is the relevant comparison when names repeat.

[Persistence](RHReturn.lean#L111) records the calculation through arbitrary finite interleavings of full replies, new observations and proposition records. [The constructed model](RHReturn.lean#L136) has no parameters or premises and supplies an actual first reply before the subsequent histories. [The general result](RHReturn.lean#L127) takes only the carrier, relation and the datum on that relation.

## Boundary of the RH claim

[The family criterion](RHReturn.lean#L25) quantifies over any predicate \(Z\) on the parameter axis. All its scalar members lie on the line exactly when every complementary pair has the common diagonal reading. Equivalently their Casimirs must be real and every self-conjugate member must satisfy \(s+s=e\).

[The trace limit theorem](RHTraceLimit.lean#L59) allows the word to vary. Arbitrary approximation by actual shifted finite trace roots suffices for criticality. The distance used in that test comes from the [same compact face](NATIVE.md#recovering-distance-from-projective-measurements). At a finite trace zero the [local denominator at unit exponent](RHTraceLimit.lean#L23) is strictly positive after clearing the norm.

[The continued Euler product](LOOPS.md#what-a-zeta-zero-gives) inherits nontrivial zeta zeros with the prime-dependent substitution. A second argument uses a shared shift with exponent \(1+s\), allowing finitely many local omissions at a given zero. Both calculations use external complex analysis. Neither implies that finite trace roots approach the zero.

**An arithmetic zero theorem is still needed.** There is no definition here of an analytic zeta function or an identification of its nontrivial zeros with such a family satisfying the test. The existence of a reciprocal return alone cannot supply that identification. These results establish a conditional route and do not prove the Riemann hypothesis.

## Earlier work and package boundaries

The earlier calculations are in the parent research repository. The main Lean sources under `v2/research/hilbert-polya/HilbertPolya/` supply the conventional notation.

| Earlier source in the repository | Part recovered here |
|---|---|
| `v2/research/hilbert-polya/HilbertPolya/CasimirFrameBalance.lean` | Partner fixed point, channel weights, Casimir and the real-axis exception |
| `papers/riemann-hypothesis/spectral-compatibility-proof/KernelDualAdjoint.lean` | Pairing adjoint, reciprocal and adjoint returns on the same mode |
| `NoncompactBoundaryZeros.lean` | Normalized finite boundary response |
| `NoncompactProjectorQuadratic.lean` | Rank weights, shifted energy and strict boundary constraint |
| `ResponseJet.lean` | Casimir coordinate |

The earlier sources are not imported. The new files contain no field instance, Mathlib dependency or analytic input. Axis operations are graphs supplied by the modular proof. The work uses Lean's type theory and checking kernel.

## Verification of both branches

The 448 modules include a historical loader, 1,885 new theorems and 407 new definitions. The joint replay includes all 6,444 declarations in the signed modular inventory, 496 additional historical declarations, 2,292 new named declarations and six generated pattern matchers. The fresh trust-zero kernel checked all 9,238 declarations and regenerated 82 recursors. It verified recordings of 7,179 entire theorem statements, rejected a deliberately corrupted model proof and checked 263 result profiles independently. The ledger has no axiom declarations. A recorded conditional statement retains its premises. Recording a proposition does not discharge a hypothesis.

Use Python 3.11 or later and the base project's pinned Lean 4.29.1 Apple silicon executable. Set `MODULAR_LEAN` if the executable is outside the default location. The lightweight commands read the saved ledgers. A fresh check needs process-list access for the memory guard. It runs only one Lean worker with a 9,536 MiB limit and asynchronous elaboration disabled.

```sh
python3 -B verify.py --inventory
python3 -B test_native.py
python3 -B test_audit.py
python3 -B test_continuants.py
python3 -B check_coefficients.py
python3 -B scope/check.py
python3 -B scope/test_scope.py
python3 -B scope/read.py --item 303
python3 -B scope/read.py RH.frames_from_datum
python3 -B scope/read.py RH.markers_from_datum
python3 -B scope/read.py RH.transverse_from_datum
python3 -B scope/read.py RH.defect_bound_from_datum
python3 -B scope/read.py RH.bounds_from_datum
python3 -B scope/read.py RH.label_from_datum
python3 -B scope/read.py RH.insertion_from_datum
python3 -B scope/read.py RH.ray_from_datum
python3 -B scope/read.py RH.ten_from_datum
python3 -B verify.py --book
python3 -B verify.py --fresh
```

To regenerate the reports, `--replay` runs a new kernel audit using hash-checked compiled modules. `--refresh` rebuilds all modules before the audit. Run `python3 -B scope/check.py --refresh` after regenerating the combined reports.

In the project the verifier reads the base from the pinned Git objects. The portable source bundle includes the matching base archive and works outside the repository with the pinned compiler. All build products stay under `.build/`. No Lake run or original project edits are needed.

[The source inventory](verification/inventory.tsv) lists each new declaration, its premises and its dependency count. [The recording index](verification/recordings.tsv) covers all theorems, including the independent modular roots. The standalone proof and combined proof have separate ledgers. A regression test compares all signed and native declarations, binder reports and frame applications across the two runs. [The profile table](verification/profiles.tsv) shows separate empty-environment replays. [The ledger](verification/kernel.json.gz) contains the printed statements, dependencies and binder analyses. [The totals](verification/totals.json) pin the sources and ledger. The replay checks each complete theorem statement as a record, retaining all implications and quantified hypotheses.
