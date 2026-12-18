# Coverage of the compact-dual claims

The kernel audit counts proofs in the current Lean package. The historical project also tracked claims in two manuscripts and statements expressed in older libraries. Their units of counting differ. This index preserves the earlier statuses and compares them with the current proof inventory by qualified name.

## The remaining work at a glance

The [named assertions](scope/claims.tsv) list all 198 statements, one per row, in manuscript order. Of these, 131 have at least one internal comparison. Filter `internal_comparisons` to zero to find the **67 without a mapped comparison**. A missing mapping may mean an existing proof has yet to be linked. The columns for no remaining outer propositions and no remaining outer arguments count compared Lean theorems after application to the common model. A zero in the historical conditions column only means the earlier index listed no condition there. The exact source status remains separate throughout.

The [premise index](scope/premises.tsv) groups every outer proof input in the combined ledger by its head symbol. A theorem using the same relation three times contributes one theorem and three occurrences. A binder is counted as supplied only if the model application fills that position. For example, contact is supplied in [the Ricci weight theorem](RHCurvatureWeight.lean#L86). The two readings in [the face comparison](RHCurvatureWeight.lean#L57) range over arbitrary points, so they remain parameters of the comparison. The [joint laws](RHCurvatureLaws.lean#L20) give existence on the regular domain.

To inspect which applications still contain a hypothesis, use a unique suffix or full head name.

```sh
python3 -B scope/read.py --premise Concise.ContactInput.datum
python3 -B scope/read.py --premise OrbitSource
python3 -B scope/read.py --premise CurvatureStep
python3 -B scope/read.py RH.connection_secant
```

The premise query prints the theorem name, one-based binder position and local variable for each use, with remaining positions first. The theorem query gives the complete statement and application. The labels `forall`, `Not` and `other` can group very different statements. Even a named predicate can have different arguments in different uses. Counting these rows does not give a count of independent assumptions. For the check on declared axioms use the [kernel audit](README.md#verification-of-both-branches).

## How to look up a claim

1. Find the assertion in [the source index](scope/items.tsv). The key joins the other files. The index lists 198 named assertions, 107 definitions, 390 unnumbered items, 33 dashboard claims and 7 source issues. The prose index is selective. The two manuscripts contribute 194 and 4 named assertions respectively.
2. Read its [conditions](scope/conditions.tsv). The 897 entries comprise 592 inherited and 44 explicit conditions, 129 retained assumptions, 30 external inputs and 102 dependencies on source definitions. These count occurrences. Some retain the source's stated domain, and others describe what the earlier formalization still had to supply.
3. Follow the [declaration references](scope/links.tsv) to the [historical theorem index](scope/historical.tsv). The 931 reference occurrences mention 600 distinct declaration names. Roles such as component and whole assertion are kept separate.
4. If a row has proposed replacements, join the keys in `current_candidate_keys` to [the supplier index](scope/suppliers.tsv). A matching definition supplies vocabulary. A matching theorem supplies the full statement printed in the new ledger, subject to its actual hypotheses. Neither establishes that the older statement has the same meaning.

For example, item 133 concerns exterior spread and side-polar spread. Its original conditions include a three-dimensional complex module, a volume form and a nondegeneracy condition. The current proof uses a recovered pairing and two nonzero self-readings for the exterior pairs. Inspect the internal result and the older references separately.

```sh
python3 -B scope/read.py --item 2
python3 -B scope/read.py --item 10
python3 -B scope/read.py --item 12
python3 -B scope/read.py --item 14
python3 -B scope/read.py --item 37
python3 -B scope/read.py --item 43
python3 -B scope/read.py --item 48
python3 -B scope/read.py --item 63
python3 -B scope/read.py --item 76
python3 -B scope/read.py --item 88
python3 -B scope/read.py --item 90
python3 -B scope/read.py --item 151
python3 -B scope/read.py --item 167
python3 -B scope/read.py --item 180
python3 -B scope/read.py --item 182
python3 -B scope/read.py --item 202
python3 -B scope/read.py --item 206
python3 -B scope/read.py --item 224
python3 -B scope/read.py --item 226
python3 -B scope/read.py --item 228
python3 -B scope/read.py --item 239
python3 -B scope/read.py --item 252
python3 -B scope/read.py --item 291
python3 -B scope/read.py --item 303
python3 -B scope/read.py --item FPL:thm:recursive-realization
python3 -B scope/read.py --item 331
python3 -B scope/read.py hs_exact_line_test
python3 -B scope/read.py hs_exact_point_test
python3 -B scope/read.py RH.height_presentation_iff
python3 -B scope/read.py RH.chart_return_from_datum
python3 -B scope/read.py RH.ricci_from_datum
python3 -B scope/read.py RH.curvature_closure
python3 -B scope/read.py RH.band_from_datum
python3 -B scope/read.py RH.lift_table_iff
python3 -B scope/read.py RH.chart_partner
python3 -B scope/read.py RH.chart_kernel_word
python3 -B scope/read.py RH.automorphy_from_datum
python3 -B scope/read.py RH.gram_from_datum
python3 -B scope/read.py RH.phase_disjoint
python3 -B scope/read.py RH.center_laws
python3 -B scope/read.py RH.projector_from_datum
python3 -B scope/read.py RH.normalized_cross
python3 -B scope/read.py RH.hermitian_action
python3 -B scope/read.py RH.index_walk_trace
python3 -B scope/read.py RH.chart_records
python3 -B scope/read.py RH.frames_from_datum
python3 -B scope/read.py RH.history_pull
```

With `--item` the reader rebuilds the comparison from the pinned source records and the current kernel ledger. It prints historical conditions and references separately from the recovered statements and their remaining inputs. A zero count means there is no indexed entry in that category. It says nothing about the truth of a claim.

For theorem lookup the reader accepts a full theorem name, a unique suffix or a projection path printed by a previous lookup. It checks that descending the balanced conjunction reaches the requested leaf, then shows the original statement and which arguments the frame actually supplied. Pass `--native` for the independent arithmetic ledger. A path belongs to its own inventory version. The two ledgers can assign different paths to the same statement. The `used_for_application` field tracks the direct proof inputs of the frame translation. The three separate projections of `model_book`, `roster_return` and `roster_read` for constructing and reading the model are checked by the [audit driver](audit/BookCheck.lean.inc) outside that count. Run the inventory check below to validate the saved application table before using the reader.

## Internal comparisons with the two manuscripts

The [internal comparison table](scope/internal.tsv) makes 665 comparisons for 131 named assertions, 45 definitions and 88 unnumbered items. These cover 256 items in the compact-dual manuscript and eight in the fixed-point manuscript. Each row gives the recovered statement, the proposition inputs supplied by the common frame and the conditions left on the particular objects being compared. The comparison script checks these lists against the kernel ledger. It also checks that every argument is supplied for the [projection](RHProjectionLaws.lean#L89), [projective](RHProjectiveLaws.lean#L95), [bisector](RHBisectorLaws.lean#L93), [pencil](RHPencilLaws.lean#L131), [reversal](RHReversalLaws.lean#L68), [cycle](RHCycleLaws.lean#L77), [two-point bound](RHBoundLaws.lean#L68), [frame return](RHFrameReturn.lean#L72), [chart return](RHChartReturn.lean#L85), [curvature return](RHCurvatureReturn.lean#L68) and [automorphy](RHAutomorphyReturn.lean#L76) results from the datum. The corresponding model theorems have no arguments.

The [one-table presentation](RHAxisHeightReturn.lean#L63) is an internal equivalence. It retains a relation between the original names and the occupied rows, separation on those rows and the test for axial names. On the compact table's own contacts, the [frame and six conditions](RHChartReturn.lean#L21) suffice to [recover the chart laws](RHChartReturn.lean#L77). The script checks that the frame supplies every argument for constructing the presentation and recording its equivalence with the datum. These internal steps are counted separately from the manuscript comparisons.

The curvature checks require full applications of the [first trace at the origin](RHCurvatureWeight.lean#L86), [joint laws](RHCurvatureLaws.lean#L61), [construction](RHCurvatureReturn.lean#L68) and [record of both directions](RHCurvatureReturn.lean#L83). The [model theorem](RHCurvatureReturn.lean#L98) has no inputs. The [reverse implication](RHCurvatureReturn.lean#L76) reads the shared geometry stored in the returned pair. The numerical trace values by themselves give no such implication.

For automorphy the check also requires full applications of the [transport equations](RHAutomorphyLaws.lean#L64), the [joint laws](RHAutomorphyReturn.lean#L55) and their [recovery from any shared pair](RHAutomorphyReturn.lean#L69). The [model theorem](RHAutomorphyReturn.lean#L87) requires no inputs. The laws quantify over motions and state explicitly where a motion must preserve a form or have an affine image.

The same check covers the [three-point laws](RHGramReturn.lean#L84) and [their construction from the datum](RHGramReturn.lean#L102), the [common centering scalar](RHProjectorLaws.lean#L53), the [projector laws](RHProjectorLaws.lean#L106) and [their construction from the datum](RHProjectorReturn.lean#L20). The [three-point model](RHGramReturn.lean#L110) and [projector model](RHProjectorReturn.lean#L29) take no arguments. The projector laws include both the three-point laws and the automorphy laws for the same returned pair.

The [band laws](RHBandReturn.lean#L57) use one recovered axis for [grid labels](RHBandGridLaws.lean#L110), [grid size](RHBandGridSize.lean#L94), [finite sums](RHBandSum.lean#L53), [tensor labels](RHBandTensorLaws.lean#L89), determinant readings and characters. The [return from the datum](RHBandReturn.lean#L75) proves those laws and their membership in the shared solution. The script checks full application of these results and that the [existence theorem](RHBandReturn.lean#L84) has no arguments. Individual comparisons retain the hypotheses on their inputs.

### Compact-dual manuscript

- Item 2 concerns the [shared stabilizer](#the-stabilizer-and-the-choice-of-lift). The same affine actions occur for each sign. The [orbit theorem](RHChartDomain.lean#L66) connects any two compact chart points and gives precisely the open ball as the negative orbit of a ball point.
- Items 5 and 6 use the signed denominator \(D=1+\varepsilon\langle x,y\rangle\) and the [normalized form amplitude](RHWeightTower.lean#L63). The squared modulus is the pair reading throughout the compact affine chart and for pairs in the open ball on the other face.
- Items 9, 13 and 14 use the first coefficient of \(x/D\) with \(y\) fixed. The [quadratic remainder](RHFirstResponse.lean#L58) is exact after clearing the denominator. The [mixed tensor formula](RHChartDifference.lean#L48) specializes at \(y=x\) to the rational expression in item 9. The [plane determinant](RHPlaneJacobian.lean#L73) of the backward map is the [third power](RHChartWeight.lean#L55) of \(D\). The [forward determinant](RHChartDensity.lean#L22) therefore equals \(D^{-3}\) off the pole. The comparison leaves open the analytic Hessian of the logarithmic potential.
- For item 9 the [mixed pairing](RHTangentForm.lean#L46) also has [adjoint symmetry](RHTangentForm.lean#L63). The [positivity test](RHMetricDomain.lean#L51) requires an actual positive reading in every nonzero direction. Testing a perpendicular direction recovers positivity of the diagonal denominator. Thus the positive domain is [the whole compact chart and exactly the open ball on the negative face](RHMetricDomain.lean#L69).
- For item 10 the [four-direction theorem](RHCurvatureTensor.lean#L79) gives \(R(u,\bar j,v,\bar l)=\varepsilon(g(u,\bar j)g(v,\bar l)+g(v,\bar j)g(u,\bar l))\). This compares two graphs and does not assert totality at a pole. [Existence](RHCurvatureTensor.lean#L26) requires a nonzero denominator and [uniqueness](RHCurvatureLaws.lean#L49) uses axis separation.
- For item 11 the [bisectional formula](RHCurvatureTensor.lean#L99) uses the squared norm of a mixed pairing. The [sectional identity](RHCurvatureTensor.lean#L106) proves the numerator equals \(2\varepsilon\) times the squared diagonal reading. It proves that factor is cancellable for a nonzero direction with positive diagonal denominator.
- Item 12 uses two successive contractions with the inverse columns. The [first](RHCurvatureTrace.lean#L53) yields \(3\varepsilon g\), the [second](RHCurvatureTrace.lean#L66) yields \(6\varepsilon\). The [scalar trace exists](RHCurvatureTrace.lean#L72) precisely off the pole. Its value [distinguishes the two signs](RHCurvatureWeight.lean#L57) even at different regular points. For item 14 the [trace coefficient agrees with the determinant weight](RHCurvatureWeight.lean#L47). [Two comparisons with the origin](RHRicciColumns.lean#L67) recover the entire response vector on rows. The [inverse columns](RHRicciColumns.lean#L97) use the zero column when the trace is absent.
- For item 15 the [radial identity](RHRadialDensity.lean#L49) reads the compact determinant as the squared modulus of the normalized entry to the origin. In the ball the determinant times the corresponding squared modulus is one. The comparison stops before taking logarithms or identifying a real volume measure.
- Items 23, 24 and 29 concern [signed diagonal readings and their orbits](FRAMES.md#what-fixes-the-scale). On the open ball the positive denominator tends to zero exactly when the nonnegative radius tends to one, measured using arbitrary positive tolerances on the recovered scalar axis. A common diagonal reading on either face gives a common action. At a nonzero point the stabilizer acts by one unit on its perpendicular line, all units occur and composition multiplies the labels. Identification with an external Lie group remains outside the comparison.
- Items 25–27, 31, 32 and 208 concern [normalized entries](BOUNDS.md#recovering-normalized-kernel-entries). Positive diagonal roots fix the scale. Interchanging endpoints conjugates the normalized form entry. The compact cube includes zero mixed entries. On the ball the proof supplies the inverse cube and verifies the reciprocal by multiplication. Logarithmic distances remain external.
- Items 28, 79–82, 84, 104 and 105 concern [closed signed walks](CYCLES.md). The phase comparisons require nonzero edge entries. The [trace comparisons](#projectors-and-closed-walks) identify precisely where that restriction enters. The equality of products under rescaling is proved for represented points. Positive diagonal normalization applies on the compact affine chart and in the open ball. For 84 the proof gives a unit for each spoke and a product identity with a positive factor. For 104 and 105 it gives conjugation of the complex reading, without a separate argument function. The three-edge identification requires no frame argument.
- Items 35–41 use [weights counted on the recovered axis](RHChartWeight.lean#L22), including zero. The compact base is the signed form entry. The ball base is a genuine reciprocal. The [power law](RHWeightPower.lean#L83) carries every represented nonempty path product, including closed paths, to its power. The [joint result](RHChartReturn.lean#L62) gives raw and normalized addition laws on both faces. For item 37, [agreement with the determinant at the compact unit](RHChartWeight.lean#L81) picks out weight three among those powers. This test leaves general kernel functions and logarithms outside the comparison. The partner table's assigned zero at a pole is separate from the ball calculation.
- Items 42–48 concern the [affine factors and their cancellation](#what-cancels-under-a-chart-change). The factors depend on the homogeneous lifts. The comparison retains separate domains for pairs, signed cycles, normalized products and cross-ratios.
- Item 63 and the repeated observations in 615 and 616 use \(q=1-\eta\). The [substitution theorem](RHAutomorphyRead.lean#L56) preserves the entire graph of any given evaluation relation \(G(q,z)\) after transport and independent changes of lifts. A particular zonal polynomial can be used once its evaluation graph is given. The comparison leaves the construction of \(Q_\ell\), its hypergeometric expression and the spectral interpretation open.
- Items 73–76 and 78 compare [three-point data](#what-the-pair-moduli-leave-undetermined). Two compact triangles give an explicit test of what the three pair readings determine.
- Items 85–90 and the projector part of item 94 concern [operators on the signed carrier](#projectors-and-closed-walks). The trace test determines the centering scalar on both faces.
- Items 98, 99, 101–103 and 106 concern [signed four-point readings and reversal](REVERSAL.md). The domain, four independent rescalings and conjugation apply to represented points. Item 101 compares the entries actually transformed. If these are kernel powers, the conclusion concerns those powers. Item 103 is covered for the pair readings. Arbitrary determinant expressions remain outside this comparison. The general cycle result is recorded under 104. Two rows cite the signed checkpoint directly for conjugate linearity and pair invariance.
- Items 110–116 and 118 are compared with the [signed bisector proofs](BISECTORS.md). The polynomial and its projective zero locus include null probes. Equality of normalized moduli requires both readings to exist. Covariance of the whole level uses a total preserving relation, with surjectivity on rows derived in the proof. The additional comparison between the two signs in definition 117 requires corresponding packet data.
- For items 121–123 the [projection proof](PROJECTION.md) includes attainment of the minimum compact quadrance even for zero projection. An identification with external trigonometric distance remains open.
- For items 126, 128–130, 132 and 133 the [incidence and volume proofs](PROJECTIVE.md) derive spread on represented sides. Two independently chosen nonzero volumes give the same reading. The transport proofs for 130 work on four related representatives. They do not identify an external abstract exterior algebra.
- For items 134–140 the proof classifies alternating volumes and derives the pole, its transformation law and the Gram identity. The pairing is linear in the first slot. The [quarter-turn test](RHVolumeAction.lean#L47) rules out the opposite slot for the pole equation at 135. The table flags the corresponding adjoints for the mixed reading at 137 and the transformation rules at 139.
- Items 142–149 concern [line and pencil cross-ratios](PENCILS.md). The proof works on represented spans with a bracket induced by any nonzero alternating volume and a transverse vector. It proves independence of both choices, four independent lift changes and covariance under matrices of nonzero determinant. Only the pole must have nonzero diagonal for signed polarity. Individual line points may be isotropic. The chart realizes every scalar and both signs return its adjoint. Identifying the internal carrier with all external complex planes or all abstract exterior forms remains outside the comparison.

- Items 150–153, 159–160, 166–167, 182, 187–188 and 295–296 concern [determinants and characters on the sixth roots](#characters-on-the-sixth-roots). The comparisons separate the determinant calculation from descent of a general representation.
- Items 161–165, 168–169, 176–177, 179–186, 190, 194, 283 and 285 concern [band labels and finite counts](#band-labels-and-finite-counts). They cover the arithmetic of weights, tensor labels, duals and grid counts.

- Items 202–204, 206, 207, 247, 290 and 291 concern [diagonal normalization](#diagonal-normalization-and-phase). The cross-ratio comparison includes zero numerators.
- Items 209 and 211–216 compare [one-vector Schur residuals](#one-vector-residuals-and-side-poles). The three-point cofactor and polar comparisons cover parts of 218, 219, 221, 222 and 224.
- Items 225, 226 and 228 use a [finite enumeration of labels](#finite-hermitian-matrices-and-traces). The action and the positive-power trace formulas allow arbitrary finite sizes.
- Items 233–235 and 237–240 compare [the characteristic cubic](#the-three-point-characteristic-cubic) with the signed triangle determinant. The three-point matrix and the individual projectors have separate trace questions.
- Items 250 and 251 concern [which two-point readings occur](BOUNDS.md#which-pairs-can-occur). Every entry of the closed disk occurs between two unit compact representatives. Equality of squared moduli is exactly change by a unit, including at zero. In the ball the normalized squared modulus ranges from one upwards. Every value occurs against the origin.
- Items 249, 252, 253, 259 and 260 concern [small packets and their determinants](#what-the-small-packets-establish). The comparison gives necessary tests for compact triples. Sufficiency and classification of those triples remain open.
- Items 268–271 and 273 concern the [diagonal and residual signs](#what-the-small-packets-establish) on the two faces. Only the zero row has zero compact diagonal. With a nonzero compact pole the two-point determinant vanishes exactly on its span.

- Items 274–277 concern the radial fixed point. The two form diagonals coincide exactly on the origin row. Each kernel diagonal takes the unit value there and nowhere else. For 276 and 277 the table tracks only the algebraic inputs. Logarithms, Taylor terms and analytic continuation remain outside that comparison.

#### The stabilizer and the choice of lift

For item 2 and its repeats 539 and 669, take any relation defined on all homogeneous lifts with aligned scalar coordinate and preserving one signed form. [Fixing the origin line](RHDualStabilizer.lean#L86) is equivalent to preserving both forms. The [induced affine relations](RHChartAction.lean#L89) are exactly the table actions for either sign. The characterization has no proposition inputs left after applying the common frame. Its sign and test relation still vary. This identifies an internal stabilizer on represented points. The comparison does not identify an external Lie group, a Cartan decomposition or all associated modules.

An [origin diagonal match](RHChartUnit.lean#L22) on either raw table detects a fixed origin. For a total homogeneous isometry, so does [one factor of unit norm there](RHChartUnit.lean#L41). The [full affine domain](RHChartAction.lean#L62) is another equivalent test. The distinction matters on the negative face. Every total isometry [acts throughout the ball](RHChartDomain.lean#L31), yet moving the origin to a different affine point [forces a missing input](RHChartUnit.lean#L53) somewhere in the entire affine chart. A [single nonzero ball point](RHChartExample.lean#L38) witnesses this failure for a motion of each sign.

For item 42, \(R\) relates \((1,x)\) to a lift representing \(\lambda(1,u)\), with \(\lambda\ne0\). A chart output exists [exactly when the leading image coordinate is nonzero](RHChartLift.lean#L51). The [uniqueness of the factor](RHChartLift.lean#L42) is for a fixed total homogeneous isometry \(R\). Multiplying a homogeneous representative by a central unit phase multiplies its factor by that phase and leaves its projective action unchanged. Thus a projective group element alone supplies no distinguished choice of \(\lambda\). For an origin stabilizer the [same unit](RHChartStabilizer.lean#L67) works at every point. The [specific lift of a table action](RHUnitLift.lean#L29) keeps the first coordinate, so it admits \(\lambda=1\).

There is a separate [comparison on one move](RHCommonFactor.lean#L70). Allow different homogeneous motions of the two signs to carry \(x\) to \(y\). Requiring their two factors to have equal squared norm forces [that norm to be the unit](RHCommonFactor.lean#L31). Existence of such a pair of motions is equivalent to existence of a simultaneous table action taking \(x\) to \(y\). This leaves the two original motions free to differ elsewhere.

#### What cancels under a chart change

For item 43 the [composition law](RHChartLift.lean#L86) uses the composed homogeneous relations and requires both affine steps. On lifts \((1,x),(1,y)\) the internal form reads \(B_\varepsilon(x,y)\). The manuscript uses \(\varepsilon B_\varepsilon(x,y)\), whose common sign cancels. For factors \(\lambda,\mu\) at these points and affine images \(u,v\), [entry transport](RHChartCovariance.lean#L23) gives
\[
 B_\varepsilon(x,y)=\lambda\overline{\mu}\, B_\varepsilon(u,v).
\]
Items 446, 447, 508 and 509 repeat these lift and entry equations. In item 44 the [pair modulus and quadrance](RHAutomorphyRead.lean#L32) retain their values and [their domain](RHAutomorphyRead.lean#L41), even if the mixed entry vanishes.

For items 45 and 46, the [compact formula](RHChartCovariance.lean#L51) multiplies the **image** entry by the endpoint powers to recover the original. The [reciprocal formula](RHChartCovariance.lean#L64) multiplies the **original** entry to recover the image. It requires the two inputs in the ball and derives membership of the images. [Normalization](RHAutomorphyWeight.lean#L143) retains only the powers of the unit phases. The weights are internal counts, including zero, and weight three gives the two returned tables. Items 500, 510 and 511 repeat these transformations.

Items 47 and 48 compare families whose transported lifts preserve the signed Gram entries and admit nonzero scales at each vertex. The [signed cycle](RHAutomorphyCycle.lean#L58) requires nonzero visited mixed entries and outgoing diagonals. The [cross-ratio](RHChartInvariants.lean#L21) needs only the four chart images and permits a zero numerator. On positive diagonals the [normalized form product](RHAutomorphyCycle.lean#L114) allows mixed zeros too. Given an affine image at each vertex, the [word construction](RHChartWord.lean#L51) transports a closed word without requiring a simultaneous choice of image lifts. The weighted results apply on the [compact chart](RHChartWord.lean#L78) and [from ball inputs](RHChartWord.lean#L92). The [returned tables](RHChartInvariants.lean#L44) have their own normalized product theorem for every nonempty closed word. Its outer premises are the path and the projected images. The two implications inside the result still require preservation of the corresponding signed form, and the negative one requires ball inputs. Items 612, 621, 666 and 691 repeat the cancellation statements. Only that part of 691 is compared here. The projector trace formulas below use separate algebraic proofs. Differentiating a connection and identifying analytic holonomy or moment maps remain outside this comparison.

#### What the pair moduli leave undetermined

Write \(b_{ij}=h_\varepsilon(z_i,z_j)\) and \(d_i=b_{ii}\). Item 73 uses the [outgoing ratios](RHGramRatios.lean#L22) \(r_{ij}=b_{ij}/d_i\). For three aligned representatives with nonzero diagonals the [joint existence theorem](RHGramTriangle.lean#L28) gives the three pair readings \(\eta_{ij}=r_{ij}r_{ji}\), the loop \(\Omega=r_{12}r_{23}r_{31}\) and the determinant \(\mathcal D\) together. The mixed entries may vanish. The [nonzero part of the loop](RHGramLoop.lean#L36) is the earlier phase graph. Items 505–507 repeat the loop, closed walk and first two cases.

For item 74 the [Gram columns](RHGramVolume.lean#L83) use the linear slot as the column index. Dividing each column by its diagonal gives the transpose of the matrix written with the linear slot on rows. The [determinant test](RHGramNormalized.lean#L59) reads \(d_1d_2d_3\mathcal D=\det(b_{ij})\) with \(d_1d_2d_3\ne0\). It allows \(\mathcal D=0\). Write \(S=\eta_{12}+\eta_{23}+\eta_{31}\) and \(\Xi=\Omega+\overline\Omega\). [Reversing the loop](RHGramLoop.lean#L71) gives its adjoint. The [identity for item 75](RHGramTriangle.lean#L57) is
\[
 \mathcal D+S=1+\Xi .
\]

With the three pair readings fixed, [two determinants agree exactly when their values of \(\Xi\) agree](RHGramTriangle.lean#L84). For item 76 the [compact examples](RHPhaseExample.lean#L44) have matching pair readings and different determinants. Their [opposite nonzero loops](RHPhaseWitness.lean#L52) are self-adjoint. This proves the failure of determination on the compact chart. Item 617 also mentions the other face. The comparison criterion applies on either face, while the explicit examples here are compact.

Item 78 uses [three independent nonzero changes of lifts](RHGramGauge.lean#L21). They preserve the full normalized loop, even at zero. For a direct comparison of the three entries themselves, see [diagonal normalization](#diagonal-normalization-and-phase). The comparison leaves the unrestricted two-face phase condition in item 77 open.

#### Projectors and closed walks

For item 85 the [projector graph](RHProjector.lean#L24) is \(P_zx=z\,h_\varepsilon(x,z)/h_\varepsilon(z,z)\) for nonzero diagonal. Its output is precisely the [component along the line in the orthogonal decomposition](RHProjector.lean#L37). The [fixed vectors](RHProjector.lean#L83) are the multiples of \(z\). Item 86 uses [projective descent](RHProjectorAction.lean#L111), [idempotence](RHProjector.lean#L93) and [self-adjointness](RHProjectorAction.lean#L63).

The [trace](RHCarrierTrace.lean#L24) sums the three diagonal readings on the recovered homogeneous basis. The [projector trace](RHDyadProjector.lean#L72) is one. For any aligned scalar \(j\), the [zero trace test](RHCenterTrace.lean#L64) for \(P_z-jI\) is exactly \(3j=1\). The [unique solution](RHCenterPair.lean#L21) is self-adjoint. The [joint construction](RHProjectorLaws.lean#L53) forms three from the unit and obtains the same \(j\) for all lines on both faces. Thus \(M_z=P_z-jI\) is [self-adjoint](RHCenterProjector.lean#L77), and applying the scalar quarter-turn gives a [skew-adjoint](RHCenterProjector.lean#L113) operator of [trace zero](RHCenterTrace.lean#L108). These are internal operator identities. The comparison leaves identification with an external Lie algebra open.

For items 87 and 88 the [two-projector trace](RHProjectorPair.lean#L62) equals \(\eta\). The [centered pair trace](RHCenterPair.lean#L82) satisfies \(j+\operatorname{tr}(M_zM_w)=\eta\). A [nonempty word](RHProjectorWord.lean#L68) gives a product in which the first outgoing projector acts first. On an aligned family of nonisotropic representatives the [closed word formula](RHProjectorWord.lean#L108) gives
\[
 \operatorname{tr}(P_{z_m}\cdots P_{z_1})=\prod_{i=1}^{m} r_{i,i+1},
 \qquad z_{m+1}=z_1.
\]
This includes a zero trace. The [signed cycle of item 79](RHProjectorPair.lean#L83) requires the trace to be nonzero. For item 81 independent lift changes preserve both the [outgoing product](RHProjectorGauge.lean#L73) and the [composite operator graph](RHProjectorGauge.lean#L86).

Items 89 and 90 use the [commutator square](RHProjectorBracket.lean#L73) and the [spread formula](RHBracketSpread.lean#L46). With \(t=\operatorname{tr}([P_z,P_w]^2)\), the equations are \(2\eta+t=2\eta^2\) and \(\kappa_\varepsilon=\varepsilon\eta(1-\eta)\). Items 451–454 and 516–519 repeat the projector, trace and spread formulas. Item 619 also suggests a moment-map interpretation. For item 94 a total relation preserving the signed form [preserves and reflects the projector graph](RHProjectorAction.lean#L127) and the [centered graph](RHCenterAction.lean#L79) on related inputs and outputs. This covers the operator part. The coadjoint conclusion, Hamiltonian identity and moment-map construction remain open.

#### The three-point characteristic cubic

Items 233–235 use a matrix \(H\) with unit diagonal. For six specified off-diagonal entries the [centered expansion](RHCenteredCubic.lean#L79) uses the sum of opposite products and the sum of both oriented products. On a signed triangle the [resulting polynomial](RHGramCubic.lean#L98) at \(h\) and its [shift](RHPhaseCubic.lean#L20) at \(h=\lambda-1\) read
\[
 \det(hI-(H-I))=h^3-Sh-\Xi,\qquad
 \det(\lambda I-H)=(\lambda-1)^3-S(\lambda-1)-\Xi .
\]
The comparison uses evaluation on the recovered scalar axis. At \(\lambda=0\) the [constant term](RHGramConstant.lean#L46) is \(-\mathcal D\). This sign matters when reading item 240. For **positive diagonals**, [unit representatives](RHGramRoot.lean#L70) realize the symmetric normalization \(H_{ij}=b_{ij}/\sqrt{d_i d_j}\). The [specialization](RHGramSpecialization.lean#L36) gives three adjoint pairs, the ordered product and the same determinant and polynomial. The outgoing ratios require only nonzero diagonals and need not themselves form a Hermitian matrix.

For items 237 and 238, [independent nonzero changes of lifts](RHGramGauge.lean#L80) preserve the three readings and the loop, and [preserve the cubic](RHGramSpecialization.lean#L23) at every aligned argument. The comparison covers changes of represented Gram data. For item 239 a [fixed pair comparison](RHGramCubic.lean#L32) reduces agreement at a common argument to agreement of \(\Xi\). The [compact triples](RHPhaseCubic.lean#L56) produce different values at every aligned argument and [admit no equal readings](RHPhaseCubic.lean#L83) at any shared argument.

Items 480, 481, 575 and 576 repeat the two determinants. Only the determinant part of 577 is indexed. The traces of powers of \(H\) in item 236 are distinct from traces of projector products. For item 643 the common polynomial is covered. The inertia restrictions, a classification of realizable matrices and an external spectral interpretation remain open.

#### Band labels and finite counts

Items 161–165 and 283 use a signed exponent \(a\) and a nonnegative count \(k\) on the recovered axis. The [central weight](RHCentral.lean#L23) is \(w=2a+k\). For \(k\le m\), the [bidegree construction](RHBandTensorLaws.lean#L18) gives a complement \(n\) with \(n+k=m\) and takes \(a=-n\). Consequently [the weight](RHBandTensor.lean#L98) is \(-2m+3k\). It increases by three at each [adjacent rank](RHBandTensor.lean#L114) of the same level.

For items 168, 169 and 183–184, every count \(j\) bounded by both \(k\) and \(l\) gives the [tensor label](RHBandTensorLaws.lean#L29) \((a+b+j,k+l-2j)\) with the same weight \(w(a,k)+w(b,l)\). The [dual label](RHBandTensor.lean#L76) is \((-a-k,k)\) with weight \(-w(a,k)\). For item 190, [dualizing both inputs](RHBandTensorLaws.lean#L46) gives the dual output at the same index \(j\). These are identities of labels. Construction of tensor product representations and proof of a direct sum decomposition remain open.

For items 179–182 and 185–186, the [grid](RHBandGrid.lean#L19) uses \(r+u=s+v=\ell\). Its label \((a,k)=(r-2v,r+v)\) [determines both indices](RHBandGrid.lean#L86) at that level. The [unique corner](RHBandGridLaws.lean#L18) with rank zero is \((0,\ell)\). The weight is \(3(r+s-\ell)\). The [reflection](RHBandGridLaws.lean#L68) \((r,s)\mapsto(v,u)\) preserves rank, dualizes the label and negates the weight. These results leave open whether the labels exhaust the summands in a representation or identify its fixed vectors.

Items 163, 176–177, 180, 194 and 285 compare finite counts. On [one enumeration](RHBandSum.lean#L53) of \(0,\ldots,\ell\), let \(N=\ell+1\). The sum \(C\) of \(k+1\) on that interval satisfies \(2C=N(N+1)\). The square of the interval has \(N^2\) cells, with [unique total](RHBandGridSize.lean#L94) \(N^3\) for the actual grid readings \(k+1\). The proof pairs each cell with its [transpose](RHBandGridSize.lean#L34), whose reading completes the pair to \(2N\). Counting labels leaves the identification with dimensions of symmetric powers, the coefficient formula in 192 and the infinite series in 194 open.

#### Characters on the sixth roots

For items 150–151, start with determinant-one columns of sizes three and two. [Scaling them](RHBandMatrix.lean#L65) by \(z^2\) and \(z^3\) respectively gives a common determinant. [The determinant equals one](RHBandMatrix.lean#L85) exactly when \(z^6=1\). This tests determinants alone. An identity matrix in each component would require further conditions. For 159–160, [inserting the reciprocal determinant](RHBandMatrix.lean#L41) on the first line of a nonsingular two-column block gives determinant one. These calculations leave unitarity, the group quotient, its surjectivity and the representation isomorphism open. They also leave open the finite-field comparison in 279.

For 152–153 the [constructed pair](RHSixUnit.lean#L25) satisfies \(u+v=uv=1\). The powers of \(u\) [run through](RHSixPowers.lean#L79) \(1,u,-v,-1,-u,v,1\). The first six powers occupy [pairwise distinct rows](RHSixList.lean#L29), and [membership in those rows](RHSixList.lean#L52) is equivalent to the sixth-root equation. Every count returning \(u\) to one is a [multiple of six](RHSixPeriod.lean#L73). To evaluate a [signed weight](RHSixAction.lean#L22) \(m\), take counts \(i,j\) with \(m+i=j\) and solve \(rz^i=z^j\). Each sixth root gives a value unique on rows. [Addition of weights](RHSixAction.lean#L92) corresponds to multiplication of their values.

[Trivial action](RHBandDescent.lean#L67) on all sixth roots is equivalent to divisibility by six. Thus for items 166–167 the [compensated character](RHBandDescent.lean#L84) is trivial exactly when \(x+2a+k\) is a multiple of six. For 182 this becomes [evenness of the grid offset](RHBandDescent.lean#L93) \(r+s-\ell\) at zero compensation. For 187–188 and 295–296, [negation](RHBandDescent.lean#L33) preserves and reflects triviality, and [addition](RHBandDescent.lean#L37) preserves it. These tests address the central scalar character. Descent of an arbitrary representation and admissibility of complete nodes in 172 and 189 remain open.

#### Diagonal normalization and phase

The phase of \(a\) is represented by a scalar \(p\) of norm one with \(a=rp\) for some positive \(r\). Each nonzero aligned scalar has [exactly one such phase](RHAutomorphyWeight.lean#L33). The [positive factor test](RHNormalizedCross.lean#L20) uses this relation throughout, so zero acquires no phase.

Items 78 and 202 compare entries of two triples directly. If \(b_{ij}=c_i\overline{c_j}a_{ij}\) on the three oriented edges, with each \(c_i\ne0\), the [second product is a positive multiple of the first](RHNormalizedCross.lean#L111). Their unit phases agree. The proof uses the supplied entry relations and products and requires one source entry to be aligned. It needs no stability hypothesis. It leaves open when two particular packets admit such a congruence. In item 108 and the related observation 622, reversing the signed form keeps the pair readings while taking the adjoint of the [cycle](RHCycleWalk.lean#L67) and [cross-ratio](RHGramReverse.lean#L49). Preservation of the full stability conditions and inertia remains outside this comparison.

For items 203, 204 and 290, the [amplitude](RHCycleNormalize.lean#L28) divides a raw entry by the positive square roots of its endpoint diagonals. The [transport theorem](RHAutomorphyWeight.lean#L98) uses two diagonal transports, a mixed transport and the phases of the two factors. In the [direction of transport](RHAutomorphyWeight.lean#L26), each reading of \(L\) gives a reading of \(K\). When \(K_{ij}=c_i\overline{c_j}L_{ij}\), the amplitudes obey the same rule with the unit phases in place of \(c_i,c_j\). This covers the entry formula in 477 and 567–569 for positive diagonals. The invariance of the [three-point cubic](RHGramSpecialization.lean#L23) covers represented triples. The full spectral, rank and inertia claims for arbitrary matrices in 204 remain open. The manuscript also uses absolute values of negative diagonals and separate sign labels. The comparison leaves that extension open.

For item 291, consider any table on any label type whose entries are aligned and single valued on rows, with a positive reading available on every diagonal. Given a raw closed product, the [closed product theorem](RHNormalizedCross.lean#L41) produces a normalized product and a positive factor, the product of the visited diagonals, restoring the raw product. They have precisely the same phases. The [four-point theorem](RHNormalizedCross.lean#L63) proves equivalence of the raw and normalized cross-ratio graphs, on the exact domain where the denominator product is nonzero. A zero numerator is allowed. Thus normalization preserves any existing agreement between two such packets in item 681. No agreement between arbitrary packets follows.

For item 207 the [three-point determinant test](RHGramNormalized.lean#L59) uses the signed diagonal product. On positive diagonals it gives the determinant of the symmetric normalization by [specialization](RHGramSpecialization.lean#L36). The [lift invariance](RHGramGauge.lean#L105) holds for the outgoing determinant even with signed diagonals. The comparisons to 570, 636 and 674 cover the stated entry, closed product or three-point formulas. The general formula summing principal minors to obtain each characteristic coefficient remains open.

#### One-vector residuals and side poles

Let \(z\) be a base vector with \(j=h(z,z)\ne0\), and \(x\) an input with \(d=h(x,x)\). For items 211, 212 and 214 the [signed decomposition](RHProjectionLaws.lean#L35) removes \(z\,h(x,z)/j\). The [residual diagonal](RHOrthogonal.lean#L113) is
\[
 \sigma=\frac{d j-h(x,z)h(z,x)}{j}.
\]
If \(d\ne0\), the [normalized residual](RHOrthogonal.lean#L147) is the quadrance, \(1-\eta\). The [minor identity](RHBisector.lean#L73) and [projective descent](RHPointScale.lean#L74) give the one-vector comparisons for 209, 213 and 216. In item 209, replacing the diagonal factors by absolute values for the normalized minor agrees with this expression on positive diagonals. Items 484, 581 and 638 use this same special case. The raw residual scaling law, larger bases and the general inertia formula require further proofs.

For item 218 the [three-column identity](RHVolumeAction.lean#L98) applies the transpose of the original matrix after its cofactor action to obtain the determinant times the input. For items 219 and 221 a [side pole](RHJoinGeometry.lean#L44) annihilates its generators and spans their common perpendicular when the pole is nonzero. The [basis-change theorem](RHLineBasis.lean#L157) gives invariance of the normalized exterior reading under independent invertible changes on both sides. For the diagonal cofactor in 222 and 584, the [self-minor](RHSidePacket.lean#L31) of the two retained columns is the [diagonal of their pole](RHProjectionLaws.lean#L60).

For item 224, [consecutive sides](RHSidePacket.lean#L89) give the mixed minor \(h_{12}h_{23}-h_{13}h_{22}\). Its product with its adjoint divided by \(\Delta_{12}\Delta_{23}\) gives the [pair modulus of the two poles](RHProjectionLaws.lean#L60). Both self-minors must be nonzero. The polar calculation uses the linear first slot, so exchanging the order of the two poles conjugates the mixed entry. The modulus is unchanged. The comparison leaves open the full inverse-matrix transformation, the normalized dual basis of item 220 and the reciprocal Schur formula for its diagonal.

#### Finite Hermitian matrices and traces

Items 225 and 226 use an [enumeration without repetition](RHIndexSum.lean#L31), built by adjoining a fresh label and adding its contribution. The empty enumeration is included. The [row theorem](RHIndexMatrix.lean#L55) gives a unique output coordinate for each included index of a Hermitian matrix acting on an aligned vector. The [standard label pairing](RHIndexPair.lean#L51) has nonnegative diagonal and detects whether all included coordinates vanish. It is independent of the sign of the form that produced the entries.

For two specified actions, [self-adjointness](RHHermitianAction.lean#L58) is the equivalence of the two mixed pairing graphs. On a vector with a nonzero included coordinate, a [given eigenvalue](RHHermitianAction.lean#L84) is fixed by the scalar adjoint. [Distinct eigenvalues](RHHermitianAction.lean#L92) give orthogonal vectors. A total Hermitian table has [self-adjoint power traces](RHIndexConjugate.lean#L113). These results leave eigenvalue existence, a spectral decomposition and the reality of arbitrary characteristic coefficients open.

For item 228, [the power recursion](RHIndexWalk.lean#L51) begins at one edge. Each step computes a matrix product on one side and sums path products with one more edge on the other. The [trace comparison](RHIndexWalk.lean#L115) identifies the two diagonal sums at every positive length, including walks with repeated labels and entries of value zero. It requires aligned entries on the enumerated labels. Existence of power entries uses [totality](RHIndexWalk.lean#L71), and uniqueness on rows uses [single-valuedness](RHIndexWalk.lean#L78). Items 478, 571 and 572 repeat the action or trace formulas. The specific trace evaluations for the unit triple in item 236 remain open.

For items 206 and 570, every positive power supplies [walks of the corresponding length](RHIndexRoutes.lean#L48). For each closed walk, the [normalized product](RHNormalizedWord.lean#L24) divides the raw product by a diagonal factor for every visit. The [normalized trace](RHIndexRoutes.lean#L174) sums these quotients. The table must have aligned entries, be single valued on rows and admit a positive reading on every diagonal. Mixed entries may vanish. For a partial table the theorem compares the two sum graphs without promising a sum exists.

For items 242, 243, 483 and 579, let \(A\) be any square matrix with aligned entries on the enumerated labels. Count [each unordered pair once](RHIndexPairs.lean#L25), and write \(e_2\) for the sum of the [actual principal minors](RHIndexNewton.lean#L24) of order two. The [second Newton identity](RHIndexNewton.lean#L51) gives
\[
  (\operatorname{tr} A)^2=\operatorname{tr}(A^2)+2e_2.
\]
[Existence of all the readings](RHIndexNewton.lean#L76) follows for these matrices, including the empty matrix. This does not require Hermitian symmetry. The order-one minor sum here is the diagonal sum itself. The comparison does not identify either minor sum with an independently constructed characteristic coefficient. The general recurrence and the third and fourth formulas in item 243 remain open.

#### What the small packets establish

Item 247 uses normalized form entries \(\alpha_{ij}\). The [compact normalized kernel](RHOverlap.lean#L22) is their cube. The [partner](RHOverlap.lean#L33) in the ball is their reciprocal cube. For item 249, [one spoke](RHSpokeGauge.lean#L26) with nonzero reading can be made positive by a unit change of its endpoint. With a common base and nonzero spokes the [based triangle product](RHBasedTriangles.lean#L24) recovers the closed product up to a positive factor. A gauge on an arbitrary prescribed spanning tree is still open.

For item 252 the [two-point bound](RHFormBound.lean#L22) controls each mixed entry of a compact unit triple. The [Gram determinant](RHGramVolume.lean#L112) is the coordinate determinant times its adjoint. The [triangle identity](RHGramTriangle.lean#L57) supplies the expression in the manuscript. These necessary conditions leave the converse construction open. For item 253 the [product of normalized amplitudes](RHGramSpecialization.lean#L36) equals the loop, which survives lift changes. Its [squared modulus](RHCycleNorm.lean#L71) on the nonzero domain is the product of the three pair readings. The comparison leaves completeness of the phase classification open. Items 479 and 676 repeat the entry and determinant relationships.

Items 259 and 260 use the compact two-point determinant to test proportionality and the three-point Gram determinant to test the coordinate volume. The [pairing with the opposite pole](RHJoins.lean#L26) reads that volume. The comparison stops short of a rank classification for arbitrary finite sets. For 268–271, [rescaling a vector](RHPointScale.lean#L29) multiplies its diagonal by the norm of the scale. Every compact diagonal is a [real square](RHProjectionGap.lean#L102), including the residual after removing the component along a nonisotropic pole. For 273 the comparison covers the compact bound, the [lower bound of one in the ball](RHBallRange.lean#L22) and the two diagonal domains. The remaining boundary, inertia and dynamical statements are outside this comparison.

#### Curvature convention and repeated readings

Items 403 and 604 specify the convention for item 10. Let \(G\) denote the response and \(B=G^{-1}\) off the pole. In formal coefficient notation, \(\partial\) varies the first point and \(\bar\partial\) varies the second. Comparing coefficients in \(BG=GB=I\) gives
\[
 C=(\partial B)G=-B(\partial G),\qquad
 G(\bar\partial C)=-\bar\partial\partial G+(\bar\partial G)B(\partial G).
\]
This explains the sign and order of the two terms in the manuscript. Lean implements the left-hand construction with an [exact remainder for the backward map](RHBackVariation.lean#L48), a [denominator-cleared equation for \(C\)](RHBackVariation.lean#L80) and a [finite difference for the change of \(C\)](RHConnectionChange.lean#L100). The display translates the convention. Analytic differentiation of the metric or the logarithmic potential and an identification with external Kähler curvature remain open.

Items 425, 426, 494, 495 and 591 repeat tensor or trace identities in later displays. The index retains those source locations separately and points to the same proofs. Item 688 covers the sign and affine density statements only. The geodesic-polar Jacobian requires a further change of variables.

### Fixed-point manuscript

Item 302 excludes three families and states a dimension criterion inside the specified four-family list. Item 305 concerns nonsingularity of a complex square matrix of arbitrary size from a trace-shifted quadratic alone. Both remain unmapped. The comparisons for the reconstructed two-dimensional frame and for Hermitian label matrices use different hypotheses.

- Item 303 concerns [exact return](FRAMES.md#one-moving-frame). The prescribed determinant and unit anchor recover a unique companion on rows. The reconstructed frame gives one action on both tables. The section calculation is on the finite span. It retains coefficients, proves independent evaluation and uses the open ball for partner labels and arguments. Hilbert-space completion and the integral formula remain external.
- Item 304 concerns [recursive realization](FRAMES.md#what-actually-moves). The result ranges over every fixed index type and every finite section family in the sense that each member lies in the algebraic span. The index set can be infinite. Reconstructing the operator at each event gives the same action, with a uniquely determined result for every positive number of steps. Four steps return the initial state. The third is an admitted predecessor. Agreement is on contact rows and on section evaluations.
- Items 314 and 315 repeat the [lift and cubic transport equations](#what-cancels-under-a-chart-change) with the scalar coordinate written last. For item 316 the [frame turn](RHFrameTurn.lean#L25) acts on both tables. Choosing [its lift with unchanged scalar](RHUnitLift.lean#L29) gives the unit factor. This argument does not require a construction of a section bundle or a special-unitary matrix group.
- The comparison with unnumbered item 331 is a related rigidity statement. A common multiplier on the two raw diagonal labels must be one, even at distinct points. The original integral argument holds the section pairing fixed. That argument is outside this proof.
- Unnumbered item 332 gives the self-adjoint label operator. In the internal calculation the frame generator is skew-adjoint. Composing it with either simultaneous scalar quarter-turn gives a self-adjoint involution. The calculation stays on the label plane.
- The complex-index contractions above use the compact-dual manuscript's normalization. Items 369 and 370 of the fixed-point manuscript use a real metric with a factor of three and report \(2\varepsilon g_K\), \(8\varepsilon\) and \(4\varepsilon/3\). The table leaves that change of convention and those claims outside its coverage.
- Unnumbered item 371 uses the reciprocal diagonal of the kernel as the Hermitian metric on its section line. The [internal identity](RHRadialDensity.lean#L49) supplies this scalar on each face from the squared amplitude to the origin. The bundle interpretation remains external. In particular, the fixed-point manuscript scales its metric tensor by three in item 358. The determinant in compact-dual item 14 uses the unscaled tensor. The real volume normalization in fixed-point item 367 remains outside the comparison.

The convention column describes the formula used on recovered coordinates. The source keys are a mathematical interpretation of the earlier claims. Checking the references and binder lists does not prove an external equivalence.

## What still needs comparison

Of **7,343** historical theorem names, **520** also name theorems in this combined replay. A name match is only a way to find a statement. The original index flags **2,435** comparisons as open, none of which has a theorem with the identical qualified name in this replay.

| Earlier finding | Names | What a faithful comparison would require |
|---|---:|---|
| Declared axioms occur in the statement's type dependencies | 2,280 | Identify the internal objects that can replace the external dependencies and prove a correspondence for the actual claim. |
| Generated literal equality between propositions | 153 | Separate equality from logical equivalence. A proof of both implications by itself supplies no equality term. |
| Arithmetic proof search | 2 | Construct a trace accepted by the specified checker for every true closed supported formula, or settle the remaining witness-extraction question. Reading a known finite inventory does not do this. |

The [historical statement archive](scope/source-statements.tsv.gz) preserves the exact text of all 7,343 statements. Its digest comes from the original coverage report. The [equality index](scope/equalities.tsv) groups the 153 generated equalities into **33 distinct printed types** after removing the declaration names. It preserves all occurrence names. The earlier index marks 151 corresponding biconditional tests as proved and two as pending. None of those labels closes the original literal equalities.

The two pending tests have direct geometric uses.

- In group `raw23` the backwards implication would give equality of arbitrary dependent functions from pointwise equality. The recovered [join calculation](RHJoinGeometry.lean#L44) uses `hp_zero` to compare component rows with the zero triple. This avoids an extensionality rule for functions.
- In group `raw36` the test asks when division in an arbitrary group with zero gives zero. The recovered [incidence calculation](RHBisector.lean#L73) uses `hs_incident`, which uses `hs_div_zero` on the internal scalar axis. There, a quotient represents the zero row exactly when at least one of its two inputs represents that row.

The script verifies these dependencies in the replay. Both uses concern the internal geometry. Neither proves the original universally quantified simplifier. For comparison, inspect the earlier statement and the current result separately.

```sh
python3 -B scope/read.py --historical QuadranceSpread.pointLineSpread_zero_iff._simp_1_1
python3 -B scope/read.py hs_div_zero
```

The previous type analysis reports all three standard axioms in 2,269 of the 2,280 types, propositional extensionality and quotient soundness in two, and propositional extensionality alone in nine. Those are historical type findings. This comparison did not compile the external library. The current trust-zero replay rejects all three constants.

The 600 names directly referenced by the earlier source index have no identical names in the current replay. Of 115 proposed suppliers, 33 theorem names and 9 definition names appear. They give leads for eleven named assertions and one issue. No assertion is automatically reclassified. The finite record of all current proofs and the outstanding historical comparison work can therefore both be inspected without conflating them.

## Reproducibility

[The frozen indexes](scope/source-index.json.gz) contain six earlier reports from the separate search study. The [comparison script](scope/check.py) checks their aggregate digest and the current source and ledger digests. It recomputes every join, validates the reference counts and compares the results with the saved reports. It leaves the source project untouched. [Summary counts](scope/totals.json) identify the versions.

```sh
python3 -B verify.py --inventory
python3 -B scope/check.py
python3 -B scope/test_scope.py
```

Where the earlier checkout is available as a sibling, `python3 -B scope/check.py --compare-original ../concise-ch2-cp2` also checks the six frozen reports against the earlier files and validates the five underlying input hashes from the historical coverage report. The other commands work on the distributed package alone.
