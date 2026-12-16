# Recovering a proof code from a compact reading

**Closure for the formal datum.** The [two-way proof on the original points](fold/FoldAdmission.lean#L106) recovers a fixed table and a trial from the datum, and recovers the datum from them. [The recorded solution](fold/FoldClosure.lean#L74) also contains the two-face geometry, the unique common unit and the proof-reading rule. [Every finite sequence of full replies](fold/FoldHistory.lean#L71) on distinct rows preserves both tables and allows a next reply. See [the admission and iteration guide](fold/README.md#repeated-evaluation-on-admitted-tables).

**[The short principle and the formal target](DATUM-IN-ENGLISH.md#the-short-version)** are kept separate. A [growing table](fold/FoldMatching.lean#L31) preserves every comparison under a symmetry read from the table and keeps its unit. [No candidate predecessor reconstructs it](fold/FoldHistory.lean#L96), so it fails admission. For the existing Lean return equation, the [column reduction](fold/FoldColumn.lean#L111) identifies exactly which global checks remain when evaluation is restricted to the reference column.

**[When the sentence is the return datum](paths/DATUM.md)**, the solution recovers it from the recorded geometry and the distinction between scalar names. The [dependency audit](paths/datum.tsv) separates this result from the general question about arithmetic proof search.

**Can the table reproduce its own comparisons?** For a table passing whole comparison, the [new test](fold/FoldRecorded.lean#L31) is equivalent to the named datum on its contacts. Take two answers, both live or both blank. A symmetry of the table must take them to the outputs of a single comparison in opposite orders. The [two-face proof](fold/FoldReproduce.lean#L32) then reproduces all four readings even for a mixed pair, where a symmetry taking one pair to the other is impossible. The [proof guide](fold/README.md#when-an-old-comparison-returns-as-a-new-pair) explains the difference.

**Which new relationships matter?** Under the local laws, the [finite extension criterion](fold/FoldBatch.lean#L117) is equivalent to the named datum. Each old row can have a new row that copies its scalar readings and has a contact no old row has. [One finite extension](fold/FoldBatch.lean#L77) keeps the old rows and all answers of both tables. [Repeated evaluation alone](fold/FoldGrowth.lean#L107) can grow at every step entirely within one line. See [the two constructions](fold/README.md#what-a-growing-record-has-to-reproduce).

**One pairing, two contact values.** The [local laws](fold/README.md#what-the-local-comparisons-determine) recover the pairing, adjoint and squared length without a supplied second direction. The [named datum](fold/FoldLevels.lean#L20) is equivalent to those laws plus a two-row pattern. At the [normalized unit](fold/FoldLevels.lean#L34), the compact and reciprocal contact relations test that same pairing against \(-1\) and \(+1\), respectively. The [closed model](fold/FoldLevels.lean#L87) has one nonzero orthogonal pair common to both faces.

**One reconstructed unit.** The [criterion](fold/FoldUnit.lean#L51) replaces agreement at every reconstructed entry with a single return at the constant row's diagonal, together with the contact, unit and neutral multiplication tests. The [guide](fold/README.md) explains the global geometry still checked by reconstruction. For each true closed supported arithmetic sentence, [one such return on its associated restriction](fold/FoldUnitSearch.lean#L26) is equivalent to obtaining an accepted proof.

**Current verification.** The [latest replay](paths/reflection-totals.tsv) checked 17,000 input declarations and all 13,312 theorem recordings on both faces. It used a single Lean worker with a peak of 1,421.2 MiB. The kernel replay began at trust level zero without axioms or quotient primitives. The [196 additions](paths/reflection.tsv) include 162 theorems beyond the previous replay. The arithmetic and geometric arguments have no dependency on the premises of the historical logic comparison.

**Earlier expanded replay.** Starting with [one table](signed/next/SignedExactScale.lean#L220), the return test can now express scalar distinction through the ability to reverse one scale action. The [new proof audit](paths/sentence.tsv) shows that the 22 return and scale theorems use no arithmetic search results. The [expanded inventory](paths/expanded-totals.tsv) includes the 50 additional arithmetic declarations. Lean replayed 16,804 input declarations from an empty environment at trust level zero without axioms or quotient primitives. It checked recordings of all 13,150 theorems and their readings on both faces. Hypotheses within those statements still apply.

**Standalone comparison checked.** Lean checked [85 theorems, 20 definitions and one structure](signed/standalone/inventory.tsv) with only Init and [empty axiom lists](signed/exact-check.txt). The [single file](signed/standalone/Exact.lean) is the exact source checked. The original combined standalone replay covers the signed geometry and [the 355 search and probe declarations in the replay](paths/search-coverage.tsv). The [separate arithmetic run](core/init-check.txt) reported 185 empty axiom lists with only Init. The [separate orbit package](../work-intrinsic-return-row-orbit/README.md) contains the earlier project audit. The separate legacy comparison remains outside the replay. The two original formulations of arithmetic completeness remain open in general. The [guarded fragment](core/Positive.lean#L159) passed a separate Init check.

**One pair of tables.** The [common model theorem](signed/SignedExactCommon.lean#L33) has no parameters or hypotheses. Its single pair realizes the named datum and both kernel equations. It gives arithmetic on the scalar axis, measurements, and operations on represented truth values. The [recorded statement](paths/SELECTION.md#one-pair-throughout-the-proof) includes the rule for reading records back. This proof passed standalone replay.

**The role of a second direction.** [Remove the outside witness](signed/SignedExactLocal.lean#L22) from the exchange test. The remaining conditions still [construct a candidate unit](signed/SignedExactMiddle.lean#L24). At each such candidate, [existence of the pair](signed/SignedExactMiddle.lean#L73) is exactly equivalent to finding an outside point. [Universal recovery from this shorter test](signed/SignedExactDecision.lean#L55) is equivalent to excluded middle. The [proof guide](paths/SELECTION.md#what-an-outside-point-supplies) explains why this cost applies to the proposed deletion. The full named datum retains its constructive proof.

**A second direction from one comparison.** A [productive reply](signed/SignedExactTableDirection.lean#L91) provides the comparison along a ray needed to recover an outside point. With the shorter local test, [whole comparison](signed/SignedExactTableDirection.lean#L110) restores the given table and its dual. [Restricting a genuine table](signed/SignedExactTableSlice.lean#L39) explains why preserving every reading on retained pairs, including the unit, leaves a constructive question about the available directions.

**A smaller scalar proof.** [Actions.lean](signed/standalone/Actions.lean#L133) uses Init alone. With a blank row, one-step access to each live scalar and equal outputs in both orders at the reference and blank are equivalent to total, single-valued, commutative multiplication on the line. The [remaining product laws](signed/standalone/Actions.lean#L193) include associativity and unique two-sided inverses away from zero. This works even for directed contact. All [21 declarations](signed/standalone/actions-check.txt) were checked with Init. The [signed versions](signed/SignedExactActions.lean#L21) of the five new proofs also passed combined replay.

**Multiplication from movements.** The [new comparison](signed/SignedExactExchange.lean#L10) requires literal agreement under reversal of the order of two paired movements at just the reference and the blank. The [proof for the full state](signed/SignedExactMultiplication.lean#L24) adds contact symmetry and exclusion of universal alignment to extend the inverse relation to inputs outside the scalar axis. Repeated placements and the other movement conditions allow [recovery of the named datum](signed/SignedExactExchangeProof.lean#L155). The [proof guide](paths/SELECTION.md#comparing-two-orders-at-two-names) separates these steps. The [full dependency index](paths/declarations.tsv) links each theorem to its premises and the declarations it uses.

**The one-point case.** A [test using just a binary relation](signed/SignedExactScan.lean#L10) allows a blank one-point state. [Excluding collapse](signed/SignedExactProbes.lean#L211) gives precisely the named datum. Equivalently, some table must [read True](signed/SignedExactNull.lean#L65). The [recorded solution](signed/SignedExactNull.lean#L105) reproduces the initial tests on both faces and fixes both powers and both scales. The [guide](paths/SELECTION.md#a-binary-relation-and-one-recoverable-distinction) spells out the movement conditions.

**What is unique.** Two [models of the named datum](signed/SignedExactAdmission.lean#L253) disagree on the existence of a cube root of two. Their contacts cannot be matched by a total correspondence on either face. The equation selection here applies within each model.

## Selection of the equation

The [selection audit](paths/SELECTION.md) checks two archived results. The observation rule has one ordered output pair at a fixed admissible mark. A separate equivalence identifies exactly the cubic and reciprocal cubic of the same recovered pairing. The [premise counts](paths/selection.tsv) distinguish a conditional theorem for any relation satisfying the input from existence on some carrier.

The [selection theorem](signed/SignedExactSelection.lean#L157) recovers the named datum on both faces at the same mark. The [simultaneous test](signed/SignedExactPowers.lean#L156) lets each face have its own scale and exponent. On either decoded relation the observation rule holds exactly when both scales equal the unit and both exponents equal the point $(e+e)+e$. The proof also returns the same addition and multiplication graphs and a unique two-sided inverse for every nonzero scalar. The [existence theorem](signed/SignedExactPowers.lean#L189) has no parameters or hypotheses. These results passed standalone replay from an empty kernel environment.

The [arithmetic and logic theorem](signed/SignedExactBits.lean#L204) also starts with just the named datum. It proves unique scalar outputs, realizes conjunction by multiplication and disjunction by $x+(e-x)y$, and verifies the datum and the truth of the readback rule on both tables.

The [geometry theorem](signed/SignedExactGeometry.lean#L158) derives compact anisotropy, the tests for point quadrance and line spread, and a maximal region for the reciprocal. Another presentation of the same two ordered tables preserves the exact unit, origin and measurement graphs. The [constructed model](signed/SignedExactGeometry.lean#L218) has a nonzero interior point and exhibits boundary exclusions. The [measurement guide](paths/SELECTION.md#quadrance-and-spread-in-the-same-unit) explains the domains.

**One table and its record.** The [two characterizations](paths/SELECTION.md#recovery-from-a-single-table) each recover the named datum from a single table with precise additional tests. The [expansion result](signed/SignedExactSingle.lean#L127) derives the placements, quarter turn, response sequence and finite extensions on one presentation. The [recording equivalence](signed/SignedExactSingle.lean#L152) shows exactly what follows from recording the geometry and the readback rule together with an extra claim. The [closed witness](signed/SignedExactSingle.lean#L168) realizes the [125 clauses](paths/geometry.tsv) and the rule with no assumptions.

**Original combined verification.** The [saved audit](paths/combined.tsv) covers 13,088 theorems, including 1,464 signed results, 248 search and probe results, and 98 additional helpers alongside the 11,278 archived theorems. The [per-declaration report](paths/signed-coverage.tsv) maps each signed name to its source and distinguishes standalone verification from checking the full module imports. Lean checked the two-table recording of each of the 13,088 theorem statements, including its hypotheses. The [scope and premise guide](paths/SELECTION.md) explains the distinction between recording a proved implication and deriving its antecedent.

## Which conditions are already proved?

The [premise audit](paths/README.md) traces the named Lean datum to the earlier row theorem for the four-step cycle and the bound of three strict contact cuts. It also shows where the six placements and the negative unit come from. The [checked composition](signed/SignedExactBridge.lean#L193) keeps the same witnesses throughout. The complete imported modules remain to be checked together. The [route table](paths/routes.tsv) and [source search](paths/audit.py) include earlier work outside the signed imports.

## The datum and the unit

The [English statement](DATUM-IN-ENGLISH.md) makes agreement in the same unit explicit. Predecessor existence and strict growth remain proposed consequences. If an old and new kernel agree at a single unit entry, [any proposed overall rescaling](signed/standalone/Exact.lean#L723) relating them must be the unit and their values must agree everywhere. The [version on different carriers](signed/standalone/Exact.lean#L707) preserves the compared old readings.

The [whole-table comparison](signed/standalone/Exact.lean#L1100) applies the same coefficient to the two inputs and the answer. Under the two-sided constant unit and nontriviality conditions, it gives both unit laws on their stated domains and [reproduces the recovered multiplication](signed/standalone/Exact.lean#L1450). The [five-name example](signed/standalone/Exact.lean#L2392) preserves every comparison under all paired movements and returns its own multiplication, yet fails the placement requirement. It also gives two conflicting answers on the reconstructed opposite face. The [inverse theorem](signed/standalone/Exact.lean#L1768) and [perpendicularity result](signed/standalone/Exact.lean#L2091) specify which constraints each uses. The [proof guide](signed/README.md#the-standalone-comparison) explains which interpretation of a movement is used and what remains open in the [dimension bound](signed/SignedExactBridge.lean#L117).

## Signed projective geometry

The [two-target test](signed/README.md#two-targets-with-a-shared-corner) asks for a common endpoint when two placements are mixed. The [proposed equivalence](signed/SignedAltReport.lean#L103) takes a contact symmetry perpendicular at one pair. The [six placements](signed/SignedAltRectangle.lean#L23) yield the order law, and the [translated corner](signed/SignedAltCorner.lean#L25) separates an action from its adjoint. The [return](signed/SignedAltReport.lean#L138) includes a global perpendicular motion and the test on all live axes. The initial geometry, movement and simultaneous placements still need a joint derivation from primitive reproduction.

The [joint criterion](signed/SignedColReport.lean#L110) combines [ordinary geometric access](signed/SignedShiftPlane.lean#L25), movement under [symmetries of triples](signed/SignedColLiteral.lean#L11) and two placements sharing a column on any one live axis. The [derivation and examples](signed/README.md#from-the-symmetry-of-triples-to-translations) explain why both additional tests matter. A square with a blank has the shared placements and fails movement. An earlier field model has movement and a skew imaginary unit but fails the shared placements on every live axis. The [fold](signed/SignedColReport.lean#L127) retains the actual starting witnesses and recovers a uniform motion and placements on every live axis. The derivation of these inputs from primitive reproduction remains open.

The [slide construction](signed/README.md#deriving-the-slide-from-point-comparisons) uses an [existence test on points](signed/SignedShiftCorner.lean#L28). On a site with two distinct directions, the proof derives the translation, coverage in both directions and [both inverse identities on rows](signed/SignedShiftPoint.lean#L109). A [five-point example](signed/SignedShiftFive.lean#L25) has candidate answers everywhere, with incompatible answers at one input. The [proposed equivalence](signed/SignedShiftReport.lean#L44) leaves the geometric site and simultaneous compatibility to be obtained from primitive reproduction. These thirteen modules propose 67 theorems and five definitions.

The [unit construction](signed/README.md#recovering-the-unit-from-an-arbitrary-direction) removes the prescribed incident level from the geometric frame. When the two directions are distinct, the proposed [middle point calculation](signed/SignedRayMiddle.lean#L57) gives exactly two opposite rows of the same unit length. Changing the sign [negates both tables' output labels](signed/SignedRayReturn.lean#L27). The [four-point example](signed/SignedRayReport.lean#L26) explains why a nonempty set of contacts alone cannot replace separation. These nine modules propose 34 theorems and one definition. The motion and cover conditions still need a derivation from the primitive datum.

The [two comparisons](signed/README.md#two-comparisons-with-a-shared-column) argument replaces the closure condition on all classes with two moves sharing a column. On the same geometric frame this yields [one pair of motions](signed/SignedOrbitForce.lean#L88) that works at every input and [preserves both tables](signed/SignedOrbitTables.lean#L77). The [field example](signed/SignedFieldInterchange.lean#L62) identifies a particular target that can be reached by an ordinary move and fails the shared condition. The primitive preservation principle still needs to supply the frame and those two moves. These seven modules propose 32 theorems and one definition.

The [direct construction](signed/README.md#closing-paths-on-both-faces) derives the point and path clauses on both faces of a nonempty fixed comparison, with any number of names per row. [Reflecting the outer points](signed/SignedRawBoth.lean#L62) gives opposite closing points. [Requiring the same reply](signed/SignedRawConflict.lean#L94) at the opposite of the unit fails even up to equality of rows. The chart in the rebuilding rule still supplies square roots. These ten modules add 36 theorems and no new definitions.

The [return from the table](signed/README.md#recovering-the-return-from-the-table) argument replaces the marked return in the record with two conditions on point names. On distinct rows, [eight compact readings](signed/SignedNameProbes.lean#L95) supply codes if the scalar unit column is single-valued. [The construction](signed/SignedNameReport.lean#L45) carries both tables to those rows. The fixed rebuilding rule still requires geometric admission. The six additional modules propose 21 theorems and introduce no new definitions.

The [column test](signed/README.md#two-readings-in-one-column) uses one table and point quantifiers. Under a marked return it recovers all path tests by comparing the original label and its opposite at a single column. The [recording argument](signed/SignedPointReport.lean#L129) relates that clause and whole comparison to the joint product and temperature laws recorded with the marked return.

The [path test](signed/README.md#closing-a-path-on-one-table) asks for a single closed path whose readings agree under all central motions of the table. The theorem retains whole comparison as a separate condition. The [model comparison](signed/SignedPathModels.lean#L68) proposes two examples meeting both conditions that disagree on whether the doubled unit has a cube root. This would leave scalar selection open.

The [contact comparison](signed/README.md#recovering-the-comparison-from-contact-symmetries) obtains the ordered area test by turning one input of the original contact relation. The [return criterion](signed/SignedMotionReturn.lean#L56) uses every perpendicular contact symmetry. The [reverse implication](signed/SignedReversingTurn.lean#L86) recovers exactly these motions by combining order reversal with the half turn obtained from either table. The chart construction and comparison of entire rows remain part of the rule.

The [chart translation](signed/README.md#recovering-the-cubic-from-a-chart-translation) gives a proposed route to the cubic without prescribing an exponent or a step per cut. The [return equivalence](signed/SignedChartReturn.lean#L68) retains the marked geometry, an exact homogeneous displacement and an ordered comparison on the plane. The [finite tests](signed/chart_examples.py) include the hyperplanes where the chart cannot be normalized.

The [contact exchange test](signed/README.md#recovering-the-pairing-from-contact-exchanges) reads the pairing from the binary relation and a unit. In the marked geometry, the two polarities give the same family of tests. Two reversible exchanges reduce a nonzero pairing to the unit column. The [orthogonality test](signed/SignedReversibleZero.lean#L21) handles zero. The [new column criterion](signed/SignedColumnReturn.lean#L22) removes the earlier need to compare against the output partition of a reference table.

The [response reconstructed from labels](signed/SignedLabelMove.lean#L22) recovers the entire family of tests used to read those labels. The [one-table equation](signed/SignedLabelMove.lean#L86) keeps the marked geometry and the observation rule, with the response itself now derived.

The [displacement observation](signed/README.md#reading-the-response-from-displacements) derives the trace recurrence from two successive responses. In the proof, one response per strict contact cut reproduces the earlier area calculation. The [joint column criterion](signed/SignedColumnJoint.lean#L68) combines the trace and the quarter-turn law for candidates with the same pattern of equal outputs. The [mixed cubic](signed/mixed_cubic_examples.py) shows why the turn law alone leaves room for other readings. That displacement formulation still requires the marked geometry and the rule coupling motion to cuts.

The [reconstruction from lengths](signed/README.md#rebuilding-from-lengths-and-contact-cuts) takes two diagonal measurements and updates each once per strict contact cut. In the proof the [nonempty fixed tables](signed/SignedRebuild.lean#L108) are exactly the valid faces. A [contact relation and one unit name](signed/SignedRebuildInput.lean#L43) give a unique such table precisely when the relation admits the existing marked geometry at that name. The reconstruction still tests for that geometry. The [finite checks](signed/length_examples.py) include earlier alterations preserving the bare double return.

The [standalone dual formula](signed/SignedLiteralDual.lean#L10) imports only Init. The [proposed derivation](signed/README.md#from-symmetry-to-the-second-table) uses the central turns of exact order four to locate opposites, point stabilizers to find lines and reflections to test orthogonality. Together with the entries of one table this gives [scalar operations](signed/SignedSymmetryDual.lean#L22) and [a return after two applications](signed/SignedSymmetryDual.lean#L109). The argument applies to a valid face and still uses the existing geometric conditions in its proof.

The [converse theorem](signed/README.md#what-double-return-leaves-open) tests the weaker requirement of exact return after two applications. Swapping the input order only at outputs \(i,-i\) preserves the point group, contacts, diagonals and both round trips. A [quarter-turn law](signed/SignedTurnColumn.lean#L83) derived from the compact response distinguishes the original within the stated class of alterations. The [finite tests](signed/converse_examples.py) compare all 128 ways to reverse the seven conjugate pairs in a sample. This leaves open how to obtain the response law from the primitive datum.

The [single-table theorem](signed/SignedFace.lean#L34) starts with either face. A [constant row](signed/SignedConstant.lean#L47) supplies both zero and one. [Negating one argument and taking the reciprocal](signed/SignedMate.lean#L24) reconstructs the other face. The [equivalence with the original input](signed/SignedFaceReturn.lean#L65) and [recorded geometry](signed/SignedReport.lean#L524) retain the existing motion and observation requirements. The [strength statement](signed/SignedFaceReturn.lean#L97) separates recording a proof from establishing its conclusion.

The [reduced observation test](signed/SignedReadBoth.lean#L66) uses a marked presentation, four response conditions and one output selected by the unit loop. The proof recovers the cycle condition and the untested table. With those response and readout tests in place, [one shared contact and one missing output contact](signed/SignedCalibration.lean#L42) suffice to fix the scale relative to the marked unit. The [negative-unit example](signed/SignedSwitch.lean#L27) explains why the choice of readout matters. [Finite coordinate trials](signed/calibration_examples.py) cover both starting signs.

The [fixed point theorem](signed/SignedFixedFace.lean#L72) allows either direction of the full readout. For a nonzero interior point, the [diagonal output](signed/SignedBallDirection.lean#L58) distinguishes the intended table from its entrywise reciprocal. The [recovery operation](signed/SignedResolve.lean#L26) uses only the table. Within the marked response domain its proposed fixed points are the valid faces, with uniqueness for a given incidence and unit on a fixed type.

The [single-table symmetry test](signed/SignedOneTable.lean#L46) uses a normalized column and the opposite point to recover both tables from a total relation preserving either one. The [unique extension](signed/SignedSingleAction.lean#L135) includes all names for each image point. Both faces give the [same point group](signed/SignedPointGroup.lean#L31), with the converse relation as inverse and row agreement as identity. The [finite tests](signed/symmetry_examples.py) exhibit extra symmetries on a restricted sample and test which extend when the normalized columns are added. These results still require the existing geometry of a valid face.

The [growth and return comparison](signed/README.md#what-growth-must-reproduce) starts with a marked return. The proof relates closure of the axis to a joint test of the ordered products and the temperature response. [Delayed reversal of successful comparisons](signed/SignedStages.lean#L65) would suffice for joint storage along a nested exhaustive sequence of finite states. The [recovery theorem](signed/SignedReport.lean#L680) retains the given table and computes the other face directly from it. Strict growth alone leaves a gap.

The [frame theorem](signed/README.md#recovering-the-separating-pair-and-the-paths) derives the separating pair, the repeated motions and the cyclic paths from a [geometric frame](signed/SignedFrameData.lean#L34) and [closure under two crossings](signed/SignedFrameData.lean#L27). The [comparison with field planes](signed/README.md#which-field-planes-pass-the-return-test) gives the exact scalar test in those models. One constructed complex plane has a skew unit but fails the test. A [second construction](signed/SignedReport.lean#L650) supplies the recorded geometry at its coordinate mark.

The [homogeneous construction](signed/README.md) relates both returned tables to a common pairing. It derives the two normalized ratios from an orthogonal projection and constructs the signed pole by three alternating minors. The [historical comparison](signed/history.tsv) keeps the original statuses separate from the proposed row analogues. The volume and Gram identities connect the signed pole to line spread and its invariance under changes of spanning pair. The [orientation test](signed/SignedSkew.lean#L128) compares two interior triangles sharing both faces’ pair measurements while their ordered cells and normalized cyclic products differ. The [joint comparison](signed/SignedAxis.lean#L83) identifies the leading axis by equal self-readings and reconstructs the second form using any common unit on that axis. A [whole-state action](signed/SignedRigidity.lean#L36) preserving or reversing all homogeneous comparisons must reach every row. The [two orientations](signed/SignedJoint.lean#L57) must agree across signs. The [three basis images](signed/SignedRepresentation.lean#L102) determine the preserving matrix on rows. The [determinant calculation](signed/SignedPhases.lean#L45) shows that every unit phase occurs even among actions preserving both forms and both ordered tables. The [five-position test](signed/SignedProbe.lean#L67) recovers the pairing from a total action on the two tables. The [unit test](signed/SignedDecoder.lean#L24) uses a constant row of the compact table. The [comparison of presentations](signed/SignedComparison.lean#L29) proves that the same two tables determine the arithmetic and signed measurements even when the unit, origin and contact relation are named differently. The standalone replay covers all 1,464 signed theorems and 126 definitions. No build with every original import was attempted.

## Witness bounds and fixed points

The [independent arithmetic checker](core/README.md) uses a finite bound on the numerals in a proof tree. The first bound that passes is a candidate for both the minimum witness bound and the unique attracting index of an explicit search map. The [standalone source](core/SearchCore.lean) imports only `Init`. The [comparison](core/Contact.lean) connects each sample to a bounded proof and uses the same separator 2 and endpoint 8. The [row interpretation](core/ROWS.md) connects arithmetic formulas to both faces, including the complete finite cubic calculation. The [search inventory](core/inventory.tsv) and [row inventory](core/row-inventory.tsv) together list 304 explicit declarations. All passed standalone replay. The [search comparison](core/Contact.lean#L90) identifies the remaining issue. To extract a proof from a least upper bound, one needs an actual successful stage. The equivalence leaves that implication open for the specified arithmetic streams.

## Historical proposition equalities

On a solution, [complete reading profiles](signed/SignedExactLogic.lean#L20) agree precisely for logically equivalent propositions. [Unrestricted substitution](signed/SignedExactLogic.lean#L71) of such readings into all predicates would be equivalent to propositional extensionality. The [mixed-row theorem](signed/SignedExactLogic.lean#L118) identifies the universal and False at the same literal zero point after any finite deletion that leaves a failure.

The [logical comparison](logic/README.md) isolates the remaining test on rows that still contain both a pass and a failure after every finite deletion. Its [crosswalk](logic/helpers.tsv) distinguishes 153 open literal equalities from the status of their biconditional counterparts. The [reduced comparison](logic/Comparison.lean#L3) no longer needs the empty-list premise. The standalone replay includes 22 theorems and two definitions from these two local sources. The final definition and its application to the external archive remain outside the replay.

## Local resource limits

Earlier parallel elaboration put the host under severe memory pressure. All local Lean entry points in this copy now use [one guard](lean_guard.py). The build traverses the import graph serially. A shared nonblocking lock prevents a second guarded compiler from starting. The guard defaults to one worker and a 1,024 MiB Lean allocation limit. It samples process resident memory, stopping its own child if usage reaches 1,536 MiB or monitoring fails. Before startup and at each sample, the guard also checks for another visible Lean or Lake job. A detected overlap prevents startup or stops only the guarded child. The checks are sampled and cannot enforce a hard operating-system ceiling. It requires access to the process list and the child RSS. System-wide memory pressure and free memory are outside this check.

The [standalone comparison verifier](signed/verify_exact.py) uses tighter limits of 512 MiB for Lean allocation and 1,024 MiB for the RSS monitor. The verified run peaked at 507.7 MiB. The [scalar check](signed/verify_actions.py) used the same limits and peaked at 372.8 MiB. The default receipt check below starts no compiler.

The [combined standalone verifier](signed/verify_bridge.py) runs one worker with a 10 GB budget. The Lean allocation and process RSS stop limits are each 9,536 MiB, the largest whole MiB below 10 billion bytes. The original saved run used a 2,048 MiB allocation limit and a 2,560 MiB RSS stop threshold. The recorded peak was 967.6 MiB. The [expanded run](signed/standalone/sentence-receipt.json) used the 10 GB budget and peaked at 1,435.9 MiB. The [command reader](signed/bridge-stream.txt) released temporary elaboration data after each command. The kernel checked the signed, search and probe proofs together with saved kernel terms. No Lake build was run.

These limits cover this copy's scripts. Direct compiler invocations, editors, Lake, other workspaces and older archives have separate launch paths. Full geometry and legacy comparison loads remain large. The archived declarations used for comparison have their own dependencies. The historical comparison fragments retain their own verification status.

The [mock guard tests](test_lean_guard.py) include three simultaneous 22 GiB jobs and a single abrupt rise to 22 GiB. They use simulated process readings. The following checks run without starting Lean.

~~~sh
python3 -B test_lean_guard.py
python3 -B check_source.py
python3 -B core/check.py
python3 -B core/check_rows.py
python3 -B logic/check.py
python3 -B signed/check.py
python3 -B signed/verify_exact.py
python3 -B signed/verify_actions.py
python3 -B paths/combined.py
python3 -B paths/sentence.py
python3 -B paths/reflection.py
python3 -B signed/examples.py
python3 -B signed/polar_examples.py
python3 -B signed/cycle_examples.py
python3 -B signed/frame_examples.py
python3 -B signed/volume_examples.py
python3 -B signed/cell_examples.py
python3 -B signed/face_examples.py
python3 -B signed/calibration_examples.py
python3 -B signed/orientation_examples.py
python3 -B signed/symmetry_examples.py
python3 -B signed/center_examples.py
python3 -B signed/converse_examples.py
python3 -B signed/length_examples.py
python3 -B signed/feedback_examples.py
python3 -B signed/mixed_cubic_examples.py
python3 -B signed/transport_examples.py
python3 -B signed/chart_examples.py
python3 -B signed/section_examples.py
python3 -B signed/slide_examples.py
python3 -B signed/crossing_examples.py
python3 -B signed/revisit_examples.py
python3 -B signed/path_examples.py
python3 -B signed/point_examples.py
python3 -B signed/name_examples.py
python3 -B signed/raw_examples.py
python3 -B signed/orbit_examples.py
python3 -B signed/ray_examples.py
python3 -B signed/shift_examples.py
python3 -B signed/col_examples.py
python3 -B signed/alt_examples.py
python3 -B signed/admission_examples.py
~~~

The guard tests use mock jobs. The source checks validate local imports, declaration inventory, axiom-report commands, the two replay program generators and the finite cases below. They do not check Lean proof terms. For a resource-limited verification effort the first two modules to consider in isolation are [finite search](ProbeSignal.lean) and [the order argument](ProbeLogic.lean). They depend only on Init. Loading the full predecessor is unnecessary for those two.

## How the test works

Start with the previous positive orbit, x₀ = 1 and xₙ₊₁⁴ = 2xₙ. At stage j, let a = xⱼ₊₁³ and b = a³. Evaluate the same compact unit column twice at appropriately shifted inputs. The [paired observations](ProbeSample.lean) include the reciprocals from the opposite table. Each candidate uses the recovered multiplication. The external index and Boolean stream describe a search experiment.

At stage j the selected observation is a unless one of the indices 0 through j has passed the test. Once an index passes, use b. The proved inequalities a < 2 < b < 8 separate the branches, and both branches increase. Seeing a reading above 2 gives a finite index that passed. A finite simulation checks all 4,096 streams of length 12, totaling 49,152 stage comparisons. In the numerical simulation alone, the base-two exponents of a and b are 1 − 4⁻⁽ʲ⁺¹⁾ and three times that value. The simulation uses rational exponents exactly and imports no numerical facts into Lean.

The [upper endpoint argument](ProbeLimits.lean#L68) uses the already defined condition that ordinary orbit readings pass every fixed threshold below 2. Write H for existence of a successful test index. The result distinguishes two questions.

| Statement about the selected readings | Logical condition |
|---|---|
| 8 is the least upper bound | ¬¬H |
| A reading can be supplied above each threshold below 8 | H |

For the first implication, if no test passes, 2 is an upper bound. Conversely, a candidate upper bound below 8 would refute every hit, because after a hit the higher readings approach 8. For the second question the threshold 2 already extracts a witness. The [window argument](ProbeDecide.lean#L37) gives a finite membership test for each fixed row independent of any decision about the entire stream.

The [two models](ProbeModels.lean) use the prior examples with different answers to whether 2 is in the unit column. The [historical comparison](legacy/Bridge.lean) restricts the Boolean streams to those of the original checker. Its goal is to identify exactly what the two original statements require if all their input hypotheses hold. It supplies no general rule for turning a least upper bound into a witness. Neither historical proof has been counted as recovered.
