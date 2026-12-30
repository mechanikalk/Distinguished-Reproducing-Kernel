# Two signed forms from one plane pairing

**Return at the same unit.** The [restart proof](next/SignedExactSentence.lean#L194) reads the unit back from either face through any finite number of evaluations. The [one-table criterion](next/SignedExactScale.lean#L220) uses reversibility of one scale action, together with the contact, unit and reconstruction tests. The [expanded replay](../paths/sentence.tsv) checked all 22 theorems in these two modules. The [proof guide](../paths/DATUM.md#returning-from-either-face) explains which tests are still required.

**Verified standalone comparison.** The [portable Lean file](standalone/Exact.lean) contains 85 theorems, 20 definitions and one structure with [empty axiom lists](exact-check.txt). Start with the [comparison of two tables](standalone/Exact.lean#L723) and the [return of the recovered multiplication](standalone/Exact.lean#L1450).

**Scalar multiplication.** [Actions.lean](standalone/Actions.lean#L133) proves both directions of the test on the scalar line and [derives inverses](standalone/Actions.lean#L193). Its only import is Init. The [verifier](verify_actions.py) compares the shared definitions and lemmas with their source blocks and checks [all 21 axiom lists](standalone/actions-check.txt). The [five new proofs](SignedExactActions.lean#L21) also enter the signed replay, with their source text compared by the verifier.

**Equation selection.** [The archived proof](../paths/SELECTION.md) first establishes uniqueness without the two kernel formulas, then calculates both readings. The [selection theorem](SignedExactSelection.lean#L157) recovers the named datum from both decoded relations with one mark. The [four-parameter test](SignedExactPowers.lean#L84) fixes both scale factors and both exponents simultaneously, even when the candidate powers have no prior count witnesses. The [combined theorem](SignedExactPowers.lean#L156) starts from the named datum alone. These statements passed standalone replay.

**Point and line measurements.** The [geometry theorem](SignedExactGeometry.lean#L158) derives the signed measurement graphs from the same named datum. The [comparison theorem](SignedExactGeometry.lean#L93) fixes the unit and origin for any second presentation of these two tables and preserves all signed point and line readings. The [domain proof](SignedExactGeometry.lean#L139) identifies the largest region closed under scalar contractions on which the reciprocal table never returns the blank. The [existence proof](SignedExactGeometry.lean#L218) exhibits both an interior reading and a boundary exclusion. See the [derivation](../paths/SELECTION.md#quadrance-and-spread-in-the-same-unit).

**One realization.** The [common model](SignedExactCommon.lean#L33) constructs one pair meeting the equation, arithmetic, measurement and recording conclusions together. The [readback rule](SignedExactCommon.lean#L24) is part of the recorded statement. Each possible endpoint on either table verifies exactly the original proposition.

**A direction from a returned reading.** The [one-direction criterion](SignedExactTableDirection.lean#L64) replaces an explicit outside witness by agreement of the blank and its constant output along a single ray. The [whole-comparison proof](SignedExactTableDirection.lean#L110) extracts that agreement from a reply and restores the same table and its dual under the local exchange conditions. The [restriction experiment](SignedExactTableSlice.lean#L39) keeps the unit and exact readings on each retained pair. On those assumptions a [universal ray construction](SignedExactTableSlice.lean#L170) is equivalent to excluded middle.

**One table.** The [fixed table proof](SignedExactSingle.lean#L41) uses a reconstruction from contacts and lengths with geometric admission. The [second proof](SignedExactSingle.lean#L93) uses a whole comparison and a point test on one table, allowing another presentation of the original relation. Both are equivalent to the named datum. The [scope guide](../paths/SELECTION.md#recovery-from-a-single-table) explains which names have to be distinct.

**Recording.** The [closed model](SignedExactSingle.lean#L168) realizes all [125 geometric clauses](../paths/geometry.tsv) and records the rule for reading a chain on both tables. The [exact strength](SignedExactSingle.lean#L152) of the record with an additional proposition $Z$ is the named datum together with $Z$. The [expansion theorem](SignedExactSingle.lean#L127) derives finite extensions and the specified response sequence on one presentation.

**One binary relation.** The [literal test](SignedExactScan.lean#L10) uses five simultaneous requirements. The [normalization proof](SignedExactProbes.lean#L121) selects the unit on the given direction. The test and any two distinct points are [equivalent to the datum](SignedExactProbes.lean#L211). A [blank singleton](SignedExactNull.lean#L41) reads False but admits no reading of True. [One true reading](SignedExactNull.lean#L105) suffices in conjunction with these tests to recover and record the original probes and their reproductions on both faces.

**Two orders.** The [literal exchange test](SignedExactExchange.lean#L10) uses one repeated movement for each target. The [joint argument](SignedExactExchangeProof.lean#L52) derives the six placements and distinguishes scalar names. [Direct multiplication](SignedExactMultiplication.lean#L24) uses only a single placement per live scalar. The [recording equivalence](SignedExactExchangeReturn.lean#L24) covers every intermediate mark on a qualifying path. A [closed instance](SignedExactExchangeReturn.lean#L74) records the test on both returned faces. [Two independent obstructions](../paths/SELECTION.md#comparing-two-orders-at-two-names) clarify which movement hypotheses matter.

**Outside direction.** [Omitting the outside witness](SignedExactLocal.lean#L22) preserves pointwise alignment decisions, a [shared-column middle](SignedExactMiddle.lean#L24) and [double negation of full exchange](SignedExactLocal.lean#L101). The [restricted carriers](SignedExactSliceTest.lean#L57) show why universal positive recovery costs [exactly excluded middle](SignedExactDecision.lean#L55). A different [equivalent test](SignedExactQuiet.lean#L75) gets an aligned contact from a transverse ray that misses the reference column.

**Scope of selection.** [Whole comparison](SignedExactAdmission.lean#L35) identifies the remaining test at the actual returned unit. The [storage criterion](SignedExactAdmission.lean#L100) compares a single productive reply on all finite batches of two names. [Pointwise unit scale and strict finite growth](SignedExactAdmission.lean#L163) still allow failure of the datum. [Two positive models](SignedExactAdmission.lean#L253) admit no contact correspondence between them. The [logic proof](SignedExactLogic.lean#L71) characterizes the exact cost of substitution in unrestricted contexts.

**Verification scope.** The [standalone dual formula](SignedLiteralDual.lean#L10) uses a single ternary relation. The [one-table equivalence](SignedReport.lean#L524), [paired return](SignedReturn.lean#L61) and [geometric conclusions](SignedReport.lean#L32) are the entry points. The original [inventory](inventory.tsv) lists 1,464 theorems and 126 definitions in 294 files. Every one passed standalone kernel replay. The pending status refers to verification of the individual modules with their complete original imports.

The [kernel comparison](#comparing-the-kernel-before-and-after-evaluation) asks whether exact return at the same unit forces a dimension bound. It separates selection, validity and growth.

The [simultaneous test](#two-targets-with-a-shared-corner) replaces a prescribed global perpendicular motion with a single perpendicular placement and a shared endpoint for two axial tests. A second route uses the existing comparison by contact slices.

The [symmetry of triples](#from-the-symmetry-of-triples-to-translations) gives a test for translations in terms of collinearity alone on the weaker geometric plane. Two examples separate this movement requirement from the shared-column test.

The [point test](#deriving-the-slide-from-point-comparisons) replaces the supplied slide with a compatibility condition on contact readings. The five-point example isolates the need to compare different answers simultaneously.

The [unit construction](#recovering-the-unit-from-an-arbitrary-direction) starts at any live point once the two directions are distinct. It finds exactly two opposite middle rows of the same length. Either returned table distinguishes which row names its unit.

The [shared column test](#two-comparisons-with-a-shared-column) asks two motions to take the same column to the mark. On the geometric frame it recovers a common two-step action and characterizes the existence of both tables.

The [direct path construction](#closing-paths-on-both-faces) works with repeated output names. The two faces close reflected paths together. Asking for the same reply to the same column question fails at the opposite of the unit.

The [return from the table](#recovering-the-return-from-the-table) replaces the marked return in the record by two conditions on names. It also gives a second construction on distinct rows.

The [column test](#two-readings-in-one-column) uses only point quantifiers in the new clause. The [path test](#closing-a-path-on-one-table) asks one closed path to work for all central motions of the original table.

The [contact comparison](#recovering-the-comparison-from-contact-symmetries) uses a perpendicular symmetry and recovers that symmetry class from either output table.

The [chart construction](#recovering-the-cubic-from-a-chart-translation) recovers the cubic from a homogeneous translation and one ordered comparison on the plane.

The [contact exchanges](#recovering-the-pairing-from-contact-exchanges) recover pairing labels and give a [test without a reference table](SignedColumnReturn.lean#L22).

For the [fixed-point formulation](#rebuilding-from-lengths-and-contact-cuts), see the [single-table rule](SignedRebuild.lean#L24) and [exact existence and uniqueness claim](SignedRebuildInput.lean#L43). The companion [readout theorem](SignedLengthReturn.lean#L98) concerns arbitrary pairs of tables.

## The standalone comparison

The [English datum](../DATUM-IN-ENGLISH.md) requires literal agreement of comparison values. The formal test takes an old kernel \(F\) and a candidate \(G\). At every input it compares the entire relation of rescaled answers with the answers of \(G\). It starts with the project's [movement definition of multiplication](standalone/Exact.lean#L110). A coefficient \(c\) acts on \(t\) by a paired movement sending \(e\) to \(c\) and \(t\) to the new value, with a separate zero clause. [Rescaling](standalone/Exact.lean#L151) takes all possible results of this relation. No field operation is imported.

**One matched unit fixes the scale.** If \(F(a,b)=G(a,b)=e\) and \(G=cF\), the returned reading witnesses that \(c\) acts. The [same witness](standalone/Exact.lean#L157) allows \(c\) as the new value of \(e\). The answer at \((a,b)\) is single-valued, forcing \(c=e\). The identity movement then retains all old values. Lean [derives](standalone/Exact.lean#L723)
\[
  (\forall x,y,\ G(x,y)=F(x,y))\quad\text{and}\quad
  \forall d,\quad dF=F\ \Longleftrightarrow\ d=e.
\]
The [extension](standalone/Exact.lean#L707) allows a different carrier and comparison on a specified set of old pairs. The label map needs to distinguish only the unit. For [relations with several output names](standalone/Exact.lean#L679), uniqueness up to contact rows gives the corresponding conclusion up to rows. A shared reading alone cannot identify two unrelated kernels.

**Where the restrictions interact.** Take \(e=F(o,o)\), assume the old row and column at \(o\) are constant, and require \(G(o,o)=e\). On a carrier whose names do not all coincide, comparing \(G=cF\) gives the following results.

| Checked statement | Additional input | Conclusion |
|---|---|---|
| [Two-sided unit](standalone/Exact.lean#L810) | None | The origin is blank, the unit cannot be blank and all pairs cannot be aligned. |
| [Simultaneous placements](standalone/Exact.lean#L967) | The existing [six placements](standalone/Exact.lean#L125) | All names cannot be aligned with the unit. Only two steps at equal targets are used. |
| [Symmetry at the unit](standalone/Exact.lean#L890) | Every unit answer stays a unit answer on exchanging inputs | The same exclusion holds. Contact means a zero answer in at least one order. All forward movements with fixed columns preserve contact rows. |

The last two rows give separate proofs. In the first row, universal alignment would allow a [movement onto a single contact](standalone/Exact.lean#L791) using the blank to cover all targets. Its unit action would make every answer the unit. In the second row the two steps carry alignment with every name from the unit to each nonblank target. This reduces the proposed collapse to the first row. No zero probe, diagonal law, field, dimension or family enumeration enters either argument. The exclusion is a negated universal. Constructing a specific point outside the unit direction requires more information.

For a general table with an unambiguous unit and zero reading, [return at some coefficient](standalone/Exact.lean#L404) also excludes collapse. [Row preservation](standalone/Exact.lean#L462) follows for all positive movements with fixed columns. [Full preservation](standalone/Exact.lean#L518) is then equivalent to stability of the answers under replacing an input by a name with the same contact row. The [consistency test](standalone/Exact.lean#L390) shows exactly what is required to get such a return. The identity movement always retains each answer. Other movements representing the same unit must produce no conflicting answers.

### What counts as a comparison of the whole table

The tests below all require a two-sided constant intersection at \(o\) with old unit \(e=F(o,o)\), at least the negation that all names equal \(e\), and the calibration \(G(o,o)=e\). The lowercase \(c\) is the unknown scale. The formal proofs use no decision procedure on the carrier.

| Test | Precise scope | What follows |
|---|---|---|
| [Answer only](standalone/Exact.lean#L810) | All results of multiplication by \(c\) on the answer of each old pair give exactly the new answers. | \(c=e\), pointwise agreement and exclusion of alignment of **every pair**. |
| [One movement per triple](standalone/Exact.lean#L1173) | At least one paired movement has a first leg \(H\) taking \(e\) to \(c\). Every such \(H\) sends each true triple to true triples of the new graph, using that same \(H\) in all three positions. | \(c=e\), pointwise agreement and exclusion of alignment of **every name with the unit**. Two names have the same contact row precisely when they agree as both left and right inputs. |
| [Direct image of the graph](standalone/Exact.lean#L1100) | The same coefficient acts on every position. All combinations of the allowed outputs give exactly the new graph. | Both exclusions, literal unit scale, and both unit laws up to contact rows on their respective domains. |

In the last row, the [direct image](standalone/Exact.lean#L1008) uses the product relation \(M_F\) read from the old table. In formulas,

\[
 C_c(R)(x,y,z)\ \Longleftrightarrow\
 \exists i,j,k,\ R(i,j,k)\land M_F(c,i,x)\land M_F(c,j,y)\land M_F(c,k,z).
\]

The witnesses for three multiplications may differ. This interpretation must be justified when connecting the proof to the primitive principle. It is stronger than requiring a single specified movement to preserve the table. The [left unit law](standalone/Exact.lean#L1059) reads \(M_F(e,x,y)\leftrightarrow\mathrm{SameRow}(x,y)\) for every name. The [right unit law](standalone/Exact.lean#L1081) reads \(M_F(a,e,y)\leftrightarrow\mathrm{SameRow}(a,y)\) for any coefficient \(a\) acting at least once.

### Comparing the recovered rule

Under the direct image test, [the recovery theorem](standalone/Exact.lean#L1450) computes the contacts of \(G\), then rebuilds its multiplication from those contacts and \(G(o,o)\). It proves pointwise
\[
 M_G = M_F = C_c(M_F),\qquad C_c(C_c(R))=C_c(R)
\]
for every ternary relation \(R\). The [criterion for return](standalone/Exact.lean#L1400) is stability under replacing any argument by a name with the same contact row. This criterion proves the result for the recovered multiplication itself. The [transport argument](standalone/Exact.lean#L1426) works through the movement quantifiers and avoids function extensionality.

There is also a sharp result for the answer-only test. Call its action on a ternary relation \(D_c\). The [one-cell equivalence](standalone/Exact.lean#L1503) first proves \(\neg M_F(o,e,e)\). It then proves

\[
 \big(D_c(M_F)(o,e,e)\leftrightarrow M_F(o,e,e)\big)
 \quad\Longleftrightarrow\quad
 \neg\forall t,\ \mathrm{Aligned}(e,t).
\]
When all names align with the unit, the old multiplication allows \(o\cdot e=o\) and the unit can send \(o\) to \(e\). This would introduce the false result \(o\cdot e=e\) into the rescaled table. Conversely, any such result would exhibit the collapse. These statements concern a recovered relation. They do not establish that every input is a scalar or that the relation is a field multiplication.

### Reciprocals, perpendicularity and the cycle

[hs_exact_invert](standalone/Exact.lean#L1768) adds preservation of each paired reading \(G(u,v)=F(x,y)\) to the direct image comparison. It proves reflection of contact, a unique reciprocal row for each acting nonzero coefficient, and both round trips on every name. [Output uniqueness](standalone/Exact.lean#L2208) is up to row equality. These results need no joint placement test.

[hs_exact_orthogonal](standalone/Exact.lean#L2091) takes a different route. Both single-valued faces have a common unit row and column and return their own graphs at the unit. The names do not all coincide. Each face reconstructs the other by the [mate rule](standalone/Exact.lean#L1621). Given a blank versus nonblank split on the first face, the conclusion is the double negation of existence of two live perpendicular directions on that face. If no such pair existed, [degenerate sums](standalone/Exact.lean#L1911) would be compatible with all probes. Single-valued reconstruction [constrains constant rows](standalone/Exact.lean#L1988) and [propagates a zero through a column](standalone/Exact.lean#L2027). Reading the column back makes all live contact rows coincide, contradicting the earlier exclusion of universal alignment. The [local witness version](standalone/Exact.lean#L1875) uses specified readings instead of a global split.

The [placement equivalence](standalone/Exact.lean#L2262) asks for \(u^2=a,\ p^2=b,\ up=pu=t\) on nonblank targets aligned with the unit. The [cycle theorem](standalone/Exact.lean#L2285) uses the equal-target case at \(d\), where \(d^2=e\) and \(d\) differs from the unit. It gives a single movement \(e\to u\to d\to v\to e\) on four distinct rows, with \(uv=vu=e\). The fourfold action returns exactly the original row for any input. The [route audit](../paths/README.md) identifies earlier suppliers for the hypotheses. In particular, [the original datum composition](SignedExactBridge.lean#L193) uses the same witnesses for the cycle and for the depth bound. The standalone verification includes this composition.

### Two finite tests of the hypotheses

The [four-name table](standalone/Exact.lean#L1256) passes the first test. The old constant entry uses \(o\), and the only answers are \(e,z\).

| \(F\) | \(o\) | \(e\) | \(u\) | \(z\) |
|---|---|---|---|---|
| \(o\) | \(e\) | \(e\) | \(e\) | \(e\) |
| \(e\) | \(e\) | \(z\) | \(e\) | \(e\) |
| \(u\) | \(e\) | \(e\) | \(z\) | \(z\) |
| \(z\) | \(e\) | \(e\) | \(e\) | \(e\) |

Here \(u,z\) are unaligned while every name is aligned with \(e\). The identity extended by \(o\mapsto e\) sends \((o,e,e)\) to \((e,e,e)\), contradicting \(F(e,e)=z\). Comparing only the answers misses this failure.

The [five-name table](standalone/Exact.lean#L2392) passes the third test. Its contact rows distinguish all five names. Every paired movement preserves every comparison. The multiplication table itself returns, and a second comparison has the same effect as the first on any ternary relation. A nonzero nonunit \(d\) acts, changes each reading of the original constant row, and satisfies
\[
  (\exists y,\ M_F(d,x,y)\land M_F(d,y,t))\quad\Longleftrightarrow\quad x=t.
\]
The proof classifies the paired movements as the identity or the same involution on both legs. Two moves taking the same column to \(e\) must have the same type. Repeating either type returns \(e\) to itself, so the placement with target \(d\) fails. The opposite face also fails. Its mate rule permits both the blank and the unit as answers at the unit column for every nonblank first input. This example distinguishes the single-table laws from the full conditions of a compact dual.

### Verification scope

The [combined proof audit](../paths/SELECTION.md) includes the [new arithmetic argument](SignedExactBits.lean#L204), which recovers literal scalar outputs and bit operations from the named input. For a proposition $Z$, [verified membership](SignedExactBits.lean#L51) on either table is equivalent to $Z$. The [readback rule](SignedExactBits.lean#L63) applies to arbitrary chains of records. The [combined verifier](verify_bridge.py) replayed all 13,088 theorems and checked both readings of each. The [coverage report](../paths/signed-coverage.tsv) maps all 1,464 signed theorems and 126 definitions to the checked declarations. The following paragraph concerns the smaller portable file alone.

Lean 4.29.1 checked the file with only Init, one worker, 512 MiB of Lean allocation and a 1,024 MiB RSS stop threshold. The [receipt](exact-check.txt) reports a child peak of 507.7 MiB. The [inventory](standalone/inventory.tsv) maps each reported name to the exact checked line and its source module. The [verifier](verify_exact.py) checks ten [comparison declarations](exact-inputs.tsv) and seven [dual declarations](exact-dual-inputs.tsv) against hashes and their names against the earlier ledger. It pins the signed placement and mate predicates. It assembles these declarations with the seventeen local proof modules, replacing their project imports. Two definitions specify rescaling the answer and rescaling the entire graph. Empty axiom lists include no use of propext, Classical.choice or Quot.sound. The check leaves explicit theorem premises in place. It is neither a replay from an empty environment nor an audit of imported project binaries.

The [paired comparison](SignedExactBridge.lean#L61), the [record on both faces](SignedExactReport.lean#L34) and the [four-cut obstruction](SignedExactBridge.lean#L117) passed standalone replay. The last combines the checked recovery theorem with placements and additional geometry. Which conditions follow from the [shorter English statement](../DATUM-IN-ENGLISH.md) remains open. The full row input already provides the geometric conditions.

## Comparing the kernel before and after evaluation

The rest of this section describes the signed geometry.

The [proposed return principle](../DATUM-IN-ENGLISH.md) compares the actual readings. The [comparison theorem](SignedBefore.lean#L30) separates their scale from incidence. For valid tables \(K,U\) on the same carrier, if \(e\) is a unit name in \(K\), then
\[
  (\forall x,y,z,\ K(x,y,z)\leftrightarrow U(x,y,z))
   \quad\Longleftrightarrow\quad
  (\operatorname{Links}K=\operatorname{Links}U)\ \wedge\ e\text{ is a unit of }U.
\]
Here equality of relations means pointwise logical equivalence. When the contacts agree, a [single reading of the old constant row](SignedBefore.lean#L102) tests the right side. If old names are embedded in a larger table, [old readings](SignedBefore.lean#L115) identify the new unit provided the new table is valid and the blank stays blank. These tests do not identify all possible state histories.

### Excluding dimensions using exact return

The earlier argument in [SignedBeforeBound](SignedBeforeBound.lean#L48) has no input field. A row is blank if it has no contacts. Two names are aligned when they have the same contacts or have no common contact. Three points pass the [triple test](SignedColLiteral.lean#L11) if they are pairwise aligned or have a common contact. The joint hypotheses are as follows.

* A constant row at a blank \(o\) names the unit \(e\).
* With columns fixed, allow row correspondences covering the inputs and outputs, preserving all directional comparisons in both directions and all contacts forward. The kernel must agree at every old and corresponding new entry.
* Every point touching \(e\) can be brought into alignment with \(e\) by a symmetry of contact. The [six simultaneous placements](SignedAltRectangle.lean#L23) use this same \(e\). One symmetry of the triple test sends \(o\) to \(e\).

If every name were aligned with \(e\), the [identity with one additional image](SignedUnitBound.lean#L23) taking \(o\) to \(e\) would be an allowed row correspondence. The old row returns \(e\) everywhere. Exact agreement would make the row indexed by \(e\) constant as well. The definition of contact then puts a contact at \(o\), contradicting blankness. That earlier proof uses the quantifier over **all** allowed row correspondences. The [checked unit argument](standalone/Exact.lean#L810) works directly with movement of the answers. Restricting the test to an arbitrary single map or to bijections alone leaves this step unjustified.

A strict cut intersects the remaining names with a contact row and loses at least one surviving name. A proposed fourth cut itself supplies two distinguishable rows with a common contact. [Transport to the unit](SignedUnitBound.lean#L43) produces a direction outside its ray. The [uniqueness argument](SignedFocusUnique.lean#L98) shows the common contacts agree as rows. Consequently a third cut cannot lose one and keep another for a fourth cut. This is a proof by contradiction. It never has to extract a witness from a negated universal.

On a coordinate space with contact \(\langle x,y\rangle=\pm1\), the one-dimensional case has only one direction. In dimension at least three use three orthonormal vectors \(a,b,c\), and the three columns \(\pm a,\ \pm(a+b),\ \pm(a+b+c)\), with the sign of the contact level. They produce the [forbidden pattern](SignedBeforeBound.lean#L62). Zero dimensions would already contradict a constant row naming the only row and a blank. Thus among such coordinate spaces only dimension two can pass. This conditional argument does not assume an exhaustive list of symmetric spaces or identify the field with the analytic complex numbers.

### Obtaining the two tables constructively

For the face with \(Q(e,e)\), a [witnessed failure test](SignedUnitTrial.lean#L24) asks for an old direction that would fail if a proposed single-row replacement retains all positive contacts yet changes a negative answer at the unit to a positive one. It yields an explicit witness outside the first direction. In reverse, [two fixed probes suffice](SignedUnitTrial.lean#L56). These are propositions about the geometry, with no claim that a negated universal alone constructs the witness.

The [bound with explicit witnesses](SignedUnitDepth.lean#L63) reaches exactly three cuts. The [new geometric reduction](SignedFocusReport.lean#L23) derives a transverse direction, perpendicular placement, coverage and movement of every point from the local turn, one movement of a blank, a contact on some ray and simultaneous placements. In the [calibrated version](SignedUnitReturn.lean#L23) the original \(e\) is a unit in both recovered tables and the pair is unique entry by entry for \(Q,e\). The [record](SignedBeforeReport.lean#L62) recovers exactness on all the paired movements and includes the finite growth conclusion. The scope of those movements still has to follow from the primitive rule.

### Validity and growth

The [reconstruction domain](SignedPrior.lean#L22) is an input test. [Membership in the populated range](SignedPrior.lean#L40) is a test on outputs. Every valid predecessor has the same table as its result. A [damaged table](SignedBeforeReport.lean#L43) may preserve unit names and all contacts while lying outside that range and yielding a valid table after reconstruction. [Comparing the reconstructed outputs](SignedBefore.lean#L56) avoids treating damaged inputs as valid.

A [finite record with the unit](SignedUnitGrowth.lean#L80) must gain a row if it retains the old rows and stores all their compact unit-column answers. On positive scalars the answer is \((1+x)^3>x\). The finite induction compares rows, allowing multiple names. It does not require sorting arbitrary points or selecting representatives. This conclusion uses the already recovered cubic. The [full carrier](SignedUnitGrowth.lean#L97) already answers this column, so strict growth of the total state still requires an argument relating it to the realized finite records.

The [small checks](admission_examples.py) exhibit a change preserving unit and incidence in arbitrary tables, two collapsed examples, 58 strict cuts on coordinate samples and growth of 4,096 finite rational records. These finite examples complement the general results in the combined replay.

## The common object

Write \(h\) for the plane pairing recovered from a marked contact relation. Its first argument is linear. A homogeneous vector is represented by a scalar row \(a\) and a plane row \(x\). For two such vectors set
\[
 H_\varepsilon((a,x),(b,y))=a b^*+\varepsilon h(x,y),
 \qquad \varepsilon\in\{+1,-1\}.
\]
The [implementation](SignedPair.lean#L108) uses the recovered multiplication, adjoint and addition. The Boolean selects row agreement or additive inversion. Expressions such as \(a=b\) in this explanation mean agreement on every comparison. Distinct names may represent one row.

At \(a=b=1\), the [same solution test](SignedReturn.lean#L61) gives
\[
 K(x,y)=H_+((1,x),(1,y))^3,\qquad
 L(x,y)=\operatorname{inv}_0\!\left(H_-((1,x),(1,y))^3\right).
\]
The zero extension of reciprocal is the earlier table convention. The earlier [observation argument](../../work-intrinsic-return-row-area/README.md) supplies the cubic formulas. The proof expresses them in homogeneous coordinates.

The two signs have different domains.

* The [compact diagonal](SignedDomains.lean#L22) vanishes precisely at the zero vector. The argument combines the pointed cone of squares with anisotropy of the original plane.
* The [other affine diagonal](SignedDomains.lean#L52) is positive exactly on the recovered open ball. At the unit direction it vanishes. The table still returns a value there. A normalized measurement is undefined there. Testing all radial contractions [recovers the positive domain](SignedDomains.lean#L66).
* A nonzero diagonal on the negative-sign face can also occur outside the ball. The algebraic measurement has a broader domain than the ball geometry.

## Starting from either face

The [one-table condition](SignedFace.lean#L34) takes just a ternary predicate \(T\) on a type of names. The [equivalence](SignedFace.lean#L67) tests whether it can occur in either position of a solution. Write \(D(T)\) for the other table and \(Q_T\) for the incidence predicate `Links T`. Neither a sign nor an independent second table is needed as input.

* The [constant rows](SignedConstant.lean#L47) recover two marks at once. If \(T(j,x,i)\) for every \(x\), then \(j\) represents zero and \(i\) represents one. Every choice of representatives of these two rows works. Incidence \(Q_T(x,y)\) detects when \(T(x,y)\) has a zero output.
* The [same operation](SignedMate.lean#L24) reconstructs the missing table in either direction. In scalar notation,
  \[
  D(T)(x,y)=\operatorname{inv}_0(T(-x,y)).
  \]
  In the predicate formula one finds a constant row \(j\) with output \(i\), a row \(v\) with \(x+v=j\), and an output \(t\) of \(T(v,y)\). The result is any reciprocal of \(t\) using \(i,j\) as unit and zero. The sum and reciprocal relations are defined on \(Q_T\). No field is supplied. [Negating the second point](SignedOpposites.lean#L66) works too because the negative unit is self-adjoint. The order of the two points matters.
* At any recovered unit \(i\), the [incidence test](SignedFace.lean#L84) gives the orientation. An absent loop \(Q_T(i,i)\) places \(T\) first, and a present loop places it second. The [two runs](SignedFlipReturn.lean#L76) use the incidence of opposite faces and produce the same ordered pair.
* The [single-face uniqueness statement](SignedFaceReturn.lean#L54) compares any two solutions on the same type. Pointwise agreement of the compact tables is equivalent to pointwise agreement of the partner tables. The input marks and contact relations need not coincide.

The [two-step return](SignedFace.lean#L93) gives \(D(D(T))\) equivalent to \(T\) at every input and output. The two incidence predicates differ at the unit. Thus the single face has period two, while the ordered pair is fixed by \((K,L)\mapsto(D(L),D(K))\). This still leaves open how many such pairs the full datum admits up to isomorphism.

### Why the opposite incidence also works

Starting with a marked presentation, write \(Q'(x,y)=Q(x,-y)\). For the old displacement \(M\) the [new displacement](SignedFlipMotion.lean#L48) first takes the opposite and then applies \(M\). Zero keeps the same image. Contact with the marked axis now tests the opposite incoming point. Paired motions carry opposites to opposites, and the ray and quiet tests survive the change of columns.

For the [cycle clause](SignedFlipGrid.lean#L24), if an aligned \(a\) meets the flipped unit, its opposite \(b\) meets the original unit. The old period law gives \(b^2=1\). Distributing over \(a+b=0\) on the left by \(b\) and on the right by \(a\) gives \(ba+1=0\) and \(a^2+ba=0\), hence \(a^2=1\). Saturating the motion by equivalent names supplies the exact marked endpoint. The [whole marked condition](SignedFlipGrid.lean#L71) follows with the same second axis, turn and phase relation. [Reversing the scalar probe](SignedFlipReturn.lean#L31) and its image together leaves the pairing unchanged. This supplies the missing direction of the return argument.

### Calibrating the response from a single output

Start with a candidate table \(T\) and compute \(Q_T=\mathrm{Links}(T)\). The [reduced test](SignedReadBoth.lean#L66) asks for a marked presentation of \(Q_T\), one response \(Z\) and the following checks.

1. The response is total, respects directional agreement in its first point, acts as the identity for a blank first point and exchanges contact under adjoint reversal.
2. The [readout](SignedScaledDual.lean#L71) must agree with \(T\) at every entry. At a missing unit loop use the direct readout. At a present loop use the inverse readout at the opposite first argument. The additive opposite comes from the intrinsic sum on \(Q_T\).

The [input equivalence](SignedReadBoth.lean#L81) keeps the marked motion requirements and the two stages of comparison in the readout. Both the [cycle condition](SignedCalibration.lean#L95) and [the untested table](SignedReadBoth.lean#L25) would follow for the same response. There is no separate condition on the coefficient. This reduction concerns the observation clause. The period law inside the marked presentation remains.

To see what fixes the scale, first work with an independently marked relation \(Q\). The four response tests [leave one self-adjoint coefficient](SignedScaledMove.lean#L26) \(r\), measured relative to the marked unit. On rows the displacement has the form
\[
 Z_{xy}(v)=v+h(v,y)\,r x .
\]
[Every such coefficient](SignedTrial.lean#L25) has a candidate response. The [decoded contacts](SignedScaledLinks.lean#L73) of its selected output satisfy
\[
 Q_T(x,y)\ \Longleftrightarrow\ r=0\ \lor\ Q(r x,y).
\]
At zero scale every output row is constant. This explains why a zero-entry test alone would give the wrong answer. At nonzero scale, a shared contact makes \(h(x,y)\) and \(r h(x,y)\) hit the same unit level. That level is nonzero, so cancellation forces \(r=1\).

The [exact test](SignedCalibration.lean#L42) is therefore
\[
 Q_T=Q\quad\Longleftrightarrow\quad
 (\exists x,y\; Q(x,y)\land Q_T(x,y))\ \land\
 (\exists a,b\; \neg Q_T(a,b)).
\]
Here equality means pointwise equivalence. The two witnesses can be anywhere. Agreement of the **entire readout** with the candidate table still belongs to the hypotheses. Starting directly on \(Q_T\) makes the contact equality automatic.

* The [stationary trial](SignedTrial.lean#L55) retains every old contact. It fails the missing-contact test. On a fixed set of names, [retaining all contacts and adding even one](SignedContactCases.lean#L46) forces universal incidence and loses every blank row. This leaves open growth through new names representing new points or through a change in the kind of relationship being recorded.
* The [negative unit](SignedTrial.lean#L65) produces \(Q(x,-y)\). [Switching the readout](SignedSwitch.lean#L27) makes this response reproduce every original contact despite failing admission. Thus the unit loop has a specific role in selecting the readout. This calculation does not show that exact preservation by itself selects the geometry, a field or a physical length.

### A fixed point from one table without a direction label

Let \(T\) pass the four response tests on a marked presentation of its own contacts. Allow the [direct or inverse readout](SignedEither.lean#L26) without the unit-loop test. One direction must work across the entire table. For the binary input this [unlabelled condition](SignedReport.lean#L573) still characterizes the earlier return condition.

The [converse to the switched example](SignedSwitchScale.lean#L52) forces \(r=-1\) for every switched response with exact contact return. The argument transfers the response to the opposite incidence and uses the same unit level to identify the negative unit. The [two alternatives](SignedEither.lean#L47) are therefore the admitted table \(F\) and its entrywise reciprocal \(\operatorname{inv}_0 F\). This is a different operation from constructing the other face, which also negates an argument.

To distinguish them, let \(B\) be the open ball recovered from the contact relation. Pick a nonzero \(x\in B\). The earlier construction supplies such points. With \(a=h(x,x)\) the [diagonal calculation](SignedScalarGrowth.lean#L58) gives \(0<a<1\), hence
\[
 (1+a)^3>1,\qquad (1-a)^{-3}>1 .
\]
Both are positive scalars on the recovered axis. Their reciprocals lie strictly between zero and one. The [ball test on that axis](SignedScalarGrowth.lean#L26) compares the square of the scalar with the unit, so both intended outputs are outside \(B\) and both switched outputs are inside. The origin gives exactly the unit in all four cases. This is why the [one-point test](SignedBallDirection.lean#L58) excludes the origin.

The [operation \(R(T)\)](SignedResolve.lean#L26) reads zero and one from any constant row. It keeps \(T\) if the diagonal output is outside the ball and inverts every entry if that output is inside. Zero goes to zero. The [representative argument](SignedReciprocal.lean#L81) lets every name of each mark participate. The construction is relational and requires no choice of representatives as a function.

On the stated domain the conclusions are
\[
 \mathrm{Links}(R(T))=\mathrm{Links}(T),\qquad R(R(T))=R(T),
 \qquad R(T)=T\ \Longleftrightarrow\ T\text{ is a valid face}.
\]
These equalities mean agreement at each entry. The [fixed point criterion](SignedFixedFace.lean#L72) also characterizes admission of the original response. The [uniqueness statement](SignedFixedFace.lean#L47) compares all valid tables with the **same incidence and unit on the same type**. They agree with \(R(T)\), and their mates agree as well. [Recording the solution](SignedReport.lean#L558) applies to the resulting ordered pair.

The result depends on the marked geometry, the four response tests and the complete single-direction readout. A diagonal test cannot replace the last of these. Whether the primitive datum alone forces the marked geometry and a unique scalar system up to isomorphism remains open.

### Scope of the reduction

The [compact test](SignedFaceReturn.lean#L26) and [partner test](SignedFaceReturn.lean#L39) each characterize the original solution with the other predicate checked against the reconstructed output. The [input equivalence](SignedFaceReturn.lean#L65) keeps the force of `edgeReturn` intact. The reduced test recovers the literal observation rule using the marked motion and a single selected output. Period two alone is insufficient as evidence of validity. The one-table condition writes no cubic formula into its observation clause.

At each recovered unit the [geometry statement](SignedReport.lean#L524) orders the tables and records the full report. The [validity sentence can itself be recorded](SignedFaceReturn.lean#L91). The [strength test](SignedFaceReturn.lean#L97) shows that recording any additional proposition \(Z\) has exactly the strength of the original input together with \(Z\). This identifies what must still be proved independently of the recording procedure.

## Reading the arithmetic back from the tables

Fix the two ordered ternary tables on the same set of names. Assume each presentation being compared satisfies the existing marked return condition and gives those exact tables. The two presentations may use different contact relations and different names for the origin, unit and second axis. The [comparison theorem](SignedComparison.lean#L29) proposes agreement on row equality, addition, adjoint, multiplication, the reciprocal extended by zero, the plane pairing, the two signed forms and their normalized readings. Agreement means an equivalence for every choice of input and output names, including the cases with no defined reading.

Here is how the reconstruction works.

1. **Find the unit.** Look for a name \(i\) with \(\exists u\,\forall x\,K(u,x,i)\). The origin gives such a constant row. Testing any candidate row against the origin forces its output into the [unit row](SignedDecoder.lean#L24). Every name on that row passes.
2. **Read addition.** Use the earlier intrinsic sum on the incidence relation derived from either table. [Both choices agree](SignedRecovery.lean#L64) by the polarity change and the transfer of sums along equivalent relations. The origin is the unique row satisfying \(x+x=x\).
3. **Read the pairing.** Write \(C(x,y)\sim C(u,v)\) if the two positions have a [common output on each face](SignedMatch.lean#L19). Use the recovered addition to form doubles. For any name \(i\) passing step 1, the [test](SignedDecoder.lean#L101) for \(h(x,y)=a\) is
   \[
   a\text{ lies on the axis of }i,\qquad
   C(x,y)\sim C(a,i),\qquad C(2x,y)\sim C(2a,i).
   \]
   The axis and the two doubles can all be computed on the incidence relation of either face. The formula uses both tables for each comparison.
4. **Read the adjoint and multiplication.** On the scalar axis, \(h(a,i)=a\) and \(h(i,a)=a^*\). For an arbitrary plane point, the [test for \(y=ax\)](SignedRecovery.lean#L84) compares \(h(y,t)\) with \(h(a,h(i,h(x,t)))\) for every \(t\). The inner reversal cancels the conjugation in the second argument. Agreement with every probe identifies the output by anisotropy. Restricting \(x\) to the axis gives scalar multiplication.

The argument distinguishes uniqueness of the recovered operations **for fixed tables** from the open question of whether the datum selects a unique pair of tables across all models. The observation law and the marked return condition still enter the proof that the reading procedure works.

## Why doubling is needed

At a single position the two cubic responses can coincide for distinct pairing values. For example \(a=\sqrt{-3}\) and \(-a\) both give \((-8,-1/8)\). The [collision calculation](SignedCollision.lean#L128) uses both faces simultaneously. For different inputs with the same outputs it forces
\[
 a+b=0,\qquad ab=3.
\]
The [reciprocal calculation](SignedMatch.lean#L30) includes the zero convention. A self-adjoint first input excludes the exception by positivity. For general inputs [doubling](SignedMatch.lean#L60) rules out a second collision, since it would require \(4ab=3\) as well. This argument does not assume a single-valued cube root.

## Why the measurements are geometric

For two vectors \(X,Y\) put \(A=H(X,X)\), \(B=H(Y,Y)\) and \(C=H(X,Y)\), using either sign. For \(B\ne0\), [solve](SignedProjection.lean#L71) for
\[
 U=(C/B)Y,\qquad X=U+V,\qquad H(V,Y)=0 .
\]
The coefficient and both components are [unique up to row agreement](SignedProjection.lean#L90). The [norm calculation](SignedProjection.lean#L108) gives
\[
 H(U,U)=CC^*/B,\qquad H(V,V)=H(X,V)=A-H(U,U).
\]
These steps allow \(A=0\). If also \(A\ne0\), the [readings](SignedProjection.lean#L178) become
\[
 s=\frac{H(U,U)}{A}=\frac{CC^*}{AB},
 \qquad q=\frac{H(V,V)}{A}=1-s.
\]
Thus the discarded part gives point-line spread and the retained part gives quadrance. A nonnull residual exchanges the readings when used as the second argument. Each [reading is self-adjoint](SignedMeasure.lean#L73). Both are [invariant under independent nonzero rescalings](SignedScale.lean#L98). Putting both leading coordinates equal to zero in the compact form [recovers the previous plane measurement](SignedMeasure.lean#L129).

The [cell test](SignedReturn.lean#L92) states the affine result using the returned table alone on its right side. With both diagonal cells nonzero, spread vanishes exactly at a zero cross cell. The same condition gives unit quadrance.

## The signed pole

For triples \(A,B\), form the three alternating minors \(C\). The [pole](SignedPole.lean) is
\[
 T=(C_0^*,\ \varepsilon C_1^*,\ \varepsilon C_2^*).
\]
In \(H(X,T)\) the two sign changes cancel. [Expanding the three terms](SignedIncidence.lean#L84) and cancelling a cycle of differences gives incidence with both inputs. The [degenerate case](SignedDependence.lean#L61) is included. All three minors vanish exactly when the first triple is zero or the second is a scalar multiple of it. The proof can use any nonzero coordinate as the pivot. A nonzero pole need not have nonzero signed norm on the negative-sign face.

## From signed volume to line spread

These Lean proofs passed standalone replay. All the scalar operations below refer to the ones recovered from the marked relation.

Fix a pair \(A,B\), write \(C=A\times B\) for the three minors, and set \(P_{AB}=J_\varepsilon C^*\) with \(J_\varepsilon=\operatorname{diag}(1,\varepsilon,\varepsilon)\). The [volume equation](SignedRiesz.lean#L36) is
\[
 H_\varepsilon(X,P_{AB})=X\cdot C=\det[A,B,X].
\]
The [three coordinate probes](SignedOrientation.lean#L61) recover every row of the pole. This gives [uniqueness](SignedRiesz.lean#L52) even for dependent inputs and [arbitrary volume scale](SignedRiesz.lean#L69). Reversing the slots conjugates the determinant. For the first two basis vectors the determinant reads the third coordinate. A pole in the first slot would return \(1\) on the third basis vector and \(i^*\) on its \(i\)-multiple. The third coordinate there is \(i\). The [orientation test](SignedOrientation.lean#L20) uses the earlier intrinsic quarter-turn theorem `an_quarter` to separate \(i\) from \(i^*\).

For another pair \(F,G\), calculate four comparisons and take their two-by-two determinant
\[
 E(AB,FG)=H(A,F)H(B,G)-H(A,G)H(B,F),\qquad D(AB)=E(AB,AB).
\]
In the [three-coordinate expansion](SignedBinet.lean#L46), three repeated indices contribute zero and six off-diagonal terms combine into three products of minors. [Applying the two signs](SignedCorrection.lean#L55) gives the [mixed](SignedLagrange.lean#L73) and [diagonal](SignedLagrange.lean#L92) identities
\[
 H(P_{AB},P_{FG})=E(AB,FG)^*,\qquad H(P_{AB},P_{AB})=D(AB).
\]
These identities use no division. The [line reading](SignedLines.lean#L31) agrees with the quadrance between the poles, and therefore with their normalized projection residual
\[
 S(AB,FG)=1-\frac{E(AB,FG)E(FG,AB)}{D(AB)D(FG)}.
\]
[Both Gram determinants must be nonzero](SignedLines.lean#L62). For the compact sign this is equivalent to [independence of each pair](SignedLines.lean#L101). For example, take \(A=(1,1,0)\) and \(B=(0,0,1)\). They are independent. The compact Gram determinant is \(2\). On the negative face the pole is \(A\) itself, with signed norm zero. The [boundary example](SignedLines.lean#L113) keeps that reading undefined. This vector lies on the boundary of the affine ball.

A two-by-two matrix acting on the spanning pair multiplies the pole by the [adjoint of its determinant](SignedBasis.lean#L98), including for singular matrices. Independent invertible [basis changes](SignedBasis.lean#L139) and independent nonzero [volume changes](SignedLines.lean#L89) preserve both normalized readings. The identity for the scaled pairing itself keeps the [squared modulus of the volume factor](SignedRiesz.lean#L90).

## Which information is lost by measuring pairs?

Take the three affine points with plane rows \(0,\ x=\tfrac12,\ y=\tfrac i2\) on the first coordinate axis, and compare them with \(0,x,z=-\tfrac i2\). The [interior construction](SignedInterior.lean#L19) chooses \(x\) as the inverse of the double unit. The [quarter-turn](SignedInterior.lean#L70) supplies \(y,z\) and keeps their diagonal equal to that of \(x\). All three nonzero rows are inside the ball. This argument uses the earlier marked relation and its phase condition. It introduces no external complex field.

For each sign, keep every diagonal \(H(A,A)\) and every paired product \(H(A,B)H(B,A)\). The two triangles share all these readings, including their names. This preserves quadrance and point-line spread for every pair. To detect orientation, traverse three edges in order
\[
 \Omega(A,B,C)=
 \frac{H(A,B)H(B,C)H(C,A)}{H(A,A)H(B,B)H(C,C)}.
\]
The [inequality argument](SignedPhaseGap.lean#L39) keeps this quantity distinct from its adjoint. The following fractions come from the [exact coordinate check](cycle_examples.py). They are independent illustrations of the relational argument.

| Reading | Original | Reflected |
|---|---:|---:|
| \(\Omega_+\) | \((16-4i)/25\) | \((16+4i)/25\) |
| \(\Omega_-\) | \((16+4i)/9\) | \((16-4i)/9\) |
| Compact cell from the second point to the third | \((52-47i)/64\) | \((52+47i)/64\) |
| Reciprocal cell from the second point to the third | \((3328-3008i)/4913\) | \((3328+3008i)/4913\) |

The [joint impossibility statement](SignedPhaseGap.lean#L90) quantifies over rules that get both tables of diagonal and paired products for a triangle and must return a correct oriented value for every legal representation. One common input would have to give two distinct output rows. The actual ordered cells contain more information. [Reflection](SignedSurface.lean#L36) transposes both tables and [changes an ordered entry](SignedSurface.lean#L51) on each face.

There is a reason for checking the cube separately. If distinct factors \(c,d\) have equal cubes, cancellation gives \(c^2+cd+d^2=0\), hence \((c+d)^2=cd\). For the skew edge, \(c=1+a,\ d=1+a^*,\ a+a^*=0\). The [ball estimate](SignedSkew.lean#L63) gives \(cd=1+aa^*<2\), while \((c+d)^2=4\). The collision is impossible here. Outside the bound it occurs for \(a^2=-3\) with \(a^*=-a\). This argument distinguishes the tables on the example. It gives no global inverse to cubing, no selection of the exponent and no uniqueness of the entire compact dual.

## How the two forms determine the axis

Write \(E=(1,0)\) with the second entry a plane vector. It has unit self-reading for both signs. More generally the [equal diagonal test](SignedAxis.lean#L83) identifies the entire leading axis
\[
 H_+(T,T)=H_-(T,T)\quad\Longleftrightarrow\quad T=(c,0)
 \quad\text{on rows}.
\]
Indeed, if \(T=(c,z)\), equality makes \(h(z,z)\) its own negative. The pointed cone and plane anisotropy give \(z=0\). When the common reading is \(1\), the scalar satisfies \(cc^*=1\). For any such \(T\), [multiplying two comparisons](SignedAxis.lean#L46) recovers the leading term \(ab^*\). The [reconstruction identity](SignedAxis.lean#L60) is
\[
 \boxed{H_-(A,B)=2H_+(A,T)H_+(T,B)-H_+(A,B).}
\]
The proof uses addition to express doubling. It also works on the null boundary of the negative form. The phase of \(T\) cancels. The two forms pick out a unit axis, with every unit representative of that axis giving the same formula. This calculation starts with the ordered homogeneous forms. The two-table reconstruction above supplies their arithmetic and plane pairing.

Suppose a relation preserves the ordered compact form and sends \(E\) to \(T\). Then [preserving the other form](SignedJoint.lean#L21) is equivalent to \(T\) staying on the leading axis. The [same criterion for reversal](SignedJoint.lean#L38) uses commutation of the two scalar factors. These implications only need the indicated image of \(E\). For an action on the whole homogeneous state, [mixed orientations are impossible](SignedJoint.lean#L57). A reversal conjugates the quarter-turn \(i\). Preserving the other form would give \(i=i^*\) when testing \(iE\) against \(E\). Here the nonreal quarter-turn comes from the earlier marked relation.

## What totality forces

[Coordinate conjugation](SignedMirror.lean#L68) is a relation on representatives, total and involutive up to row agreement. The [same operation](SignedMirror.lean#L101) reverses the arguments of both signed forms. It [preserves the ball](SignedSurface.lean#L28).

Fix either sign. Suppose every legal homogeneous input has an image and all ordered comparisons are preserved, or all are reversed. The conclusions are bijectivity on rows, additivity and [linear or conjugate-linear scaling](SignedRigidity.lean#L36). The argument no longer assumes surjectivity.

1. The three standard vectors have mutually orthogonal, nonnull images. By the [mixed determinant calculation](SignedComplement.lean#L70) a vector perpendicular to two of them has zero wedge with their pole. It is a multiple of this live pole. Orthogonality to the third forces this multiple to vanish. Thus three comparisons [separate all vectors](SignedFrame.lean#L47), including nonzero null vectors.
2. In the reversing case, compare a target with the three images. [Solve for an input](SignedFrame.lean#L102) from these readings using the sign and adjoint. Its image agrees with the target on all three tests. This gives [coverage](SignedCoverage.lean#L53) and [equality in both directions](SignedCoverage.lean#L70) on rows.
3. Allowing other names for an image row preserves the law. This lets the earlier [addition](SignedAntilinear.lean#L63) and [scaling](SignedAntilinear.lean#L84) arguments test every target. For a preserving action, composing with the mirror gives a reversal. Applying the two adjoints restores the original scalar.

Totality refers to every legal homogeneous input, including vectors outside either affine measurement domain. A relation with no inputs satisfies the comparison law vacuously. Duplicate names give the opposite caveat. An action can reach every row by always choosing one name and omitting its synonyms.

## What the two tables leave free

The common unit axis gives a metric normalization. An ordered three-vector volume also carries a phase. To separate those two quantities, write the three [matrix columns](SignedMatrix.lean#L20) as \(F,G,H\), let \(d=H\cdot(F\times G)\), and set \(V(A,B,Y)=Y\cdot(A\times B)\). These are bilinear contractions of scalar rows without an adjoint. The [cyclic identity](SignedCyclic.lean#L68) follows by exchanging two entries twice.

The [cofactor calculation](SignedCofactor.lean#L31) gives the columns \(G\times H,H\times F,F\times G\) of the action on alternating minors. Contracting against the original columns gives \(d\) on the diagonal and zero elsewhere. This proves [volume transport](SignedCofactor.lean#L111) with no nonsingularity restriction
\[
 V(gA,gB,gY)=d\,V(A,B,Y).
\]
The [test for exact equality of all volumes](SignedCofactor.lean#L124) reduces to \(d=1\) by evaluating one coordinate frame.

The matrix can itself be [recovered from three basis images](SignedRepresentation.lean#L102) of a total action preserving all ordered homogeneous comparisons for one sign. Each column comes from an image of a coordinate vector. Testing the resulting matrix against the image of an arbitrary input gives the original comparison by [contraction](SignedRepresentation.lean#L21). Coverage then identifies the matrix action with the original action on rows. A [reversing action](SignedUnitNorm.lean#L78) factors through the mirror followed by a preserving matrix.

For such a preserving matrix the [signed pole law](SignedUnitary.lean#L60) is
\[
 P_\varepsilon(gA,gB)=d^*\,gP_\varepsilon(A,B).
\]
Pairing the right side against \(gY\) puts the multiplier in the conjugate-linear slot. This gives precisely \(d\,V(A,B,Y)\). The comparison is available on every row by the frame argument. Computing the pole norm for the first two coordinate vectors forces [\(dd^*=1\)](SignedUnitNorm.lean#L31).

There is an [exact converse for the allowed phases](SignedPhases.lean#L45). Every recovered scalar \(d\) of unit norm occurs, even for actions preserving both signed forms, fixing \(E\), carrying the affine chart onto itself, preserving the open ball and leaving every ordered cell of both returned tables unchanged. The [diagonal action](SignedDiagonal.lean#L51)
\[
 (a,b,c)\ \longmapsto\ (a,b,dc)
\]
has determinant \(d\). In each pairing the last term gains the factor \(dd^*=1\). The [original cell witnesses](SignedPhases.lean#L23) carry over, including at zero. The [quarter-turn](SignedPhases.lean#L68) gives an internal nonreal example with \(d\ne1\). Thus the metric and the two ordered tables admit transformations changing oriented volume. Exact volume preservation is a stronger test. It is not imposed on the return datum.

## Recovering the point group from one table

Fix a valid face \(T\). Let \(R\) be a total relation on plane points. The [single-table test](SignedSingleAction.lean#L60) asks that whenever \(xRu\) and \(yRv\), there is a common output \(z\) with \(T(x,y,z)\) and \(T(u,v,z)\). The same table is tested everywhere. A constant choice of the reversed order \(T(v,u,z)\) gives the second test. No prescribed action on output names, choice of representatives, surjectivity, or linearity is required.

The main difficulty is to show that images of \(x\) and \(-x\) are opposite even though cubing loses phase information.

1. [Diagonal readings](SignedSingleColumn.lean#L23) fix squared norms on either face. Cubing is [injective on self-adjoint rows](SignedRealCubes.lean#L24). Two different self-adjoint bases with the same cube would have \(ab=(a+b)^2\), forcing \(a^2+b^2+(a+b)^2=0\). The reciprocal face uses the involution of the zero-extended inverse. At \(x=0\), anisotropy finishes the argument.
2. For \(a=h(x,x)\ne0\) the [normalized column](SignedSingleOpposite.lean#L23) is \(y=a^{-1}x\). Then \(h(x,y)=1\) and \(a h(y,y)=1\). On the direct face take an image \(p\) of \(y\). On the reciprocal face [take the opposite of an image of \(-y\)](SignedSingleColumn.lean#L53). In the latter case inverting the two readings gives the direct comparisons against \(p\) without assuming that the map already preserves opposites.
3. For an image \(u\) of \(x\), put \(c=h(u,p)\). The common reading gives \((1+c)^3=2^3\), hence [\(|1+c|^2=4\)](SignedRealCubes.lean#L77). Cauchy–Schwarz gives \(j=1-cc^*\ge0\). The [gap identity](SignedUnitSaturation.lean#L52)
   \[
   (1-c)(1-c)^*+2j=0
   \]
   forces \(c=1\). For any image \(v\) of \(-x\), the zero reading instead gives \(h(v,p)=-1\). The [equality case](SignedSingleOpposite.lean#L45) now gives \(u=ap=-v\) on rows.
4. Opposite rows and the involutive reciprocal [supply the missing face](SignedOneTable.lean#L46). Composing with the recovered mirror handles [reversed order](SignedOneTable.lean#L64). The two-table argument below now applies in either case.

### Inverses when a point has several names

Let \(I_T\) mean equality of incidence rows. The proof [recovers the same row equality](SignedPointGroup.lean#L22) from both faces despite their different incidences. The relation \(R\) may omit some names of its image points. Define
\[
 \widehat R(x,u)\ \Longleftrightarrow\ \exists v,\ R(x,v)\land I_T(v,u).
\]
The [completion criterion](SignedSingleAction.lean#L121) equates the single-table test with the existing table action laws for \(\widehat R\). The [uniqueness argument](SignedSingleAction.lean#L135) shows that every table action containing a total \(R\) agrees pointwise with \(\widehat R\). For each output, an image under \(R\) supplies its row, and the action includes every name of that row.

The [point group laws](SignedPointGroup.lean#L86) use relational composition and the converse relation as inverse. Both inverse composites of \(\widehat R\) equal \(I_T\) pointwise. For example, if each point has two names and a bijection of points always returns the first name, one inverse composite on the raw names omits the second names. Completing the relation restores both laws. The [two tests give the same point group](SignedPointGroup.lean#L31). This uniqueness concerns actions on a given valid face. Selection of that face from bare reproduction remains open.

## From symmetry to the second table

The [standalone formula](SignedLiteralDual.lean#L10) takes a single relation \(K(x,y,z)\). It imports only Lean's Init. A point can have several names. All the predicates inside the formula use logical connectives and quantification over names and relations, including relations on the entire type. This is a definition of a relation, with no claim of a terminating search algorithm. The [expansion](SignedDualExpansion.lean#L23) relates its local clauses to the named predicates for an arbitrary table. The rest of the argument assumes the input is a valid face.

### Locating the opposite point

For any \(x\), the [reflection](SignedGroupReflection.lean#L48) sends \(p+v\) to \(p-v\), where \(p\) is a multiple of \(x\) and \(h(v,x)=0\). If \(x=0\) the construction takes \(p=0\). The cross terms vanish in the pairing, and keeping both signs on the perpendicular components leaves their mutual pairing unchanged. The resulting relation meets the table action laws. Its fixed points are precisely the multiples of \(x\).

It follows that the [stabilizer of \(x\)](SignedGroupReflection.lean#L87) fixes \(y\) exactly when \(y\) is a scalar multiple of \(x\). Every central action therefore sends each point into its own line. If the unit goes to \(k\), compare \(x\), \(e\) and \(e+x\) for \(x\perp e\). The unit coordinate [forces the scalar on the sum](SignedCenter.lean#L35) to be \(k\), so the image of \(x\) is \(kx\). Splitting a general point into its unit and perpendicular components gives the [full centre](SignedCenter.lean#L109), the scalars \(k\) with \(kk^*=1\).

The earlier table selection test now has a [scalar characterization](SignedQuarter.lean#L23). Commutation with every table symmetry, return after four applications and a point moved by the square must all hold. They imply \((k^2)^2=1\) and exclude \(k^2=1\). The earlier arithmetic construction supplies a square root of the opposite unit. Splitting equal squares gives [exactly two actions](SignedQuarter.lean#L58) up to agreement at each pair of names. Their unit images are opposite, adjoint and inverse to each other. Their [common square](SignedQuarter.lean#L84) is the graph of negation. The readout can use that square without choosing an orientation.

The square fixes [exactly the zero row](SignedStabilizers.lean#L21). A single symmetry fixing \(x\) and sending \(y\) to its opposite [tests orthogonality](SignedStabilizers.lean#L31). In one direction \(h(y,x)\) must equal its negative. In the other direction the reflection supplies the witness. The [alignment test](SignedStabilizers.lean#L53) accounts for a convention in the earlier incidence construction, where zero is aligned with every point.

### Reading values from the table

The full group is the same on both faces. To go further the construction uses the actual entries. A constant row supplies a unit \(e\), and a zero output identifies a contact. A [pair of motions](SignedStabilizers.lean#L84) \(H,J\) must cover the points in both directions, preserve each line individually and take contacts to contacts when applied to the two inputs together. The [equivalence](SignedStabilizers.lean#L111) recovers the same pairs on both faces as in the earlier marked arithmetic.

For nonzero \(a\), start with \(H(e)=a\). The [three operations](SignedSymmetryDual.lean#L22) differ only in the remaining endpoint.

| Additional condition | Result |
|---|---|
| \(H(x)=y\) | \(y=ax\) |
| \(J(b)=e\) | \(b=a^*\) |
| \(H(b)=e\) | \(b=a^{-1}\) |

The zero clauses send zero to zero, including the extended inverse at a pole. To construct the dual at \(x,y\), take the common square at \(x\), read the table at that opposite point and \(y\), then take the extended inverse. [Either face yields its partner](SignedSymmetryDual.lean#L79). A [second application](SignedSymmetryDual.lean#L109) recovers every original entry.

The formula uses no preassigned arithmetic, coordinate system or field. The correctness proof uses the marked geometry to construct reflections, prove rigidity, and establish existence of the central turns. The argument below tests whether double return alone selects the response, even when the contacts already carry the geometry. The two turns give no identification with a particular complete scalar field.

## What double return leaves open

Let \(D\) denote the standalone dual operation and \(K,L\) a valid ordered pair. The [counterexample](SignedReport.lean#L587) uses the constructed witness already available in the project. Its [general construction](SignedConverse.lean#L39) works from any such pair. It concerns the full ordered readings. The example preserves the two different incidence relations, each of which already satisfies the binary return condition.

Recover opposite quarter turns \(i,j=-i\) and let \(B\) contain all names for those two rows. Change the compact face at just those outputs by the [rule](SignedReorder.lean#L24)

\[
 U(x,y,z)\ \longleftrightarrow\
 (z\in B\ \wedge\ K(y,x,z))\ \vee\
 (z\notin B\ \wedge\ K(x,y,z)).
\]

The [two rows](SignedTurnLabels.lean#L23) are exchanged by the adjoint and by reciprocal. The first fact ensures every cell still gives exactly one output row, with all its names. Two positions share an output in \(U\) exactly when they share one in \(K\). The second fact makes the [dual calculation](SignedReorderReturn.lean#L100) apply the same reversal to the partner. The proof applies \(D\) again to that actual output, giving \(D(D(U))=U\) entry by entry.

The [preserved tests](SignedReorder.lean#L37) include constant rows, contacts, point actions, central turns, the common square, paired motions and every diagonal reading. Every self-adjoint output stays fixed. The [diagonal rule](SignedSurvivingTests.lean#L47) fixes each altered table. The proof [excludes both full readout directions](SignedSurvivingTests.lean#L73) on every marked presentation of its contacts. This is why the fixed point theorem above specifies its domain.

On the scalar part of the unit column put \(F(a)=K(a-1,1)=a^3\), using scalar notation for row operations. At \(a=i\), the output changes from \(-i\) to \(i\). At \(a=2i\), it remains \(-8i\), whereas transposing the entire table would give \(8i\). The altered response therefore fails even the product test at \(2\) and \(i\).

### How one quarter turn detects the error

The [column criterion](SignedColumnCriterion.lean#L135) concerns a candidate with the same tests as \(K\) and the same [pattern of equal outputs](SignedColumnCriterion.lean#L44), including one complete row at every cell. Validity in this class is equivalent to agreement on the scalar part of the unit column. Indeed, the position \((x,y)\) shares its output with \((h(x,y),1)\), where \(h\) is the recovered pairing.

Suppose also that each candidate output on this column comes from one of the two input orders. Write \(G(a)=U(a-1,1)\). The [sharper criterion](SignedTurnColumn.lean#L83) reduces agreement on this column to a single equation for all scalar \(a\)

\[
 G(ia)=-i\,G(a).
\]

The [product of cubes](SignedTurnColumn.lean#L28) supplies the equation for \(F\). If \(G(a)=F(a)^*\), the equation demands \(-iF(a)^*\) at \(ia\). The two available readings there are \(-iF(a)\) and \(iF(a)^*\). The first forces the two initial readings to coincide. The second forces a zero reading since the turns are distinct. In both cases the [initial choice](SignedTurnColumn.lean#L48) equals \(F(a)\).

The turn law is a conclusion for the valid compact face and a diagnostic for the candidate. It has not been assumed of the primitive datum. This argument leaves open other changes of values and the origin of the full response requirement. It uses neither a classification of symmetric spaces nor an identification of the scalar rows with a complete field.

## Rebuilding from lengths and contact cuts

There is a stronger candidate operation than applying the dual twice. Let \(B(T)\) denote [reconstruction](SignedRebuild.lean#L24) from the contacts of \(T\) and its unit names. A unit name is an output common to every position of some constant row. Reconstruction requires a unit name \(e\), agreement of all such names on the contact rows, and the existing marked contact geometry at \(e\). These tests are part of the operation. It reads no further entries from \(T\). The unit loop decides which face to return.

| Result | Scope |
|---|---|
| [Idempotence](SignedRebuild.lean#L94) | \(B(B(T))=B(T)\) for every ternary predicate. |
| [Fixed points](SignedRebuild.lean#L108) | \(T\) is a valid face exactly when it has an entry and \(B(T)=T\). The [empty predicate](SignedRebuild.lean#L122) is fixed too. |
| [Reconstruction](SignedRebuild.lean#L61) | With the same contacts and unit names as a valid face, even a predicate with missing or multiple outputs is sent to that face. |
| [Uniqueness](SignedRebuildInput.lean#L25) | Two fixed predicates on the same type agree at every entry if they have the same contacts and share one unit name. |
| [Existence](SignedRebuildInput.lean#L43) | At a prescribed contact relation and unit name, existence of the unique fixed table is equivalent to the marked geometry there. |
| [Original input](SignedRebuildInput.lean#L72) | With the unit bound, existence of a nonempty fixed table with the given contacts is equivalent to the binary return condition. |

One reconstructed entry exhibits a marked presentation. The two faces computed there give a solution. Any other eligible unit represents the same row. Rebase the solution at that unit, then use uniqueness at a fixed mark and the unit loop to select the same face. This proves [validity whenever an entry exists](SignedRebuild.lean#L76) without deciding whether an arbitrary predicate is empty. Conversely, a valid face already supplies the constant rows, the geometry and the selected reading.

### Two real measurements

Write \(A=(1,x)\), \(C=(1,y)\) and \(D(A)=H_+(A,A)\). The [diagonal evaluation](SignedContrasts.lean#L25) uses

\[
 P(A,C)=D(A+C)-D(A)-D(C),\qquad t=P(A,C),\qquad s=P(iA,C).
\]

Here \(i\) is either recovered quarter turn. The proof uses \(q=H_+(A,C)\) to show that \(t=q+q^*\) and \(s=iq+(iq)^*\). Only diagonal evaluations of the homogeneous form appear in the definition of \(P\). In particular, the two lengths of the sums are essential. The list of old diagonal entries \(T(x,x)\) alone does not give these data.

The [squared norm calculation](SignedTraceNorm.lean#L62) recovers \(N=qq^*\) from \(4N=t^2+s^2\). The [projective measurement](SignedDiagonalRead.lean#L23) is then given by spread \(N/(D(A)D(C))\) and quadrance equal to its unit complement. The affine compact denominator is nonzero even when \(N=0\).

### A recurrence driven by strict cuts

Start with all names. Each [cut](../../work-intrinsic-return-row-area/RowDepth.lean#L41) intersects the remaining set with a contact row and must remove at least one name. For each \(T\) in \(t,s\) the [recurrence](SignedTraceRun.lean#L28) starts at \(u_0=2,\ u_1=T\) and advances once per strict cut according to

\[
 u_{k+2}+N u_k=T u_{k+1}.
\]

The [stopping test](../../work-intrinsic-return-row-area/RowDepth.lean#L58) asks whether any branch can attain the next count. A branch that runs out of names early does not determine the answer. The preceding development [realizes three cuts](../../work-intrinsic-return-row-area/RowDepth.lean#L105) and [excludes four](../../work-intrinsic-return-row-area/RowDepth.lean#L90). There is no chosen exponent in the recurrence.

For the first run, distributivity and the adjoint give the [invariant](SignedTraceRun.lean#L40) \(u_k=q^k+(q^*)^k\). The other run replaces \(q\) by \(iq\), which has the same squared norm. All intermediate outputs are [self-adjoint](SignedLengthReturn.lean#L54). At the terminal depth the two outputs are the traces of \(q^3\) and \(-i q^3\). A scalar and its multiple by a non-self-adjoint turn are [separated by these two traces](SignedTrace.lean#L49). This includes zero and uses no division by \(q\).

The [result](SignedLengthReturn.lean#L27) holds for either turn, even when its name is chosen independently at each position. The compact reading determines the partner by the standalone dual. The [recorded solution](SignedReport.lean#L608) starts at a marked relation and the [closed example](SignedReport.lean#L618) uses the earlier constructed witness. Neither construction takes a candidate table as an argument.

**What remains open.** This gives an equivalent readout for the full solution. The recurrence is derived below in the presence of the marked geometry and the calibrated response. The fixed-point comparison above keeps the type, contacts and a unit name fixed. It does not identify all possible carriers or prove that the primitive datum forces those inputs. The empty table illustrates why the occupancy clause must be stated.

## Reading the response from displacements

Fix a marked contact geometry and a response \(Z\) satisfying the four existing tests. Start at any \(v\) in contact with \(y\). [Apply \(Z_{xy}\) once for each strict cut](SignedFeedback.lean#L31), writing \(u\) for the point reached at the greatest attainable depth. To test an input \(a\) against an output \(b\), ask for the [same increment](SignedFeedback.lean#L26) in two experiments

\[
 Z_{ay}(u)-u=Z_{by}(v)-v.
\]

The [observation](SignedFeedback.lean#L41) uses the intrinsic sum to express this equality. A blank \(y\) has no initial contact, so its rule is the identity on rows. The [two directions](SignedFeedbackChannel.lean#L29) use the unit as input or as output. The latter uses the opposite point and keeps the earlier convention for zero.

On rows the tests give \(Z_{xy}(v)=v+r\,h(v,y)x\). Put \(q=1+r\,h(x,y)\). After \(d\) steps the evaluation against \(y\) is \(h(v,y)q^d\). The experiment compares \(r h(v,y)q^d a\) with \(r h(v,y)b\). The initial contact makes \(h(v,y)\) nonzero. For \(r\ne0\) the [cancellation](SignedFeedbackRatio.lean#L45) leaves \(b=q^d a\) even if \(q=0\). At the terminal depth this agrees with the earlier [area calculation](SignedFeedbackChannel.lean#L37) for arbitrary input and output points.

At \(r=0\) the unit is a possible output everywhere. This gives [universal contact](SignedFeedbackChannel.lean#L70), contradicting the blank row when the output is required to reproduce its own contacts. The [calibration argument](SignedFeedbackReturn.lean#L26) then recovers \(r=1\). Thus the [one-table test](SignedFeedbackChannel.lean#L97) uses only its own marked contacts, the four tests and the full displacement observation. The [input equivalence](SignedFeedbackChannel.lean#L107) binds the table existentially.

### Why the trace recurrence appears

Compare an arbitrary point to a fixed contact before and after [one response](SignedSignal.lean#L27). The [measurement on the unit](SignedSignalTrace.lean#L25) gives a multiplier \(q\) for every scalar input. An optional turn multiplies the reading after each response, replacing \(q\) by \(iq\). For either choice, let \(u,v,w\) be the traces of three successive scalar labels. Expanding the products and their adjoints gives

\[
 (q q^*)u+w=(q+q^*)v .
\]

This [two-step identity](SignedSignalTrace.lean#L46) does not require a cut count. When the steps are tied to cuts, the [trace comparison](SignedSignalTrace.lean#L79) works at each attainable depth with the same residual set. The [terminal comparison](SignedSignalTrace.lean#L97) follows. On each face the [combined statement](SignedFeedbackReturn.lean#L57) uses one response at the recovered unit throughout.

**Scope.** The recurrence follows from the response under the marked geometry. The displacement observation still couples each strict cut to one response and selects the greatest attainable depth. The earlier observation using area supplies an equivalent condition in this setting. Neither argument derives the marked geometry or this coupling from bare double return.

### Two simultaneous checks on the scalar column

For a shifted input \(a\) on the unit column write \(G(a)=U(a-1,1)\). The [joint criterion](SignedColumnJoint.lean#L68) compares \(U\) with a valid compact table \(K\) in the same marked geometry. Every position must return a full output row and the two tables must agree on which positions have equal outputs. Under these restrictions equality at every ordered position is equivalent to the conjunction of

* \(G(ia)=-iG(a)\) on the shifted column.
* The [trace of \(G(a)\)](SignedColumnJoint.lean#L26) equals the terminal trace obtained from \(a+a^*\) and \(aa^*\).

At inputs \(a\) and \(ia\), the trace test then gives agreement of the traces both before and after multiplication by \(-i\). These [two readings separate the output rows](SignedColumnJoint.lean#L49). The common partition carries column agreement to the entire table. This removes the earlier restriction to choosing one of the two input orders. The reference partition and the trace test still have mathematical content.

For example, compare the three proposed scalar readings at \(a=1+i\).

| Reading | Value | Trace | Quarter-turn law for all inputs |
|---|---|---|---|
| \(a^3\) | \(-2+2i\) | \(-4\) | Yes |
| \(\bar a^3\) | \(-2-2i\) | \(-4\) | No |
| \(a\bar a^2\) | \(2-2i\) | \(4\) | Yes |

The last polynomial preserves products, adjoints and the squared norm of the cubic. It agrees on real inputs. Its disagreement at \(1+i\) illustrates why the two requirements have to be tested together. The finite comparisons below make no claim that its output partition is the same over every field.

## Recovering the pairing from contact exchanges

The new comparison starts at a binary relation \(Q\). For a second binary predicate \(R\), [the exchange test](SignedTransport.lean#L22) asks whether

\[
 R(Z_{ab}x,y)\ \longleftrightarrow\ R(x,Z_{ba}y)
\]

holds for every family \(Z\) satisfying the earlier [four contact tests](../../work-intrinsic-return-row-area/RowProbe.lean#L44) at every blank name. The expression quantifies over every choice of images when a response has several names. Write \(\mathcal I(Q)\) for the family of predicates passing this test. The definition requires no mark, table, scalar, sum or selected response. A contact relation with a blank name passes its own test.

Under the marked geometry the proof gives two descriptions of this family.

* Two ordered positions agree on **all** predicates in \(\mathcal I(Q)\) exactly when they have the [same pairing row](SignedTransport.lean#L101).
* For a solution with faces \(K,L\), the [three families](SignedColumnReturn.lean#L74) \(\mathcal I(Q)\), \(\mathcal I(\operatorname{Links}K)\) and \(\mathcal I(\operatorname{Links}L)\) coincide. The two contact relations themselves differ at the unit loop.

This gives a common relational object before choosing names for the pairing values. Once a unit \(e\) has been recovered, compare \((x,y)\) to \((a,e)\) for \(a\) along the unit axis. The resulting [label](SignedTransport.lean#L113) is \(h(x,y)=a\) up to row agreement. On the scalar axis, swapping the two arguments gives the adjoint. Pairing \(a\) with \(b^*\) gives the product \(ab\). The [action on an arbitrary point](SignedTransportLabel.lean#L21) tests against every direction. The earlier intrinsic addition remains available. These identities use neither cubic output as input to the label test.

### Why two exchanges suffice

Every predicate \(h(x,y)=a\) passes the [exchange test](SignedTransport.lean#L31). Conversely take any \(R\) that passes. In the proof use the available response \(Z_{ab}x=x+h(x,b)a\). Put \(b=y-e\). Then \(Z_{be}e=y\), so \(R(x,y)\) agrees with \(R(u,e)\) for \(u=Z_{eb}x\). For a transverse unit \(f\), the map \(Z_{-f,f}\) projects \(u\) onto the unit axis, and the adjoint fixes \(e\). This gives

\[
 R(x,y)\ \longleftrightarrow\ R(u,e)\
 \longleftrightarrow\ R(h(x,y)e,e).
\]

The [projection](SignedTransport.lean#L53) admits every name in the required row. This [reduction](SignedTransport.lean#L75) uses no division and works at zero. The projected point in the display is represented by its scalar name in Lean.

### Rebuilding the response and recovering its tests

The [rebuilt response](SignedLabelMove.lean#L22) takes \(Q,e\) as parameters. Use the label of \((v,y)\) for \(a\). Solve for \(b\) by requiring that for every direction \(t\), the label of \((b,t)\) is the product of \(a\) and the label of \((x,t)\). This uses the adjoint and product readings above. The intrinsic sum of \(v\) and \(b\) is the output \(u\). In coordinates this gives exactly \(v+h(v,y)x\).

Denote this response by \(Z_Q\). In the marked geometry, the proof gives

\[
 R\in\mathcal I(Q)
 \quad\Longleftrightarrow\quad
 \forall a,b,x,y,\quad R((Z_Q)_{ab}x,y)\ \longleftrightarrow\
 R(x,(Z_Q)_{ba}y).
\]

The forward direction uses [admission of the rebuilt response](SignedLabelMove.lean#L37). The reverse direction uses only the two exchanges above, both of which belong to this single family. Thus [all the original tests return](SignedLabelMove.lean#L56), and reading labels from them again leaves the labels unchanged. An alternative response is [admitted](SignedLabelMove.lean#L47) exactly when it is total and uses only outputs of \(Z_Q\). This allows different choices of names within the same row.

[Both contact relations rebuild the same graph](SignedLabelMove.lean#L104), including the output names. The [two-table equation](SignedLabelMove.lean#L71) and the [one-table displacement equation](SignedLabelMove.lean#L86) consequently require no independently supplied response or proof of admission. The definition of \(\mathcal I(Q)\) still quantifies over families satisfying the four contact tests. This is a recovery result at a marked geometry. It does not establish the geometry from its own conclusions.

### What reversibility changes

The projection is singular. Restrict exchange to responses for which each side reaches every name. The adjoint relation then implies [bijections on rows](SignedReversible.lean#L31). In a simultaneous transformation of an ordered position, the first argument moves by the response and the second by the inverse of its adjoint. They need not undergo the same point motion.

At \(a=h(x,y)\ne0\), the [first reversible exchange](SignedReversible.lean#L100) uses a direction \(k\) with \(h(e,k)=1\) and \(h(y,k)\ne0\). Use \(k=e\) when possible and \(k=e+y\) when \(y\) is perpendicular to \(e\). In that case anisotropy gives \(h(y,k)=h(y,y)\ne0\). The new position is \((u,e)\) where \(u=Z_{k,y-e}x\). For the [second exchange](SignedReversible.lean#L78), put \(d=(ae-u)/a\). Then \(Z_{de}u=ae\) and \(Z_{ed}e=e\). Both exchanges have [preimages in both directions](SignedReversible.lean#L43).

The [zero case](SignedReversibleZero.lean#L37) is different. Every such reversible exchange preserves whether the first argument is blank. It cannot connect \((e,0)\) to \((0,e)\). Both have pairing zero. To recognize this entire level from contacts, test whether \(y\) is blank or \(x\) contacts no point on the radial line of \(y\). The [exact equivalence](SignedReversibleZero.lean#L55) says that full exchange amounts to reversible exchange together with constancy on this level. This is a distinction between two positions in one nonempty geometry. It has no bearing on whether an empty universe can be excluded.

### Selection without a reference table

The [candidate test](SignedColumnRule.lean#L23) replaces comparison with the output partition of a known compact table. In a marked presentation it has four clauses.

1. For each output name \(z\), the predicate \(U(x,y,z)\) belongs to \(\mathcal I(Q)\).
2. At each scalar position \((a,e)\), there is at least one output together with all names in its row.
3. The trace of each scalar output agrees with the terminal trace of the shifted input.
4. One unit quarter turn obeys the column law at every shifted input.

The [selection argument](SignedColumnRule.lean#L67) uses the last three clauses to force exactly one output row at every scalar position. The first clause transports those rows to the rest of the table. In particular, neither totality away from the scalar column nor uniqueness of any output row is assumed.

There are formulations for [two proposed tables](SignedColumnReturn.lean#L22), for [one table on its own contacts](SignedColumnReturn.lean#L37) and for the [original binary input](SignedColumnReturn.lean#L59). For a proposed partner the test checks the compact rule on its dual and requires the return to recover the proposed partner itself.

**Remaining scope.** The theorems still use the marked geometry. Their right sides do not require a prior valid table. The terminal trace rule still couples each strict cut to one step. The exchange argument recovers the pairing and its equality pattern. It cannot on its own decide which function of that pairing the returned table must record.

## Recovering the cubic from a chart translation

The [chart formulation](SignedChartReturn.lean#L68) uses the same marked contact geometry as the preceding criteria. Its observation rule compares ordered pairs of translated directions once. There is no power, iteration count or instruction to take a step at each cut in this formulation.

### Why the level occurs

Fix a sign \(\varepsilon\), an input \(A=(1,x)\), a center \(C=(1,y)\), and the origin \(O=(1,0)\). Write \(\ell(W)=H_\varepsilon(W,C)\). The hyperplane at infinity for this chart is \(\ker\ell\), and \(\ell(O)=1\). A plane displacement \(v\) has a lift \(U=(-\varepsilon h(v,y),v)\) in that hyperplane.

We ask for a translation with increment \(D(O)=U\). Adding any vector at infinity to the input leaves the increment alone. Changing a homogeneous representative by a scalar scales the increment by that same scalar. These are consequences of a linear translation fixing every vector at infinity and sending \(O\) to \(O+U\). The [definition](SignedChartChange.lean#L26) intersects all relations closed under those two rules and containing the given seed. It supplies no operator or level formula.

Every \(W\) [splits](SignedChartChange.lean#L58) as \(\ell(W)O+W_\infty\) with \(\ell(W_\infty)=0\). Applying the rules once each forces
\[
 D(W)=\ell(W)U.
\]
Conversely this expression satisfies the rules, giving the [exact graph](SignedChartChange.lean#L73). The homogeneous map \(T=I+D\) is reversible. Since \(\ell(U)=0\), \(D(TW)=D(W)\). The [preimage construction](SignedChartChange.lean#L136) subtracts the increment at the target.

### What remains after removing the input line

Write \(D(A)=(b,z)\). Its [class modulo the input line](SignedChartAction.lean#L22) is represented by \((0,z-bx)\). Thus, writing \(q=1+\varepsilon h(x,y)\), the [induced action](SignedChartAction.lean#L74) is
\[
 B(v)=q\big(v+\varepsilon h(v,y)x\big).
\]
The seed projection gives the expression in parentheses. The factor \(q\) comes from evaluating the homogeneous translation at \(A\). For \(q=0\) the full translation fixes \(A\) and the [induced action vanishes](SignedChartAction.lean#L106). There is no division by \(q\) or claim that \(A\) is a finite point of this chart.

The ordered comparison now measures the area change of \(B\) on the plane. The rank-one update in parentheses has determinant \(1+\varepsilon h(x,y)=q\). Scaling its two output columns contributes \(q^2\). Hence the forward reading is \(q^3\), with the reciprocal extended by zero for the other face. The Lean proof [compares the actions](SignedChartReturn.lean#L23) with the earlier area proof. It reuses that proof for the final comparison.

At the compact unit pair and the opposite partner pair the level is \(2\). Within the existing family of powers indexed by contact cuts, [matching the two readings](SignedChartReturn.lean#L83) forces each count to be terminal, even when the counts are independent. This is a consequence of the chart reading. The test at those two pairs alone does not determine an arbitrary function of the pairing.

**Scope.** These translations change the chart coordinates. They need not preserve the signed Hermitian form and are distinct from symmetries of the whole table. The construction uses an exact linear lift with a specified displacement at the origin. Preserving the rays at infinity alone does not fix that lift. Deriving this normalization, the choice of ordered comparison and the marked geometry from bare return remains open. This argument makes no classification of candidate fields.

## Recovering the comparison from contact symmetries

In the preceding construction \(B\) acts on the recovered plane. How should the state compare a pair of images with the original points? The new [return criterion](SignedMotionReturn.lean#L56) tests contacts with a perpendicular image of the second point. It uses only the original contact predicate \(Q\) in the comparison. It quantifies over symmetries of \(Q\) and supplies none as additional data.

For a perpendicular motion \(J\), the [row test](SignedMotionReturn.lean#L22) for a candidate output \(b\) at \(a\) is
\[
   Q(b,Jk)\quad\Longleftrightarrow\quad Q(Ba,J(Bk))
   \qquad\text{for every }k.
\]
Maps in these formulas stand for relations. The test includes **every** choice of related names for each image. On the compact side take \(a=e\). On the partner side solve the reverse problem with \(b=e\), retaining the blank value when the forward unit reading is blank.

### Why this measures the ordered area

Consider [binary predicates](SignedFrameData.lean#L47) \(S\) with three properties.

1. For each fixed second argument, the first-argument slice of \(S\) is an existing contact row of \(Q\).
2. For each fixed first argument, the second-argument slice is also an existing contact row of \(Q\).
3. \(S(x,y)\) is false on every aligned pair.

For a fixed \(y\), the first slice has the form \(Q(x,t)\). The exclusion of pairs on the same radial line means that no point of the line of \(y\) contacts \(t\) when the slice is live. Sliding \(x\) along \(y\) therefore leaves this test unchanged. The other slice gives the second shear. The [argument](SignedSections.lean#L32) obtains both invariances from the contacts.

Write \(\omega(x,y)\) for the oriented area in a marked frame. The [classification](SignedSectionFamily.lean#L88) says that these are precisely the predicates
\[
    S(x,y)\quad\Longleftrightarrow\quad Q(\omega(x,y),t)
\]
for scalar rows \(t\), including the blank row. To see why there are enough predicates, put \(y=(c,d)\). The [representing direction](SignedSectionFamily.lean#L23) \(j=(d^*,-c^*)\) gives \(h(x,j)=\omega(x,y)\). The direction for the other slice has the opposite sign. Scaling these directions gives contact slices for every \(t\).

Consequently, agreement on all these predicates [recovers the previous ordered comparison](SignedSectionFamily.lean#L111) at a single position. For an entire row, [one nonempty predicate suffices](SignedSectionReturn.lean#L35) whenever the change is total and a returning row exists. A nonzero scalar test can be rescaled by varying the second point. Thus its row distinguishes all distinct point rows. The proof [supplies the returning row](SignedSectionReturn.lean#L54) for both chart actions using the earlier geometric calculation. Existence for an arbitrary change is not asserted.

### Which symmetry supplies the test

A [perpendicular motion](SignedFrameData.lean#L21) relates every point in both directions, preserves \(Q\), and takes \(x\) to a direction having no contacts along the radial line of \(x\). The [existence construction](SignedPerpMotion.lean#L66) uses \(J(c,d)=(d^*,-c^*)\). For any such motion, \(S(x,y)=Q(x,Jy)\) is a [nonempty predicate of the required kind](SignedMotionSections.lean#L25). All choices give the same returned rows.

The symmetry also has an independent description in terms of **either returned table alone**. Look for a relation covering the names in both directions which reverses the order of every comparison and whose square is the half turn recovered from the center of that table's point group. The [test](SignedReversingTurn.lean#L25) asks for a common output at each reversed position. The [equivalence](SignedReversingTurn.lean#L86) recovers precisely the perpendicular motions for a valid table.

The two restrictions work together. Reversal forces \(h(Jy,Jx)=h(x,y)\) by the earlier recovery of the pairing from a single table. Set \(y=Jx\). The square condition gives \(J^2x=-x\), so \(h(x,Jx)=h(-x,Jx)=-h(x,Jx)\). The recovered scalar laws [exclude a nonzero value](SignedReversingTurn.lean#L32). Conversely, the contact and perpendicularity conditions give [reversal, conjugate scaling and the square law](SignedMotionSections.lean#L44).

Let \(I\) be either central quarter turn. Then
\[
 I^2=J^2=-1,\qquad JI=-IJ,\qquad h(x,Jy)=-h(y,Jx).
\]
The [anticommutation](SignedReversingTurn.lean#L118) follows because \(J\) conjugates scalars and the scalar of \(I\) is skew-adjoint. The [skew identity](SignedReversingTurn.lean#L134) concerns the bilinear pairing with \(J\) in its second slot. The motion \(J\) is conjugate-linear. Neither sign of \(I\) is preferred by this calculation.

**Scope.** The marks and the homogeneous chart construction are still used. Matching a complete row after changing both inputs is still a rule of the presentation. The proof recovers the previous ordered comparison from contact tests and recovers the testing motions from either valid output table. This does not prove that preserving the old relationships alone forces that return rule. In particular the table characterization uses validity of the returned tables. The construction starting at a marked \(Q\) establishes existence of a motion independently of that characterization.

## Recovering the separating pair and the paths

The [proposed input](SignedFrameData.lean#L41) uses a symmetric contact relation \(Q\), a blank row \(o\), a proposed mark \(e\), a transverse point \(f\), a perpendicular symmetry \(R\) taking \(f\) to \(e\), and one slide \(N\) taking \(o\) to \(e\). A slide preserves equality of readings along each live direction in both directions. Each point and its image also have the same readings along \(f\). Relations may have several representatives. The formulas below use function notation for readability and identify points only up to equality of their entire contact rows.

The following requirements remain explicit.

* The mark passes \(Q(e,e)\) or there is an \(n\) with \(N(n)=o\) and \(Q(n,e)\).
* Each point has a contact on the transverse line or belongs to the line of \(e\).
* Each point contacting \(e\) can be taken onto its line by a symmetry of \(Q\).
* Any class of points containing \(e\) and stable under the following two ways of crossing a pair covers the nonblank axis. For each axial point the [closure test](SignedFrameData.lean#L27) supplies either a proof that its row is blank or membership in the class. This disjunction matters in the constructive proof.

For paired motions \(H,G\), each leg is total, onto and preserves direction membership. The contact test is \(Q(x,y)\leftrightarrow Q(Hx,Gy)\). A class containing \(x\) is closed under the crossings if it contains \(y\) in either diagram
\[
 x \xrightarrow{H} z \xrightarrow{G} y
 \qquad\text{or}\qquad
 x \xrightarrow{H} z \xleftarrow{G} y.
\]
There is no choice of word, number of steps or square root in this condition. It quantifies over predicates on the points. This is an additional requirement on the relation.

**How a repeated motion is recovered.** The [first application](SignedCrossing.lean#L21) takes the class of endpoints of arbitrary paired motions from \(e\). This suffices for the faithfulness and commutation argument below. After commutation, the forward crossing acts by the same motion in both slots. The backward crossing acts by a motion in one slot and its inverse in the other.

The [second application](SignedCrossFactor.lean#L21) takes endpoints of products \(D A\), where \(D\) acts on both slots and \(A\) has inverse partner. This class is closed under the two crossings. A factorization of \(He\) then gives \(H=DA\) and \(G=DA^{-1}\) on all rows. Consequently
\[
  GH=D^2,\qquad G^{-1}H=A^2.
\]
The [third application](SignedCrossRoots.lean#L36) takes endpoints of repeated identical motions. The two identities and commutation make this class closed too. Enlarging a motion to include all names of an output row gives the prescribed endpoint literally.

Conversely, given \(e\xrightarrow{H}i\xrightarrow{H}a\), choose \(b\) with \(Gb=i\). The backward crossing reaches \(b\) and the forward crossing using the swapped pair reaches \(a\). The [equivalence](SignedCrossRoots.lean#L84) uses the slide, the perpendicular motion, a blank row, a live mark and an outside direction in the negative sense. It removes the explicit square witness from the input and preserves its mathematical strength under those conditions.

**Why the two ends of a slide matter.** Write \(N(n)=o\). The [slide calculation](SignedSlideBalance.lean#L45) gives
\[
  Q(He,Ry)\ \longleftrightarrow\ Q(Hy,Rn).
\]
Taking the identity motion at \(Hy\) gives \(Q(He,Ry)\leftrightarrow Q(e,RHy)\). Agreement at the mark for paired motions then [extends this equality](SignedPencilPaths.lean#L29) to every \(x\) in place of \(e\). Moving a composite across the comparison in one step and moving the factors separately gives the two orders of composition. They [agree on every row](SignedPencilPaths.lean#L55). After including equivalent output names, [one fixed motion](SignedPencilPaths.lean#L77) closes the paths for all destinations.

**Why a separating pair appears.** The [root argument](SignedRootCorner.lean#L99) first puts \(R^2e\) on the line of \(e\). Choose \(H,G\) with \(H^2e=R^2e\). If \(He\) and \(G^{-1}e\) have the same row, [the comparison law](SignedRootRead.lean#L22) makes \(H\) commute with \(R\). Now take \(x=N(Hf)\). The two perpendicular readings [force](SignedRootCorner.lean#L52) \(Rx\) and \(Hx\) to have the same row. Since \(H\) preserves lines, \(x\) cannot contact anything on its own line. But \(x\) has the same axial readings as \(e\). Its axial contact and the local symmetry requirement [give just such a contact](SignedRootRead.lean#L59). Hence the two rows at the mark must differ. This is the separating pair formerly requested in the grid.

**What fixes the scale.** The identity case of the slide calculation identifies the [incoming row](SignedSlideBalance.lean#L91) with a preimage of \(f\) under \(R\). In any recovered chart \(R^2\) acts by negation, so \(n\) represents \(-e\). The [two contact alternatives](SignedFrameInput.lean#L50) are precisely the earlier unit test. They leave open which unit point represents the mark. A mere axial contact would allow a rescaled reference.

The [forward construction](SignedFrameShift.lean#L120) rebuilds the old shift and its path grid before invoking a recovered chart. The nine local modules for this direction import earlier results through `InterLive`. A source check keeps this part separate from the later construction of \(R\). In the [converse](SignedFrameInput.lean#L67) the old marked development supplies both \(R\) and the slide. The [equivalence on \(Q\)](SignedFrameInput.lean#L89) and [equivalence at the same \(e\)](SignedFrameInput.lean#L100) passed standalone replay. The [recorded geometry](SignedReport.lean#L500) includes existence of a frame at the recovered mark and origin. Auxiliary witnesses can change.

The [geometric frame](SignedFrameData.lean#L34) alone does not force closure in the examples below. Deriving the joint conditions from preservation of the whole relation remains open. Recording a proposition in the returned tables uses the earlier recording theorem. The kernel replay checks the proofs, including the recording step.

## Two targets with a shared corner

The [equivalence](SignedAltReport.lean#L103) asks for three conditions on a symmetric contact relation \(Q\). Their joint conclusion is the existence of \(i,K,L\) satisfying `rax_solution Q i K L`. It is still necessary to derive the conditions together from primitive reproduction.

1. **Reference geometry.** A blank \(o\) and two distinct directions \(e,f\) are available. A symmetry of \(Q\) sends \(f\) to \(e\), and \(e\) misses the entire ray of \(f\). Every point either touches this ray or lies on the ray of \(e\). Every point touching \(e\) can be moved onto the ray of \(e\) by a contact symmetry. Perpendicularity is required at just the displayed pair. The [reorientation argument](SignedColAxes.lean#L50) constructs a new reference symmetry for each live point.
2. **Movement.** At each point \(x\) a symmetry of the collinearity triples sends it to a \(y\) for which some \(z\) lies outside their line. The [triple test](#from-the-symmetry-of-triples-to-translations) is unchanged.
3. **Simultaneous placement.** Use the [six placements](SignedAltRectangle.lean#L23) below for every two live targets on the reference ray. For any two targets the formal statement requires evidence that one is blank or witnesses to all six placements. The explicit blank alternatives matter in constructive logic.

Write \(x\xrightarrow{v}y\) when some pair of forward motions sends \(x\) to \(y\) in the first slot and \(v\) to \(e\) in the second. A label names the **second input**, with the same second output \(e\) throughout. Ask for

\[
\begin{array}{lll}
e\xrightarrow{v}u,& u\xrightarrow{v}a,&p\xrightarrow{v}t,\\
e\xrightarrow{q}p,& p\xrightarrow{q}b,&u\xrightarrow{q}t.
\end{array}
\]

The two rightmost entries are the new restriction. All six arrows may initially be witnessed by different pairs. Setting \(a=b\) gives the earlier shared-column test and hence ordinary access to the axis. The requirement on two different targets goes further.

**Why the common endpoint matters.** Agreement at the partner column identifies the first actions on rows. Enlarge the allowed output names within those rows. [Three placements at a time](SignedAltRectangle.lean#L38) then give two actions \(U,V\) satisfying
\[
U^2e=a,\qquad V^2e=b,\qquad UV e=VU e=t.
\]
Agreement at \(e\) determines a paired action on all rows. Thus \(UV\) and \(VU\) agree everywhere. Moving one factor twice shows that \(U^2\) and \(V^2\) also commute. Since their endpoints were arbitrary, [all paired first actions commute on rows](SignedAltRectangle.lean#L105). These equalities use contact rows and allow multiple names. The [converse construction](SignedAltRectangle.lean#L57) supplies an actual common name for \(t\).

**Where the adjoint enters.** Let a slide take \(n\) to \(o\) and \(o\) to \(e\). Choose a paired action \(A\) with \(Q(An,e)\), then choose \(u\) along \(f\) with \(Q(Au,f)\). Transfer a repeated placement to this axis so that \(Hf=b\) and \(Hb=u\). If \(H\) agreed with its adjoint at \(e\), it would do so everywhere. Commutation and adjointness would give
\[
Q(Au,f)\leftrightarrow Q(HAb,f)\leftrightarrow Q(Ab,b).
\]
This is the [excluded corner](SignedAltCorner.lean#L25). The translate of \(b\) would have a contact and simultaneously agree with the blank on its own ray. Every live point has a contact on its ray. This [separates an action from its adjoint](SignedAltCorner.lean#L80) before an arithmetic chart is used. It does not assert that every such separating action is skew-adjoint.

The [forward construction](SignedAltReturn.lean#L52) then builds the unscaled incidence grid, normalizes a unit and obtains both tables. The [return statement](SignedAltReport.lean#L138) keeps the original reference symmetry, recovers a global perpendicular motion and obtains the simultaneous test on **every** live axis. The recovered motion can differ from the reference symmetry. This is a conditional recovery of the premises within a solution. It leaves the initial existence and selection question open.

### An alternative using a comparison table

The [second equivalence](SignedAltReport.lean#L25) keeps ordinary axis access and the original shared-column test. It allows their reference points to differ. Instead of imposing the common corner, ask for an occupied predicate \(S\) whose rows and columns are slices of \(Q\) and which vanishes on aligned pairs. No permutation of the points is supplied by this predicate.

Given movement, construct a slide at each live input. Comparing the two ends of the slide gives [balance](SignedAltBalance.lean#L68), \(S(Hx,y)\leftrightarrow S(x,Hy)\). Starting at one occupied position, lift the second input through two motions. Transferring the composite and transferring the factors separately puts the outputs in the two orders on the same ray and in the same contact column. [Their rows agree](SignedAltOrder.lean#L36). This argument precedes the shared-column requirement. Under the remaining conditions, [existence of such a predicate, commutation, existence of a global perpendicular symmetry and existence of a solution are equivalent](SignedAltReport.lean#L43). The [record](SignedAltReport.lean#L71) includes the original occupied position, separation of rows by every admissible nonempty predicate, and the two tables read through each predicate.

### Small checks and limits

The [exact examples](alt_examples.py) check the following points.

* On the nine-point plane over \(\mathbb F_3\), switching coordinates preserves contacts and exchanges the two reference points. It fails the global perpendicular condition at \((1,1)\). The program tests 432 slide comparisons, 192 lifts of occupied positions and 32 exclusions of the corner. This plane lacks some required repeated placements.
* In 576 Gaussian rational examples the two placements by a square root and its adjoint are different. These checks use explicit coordinates.
* Two groups of order 21 act on the comparison \(xy=1\) by \(x\mapsto gx,\ y\mapsto yg^{-1}\). Every single target succeeds for both groups. The cyclic action has common corners for 441 of 441 ordered pairs. The affine group \(t\mapsto at+b\) over \(\mathbb F_7\), \(a\in\{1,2,4\}\), has 105. This comparison is restricted to the displayed actions. It isolates the shared-corner condition and makes no claim of a countermodel to the full geometry.

The [source check](check.py) traces explicit local declaration names. It finds 131 along the simultaneous route, with neither the global perpendicular condition nor the auxiliary predicate. It finds 132 along the predicate route, including 107 through the order argument. Imported declarations are checked separately against the previous ledger. None of these source counts reports kernel dependencies.

## From the symmetry of triples to translations

The [joint criterion](SignedColReport.lean#L110) separates three conditions on a symmetric contact table \(Q\). They can be checked independently on the same table. Their witnesses need not use a common mark.

1. **Geometry.** The [weaker geometric condition](SignedShiftPlane.lean#L25) supplies a blank, distinct perpendicular directions, a perpendicular symmetry, transverse coverage, local changes of direction and ordinary access to live points on the chosen axis by paired actions. It asks for one placement per target. The stronger condition about two placements sharing a column enters only in step 3.
2. **Movement.** For every \(x\), some exact symmetry of the triple relation below takes \(x\) to a \(y\) with a point \(z\) outside their line. The condition refers to no mark or unit. The symmetry can depend on \(x\).
3. **Shared column.** On some live axis \(k\), the [two placements](#two-comparisons-with-a-shared-column) are possible for every live axial target. This \(k\) can differ from the reference in step 1. The [change of reference](SignedColAxes.lean#L22) works before assuming either step 2 or step 3.

The equivalence is between these three conditions together and the existence of \(i,K,L\) satisfying `rax_solution Q i K L`. It does not claim that preserving an arbitrary binary relation supplies these three conditions.

### A change of origin visible to the triples

An exact symmetry of \(Q\) itself has to keep blank rows blank. A different geometric question is whether the **lines** remember which point was the blank. The [literal formula](SignedColLiteral.lean#L11) uses only \(Q\), point quantifiers and logical connectives. Write
\[
\begin{aligned}
 A(x,y)&\iff (\forall t,\ Q(x,t)\leftrightarrow Q(y,t))
              \ \lor\ \neg\exists t,\ Q(x,t)\land Q(y,t),\\
 C(x,y,z)&\iff (A(x,y)\land A(x,z)\land A(y,z))\\
 &\qquad\lor\ (\exists t,\ Q(x,t)\land Q(y,t)\land Q(z,t)).
\end{aligned}
\]
The two clauses describe a radial line and a common contact column. An [exact symmetry of \(C\)](SignedColLiteral.lean#L17) is a total, onto relation preserving and reflecting the truth of every triple for every placement of the three names. It need not carry the witness \(t\) or preserve the two clauses separately.

For the blank \(o\), the assertion \(C(o,y,z)\) is just \(A(y,z)\). Every live \(x\) already [passes the movement test](SignedColFree.lean#L86) under the geometry of step 1. The missing case is the blank. If one symmetry carries it to a live row, then the existing motions carry that image to any live target. Thus the group is [transitive](SignedColOrbit.lean#L77). If transitivity fails, [every symmetry preserves blankness](SignedColMotion.lean#L77). This is a conditional statement and uses no decision procedure for transitivity.

### Recovering the directions

* Through a blank the lines are radial. Transitivity [transfers their intersection rule](SignedColRows.lean#L85) to every other point. It also recovers equality of rows by the test \(\forall z,\ C(x,y,z)\).
* The two reference directions share a contact column. It contains a [third row](SignedColRich.lean#L22). Moving one of these rows to the blank gives two distinct live rows on a radial line. Ordinary access and changes of direction then give a [second live row on every live ray](SignedColRich.lean#L73).
* If distinct rows \(x,y\) both touch columns \(k,l\), take a different column \(v\) on the ray of \(k\). A common contact of \(v,l\) could be moved along its own ray to \(k\). The intersection rule would identify those two rows, contradicting the separation of \(v,k\). Thus \(v,l\) have no common contact and \(k,l\) are aligned. Their contact with \(x\) gives [equality of their rows](SignedColUnique.lean#L44). This argument derives the uniqueness needed to recognize a full line from two different rows.
* Images of disjoint lines remain disjoint. [Disjointness forces alignment of their directions](SignedColParallel.lean#L44), including a line through the blank. Consequently a [single direction works for all levels](SignedColParallel.lean#L82) of any given direction after applying the symmetry.

Choose \(g\) taking the blank to the first of two distinct live rows on one ray. A paired motion \(h\) takes the first to the second and preserves all directions. Applying \(g\), then \(h\), then the converse of \(g\) gives a [motion fixing every direction](SignedColMotion.lean#L23) and [moving the blank](SignedColMotion.lean#L35). The earlier [point construction](SignedColMotion.lean#L46) now supplies the slide. In particular the separate movement witnesses yield [one symmetry moving every row](SignedColFree.lean#L70). This part of the construction does not import the signed shared-column modules.

### Why both restrictions matter

| Example | Ordinary geometry | Movement of triples | Shared column |
|---|---|---|---|
| [Blank and four vertices of a square](SignedColReport.lean#L100) | Yes | Fails at the blank | Holds at the displayed axis |
| [Earlier field extension with a skew imaginary unit](SignedFieldCol.lean#L41) | Yes | Holds | Fails on every live axis |
| [Earlier constructed solution](SignedColReport.lean#L152) | Yes | Holds | Holds |

The [finite test](col_examples.py) checks all 1,024 symmetric five-point tables with a designated blank. Each of the three tables with a site has eight contact symmetries and 24 triple symmetries. All 24 fix the blank. Across the full search 206 tables pass the single-motion test alone.

An independent nine-point calculation uses the affine plane over the field of three elements. The program checks all \(9!\) permutations, obtaining 432 exact triple symmetries. Of these, 384 move the blank, 128 fix no point and 18 preserve each individual direction. Conjugating the half turn by each of the 384 moving symmetries gives a motion preserving directions and moving the blank. The two admissible paired actions fail the shared-column test at the negative of each live mark. This finite example is separate from the field extension in the table. A further check duplicates two names and tests all triples of placements of a saturated translation.

The [fold into the returned tables](SignedColReport.lean#L127) retains the starting plane, the movement condition, the independent live axis and its shared placements. It also includes the common motion, shared placements at every live axis, and the intersection and equality rules. The [positive example](SignedColReport.lean#L152) uses the earlier constructed model. It supplies an existence witness in the formalization, with no claim of uniqueness of that model. A proof from the primitive return requirement still has to produce the geometric, movement and shared-column conditions. Recording them does not discharge this obligation.

## Deriving the slide from point comparisons

The [criterion](SignedShiftReport.lean#L44) replaces the supplied translation with an existence test on points. It keeps the following [geometric conditions](SignedShiftSite.lean#L23), called a site here.

* The contact relation \(Q\) is symmetric and \(o\) has no contacts.
* A perpendicular symmetry \(R\) sends \(f\) to \(e\). These two directions are unaligned.
* Each point has a contact on the \(f\) line or lies on the \(e\) line. Each point touching \(e\) can be brought onto its line by a symmetry.
* The two placements on the \(e\) line share a column as in the [comparison test](#two-comparisons-with-a-shared-column).

Write \(x\sim_k y\) for agreement of the two contact rows on all radial probes at \(k\). A direction is live when its row is nonblank. Define the [two point tests](SignedShiftCorner.lean#L23) by
\[
\begin{aligned}
 C(x,y) &\iff x\sim_f y \ \land\
   \forall k\text{ live},\ (o\sim_k x \Rightarrow e\sim_k y),\\
 F(x,y) &\iff C(x,y) \ \land\
   \forall a\text{ off the }e\text{ line},\ \forall b,\ C(a,b)\Rightarrow
   \forall k\text{ live},\ (x\sim_k a\Rightarrow y\sim_k b).
\end{aligned}
\]
The new clause is \(\forall x\,\exists y\,F(x,y)\). In particular it does not quantify over motions, require an inverse, or ask for any reverse existence. The other site conditions still quantify over symmetries and paired motions.

Here is how the proof uses the conditions together.

1. The [forward comparison](SignedShiftReading.lean#L61) applies to any two placements. If both inputs are axial, an off-axis point with the same axial reading supplies a common comparison.
2. A [common contact](SignedShiftBack.lean#L42) of the two references gives a perpendicular direction. Adjusting the point on this direction and projecting onto the first axis produces a [predecessor of the blank](SignedShiftBack.lean#L105).
3. A paired motion taking \(e\) to that predecessor gives a [round trip](SignedShiftPoint.lean#L23) fixing all transverse rows. The same comparison with an off-axis point establishes the axial case. This proves [coverage of every destination](SignedShiftPoint.lean#L50).
4. [Reflection of readings](SignedShiftInverse.lean#L46) gives the reverse implication. The constructed [slide](SignedShiftPoint.lean#L74) carries \(o\) to \(e\). Every slide with those endpoints has [exactly the same output rows](SignedShiftPoint.lean#L95). Both [compositions with the converse](SignedShiftPoint.lean#L109) are equality of rows. Two names with identical contacts may still be distinct.
5. The [existence equivalence](SignedShiftReport.lean#L23) works at any site. Equivalently one can supply a [total, onto, forward comparison map](SignedShiftReport.lean#L54) moving any blank row to any live row. The [record on both tables](SignedShiftReport.lean#L67) retains the starting conditions, the derived motion, both inverse laws and the recovered geometry.

**Why simultaneous agreement matters.** Take a blank and four live vertices. Each live vertex touches itself and its two neighbours on a square. Let \(e,f\) be opposite. In the [five-point example](SignedShiftFive.lean#L25), the site conditions hold and every point has a candidate under \(C\). The two candidates for \(f\) are the other two vertices. They disagree on a live reading, so no answer for \(f\) passes \(F\). The [failure theorem](SignedShiftReport.lean#L86) rules out a solution for any choice of mark on this table.

The [independent search](shift_examples.py) checks the 1,024 symmetric labeled five-point tables with a designated blank. Three admit sites, giving 12 ordered choices of axes. All 12 have candidates everywhere and none have compatible answers everywhere. For the positive test, exact Gaussian rational samples use the full-plane formula for agreement along a line. In 144 input cases the unique accepted output in the sample is \(x+e\). Explicit contacts distinguish the other 5,268 tested outputs for each sign, including 104 that require the off-axis comparison in this test. The arithmetic serves as an independent check and is absent from the point rule.

The thirteen slide modules contain 67 theorems and five definitions. The derivation of the slide and both inverse laws now uses the [one-pair condition and ordinary paired access](SignedShiftPlane.lean#L34). The [return to the earlier frame](SignedShiftSite.lean#L41) restores the shared-column test. The outstanding implication is from primitive exact reproduction to the geometric conditions and compatible point existence together. Recording the conditions after deriving the slide leaves that implication open. The finite search and source checks cannot verify the Lean proofs.

## Recovering the unit from an arbitrary direction

The [new frame](SignedRayGrid.lean#L23) retains the symmetric contact relation \(Q\), a blank row \(o\), a perpendicular symmetry \(R\) taking \(f\) to \(e\), a slide taking \(o\) to \(e\), the cover and local symmetry conditions, and the two placements with a common column. It deletes the old requirement
\[
  Q(e,e)\ \lor\ \exists n,\ N(n,o)\land Q(n,e).
\]
The point \(e\) now specifies a direction. We ask that \(e\) and \(f\) be unaligned. The Lean statement uses only the negation of alignment, which is defined by the contact relation.

The [existence criterion](SignedRayReport.lean#L35) is
\[
 \exists\, \iota,K,L\;\mathrm{Solution}(Q,\iota,K,L)
 \ \longleftrightarrow\
 (\exists\,e,o,f,R,N\;\mathrm{Frame}(Q,e,o,f,R,N))
 \ \land\ \neg\forall x,y\;(\mathrm{Aligned}(x,y)\to\neg Q(x,y)).
\]
Here “Frame” means precisely the new input above before testing separation. The symbol \(\iota\) names the recovered unit, which can differ from \(e\). For any fixed frame, the rightmost condition is [equivalent to separation of the two directions](SignedRayGrid.lean#L54). The [comparison to the earlier return](SignedRayReport.lean#L47) uses this version.

**How the first contact is found.** Apply the cover at \(f\). A contact on its line goes through \(R\) to a contact \(Q(k,e)\) on the line of \(e\). In the other branch \(f\) is aligned with \(e\). Suppose there were a contact between aligned points anywhere. If its first point is already on the axis, pull the pair back to the mark. Otherwise the cover supplies a contact on the transverse line. Rotate that line onto the axis, then apply a paired motion and the local symmetry at a point touching \(e\). This [transports the original contact](SignedRayContact.lean#L62) to the axis. That would [separate the two directions](SignedRayContact.lean#L78). Hence the second branch excludes every contact between aligned points. The [case split](SignedRayGrid.lean#L31) recovers a witness from the cover even when the other information is negative.

**Where normalization occurs.** The axial contact suffices to [construct the old unscaled grid](SignedRayGrid.lean#L64). Only then does the [normalization step](SignedRayUnit.lean#L28) use the earlier results `ixc_pointed` and `un_select`. They give a paired motion with \(e\mapsto \iota\mapsto k\), \(Q(k,e)\), and a recovered chart with unit \(\iota\). This use of the earlier normalization proof is an explicit dependency.

**Why the middle row has exactly two signs.** Fix any \(t\) with \(Q(t,e)\). Test the placements
\[
 (e,v)\to(u,e),\qquad (u,v)\to(t,e).
\]
Independent motions are permitted. Sharing the column forces their first legs to agree on rows. Thus \(t\) lies on the axis and has the same row as \(k\). In the recovered chart write products as juxtaposition. If \(b\) is the image of \(\iota\) under the new motion, the two paths give
\[
    ke=\iota,\qquad be=u,\qquad bu=k,\qquad u^2=u(be)=(ub)e=ke=\iota.
\]
The [square calculation](SignedRayUnit.lean#L40) is an equality of rows. The earlier order-two theorem gives \(u=\iota\) or \(u=-\iota\). Composing the first motion with negation [realizes the other sign](SignedRayUnit.lean#L77). The [full equivalence](SignedRayMiddle.lean#L57) includes every name of both rows and the contact. Both middle rows have diagonal pairing equal to the same unit and support solutions.

**What the tables distinguish.** With the input points fixed, switching signs [negates the outputs on both tables](SignedRayReturn.lean#L27). The [constant rows](SignedRayReturn.lean#L40) distinguish the sign in either table. Thus the construction fixes the measured unit along the chosen direction, with two opposite representatives before a table is chosen. It does not pick a preferred direction. In the converse, the [admissible starting points](SignedRayEvery.lean#L77) are exactly all nonblank points of a relation admitting a solution. The [joint record](SignedRayReport.lean#L61) and [proof chain](SignedRayReport.lean#L80) include the geometric input again. This does not show that preserving comparisons alone supplies the frame.

**Why separation still matters.** The [four-point example](SignedRayTriangle.lean#L25) joins each of three active points to the other two and leaves a fourth point blank. The identity serves as the perpendicular symmetry. The slide exchanges the mark with the blank point and the other two points with one another. All required motions exist with \(f=e\), yet [no mark supports a solution](SignedRayReport.lean#L26). In particular, excluding the empty relation alone would be insufficient for this formulation.

The [independent enumeration](ray_examples.py) scans all 65,536 labeled binary relations on four points. Of the 215 symmetric relations with a blank row, 87 have repeated rows. Only the four labeled triangles admit a nonempty frame before separation, each with three choices of the starting point. The computation allows relations with multiple images. For bridges and slides it tests permutations of distinct rows, since equality of rows is preserved and reflected. For the one-way pairs it enumerates the first relation and tests the largest compatible second relation. A separate calculation with rational complex coordinates checked eight cases on four starting rays across the two signs of contact, 16 middle rows and 512 input pairs. The finite tests complement the general Lean proof.

**A concrete scale check.** In the coordinate example with \(h(x,y)=x_1\overline{y_1}+x_2\overline{y_2}\), take \(e=(3,4\mathrm i)\). Its squared length is 25. On the compact side \(h(k,e)=-1\) gives \(k=-e/25\) along this line. Multiplication by \(\mathrm i/5\) twice takes \(e\) to \(k\), and the middle point \(\mathrm i e/5\) has squared length 1. The partner multiplies by \(5\mathrm i\) and takes \(-\mathrm i e/5\) to \(e\) in both placements. On the other side \(k=e/25\), so the multipliers are \(1/5\) and \(5\). Reversing both multipliers gives the opposite middle point in each case. The numbers here illustrate the normalization after coordinates are available.

**Scope of the reduction.** The kernel audit includes the implications in the table below.

| Condition | Use in the construction | What a solution supplies |
|---|---|---|
| Symmetric contacts and a blank row | Both remain in the frame | [Read back a frame](SignedRayReturn.lean#L68) |
| A perpendicular symmetry and a slide on the same frame | Both remain in the frame | [Construct a symmetry](SignedPerpMotion.lean#L66) and [recover a slide](SignedRayEvery.lean#L57) |
| Transverse cover and local changes of direction | They transport a comparison onto the axis | [Recover the empty readings](SignedRayEvery.lean#L23) and [move arbitrary points](SignedRayEvery.lean#L44) |
| Two placements with the same column | Required on the starting axis | [Recover them at every live point](SignedOrbitAnywhere.lean#L56) |
| Distinct directions | Equivalent on this frame to excluding absence of all contacts within lines | [Recover separation on any such frame](SignedRayReturn.lean#L82) |
| An incident level at the starting point | Removed for existence of some solution | [Normalize at the middle point](SignedRayMiddle.lean#L57). If the starting point itself must be the unit, [its level still matters](SignedFrameInput.lean#L50) |

The two implications establish an equivalence in this formalization. Recording the input also requires a proof of it. The missing foundational step is a derivation of the remaining frame conditions from the more primitive return requirement.

## Two comparisons with a shared column

For a live point \(a\) on the line through the mark \(e\), ask for two moves
\[
   (e,v)\xrightarrow{(H,G)}(u,e),\qquad
   (u,v)\xrightarrow{(A,B)}(a,e).
\]
The [test](SignedOrbitExchange.lean#L23) quantifies the two motion pairs separately. Each leg is total, onto and preserves membership in every named line in both directions. Each pair need only send contacts to contacts. The witnesses share \(u\), the input column \(v\) and its image \(e\). Blank rows are exempt. The test uses no arithmetic operation, no subset variable and no equality of the two motions.

**Why the shared column matters.** Composing the first legs already [reaches each live point](SignedOrbitForce.lean#L23). On the [geometric frame](SignedFrameData.lean#L34), the perpendicular direction gives a point off the axis. The earlier reflection lemma then makes each pair reversible on contacts. Reverse the pairs and exchange their slots. Both first legs now take \(e\) to \(v\). Agreement at the mark [forces agreement of the original first legs](SignedOrbitForce.lean#L38) on every input, up to equality of rows. Including the other names of each output row lets [one motion reach the prescribed target in two steps](SignedOrbitForce.lean#L51). The argument does not choose a scalar root.

There is a second proof of [closure under crossings](SignedOrbitForce.lean#L75). Given a class stable under the two crossings, [change coordinates by the second motion](SignedOrbitExchange.lean#L42). One crossing followed by two steps of a conjugated motion connects the two outputs. This argument allows noncommuting motions. On the frame the new test is [equivalent to the old closure condition](SignedOrbitFrame.lean#L36). It [recovers the shift and path grid](SignedOrbitFrame.lean#L45) and, together with the frame, [characterizes existence of the two tables](SignedOrbitAnywhere.lean#L24).

**A single pair works everywhere.** For each admissible pair \(H,G\), the [factorization](SignedOrbitForce.lean#L88) constructs one reversible pair \(U,V\) with
\[
 H\subseteq U\circ U,\qquad G\subseteq V\circ V .
\]
First match the image of \(e\) under \(H\). Agreement there determines both actions on rows. Including all names on those rows gives the displayed inclusions. This distinction matters with duplicated names. The proof claims no equality of the original graphs. Once the tables are recovered, the test [holds at every live point](SignedOrbitAnywhere.lean#L56). Among the line motions, forward preservation of contact is then [equivalent to preserving every output](SignedOrbitTables.lean#L64) on both tables, in both input orders. [The same holds for the factor](SignedOrbitTables.lean#L77).

**What still has to be supplied.** The [single-table result](SignedOrbitReport.lean#L49) starts from a populated fixed table under the existing rebuilding rule. That rule includes geometric admission. Under the earlier marked return, the shared column is equivalent both to the [point test](SignedOrbitReport.lean#L37) and to [ordered products together with the temperature response](SignedOrbitReport.lean#L42). The [record](SignedOrbitReport.lean#L69) and [readback through proof chains](SignedOrbitReport.lean#L82) include the input again. They leave open whether the primitive preservation requirement forces the frame and the shared column.

**A specific obstruction.** In the comparison fields an ordinary motion can [reach every live axis point](SignedFieldInterchange.lean#L21). For a nonzero scalar \(a\), the two placements with a common column are possible [exactly when \(a=b^2\)](SignedFieldInterchange.lean#L34). The first multiplier is \(b\). The second is also \(b\) since both partner maps take the same column to the mark. In the earlier extension containing a skew square root of \(-1\), [one move reaches \(1+i\)](SignedFieldInterchange.lean#L62) while the two required placements fail there. This is a failure in that particular extension. The argument makes no claim that every field containing \(i\) has this defect.

**Finite checks.** The [examples](orbit_examples.py) compare the scalar formulas over quadratic extensions of the fields of 7 and 11 elements. Independent columns reach all 48 and 120 nonzero targets. Sharing the column reaches exactly the 24 and 60 nonzero squares. Both orders on both faces agree in all 1,872,168 tested placements. In a separate permutation action, all 864 crossing paths preserve the chosen class. In 48 of the 144 cases with shared endpoints, repeating the first action misses the target. This action lacks determination by the mark. It tests the crossing argument alone. Neither finite calculation establishes the geometric hypotheses or verifies a Lean proof.

## Closing paths on both faces

The [direct result](SignedRawTests.lean#L50) starts with a nonempty table \(K\) whose [rebuilding rule](SignedRebuild.lean#L24) returns exactly \(K\). It derives the point and path tests on the original carrier. Several names may describe a single row, including an output row. This argument uses neither the old marked return nor a choice of one name per row.

**Where the square root comes from.** The rebuilding rule asks for a [marked chart](../../work-intrinsic-return-row-datum/ReturnRowBase.lean#L50). Its [grid condition](../../work-intrinsic-return-row-datum/ReturnRowBase.lean#L38) gives, for each nonzero scalar row, a motion taking the unit to an intermediate row and that row to the scalar. The [earlier square-root lemma](../../work-intrinsic-return-row-order/ReturnOrderRoots.lean#L39) reads these steps as multiplication by the same scalar. Deriving this condition from bare preservation of the table remains open.

**One edge before all motions.** For a path \(a,b,c\), abbreviate \(A=\langle a,b\rangle\) and \(C=\langle c,b\rangle\). Write \(x,y\) for the two consecutive compact labels. Their pairing is

\[
   x\bar y=\big((1+A)(1+C)\big)^3 .
\]

When \(b\) is nonblank, [take a square root](SignedRawProduct.lean#L45) \(r\) of \((1+A)(1+C)\) and realize \(\langle d,b\rangle=r-1\). The closing labels \(u,v\) are \(r^3,\overline{r^3}\), so \(u\bar v=x\bar y\). At a blank middle point the [construction](SignedRawProduct.lean#L64) reuses the initial names. The [same edge](SignedRawPath.lean#L29) reproduces the final comparison on both tables when the second slot is multiplied by any scalar. The [motion argument](SignedRawRead.lean#L68) proves that every central motion acts this way on the scalar line. The [contact diagram](SignedRawMirror.lean#L47) recognizes an opposite for any name of a scalar, giving the [point test](SignedRawPoint.lean#L30).

**How to couple the two faces.** For the partner path use \(-a,b,-c\). Both outer points are reflected. The [coupled construction](SignedRawBoth.lean#L62) uses \(-d\) to close this path and produces the reciprocal pairing, extending the reciprocal by zero. The [motions and their commuting test](SignedRawMotion.lean#L64) agree across the two faces. The partner [point test](SignedRawTests.lean#L30) is particularly weak since its unit diagonal reads zero.

**Why a common endpoint fails.** Ask both tables the same column question at the opposite of the unit. The compact readings begin with zero and the partner readings end with zero. On each face the two final observations are therefore units. The [two signs](SignedRawConflict.lean#L28) force zero pairing of the proposed closing labels, which are conjugates. Their first label must vanish. A common reply would force zero on both faces at the same cell, contradicting disjointness. The [two sets of replies](SignedRawConflict.lean#L94) contain \(-e\) and \(e\), respectively, and have no row in common.

**What remains of the older requirement.** The [record](SignedRawReport.lean#L60) uses the literal dual and the geometry in either order. From this record the [readback](SignedRawReport.lean#L86) recovers both tests on both faces. The [selection statement](SignedRawReport.lean#L48) excludes whole comparison on the partner and characterizes it on the compact face by the two naming conditions below. The [duplicate example](SignedRawReport.lean#L107) retains the recorded geometry and both tests while whole comparison fails on both faces. Neither test by itself determines which face is compact.

[Finite checks](raw_examples.py) enumerated scalar paths with middle point 1. Over the quadratic extensions modulo 7 and 11, respectively, 1,249 of 2,401 and 7,441 of 14,641 paths closed in the pairing test. Closure agreed exactly with the existence of the square root above. The two sets of closing points corresponded by negation, including all 338 zero products. With the same opening point \(-1\) in both column questions the replies were disjoint. A separate 1,728 checks exercised the mirror diagram with two names for every point. These computations test the identities in finite examples where the full chart condition can fail.

## Recovering the return from the table

The proof separates a question about geometry from a question about names. Put \(Q=\mathrm{Links}(K)\) and write \(x\sim y\) when \(Q(x,t)\leftrightarrow Q(y,t)\) for every \(t\). The [rebuilding rule](SignedRebuild.lean#L24) uses the contacts, a coherent unit row and a marked geometric chart. It computes a table from lengths and uses the dual formula for the opposite orientation. **The existence of the chart is still in this rule.** Deriving that geometry from preservation of an arbitrary relation remains open.

**On the original names.** The [equivalence](SignedNameInput.lean#L37) recovers whole comparison together with the point test precisely when these conditions hold.

* Rebuilding gives back every entry of \(K\).
* A constant row names a unit \(e\) with \(\neg Q(e,e)\). This selects the compact orientation.
* For all \(x\sim y\), their inequality leads to a contradiction. This is the double negation of equality in `Thin`.
* When \(x\) is radial on the axis of \(e\), every \(y\sim x\) satisfies \(y=x\). This is the equality in `DistinctAxis`.

The [reverse argument](SignedNameReturn.lean#L55) constructs a pointed solution, checks its orientation and recovers a marked return on its comparison table. Uniqueness at the same mark identifies the entries with the given table. The [new record](SignedNameInput.lean#L58) contains the two conditions on names and the geometry. The old [point record](SignedPointReport.lean#L30) included the original marked return itself. Recording still needs a justified writing rule.

**On the rows.** If several names describe one point, use a type of codes whose equality is exactly equality of rows. The [presentation criterion](SignedNameReport.lean#L28) relates the existence of these codes and a paired solution to the existence of a returning presentation on distinct rows. One relation carries the two inputs and the output of each table. It works for both faces at once. The [converse](SignedNameAcross.lean#L87) recovers the codes even when the receiving presentation is allowed repeated names.

There is a concrete sufficient condition for the codes. Suppose the scalar part of the unit column has a unique output whenever it gives an answer. [This extends to all compact cells](SignedNameProbes.lean#L29) because each has the same response as a scalar in that column. For each chart direction \(p=e,f\), use the four entries

\[
  K(p,x),\quad K(-p,x),\quad K(2p,x),\quad K(-2p,x).
\]

The negative input supplies the reciprocal reading of the opposite face. [Doubling resolves the cubic ambiguity](SignedNameProbes.lean#L59). The [eight outputs together](SignedNameProbes.lean#L95) identify the entire comparison row. The construction takes the codes that actually occur and [carries both tables](SignedNameReport.lean#L45) to them. It does not select an old name from each class. The theorem asserts existence of a presentation and leaves the choice of chart open.

**Why the distinction matters.** In the [duplicate example](SignedNameAlias.lean#L42), a transverse point acquires a second name. All compact outputs remain on the original axis. Both tables keep their comparisons, and every compact cell has a unique output. The two names still have identical rows, so `Thin` fails. The [example from a point model](SignedNameAlias.lean#L104) would rule out recovering whole comparison on arbitrary original names even from this much structure.

[Finite checks](name_examples.py) tested the probe calculation in the quadratic extensions modulo 7, 11, 23 and 47. In each field the first pair had one collision. For instance, modulo 11 it confused \(5i\) with \(-5i\). The four entries distinguished every scalar. All 14,641 points over the 121-element field decoded correctly from the eight entries. These are checks of the formulas only. Finite fields do not model all the return hypotheses.

## Two readings in one column

The [point formula](SignedLiteralPoints.lean#L10) uses one ternary relation \(K\), equality and quantifiers over points. This replaces the path clause only. **WholeComparison remains a separate input** and still quantifies over relations. The [equivalence](SignedPathPoints.lean#L67) uses the marked return supplied by whole comparison.

Read \(K(a,b,x)\) as a comparison with output \(x\). In the following explanation write the output as \(K(a,b)\). Identify the blank row \(o\) by absence of contact and read \(e=K(o,o)\), \(y=K(e,e)\). Construct the opposite \(j\) of \(y\) once. For each \(x=K(a,e)\), find one point \(d\). Set \(u=K(d,e)\), \(v=K(e,d)\) and let \(k\) be the opposite of \(v\). Require both equalities together.

\[
  K(x,y)=K(u,v),\qquad K(x,j)=K(u,k).
\]

[The diagram](SignedPathMirror.lean#L29) constructs opposites by parallel lines. To see how the construction works, use the recovered grid. For \(x=(a,0)\) and a proposed opposite \(b=(b_1,0)\), move \(x\) along a diagonal to \(z=(0,a)\). The horizontal line through \(z\) and the vertical through \(b\) meet at \((b_1,a)\). Requiring that intersection to lie on the parallel diagonal through zero gives \(a+b_1=0\). In the general argument the directions can vary. Two directions must isolate the blank row. The proof uses compatibility of addition with each parallel comparison, including the zero case.

[Reduction to the column](SignedPathClosure.lean#L55) allows the two readings to recover a reversal, possibly at a different edge. The previous extension argument then handles every path and simultaneous storage for finite states. The recovered [product and response laws](SignedPointReport.lean#L129) together with the marked return can be recorded on the two tables and read back to obtain the column rule. The [geometry version](SignedPointReport.lean#L30) uses the same argument. Writing a record uses a proof of its contents. The [two constructed examples](SignedPointReport.lean#L105) aim to supply those witnesses with no field parameter and still disagree on the cube root of two.

The proof treats the two clauses separately. The [NAND table](SignedPointReport.lean#L59) on two points passes the column test with a zero diagonal label. A marked return would require a fresh row outside those two points. The [skew example](SignedPointReport.lean#L49) has full comparison, growth, the history, bound and ordered products, yet fails the column test.

### Keeping the same ordered pair

To test a specific candidate without reselecting the edge, [four readings](SignedPathOrder.lean#L67) suffice under marked return alone. Let \(a=h(y,x)\), \(s=a-a^*\). [The Cayley construction](SignedPathCayley.lean#L46) gives a unit \(c\) satisfying \((1+s)c=1-s\). Use the motions \(1,-1,c,-c\) on the second argument. They depend only on the reference pair.

If both pairs of readings give the reversed order, then \(ca=c^*a\). A zero pairing is already fixed. Otherwise cancellation gives \(c=c^*\). The unit then interchanges \(1+s\) and \(1-s\), so it fixes their nonzero sum and must be one. This forces \(s=0\). The two orders now agree. [Order recovery](SignedPathOrder.lean#L109) uses no temperature response. The order module now uses the earlier axial lemma `cayley_mate`. Its [source import graph](imports.tsv) covers 3,645 project modules. The separate [normalization argument](SignedPathRecovery.lean#L70) still uses one.

[Exact checks](point_examples.py) reconstructed all 204 opposites in the planes modulo 3, 5, 7 and 11, rejecting 17,544 other pairs. Only NAND and NOR passed among the sixteen two-point tables. In the quadratic extensions modulo 11 and 23, four readings separated all ordered comparisons tested. Modulo 7 and 19 the construction missed opposite fixed roots of \(-3\). The checks exhibit distinct fixed norms with equal cubes in those cases, violating the earlier cancellation step in `nx_norm`. None of these finite tests supplies a marked return or verifies a Lean proof.

## Closing a path on one table

[The proposed rule](SignedLiteralPath.lean#L10) uses only the ternary relation K and logic. Given a path a → b → c with labels x and y, find a closed path d → b → d with labels u and v. For every central motion M, the comparisons of x with M(y) and of u with M(v) must share an output. **Choose d, u and v once, before varying M.** The images and the common output may depend on M.

A motion is a total, onto relation preserving every comparison label. Centrality means it commutes with every motion up to equality of complete comparison rows. [The motion argument](SignedPathMotion.lean#L50) relates this description to the existing symmetry construction under marked return.

[The reduction](SignedPathClosure.lean#L77) uses the same closed path for identity and negation. Even testing a → e → e in this direction suffices for reversal. Conversely, the construction transports the recovered pair to the requested middle point b and treats the constant row separately. [The order argument](SignedPathOrder.lean#L109) resolves a possible swap without assuming a temperature response. [Recovery](SignedPathRecovery.lean#L34) supplies the response from the path rule under marked return and [carries the witness to both faces](SignedPathRecovery.lean#L92).

[The equivalence](SignedPathReport.lean#L36) still requires WholeComparison, which supplies the marked return. Recording the two conditions inside the solution does not discharge them. A constant table passes the path test alone. An earlier example passes whole comparison and growth but fails the path test.

[The model comparison](SignedPathModels.lean#L68) reuses two constructed examples. Both would satisfy the joint rule and record the geometry. A cube root of the doubled unit exists in just one, obstructing a contact correspondence between any choices of faces. This limits uniqueness across tables. It leaves open uniqueness for fixed input data.

[Finite checks](path_examples.py) found 24 three-point tables that pass with a separate witness for each motion and fail with a shared witness. In the table with rows (0,0,1), (2,2,2), (1,0,0), the path 0 → 0 → 2 requires readings (0,0) under identity and the swap of 0 and 2. The three possible endpoints give (0,1), (1,0) and (2,2). A separate cubic test over the field with 121 elements exercises all twelve unit phases. These tests check the quantifiers and arithmetic only.

## What growth must reproduce

Assume the earlier marked return \(\mathrm{ReturnsAt}(K,e,f,o)\). Write \(Q=\mathrm{Links}(K)\) and \(D(K)\) for the standalone dual computed from \(K\). The proofs compare three requirements at the same mark.

* Every nonblank point on the axis lies in every class containing \(e\) and closed under the [two crossings](SignedFrameData.lean#L27).
* The [ordered product laws](SignedHeatAxis.lean#L52) hold and every point has a response at indices \((3,2)\). The product laws can be replaced by [one quarter-turn test](SignedHeatAxis.lean#L60).
* On the two tables \(K,D(K)\), [one can read back the geometry](SignedReport.lean#L680) at \(e,o\). Its auxiliary transverse point can change.

The argument uses the two tests together. The original start condition already implies [commutation on rows](SignedStartAxis.lean#L30). The [crossing proof](SignedCrossRoots.lean#L36) then identifies closure with the existence of [square roots for all axial scalars](SignedStartAxis.lean#L38). The earlier sign and cycle theorems translate the square condition to the simultaneous tests above. The [return argument](SignedRevisitReturn.lean#L45) uses the original table’s agreement with the compact cubic, then recovers its other face from the symmetries. This keeps the given table on the original carrier.

The [alternative threshold test](SignedHeatAxis.lean#L73) pairs the identity probe with responses at \((2^{k+1}+1,2^{k+1})\) for arbitrarily large \(k\) at each point. These are response indices in the formal model. They give no physical temperature or absolute length calibration.

### From one successful comparison to joint storage

Let \(W_i\) be a family of finite states containing every finite subset in some member. The [local test](SignedRevisit.lean#L32) starts with \(x,e\in W_i\). Suppose a probe succeeds on \(K(x,e),K(e,e)\). In an enlarged state it must succeed on \(K(z,e),K(e,z)\) for a row \(z\) distinct from every old row. The state must retain the old points and contain \(z\) and both new outputs. Each request may be met in a different state.

The [equivalence](SignedRevisit.lean#L68) identifies this test with axis closure. For sufficiency, it is enough that every pair \(x,e\) occurs together. The earlier reduction to a marked column converts any successful probe to such a request. In the other direction, [a single fresh row](SignedRevisit.lean#L52) can match every probe on the requested pair and avoid even the old outputs. Taking [all finite states](SignedRevisit.lean#L86) avoids any countability assumption.

For a nested sequence of finite states covering the carrier, the [synchronization result](SignedStages.lean#L65) is stronger. For each nonempty stage, every sufficiently late stage stores **all** ordered pairs of its outputs together, with one common bound and distinct fresh representatives. The time can depend on the old stage. The proof uses the earlier finite extension theorem and [preservation of its witnesses](SignedStages.lean#L31) under enlargement.

**Where the implication stops.** [Strict growth](SignedHeatFailures.lean#L31) already holds for any marked return. The [real example](SignedHeatFailures.lean#L46) has the responses but lacks the product laws. The [skew example](SignedHeatFailures.lean#L61) has the product laws, the sharp decay threshold and all integer responses in the displayed range, yet lacks the \((3,2)\) response at \(e\). Both have the earlier history and expansion properties. The fresh reversal requirement is additional content. [Recording the inputs](SignedReport.lean#L697) uses their proofs and the recovered solution. Whether a more primitive formulation of the datum entails reversal remains open.

## Which field planes pass the return test

This comparison uses the project's earlier field interface with an involution, decidable equality, anisotropy and representation of sums of two norms by a norm. In its plane \(F^2\), contact is \(x_1\bar y_1+x_2\bar y_2=-1\). Every such field [supplies the geometric frame](SignedFieldFrame.lean#L64). The new [field criterion](SignedFieldGap.lean#L24) is
\[
 \operatorname{edgeReturn}(Q_F)\quad\Longleftrightarrow\quad
 \forall a\in F\ \exists b\in F,\quad b^2=a .
\]
For necessity, parallel comparison forces a paired motion to [act by a scalar](SignedFieldFrame.lean#L80). Applying the recovered square condition to \(a x\) at a nonzero mark \(x\) then forces a square root of \(a\). Injectivity of scaling at \(x\) follows from its nonzero norm. This argument allows the mark to change. For sufficiency, use multiplication by \(b\) and its inverse conjugate on the two slots for each nonzero square, then use the two crossings.

For a field \(F\) whose involution is the identity, the project defines a complexification by pairs. The [criterion there](SignedFieldSign.lean#L102) reduces to the following statement on the fixed line.
\[
 \forall a\in F,\quad (\exists r,\ r^2=a)\ \lor\ (\exists s,\ s^2=-a).
\]
Indeed a square with zero imaginary part has a purely real or purely imaginary root. Conversely, take \(z=x+iy\) and \(t^2=x^2+y^2\), available by norm representation. The [construction](SignedFieldSign.lean#L86) uses
\[
 (z+t)^2=2(x+t)z.
\]
If \(z+t=0\), use the signed real root at \(-t\). Otherwise \(2(x+t)\) has a nonzero real or imaginary square root. Divide \(z+t\) by that root. No ordering of the two possible signs of \(t\) is required.

| Project plane | Geometric frame | Conclusion |
|---|---|---|
| [Constructed ordered line](SignedFieldObstruction.lean#L50) as the scalar field | Yes | Conjugation is trivial. No paired motion separates the two readings at any mark. |
| [Earlier complex extension](SignedFieldGap.lean#L65) | Yes | A skew \(i\) exists. The scalar \(1+i\) lacks a square root. Its root would have norm whose square is 2. That norm is a ground-field square, contradicting the earlier [fourth-root obstruction](../../work-intrinsic-completion/GapTower.lean#L56). |
| [Complexification of the constructed ordered line](SignedReport.lean#L650) | Yes | The earlier signed-square theorem gives closure, a solution at the standard mark and the recorded geometry on that specific carrier. |

The [recording equivalence](SignedReport.lean#L632) works at the specified coordinate mark. The field arguments are separate comparisons. The general frame proof makes no field assumption. The examples distinguish a skew unit from closure under square roots. They leave the selection of a complete field and derivation from bare relational preservation open. The combined replay includes these field comparisons.

## Lifting a symmetry from the two affine tables

Let \(R\) relate every plane input to at least one image. Suppose each ordered pair and every pair of its images have a common output on each table. These comparisons suffice to recover preservation of the whole pairing, even when a single position has the cubic ambiguity above.

For \(z=2x\), take any images \(u,p,v\) of \(x,z,y\). The [five positions](SignedProbe.lean#L67) are
\[
 (x,x),\quad (z,z),\quad (z,x),\quad (x,y),\quad (z,y).
\]
The first three inputs to the cubics are self-adjoint. Their readings force \(p=2u\) on rows by anisotropy of the plane. The last two then recover \(h(x,y)=h(u,v)\). Totality supplies an image for \(z\), so the action need not be assumed additive. A restriction to a subset missing the doubled rows would require a separate argument.

The [preserving extension](SignedTableLift.lean#L76) fixes the leading scalar up to row agreement. For an action exchanging the two arguments of each table, the [reversing extension](SignedTableReverse.lean#L85) conjugates the leading scalar. Each test is equivalent to its corresponding law on both homogeneous forms for that extension. The [plane consequences](SignedPlane.lean#L22) give coverage of all output rows, agreement and separation of rows, addition in both directions and linear or conjugate-linear scalar transport. These extensions supply the totality and form hypotheses used by the matrix results above. The construction leaves the determinant phases available.

## Cyclic measurements

The [packet theorem](SignedPacket.lean#L76) transports the very same functions naming the diagonal and paired rows. A [finite family](SignedPacket.lean#L105) has witnesses by induction. For arbitrary index types, the claim compares the admissibility of given witnesses. It makes no infinite choice. Each [fixed expression](SignedPacket.lean#L118) has the same set of possible outputs. These include the outputs of the [Laplace determinant](SignedDeterminant.lean#L30) on any common ordered list of row and column indices. A function sensitive to representative names need not agree on two independently chosen packets.

The [cycle formulas](SignedCycles.lean#L20) use nonzero denominators. Their [projective laws](SignedProjective.lean#L70) cancel a common multiplier, including when the numerator vanishes. Each simultaneous reversal conjugates both the normalized triangle and the cross ratio \(H(A,C)H(B,E)/(H(A,E)H(B,C))\). The [triangle orbit](SignedCycles.lean#L101) has one or two value rows even when the underlying point transformation has higher order. This statement applies along any supplied sequence of successive images. It does not choose an infinite sequence of representatives.

## Assumptions and the historical proof ledger

The [input theorem](SignedReport.lean#L488) starts at the existing [edgeReturn](../../work-intrinsic-return-row-coordinates/CoordInput.lean#L8) condition. It has substantive motion and comparison requirements. The [closed example](SignedReport.lean#L513) uses the existing constructed witness. The argument first derives the geometric statements and then records them on both tables. It does not discharge an arbitrary proposition by recording it.

The length construction uses the homogeneous extension by a leading scalar. Its proof of equivalence uses the existing observation results. Deriving the geometric tests and the update rule from bare preservation of all relationships remains open. The checked proofs use no axioms. Classification of analytic spaces, identification with the complete complex field and derivation of the Lean inference rules remain separate questions.

The [crosswalk](history.tsv) retains all 155 earlier ledger entries in the CrossPole, QuadranceSpread and HermitianCycles namespaces.

| Historical scope | Count | Meaning |
|---|---:|---|
| Row analogue | 94 | Corresponding content in row arithmetic, with different Lean types |
| Partial | 10 | A component or a restricted domain only |
| Unmapped | 8 | No proposed match here |
| Historical helper | 37 | Tracked separately in the [helper inventory](../logic/helpers.tsv) |
| Earlier replacement | 5 | Existing ledger status |
| Earlier arithmetic | 1 | Previously recovered affine lift |

The eight unmapped entries concern the external cross-product identity, four generated simplifier statements and three generated statements about the antiunitary structure. The proposed row analogues of `volume_mulVec` and `unitary_covariance` use the same orientation as the historical statements. Their original Lean types and audit statuses remain unchanged. The ten partial entries reflect either the different domain convention for normalized ratios or the distinction between transporting packet witnesses and equating functions.

The [division proof](SignedPair.lean#L23) applies to the recovered scalars, and the [pole zero test](SignedPole.lean#L111) compares three rows individually. This bypasses two generic simplifier steps in these geometric arguments. The original statements about every group with zero and equality of arbitrary dependent functions remain open. The 2,435 open historical comparisons retain their previous status.

## Checks performed without Lean

The following checks use the Python standard library and run serially from the parent directory. With no options, `verify_exact.py` checks the smaller portable comparison and `paths/combined.py` checks the combined receipt and all three crosswalks. Both read saved evidence without invoking the compiler.

~~~sh
python3 -B signed/check.py
python3 -B signed/verify_exact.py
python3 -B signed/verify_actions.py
python3 -B paths/combined.py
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

The [source check](check.py) compares 656 referenced earlier names to the existing proof index, records [source imports](imports.tsv), checks the explicit declaration inventory against the planned axiom commands and reconstructs the historical crosswalk. Its traversal reached 5,431 project modules and stopped at Init and Lean toolchain imports. It found no Mathlib import. Separate vocabulary checks restrict the standalone dual, path and column formulas to their binders, logical syntax and local clauses. The checks also inspect the order of the path and column quantifiers and compare the incidence diagram with the statement of the reflection lemma. Nine direct closure modules are checked for dependencies on the previous signed proofs on names, and the two contact diagram statements are compared with the literal formula. The comparison check fixes the two placements and their shared variables, restricts the imports of the forward argument and checks for direct use of scalar root extraction. The direction check compares the reduced frame to the earlier marked one, checks its local imports and inspects the statements about the two possible unit rows and all live starting points. The slide check fixes the point quantifiers, both inverse identities, the geometric conditions and the statements of the existence tests. It checks that the five-point example stays outside the general construction. The collinearity check fixes the logical formula, the quantifiers in the simultaneous test and the two failure statements. It checks that the movement argument has no dependency on the signed shared-column modules. The source check also compares the dependencies of thirty-three clauses, checks for three diagonal pair evaluations in the polarization formula and restricts direct mentions of the old table to contacts and unit names in reconstruction. It cannot establish elaboration, axiom dependencies of proof terms or kernel acceptance.

The [exact examples](examples.py) use Gaussian integers and fractions as an independent check. The 125 triples over \(0,1,-1,i,-i\) give 15,625 ordered pairs. Of these, 745 are dependent. Across both signs there are 23,840 normalized cases and 7,410 exclusions. Of the exclusions, 3,160 still allow a projection with a null input. The residual exchange test applies in 18,880 cases. Another 4,096 affine pairs include 178 reciprocal poles and 170 compact zeros. The examples also check the signed Gram determinant against the pole norm.

The [polar examples](polar_examples.py) test both signs on 8,192 ordered quadruples. Direct projection agrees with the determinant formula in all 3,208 defined cases. Both calculations exclude the other 4,984. Tests include 51,328 invertible basis changes on defined readings, 256 singular changes on individual pairs, 1,024 signed triples for addition and the boundary example above. Omitting conjugation changes 1,984 mixed readings. These are finite calculations on explicit coordinates. They provide no witness of the original return condition on their own.

The [cycle tests](cycle_examples.py) check 196 ordered pairs, 112 conjugate scalings and 84 determinants of orders zero through five. Laplace expansion is compared with the signed permutation sum. The 686 triangle cases include 218 exclusions and the 4,802 cross ratios include 1,912 exclusions and 738 defined zeros. The orbit tests use a transformation whose square negates both plane coordinates. The skew-edge tests include the cubic collision outside the ball estimate.

The [frame tests](frame_examples.py) reconstruct 64 preimages across eight frames for both signs and orientations, including eight nonzero null targets. They check 32 examples of omitted labels. For 256 ordered pairs they also test the expected volume and pole covariance formulas. Those finite tests leave the two historical transport statements open. The joint calculation tests 192 companion readings across three phases and 768 ordered comparisons across 12 compact actions. Six actions respect both forms. The six moving the axis give 216 failures on the second form.

The [matrix tests](volume_examples.py) check 2,058 transported volumes across six matrices, including 324 collapses of nonzero volume. The 128 signed pole cases include 84 where omitting the determinant adjoint changes the answer. The three basis images reconstruct 32 outputs across the two signs and orientations. Five unit phases preserve both ordered tables on 3,125 affine pairs, including 180 compact zeros and 290 reciprocal poles. Four phases change the unit volume. Three nonunit controls change both tables.

The [two-table examples](cell_examples.py) use exact arithmetic in \(\mathbb Q(\sqrt{-3})\). Among 2,025 ordered scalar pairs there are two nontrivial joint collisions, both resolved by doubling. Each face alone gives 22 additional coincidences. The plane tests cover 19 forced doubles, 1,381 matching pairs of readings, 578 order-preserving comparisons and 289 reversed comparisons. With two names for each output, the test finds both names for the unit. The decoder recovers 128 pairings and 18 adjoints, accepts 144 correct scalar actions and rejects 1,098 incorrect ones. These tests supply the axis and doubling in coordinates. They do not check the construction of those relations from incidence or the return condition itself.

The [one-face controls](face_examples.py) use 25 points, two names for each output and both starting orientations. The two-step calculation returns all 1,250 ordered entries, including 72 zero inputs. Negating either argument agrees in every case. Omitting negation changes 704 outputs, omitting inversion changes 896 and transposing the comparison changes 320. Of 50 displacement tests, 20 fail when retaining the old motion after flipping incidence. The adjusted motion passes all 50. The tests compute opposite and reciprocal in coordinates and check constancy on five probes. They do not establish the general return law or instantiate all its hypotheses.

The [calibration trials](calibration_examples.py) use the same coordinates with four additional points, both starting incidences and seven coefficients \(0,\pm1,\pm2,\pm1/2\). They compute the readout from two determinants and check the predicted link relation on 11,774 ordered tests. The 14 trials gave two exact returns, two universal relations and ten nonempty relations disjoint from the original contacts. The switched readout reproduced the original contacts at coefficient \(-1\) for both signs. These are finite coordinate checks. They do not verify the Lean terms.

The [direction checks](orientation_examples.py) use 49 points and four choices of response and readout. The selector inspects only the table and coordinate geometry. All 384 tests using different interior points and names of the two marks agree within each case. All 9,604 ordered cell tests recover the intended face, its mate and a fixed second application, including 272 zero entries. The selector changes 3,520 entries across the two switched cases. A control inverts a conjugate pair of off-diagonal entries of the compact table. This preserves every sampled contact and diagonal entry and survives the selector unchanged. Each of the four full readouts disagrees with that table.

The [single-table tests](symmetry_examples.py) use \(s^2=-3\). Take zero and the signed axis points with coefficients \(1,s\). For each table, diagonal agreement leaves 65,536 candidate functions on these nine points. Testing all ordered entries leaves 32 functions, of which eight preserve the pairing. Adding the four columns with coefficients \(\pm s/3\) permits precisely those eight functions to extend, each uniquely. Reversing the order gives the same counts for the conjugate pairing. Replacing \(s\) with \(2s\) on the original axes also leaves eight maps per order. The tests separately check 768 normalized comparisons and both inverse laws on 25 points with two names each, including 64 compositions and 512 triples. These calculations cover the specified samples only.

The [centre tests](center_examples.py) search for permutations using only the ordered entries of each finite table. On \(\{0,1,-1,i,-i\}^2\) each face has 32 such permutations, 16 of exact order four and two central ones of exact order four. Their common square reverses every point. On the nine-point real restriction the counts are 8, 2 and 0. These are finite samples, with no exhaustiveness claim about scalar fields. On the larger sample, the line and orthogonality tests agree with coordinates on all 1,250 ordered pairs across the two faces. Searching the 576 possible permutations of the two axis lines on each face leaves four pairs of motions per face. Contacts with these lines distinguish all 25 points. Nonunit scales can leave the grid, so the tests check those witnesses separately by exact rational arithmetic. The 1,250 dual entries agree, including 144 zeros.

The [selective reversal tests](converse_examples.py) use exact Gaussian rational arithmetic on 41 points. Each face changes at 224 of 1,681 positions. All 32 permutations preserving the ordered table survive, the constant row and the contacts agree, and both round trips return every entry. The common square comes from the permutation search. Reciprocals use coordinates, so this finite test does not implement the whole quantified dual formula. Reversing only the labels \(8i,-8i\) fails compatibility with the same reversal on the partner. Among the 128 choices of which of seven conjugate pairs to reverse, only the original passes the turn equation on all 21 shifted scalars. The rotated scalar may leave the sample. Both input orders are tested there by exact evaluation.

The [length tests](length_examples.py) enumerate all attainable strict intersections on 41 points. Both contact relations yield 1, 41, 25 and 1 distinct sets at depths zero through three. Repeating some point names leaves these counts unchanged. Both choices of turn recover all 1,681 compact cells, including 88 zeros. Stopping one cut early changes 1,593. Each projective numerator also agrees with the independent minor calculation. The partner agrees throughout using a group search and coordinate reciprocal.

Only the second trace detects the 224 selective reversals in this sample. Negating each output whose real and imaginary parts are both nonzero preserves both round trips and commutes with the quarter turn. The two-trace test catches all 784 changed compact entries. Eight reconstructions across both faces recover the originals, including predicates with missing and multivalued cells. These finite tests supply coordinates for lengths, scalar arithmetic and the inverse. They do not test the full marked geometry or discover a scalar field.

The [displacement tests](feedback_examples.py) use 41 points, both signs and every available initial contact. All 3,362 cells agree, including 176 zero outputs. The 7,216 contact paths exclude blank directions. The unrotated and quarter-turned measurements give 13,448 trace equations in total. Stopping the actual motion one step early changes 2,320 cells across the two faces. This differs from stopping the two real traces early and still combining them as though three steps had occurred. The tests also cover rescaling by 2 and −1, the stationary exception and an incorrect output at each live comparison.

In the [mixed cubic tests](mixed_cubic_examples.py) the 41-point sample retains the unit, contacts, diagonal values, equality partition, all 32 point actions and both round trips using coordinate reciprocal. Each face changes at 784 positions. On the 21 shifted inputs the mixed cubic passes all 441 product tests and the quarter-turn test. The trace detects its 12 departures there. Full reversal preserves every trace and fails the turn test at 20 of the 21 inputs. These are finite calculations. They do not test the full quantified dual operation or prove the general criterion.

The [exchange tests](transport_examples.py) use the coordinate response on 41 points. Two names for each point give 6,724 named positions. Connecting them by exchanges in two frames gives 21 classes, exactly the partition obtained independently from the pairing. Intermediate positions and scalar probes can leave the grid. The label procedure reproduces 882 scalar products. There are 1,248 nonzero pairings and 433 orthogonal positions. The reversible construction uses a transverse direction 336 times and passes 4,992 inverse checks. Using the first labels to rebuild the responses gives 8,405 matching movements and leaves all 1,681 second-pass labels unchanged. The finite reconstruction obtains the two coordinates of the output from a frame and checks two additional directions. The general theorem quantifies over every direction.

Conjugating just the readings for which neither input has unit norm changes 736 cells on each face. The altered tables retain the entire sampled unit column, contacts, diagonal readings, moduli, adjoint reversal, all 32 point symmetries and both coordinate round trips. Reversible exchanges detect all 736 changed compact entries. This tests a specific supplied response on coordinates. It does not enumerate the possible response families of a finite contact graph.

The [chart tests](chart_examples.py) construct the translation by changing one image of an adapted basis. They check the inverse in both directions, a second basis at infinity, rescaling, and removal of a multiple of the input line. Both signs give 1,681 matching ordered readings on the 41-point sample, including 88 zero levels per sign. The mixed cubic differs on 784 positions per sign. Among counts from zero through eight, only three agrees with the forward area at the indicated marks. These finite checks use Gaussian rational coordinates and do not verify any Lean term.

The [contact section tests](section_examples.py) include three different checks.

* On the plane over the field of three elements, exhaustive enumeration starts with 6,561 ways to choose the columns subject to the radial exclusion. Requiring all rows to be contact rows leaves the blank predicate and two nonempty ones. Either nonempty predicate recovers the correct row for all 81 linear maps and nine inputs, giving 1,458 comparisons. This small plane tests the section argument only. It is not a model of the full marked geometry.
* On the 41-point Gaussian rational sample, three perpendicular motions give 10,086 correct readings across both faces, including 528 blank readings. Changing each proposed scalar by one fails a contact test in every case. At the compact unit pair, ordinary contact comparison without the perpendicular motion gives 16 in place of 8. The finite tests solve for contact positions in coordinates. They do not quantify over the whole infinite plane.
* Each finite table separately has 32 order-reversing permutations. Requiring the square to equal its group half turn selects the same four permutations on both tables. Exactly these four send every point to a perpendicular point. All eight pairings of a selected reversal with a central quarter turn anticommute on each sample. This count concerns the chosen finite samples only.

The [slide examples](slide_examples.py) test both contact signs with exact arithmetic.

* The full plane over \(\mathbb F_9\) gives 12,960 restricted row comparisons, 104,976 checks of moving a scalar across the perpendicular comparison and 32 closed paths. Only four of the eight nonzero scalars are squares, so this plane tests part of the argument.
* Both \(\mathbb F_9\) with conjugation and \(\mathbb F_5\) with the identity involution have two square roots of \(-1\). In the latter plane either root \(i\) gives \(x=(1,i)\) with \(Rx=ix\). Its line has no contact with \(x\). After adjusting the sign it contacts \(e\) and cannot be turned onto the axis. The four root and sign choices in the first plane all separate the two rows and have the required contact at this point. This checks a local implication only.
* For each sign the Gaussian rational sample yields 13,552 slide comparisons, including 370 true contacts. The test accepts the eight unit marks among 44 candidates. A mark at twice unit length has an axial contact but fails normalization. Replacing the slide by translation after doubling breaks the two-ended comparison.

The [crossing examples](crossing_examples.py) use additive motion labels on \((\mathbb Z/n\mathbb Z)^2\) for \(2\le n\le6\). They enumerate all 134 involutive linear adjoints in those groups. Both crossings together reach the entire group in 46 cases, including 42 where each crossing direction alone falls short. In 57 of the 88 proper cases the reachable set strictly contains the squares. The equivalence concerns coverage of the entire axis. It does not equate the two sets before coverage.

The duplicate-name check verifies 160 pairs of permutations. Of 100 raw double steps, 50 reach a different name for the desired row. The signed-root formula works on 181 distinct Gaussian rational squares with both available signs of the radius, including 19 zero numerators among 361 cases. These finite calculations test the identities and boundary cases. They cannot establish the field theorems or kernel acceptance.

The [finite return tests](revisit_examples.py) use two Gaussian rational input pairs, including one with a zero output. They construct 26 fresh representatives at the unit and the common diagonal bound, check 150 scalar probes, and verify both orders of each stored comparison. A sequence with delayed witnesses eventually contains them all. Separate snapshots can lose that property. For an old request with labels \(s,t\), reversing the pair requires an output \(u\) with \(u^2=s\bar t\). Two explicit requests require squares \(8\) and \(-8\), both impossible over the Gaussian rationals. These examples concern selected inputs and scalar probes only.
