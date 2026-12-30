# Selection of the kernel equation

**The intrinsic observation rule selects a unique ordered pair of readings for a fixed admissible unit.** Once the recovered scalar axes are written in coordinates, the two readings are

$$
K(x,y)=(1+h(x,y))^3,\qquad
L(x,y)=\operatorname{inv}_0\!\big((1-h(x,y))^3\big).
$$

Here $h$ is the recovered Hermitian pairing. The [reciprocal convention](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticCubic.lean#L47) sends zero to the blank row. Multiplicative cancellation is used only away from zero. These equations determine the comparisons intrinsically. No identification with an external complete field or classification into families is required for this result.

## Where uniqueness enters

1. The [named datum](../prior/ReturnSingleInput.lean#L8) implies the row condition by [op_prior](../../work-intrinsic-return-one-phase/ReturnOneLiteral.lean#L86) and [rw_joint](../../work-intrinsic-return-row-datum/ReturnRowJoint.lean#L69). This implication keeps the same relation Q.
2. [rax_raw](../../work-intrinsic-return-row-area/RowAreaResults.lean#L42) produces a mark and an ordered pair. For **any** pair of candidate tables satisfying the [observation rule](../../work-intrinsic-return-row-area/RowObservation.lean#L8) at that mark, every input and output triple belongs to one table exactly when it belongs to its corresponding selected table. The [uniqueness proof](../../work-intrinsic-return-row-area/RowAreaRigidity.lean#L82) compares the permitted changes directly. The 530-declaration dependency graph omits both cubic definitions, the general power comparison, and the calculation of the exponent.
3. [rax_readings](../../work-intrinsic-return-row-area/RowAreaResults.lean#L64) proves an equivalence for arbitrary candidates. Passing the rule is necessary and sufficient for agreement with both equations. Every cell has a reading unique up to row equality. The theorem also recovers the pair by applying the rule to the decoded contact relation equivalent to Q.
4. [rax_selection](../../work-intrinsic-return-row-area/RowAreaChoice.lean#L71) allows independent exponents. Together with [rd_terminal_iff](../../work-intrinsic-return-row-area/RowDepth.lean#L209) it makes the two tests exactly equality of each exponent with the row of $(e+e)+e$. The three is internal. No list of possible geometries or common power is assumed.

For the compact face, put $q=1+h(x,y)$. The [cycle test](../../work-intrinsic-return-row-area/RowAreaRule.lean#L77) fixes the coefficient of the displacement $A(v)=v+h(v,y)x$. Reading the displacement at its own output gives $qA$. In the [second reading](../../work-intrinsic-return-row-area/RowAreaRead.lean#L94), the two columns supply two factors of $q$ and the area multiplier of $A$ supplies one. The partner uses the opposite and the reciprocal. The [definitions of the resulting formulas](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticCubic.lean#L43) use intrinsic addition, multiplication and the same pairing.

## How to count assumptions

| Result | Outer mathematical hypotheses | Axioms in the archived dependency graph |
|---|---|---|
| Existence of a relation satisfying the named datum, [sgl_exists](../../work-intrinsic-return-one-contact/ReturnSingleLiteral.lean#L62) | 0 | 0 |
| Existence of a solution for some relation, [rax_model](../../work-intrinsic-return-row-area/RowAreaModels.lean#L42) | 0 | 0 |
| Existence and uniqueness for a given Q, rax_raw | 1, rows Q | 0 |
| Actual formula and re-reading, rax_readings | 1, rows Q | 0 |
| Exponent test, rax_selection | 1, rows Q | 0 |
| Simultaneous quarter turn and contact depth, an_from_rows and rd_from_rows | 1 each, the same rows Q | 0 |

The [binder and dependency report](selection.tsv) counts each outer proposition argument, with type and relation arguments shown separately by subtracting that count from the total. The input is a bundled condition. For example, [the final lines of the datum](../prior/ReturnSingleInput.lean#L8) require a frame and a return test for every simultaneous paired movement. The frame includes symmetry, a shift, its required image, axial access, and a perpendicular turn with compatibility conditions. Counting these clauses as independent postulates would require a separate independence argument.

## Boundary of the result

The observation rule defines what counts as reading the geometry. The proof constructs admissible readings. It assumes no input kernel, candidate exponent, field, or chosen square root. The rule itself has content. [rax_counter](../../work-intrinsic-return-row-area/RowAreaJoint.lean#L66) exhibits a linear choice which retains the links and reproduces its own entries when the exponent is supplied. It fails the observation rule. Consequently bare agreement of the before and after tables does not perform the selection by itself.

Uniqueness here is pointwise at a fixed admissible unit. The same equation at different units does not require identical numerical labels. The [two positive models](../signed/SignedExactAdmission.lean#L253) rule out uniqueness up to even a total contact correspondence. The theory still uses Lean's logic and kernel.

## A binary relation and one recoverable distinction

The [literal test](../signed/SignedExactScan.lean#L10) starts with a relation $Q$ on a type $X$ and names $e,o$. The file imports only Init. The [dependency audit](combined.py) permits exactly thirteen other names in the formula’s transitive dependencies. They are `And`, `And.intro`, `Eq`, `Eq.refl`, `Exists`, `Exists.intro`, `False`, `Iff`, `Iff.intro`, `Not`, `Or`, `Or.inl` and `Or.inr`. The formula defines the relevant directions, triples and movements locally. For orientation, two names are aligned when one has a representative with the same row which is either the other name or has no common contact with it. The reference line consists of the names aligned with $e$.

The test asks for the following simultaneous conditions.

1. Contact is symmetric and $o$ has no contacts.
2. For each $x$ on the reference line, one test picks out exactly $x$ among the names on that line. Either contact with a point of the line does this, or alignment with some direction does.
3. Each point touching $e$ can be carried to the reference line by a total, onto contact correspondence.
4. On any two nonblank targets of the line, two successive placements to each target have compatible intermediate positions. The two paths must meet at a common mixed corner. Each of the six steps can have its own paired movement. The partners share a column within each set of three steps.
5. A total, onto symmetry of triples carries $o$ to $e$. A triple passes when its members are pairwise aligned or have a common contact.

There is no specified perpendicular axis, translation, chart, field, power, thermal response or history in this test. The movement and probe requirements remain substantive. In particular, the six placements occur in this alternative characterization. The proof from the original [named datum](../prior/ReturnSingleInput.lean#L8) recovers them.

The [case split](../signed/SignedExactProbes.lean#L71) uses the probes at the two distinguished names. A direction probe identifying $e$ also admits the blank, forcing $e=o$. Testing that direction against itself then identifies every name with the blank. In the other case $e$ has a contact on its own line. The blank has no contact, so its probe supplies a direction outside that line. The same two probes now furnish the contact and the transverse direction needed for the movement argument.

Follow two steps $e \to i \to k$ with a shared partner column, where $k$ touches $e$. Condition 4 applied with the two targets equal supplies at least one such path. The [frame proof](../signed/SignedExactProbes.lean#L71) works for **every** such middle $i$. The two steps may use different movements. The [shared column lemma](../signed/SignedAltRectangle.lean#L38) puts both steps into a single comparison-preserving pair. Its action transports distinguishability of names from the reference line to the middle. Moving the shift and the grid retains the same blank $o$.

At this stage the proof uses neither the named datum nor the definitions of scalar sum, product or pairing. The [next step](../signed/SignedExactProbes.lean#L121) uses [derived arithmetic to recover the interchange](../../work-intrinsic-return-row-interchange/InterSwap.lean#L106) and obtains the named datum and a marked direction before constructing a kernel. The recovered unit is on the original reference line. Its name can differ from $e$.

The forward proof passes from this interchange to [local squares](../../work-intrinsic-return-row-datum/ReturnRowBase.lean#L101) and then to [the named datum](../../work-intrinsic-return-local-squares/ReturnBareMarked.lean#L88). In the [reverse direction](../signed/SignedExactProbes.lean#L132), the row geometry factors each live placement into two steps. Commutativity of the paired movements gives the common corner. A transverse direction detects the blank, and a contact distinguishes each live name.

The [recorded dependencies](combined.tsv) include 437 declarations for the frame, 2,139 for the forward recovery and 2,519 for the equivalence. Both directions avoid the earlier table solution `rf_solution`, the ordered pair `rax_solution` and the cubic formulas. Generic relations such as `Links` still occur in the proof of a shift. The [audit](combined.py) checks each stage separately.

The [result for arbitrary relations](../signed/SignedExactProbes.lean#L211) is

$$
\operatorname{datum}(Q)
\quad\longleftrightarrow\quad
(\exists e,o,\ \operatorname{scan}(Q,e,o))\ \land\
(\exists x,y:X,\ x\ne y).
$$

A [second characterization](../signed/SignedExactProbes.lean#L227) starts at the previously proved row conditions. They suffice exactly when there is a direction $k$ and a blank $a$ such that every possible result of multiplying a name on that direction by $k$, with $k$ acting as the unit, is the original name. This uses the relation defining multiplication by paired movements. The direction and the unit chosen by the original row proof can be different.

### Can a proposition rule out the null case?

[The one-point example](../signed/SignedExactNull.lean#L41) passes the literal test and can read False at its only point. No table on that carrier can read True. Indeed a true reading would give a blank $a$ with an answer at $(a,a)$. If all names coincide then the answer itself has a constant row, making $a$ a contact with itself.

[With the literal tests](../signed/SignedExactNull.lean#L65), the named datum holds exactly when some table on this carrier can read True at some point. The witness table may be arbitrary. Its sole job in the forward construction is to exclude collapse. The selected pair comes from $Q$.

[The recording proof](../signed/SignedExactNull.lean#L105) keeps the original probes, the normalized reference on the same line, the geometry, both returned tests on the decoded faces, the two readback laws, and the simultaneous scale and power result in one two-table record. The construction does not derive the movement requirements from the existence of a true assertion.

## Comparing two orders at two names

The [exchange test](../signed/SignedExactExchange.lean#L10) is a second formula on the same binary relation. It uses a reference $e$ and a blank $o$. A paired movement $(H,J)$ consists of two total, onto correspondences. Each carries a point only to points aligned with the same directions. Whenever $H$ carries $x$ to $u$ and $J$ carries $y$ to $v$, contact of $x,y$ implies contact of $u,v$.

Compare any two such pairs $(H,J)$ and $(A,B)$. For $s=e$ and $s=o$ require

$$
H(s,u)\ \land\ A(u,y)\ \land\ A(s,v)\ \land\ H(v,z)
\quad\Longrightarrow\quad z=y.
$$

This tests **all** possible outputs, even when a movement has several witnesses. Equality of contact rows alone would leave the output names undecided.

The remaining requirements are symmetry, a blank, some aligned pair in contact, some direction outside the reference line, a contact symmetry carrying each neighbor of $e$ onto that line, and a symmetry of triples carrying $o$ to $e$. For every point $a$ on the line require either a blank row or a single paired movement whose first member takes $e$ to $u$ and $u$ to $a$ for some $u$. Different targets may use unrelated movements.

The [joint proof](../signed/SignedExactExchangeProof.lean#L52) draws two consequences from the same equality.

1. Exchange the movement reaching a point with a change to an indistinguishable name. One order keeps the original name and the other can produce its replacement. Equality forces the two names to coincide. At the blank the identity movement suffices.
2. Take the two movements for targets $a,b$. Applying each movement to the other’s intermediate point gives the two possible mixed corners. The order test identifies them. The partners are onto, supplying both shared columns. This derives the six simultaneous placements.

The [two tests are equivalent](../signed/SignedExactExchangeProof.lean#L119) at fixed $e,o$ when $e$ is live. The exchange test itself forces that liveness. Its [existential form](../signed/SignedExactExchangeProof.lean#L155) is equivalent to the named datum. The first equivalence uses 152 declarations and precedes even the definition of the scalar product operation in its dependency graph.

### Multiplication before the chart

For scalar names $a,b$ aligned with $e$, let $a$ act on $b$ by any paired movement taking $e$ to $a$. A coefficient with the blank row returns the blank row. This is the [existing definition of multiplication](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticAction.lean#L80). The [direct proof](../signed/SignedExactMultiplication.lean#L24) uses five conditions only.

* Contact is symmetric.
* The row at $o$ is blank.
* Universal alignment with $e$ is impossible.
* Each scalar name has the blank row or is reachable from $e$ by one paired movement.
* The two orders agree at $e$ and $o$.

The product has one literal output on the line. It is associative and commutative with identity $e$, and it vanishes exactly when at least one input is $o$. For each $a\ne o$ on the line there is exactly one inverse $b$ in either order. For **all** points $x,y$ the inverse satisfies

$$
a\cdot x=y\quad\longleftrightarrow\quad b\cdot y=x .
$$

Here the two sides denote relations. Single-valuedness on the entire carrier is a separate issue. The [application to the exchange test](../signed/SignedExactMultiplication.lean#L150) uses the original reference as identity. The unit selected for the final tables may be another name on that line.

Filter the [dependency ledger](declarations.tsv) by `action_algebra` to inspect the 90 inputs, including 42 theorems. There is no addition, Hermitian pairing, chart, kernel formula, triple movement or requirement for repeated placements in this proof.

### The scalar line alone

The [standalone proof](../signed/standalone/Actions.lean#L133) uses the same multiplication relation on a directed contact table with a blank $o$. For a reference $e$ it proves the following equivalence.

| Conditions on movements | Equivalent conclusion on the scalar line |
|---|---|
| Every scalar has a blank row or is reached from $e$ by one paired movement, and the two orders agree at $e$ and $o$. | Every two scalars have exactly one product on the line, with the same literal answer in either order and no other answers anywhere. |

Why does this control zero? Suppose $y$ is aligned with every point. Enlarge the identity by allowing just the additional move $o\to y$, with the identity as partner. This preserves direction profiles and every positive contact because $o$ has no outgoing contact. Comparing with the identity at $o$ now permits both $o$ and $y$ as answers, so [they must coincide](../signed/standalone/Actions.lean#L97). Since all movements preserve direction profiles, a movement goes to the blank exactly when it starts there.

At $e$, take movements reaching $a$ and $b$. Their two orders compute $ab$ and $ba$. Comparing both with a fixed run of the opposite order also gives uniqueness. Conversely, existence of $ae$ gives access to $a$ whenever its row is live. Commutativity and uniqueness give the order test at $e$. The blank coefficient has the blank as an output by definition. Commutativity and uniqueness then force every movement to fix $o$.

[Composition proves associativity](../signed/standalone/Actions.lean#L193). If $a$ is nonzero, choose a movement reaching it. The movement is onto, so $e$ has a preimage $b$. Thus $ab=e$, and the product laws give the reverse order, uniqueness, and the inverse action on the line. No scalar operation is supplied. [Universal alignment with the reference](../signed/standalone/Actions.lean#L118) is equivalent to the collapse of every name to $o$. Any distinction therefore excludes universal alignment. Producing a specific outside point remains a stronger constructive requirement.

The [21 axiom lists](../signed/standalone/actions-check.txt) come from checking this file on its own with Init. The [same five proofs](../signed/SignedExactActions.lean#L21) also enter the combined replay. The verifier compares their source blocks after accounting for the signed name prefix. This proof addresses the scalar line. The result for arbitrary points above gives the stronger inverse relation on the whole state.

### What still has to be imposed

* The [three-point example](../signed/SignedExactRotation.lean#L20) has exactly the contacts $(e,e),(e,z),(z,e)$ and a blank $o$. It satisfies all other clauses of the original scan, including the six placements and the triple symmetry. No contact symmetry takes $z$ onto the reference line. The live point $z$ has no loop, while the only live point on the line has one.
* The [field extension example](../signed/SignedExactSquareGap.lean#L20) has the exact order law and the other conditions of the exchange test except the repeated-placement requirement. It refutes the universal test for two steps sharing a column. A repeated movement would supply both steps by using an inverse image of $e$ under its partner. Thus exact order alone cannot supply this clause.

The [recording theorem](../signed/SignedExactExchangeReturn.lean#L24) covers every middle $i$ of a two-step path with a shared column ending at a contact of $e$. At least one such path exists. For each such $i$, the record includes the initial test, the 125 geometric clauses, the readback rule and the same exchange test on both decoded faces at $i,o$. The observation test recovers the same two tables and fixes the two scales and both exponents. The [closed model](../signed/SignedExactExchangeReturn.lean#L74) requires no carrier or premise from the caller.

## What an outside point supplies

Remove only the clause $\exists b,\ \neg\,\mathrm{Aligned}(e,b)$ from the exchange test. Keep the other clauses, including the aligned contact. Call the [resulting condition](../signed/SignedExactLocal.lean#L22) $W(Q,e,o)$. The [equivalence](../signed/SignedExactLocal.lean#L31) checks exactly what changed. All results in this section concern this particular comparison.

### Before constructing a second direction

The [blank argument](../signed/SignedExactLocal.lean#L43) identifies the unique point aligned with every direction. If $e$ were aligned with every point, each placement from $e$ would end at that blank. The existing aligned contact precludes this collapse. This gives the negation of universal alignment. In particular, the inverse relation proved for the whole state above is available directly from $W$.

For [each specified point](../signed/SignedExactLocal.lean#L66) $x$ one can prove that it is on the reference line or that it lies outside. A triple symmetry $G$ carrying $o$ to $e$ takes a triple with the blank repeated to one with the reference repeated. Thus every point lies on the line or shares a contact with $e$. In the second case, alignment would force $x=e$ by the distinctness of scalar names. Pull $x$ back along $G$. The preimage can be tested for blankness by the same triple comparison and the repeated placement test. A blank preimage forces alignment, while a live preimage excludes equality with $e$ in this case.

Together these facts give [double negation of the full test](../signed/SignedExactLocal.lean#L101). If every outside witness led to a contradiction, the pointwise comparison would put every point on the line.

A [shared-column path](../signed/SignedExactMiddle.lean#L24) also exists already. Carry the given aligned contact onto the line through $e$, then apply the repeated movement to the resulting neighbor of $e$. For **every** middle point $i$ obtained this way, the [selection theorem](../signed/SignedExactMiddle.lean#L73) proves

$$
(\exists K,L,\ \mathrm{solution}(Q,i,K,L))
\quad\longleftrightarrow\quad
(\exists x,\ \neg\,\mathrm{Aligned}(e,x)).
$$

A solution at any mark gives the row condition and restores the full test at the original reference. It therefore forces both scales to equal $i$ and both powers to equal $(i+i)+i$ in the observation test at each such $i$. This implication preserves the distinction between determining the parameters and exhibiting a pair.

### Pairing before a transverse direction

Under $W$ alone the [pairing](../fold/FoldPairing.lean#L120) has exactly one scalar output on every input pair. The [adjoint and its reversal law](../fold/FoldAdjoint.lean#L21) come from the two orders of the paired movements. The [local length theorem](../fold/FoldAdjoint.lean#L87) shows that a diagonal value is self-adjoint and vanishes only at the blank. Its use of a chart is conditional within the proof, as detailed in the [guide](../fold/README.md#what-the-local-comparisons-determine).

Full exchange is then [equivalent](../fold/FoldOrthogonal.lean#L47) to the existence of a nonblank orthogonal pair. Equivalently, two rows share a positive entry and differ somewhere else. Both decoded faces reproduce this criterion and give the same pairing at the normalized mark. Their [contact values](../fold/FoldLevels.lean#L34) are opposite units. The [restriction argument](../fold/FoldOrthogonal.lean#L84) preserves the entire pairing on retained points, yet a nonblank orthogonal pair there is equivalent to the proposition controlling the restriction.

### Why pointwise tests do not settle the existential question

The [universal recovery rule](../signed/SignedExactDecision.lean#L55) has exactly the strength of excluded middle.

$$
\big(\forall X,Q,e,o,\ W(Q,e,o)\to \mathrm{datum}(Q)\big)
\quad\longleftrightarrow\quad
\big(\forall Z:\mathrm{Prop},\ Z\lor\neg Z\big).
$$

Here the quantifier over carriers ranges over Lean's small types. Both implications were proved with empty axiom lists. The equivalence supplies neither side by itself. The original named datum has a constructive model and its proof does not invoke this universal rule.

To see why the reverse test is sharp, start with a fixed model of the full exchange test and let $P$ be any proposition for which $\neg\neg P$ holds. Keep the contacts unchanged on the [restricted carrier](../signed/SignedExactSlice.lean#L22)

$$
X_P=\{x:X\mid \mathrm{Aligned}(e,x)\lor P\}.
$$

1. [Alignment and triples](../signed/SignedExactSlice.lean#L35) agree with their original readings. When three points all lie on the reference line, the alignment alternative for their triple needs no extra witness. [A symmetry exchanging the blank and reference](../signed/SignedExactSlice.lean#L81) keeps the line invariant.
2. [The order comparison](../signed/SignedExactSliceTest.lean#L25) also covers every movement on the restricted carrier. If two outputs differed in row, an actual proof of $P$ would transport both movements to the whole plane and contradict the original comparison. Double negation excludes that difference. Deciding row agreement on the original plane and distinguishing its scalar names gives literal equality.
3. [All the shorter tests hold](../signed/SignedExactSliceTest.lean#L57). The [named datum on this carrier](../signed/SignedExactSliceTest.lean#L94) is equivalent to $P$. Any reference chosen by that datum must have a point outside its own line. Those two names cannot both belong to the original reference line, so one of them supplies $P$.
4. Take $P=Z\lor\neg Z$. Its double negation is provable for every proposition $Z$. The [restricted state](../signed/SignedExactDecision.lean#L27) comes with a candidate mark. Existence of a solution there, or even at any mark, is equivalent to $Z\lor\neg Z$.

The [record on both faces](../signed/SignedExactDecision.lean#L73) relates this universal rule to the existence of an outside witness for every shorter test and to a reading point for every proposition on either table. Recording the equivalence keeps its implications intact.

### Reading a second direction from one table

Take a table $U$ with contact relation $Q$, and suppose the local exchange conditions $W(Q,e,o)$ hold. Suppose the whole blank row at $o$ returns $e$. For a direction $f$, compare the contacts of $o$ and $e$ against every point radial to $f$. The [one-direction criterion](../signed/SignedExactTableDirection.lean#L64) proves that the named datum holds exactly when there are such $e,o,U,f$ for which the two contact readings agree throughout that direction. This equivalence keeps the carrier and the given contact relation fixed.

Why does it work? A [live column and a ray missing it](../signed/SignedExactTableDirection.lean#L23) cannot both lie along $e$. If they did, the shared-column construction would supply a contact on that ray. At the blank row, preserving the directional reading makes the output column miss the ray. The [proof for a general entry](../signed/SignedExactTableDirection.lean#L48) permits a different blank and output. For output $e$ the only remaining alternative is that $f$ lies outside. An existing [productive reply](../signed/SignedExactTableDirection.lean#L91) supplies this comparison. With $W$ on the links of $U$, [whole comparison](../signed/SignedExactTableDirection.lean#L110) therefore recovers $U$ itself together with its dual at the return mark.

**Does preserving the unit already supply the ray?** The [restriction theorem](../signed/SignedExactTableSlice.lean#L39) starts with a genuine return and exchange on its links. Given $\neg\neg Z$, retain the points $x$ such that $x$ lies on the reference line or $Z$ holds. On retained pairs the compact table has exactly its old values, including the unit. Every such pair still has a unique answer on the line. Contact, the local test, thinness and distinguishable axis names survive. Each of the following four statements about the restriction is equivalent to $Z$.

* Some direction reproduces the blank and unit contact readings.
* The restricted compact table satisfies whole comparison.
* The two restricted tables solve the problem at the original mark.
* Some pair solves the problem at some mark on the restricted carrier.

The [closed example](../signed/SignedExactTableSlice.lean#L153) fixes one table before choosing any proposition $P$, then uses $Z=P\lor\neg P$. A [general rule](../signed/SignedExactTableSlice.lean#L170) supplying the missing direction under these local conditions is equivalent to excluded middle. This is a constructive distinction. Under a decision of $P$ the entire original carrier is present. The restriction argument makes no claim about a process required to retain every original point.

### One geometric witness for two clauses

There is a constructive alternative within the full test. The [quiet direction equivalence](../signed/SignedExactQuiet.lean#L75) replaces the aligned contact and the outside point together with one transverse direction $f$ whose ray has no contact with $e$. The [proof](../signed/SignedExactQuiet.lean#L22) moves the blank away from both rays and the contact column. Their preimages give three columns. The two rays meet at the blank, so they cannot both miss the contact column in this configuration. This forces an aligned contact. The converse constructs the transverse quiet direction from the original two clauses. The direction is an explicit witness in this formulation.

## From row equality to point equality

The [checked equivalence](../signed/SignedExactSelection.lean#L23) uses the axis condition supplied by the named datum. If a point on the marked axis and a second point have identical contact rows, they are equal. The argument applies to three kinds of output.

- A [constant row on either face](../signed/SignedExactSelection.lean#L118) recovers the exact unit. For a fixed pair of tables, [every admissible presentation](../signed/SignedExactSelection.lean#L140) has this same unit and one of the two decoded relations up to pointwise equivalence.
- Both [power tests](../signed/SignedExactSelection.lean#L157) pick the point $(e+e)+e$. The two successive sums stay on the marked axis.
- [Each table entry](../signed/SignedExactSelection.lean#L200) has exactly one output point. The reciprocal face treats zero separately.

The [existence statement](../signed/SignedExactSelection.lean#L218) combines these conclusions for some carrier. They do not imply that a bare relation has only one possible choice of mark before the tables are fixed.

## Varying scale and exponent together

At a fixed admissible mark, consider the two candidate readings

$$
u(1+h)^i,\qquad v\,\operatorname{inv}_0((1-h)^j).
$$

All four parameters are names in the geometry. The [simultaneous theorem](../signed/SignedExactPowers.lean#L156) starts with the named datum. On either recovered face the observation rule holds if and only if

$$
u=e,\qquad v=e,\qquad i=j=(e+e)+e.
$$

At the blank pair the selected tables read the unit. A successful scaled comparison must therefore supply power witnesses there. The [normalization argument](../signed/SignedExactPowers.lean#L47) derives the counting condition on each exponent from these witnesses. Since the unscaled candidates also admit the unit there, scaling sends that answer to the proposed coefficient. Literal uniqueness forces each coefficient to equal the unit. The remaining tests identify the exponents. This argument requires neither a prior choice of scale nor a list of allowed exponents. The [existence theorem](../signed/SignedExactPowers.lean#L189) supplies a model without any parameter.

## Arithmetic and verification of propositions

The [arithmetic theorem](../signed/SignedExactBits.lean#L204) recovers single-valued graphs on the marked axis for addition, subtraction, multiplication, conjugation and powers by internal counts. Subtraction solves $y+z=x$. A [two-sided inverse](../signed/SignedExactPowers.lean#L104) exists exactly for a nonzero scalar. Total unique relations in Prop do not by themselves give a computational choice function on an arbitrary carrier.

The [bit calculation](../signed/SignedExactBits.lean#L109) uses the same arithmetic on either table. For propositions represented by bits, negation solves $x+z=e$, conjunction is $xy$ and disjunction is $x+(e-x)y$. The theorem proves that a bit representing $Z$ exists exactly when $Z\lor\neg Z$. Verifying an already proved proposition needs no universal decision procedure.

The [recording theorem](../signed/SignedExactBits.lean#L63) places each proved statement at the end of any chain of the two recording operations and verifies that endpoint on both tables. In particular the named datum and the proposition that verified bits express truth are themselves verified on both faces. A conditional theorem enters with its hypotheses intact. The operation cannot turn $P\to Q$ into a proof of $Q$ without a proof of $P$. Lean's kernel and type theory remain part of the verification method.

## Quadrance and spread in the same unit

The [geometry theorem](../signed/SignedExactGeometry.lean#L158) has one proposition input, $\mathrm{ContactInput.datum}\ Q$. From it the proof obtains the two tables, a common unit and an origin. Write $H$ for either recovered signed pairing. The [point calculation](../signed/SignedMeasure.lean#L19) gives the complementary readings

$$
t=\frac{H(A,B)H(B,A)}{H(A,A)H(B,B)},\qquad q=1-t .
$$

Here $q$ is point quadrance and $t$ is spread from a point to the polar line of the other point. The [point test](../signed/SignedExactGeometry.lean#L42) requires precisely that both diagonal pairings be nonzero. The readings are self-adjoint, add to the unit, and are unique as names on the scalar axis. Incidence is equivalent to $t=0$, or to $q=1$.

For two lines use the determinant of the four pairings between their two spanning pairs in place of $H$. The [line test](../signed/SignedExactGeometry.lean#L67) constructs the poles and reduces the spread between lines to quadrance between those poles. The two diagonal determinants must be nonzero. The [model theorem](../signed/SignedExactGeometry.lean#L218) exhibits an input where the compact line measurement exists and its partner is undefined. A zero in the returned kernel does not license division by zero in either test.

The [region theorem](../signed/SignedExactGeometry.lean#L139) identifies the open unit ball as the greatest set closed under the [specified scalar contractions](../../work-intrinsic-return-row-order/ReturnOrderBall.lean#L45) with no blank answer in the reciprocal table on any pair from that set. There the returned answer multiplies $(1-h)^3$ to the unit in both orders. The ball contains the origin and a nonzero point, and excludes the unit point. This maximality concerns the reciprocal table. It does not assert that every normalizable point lies in the ball.

For any second solution presenting these same ordered tables on this carrier, [the unit and origin agree literally](../signed/SignedExactGeometry.lean#L93). Every signed pairing, point measurement and line measurement agrees at each input and output, including places where no reading exists. This conclusion does not identify arbitrary points with equal contact rows.

## One pair throughout the proof

The [common model theorem](../signed/SignedExactCommon.lean#L33) has no parameters or hypotheses. It constructs a relation and a single ordered pair of tables before quantifying over candidate equations, decoded relations or records. This order matters. Separate existence statements could use different units or examples for the different conclusions.

In that realization, write $P$ for the conjunction called `recovered` in the proof. It includes the named datum, the equations, the arithmetic graphs, the bit operations on represented propositions, explicit measurement cases, and the rule that both faces read back any recording chain. Decoding either table reproduces the same ordered pair under the observation test, fixes both scales and exponents, and preserves the point and line readings. Lean proves $P$ and proves that every chain starting at $P$ ends in a proposition verified on both tables.

The [readback equivalence](../signed/SignedExactCommon.lean#L24) also runs in reverse. If a chain starts at $Z$ and ends at $T$, then

$$
\operatorname{VerifiedBit}(K,T)\ \longleftrightarrow\ Z
\ \longleftrightarrow\ \operatorname{VerifiedBit}(L,T).
$$

So the proof of $P$ supplies its own verified record, including the readback rule. A record of an implication still reads back as the implication. The proof does not assume a record in order to establish $P$.

## Recovery from a single table

There are two ways of testing a single table. Both characterize the [named datum](../prior/ReturnSingleInput.lean#L8). The conditions in these tests explain what the word “return” has to cover in each theorem.

* The [fixed table criterion](../signed/SignedExactSingle.lean#L41) works on the original carrier. Its contact relation must agree with $Q$. It must have a constant row with value $e$. [Reconstruction](../signed/SignedRebuild.lean#L24) uses the unit, the contacts, a marked chart test and recovered lengths. Each reconstructed entry must agree in both directions with the original entry. Finally, if $x$ is on the scalar axis, no other name $y$ may have exactly the same full row. [Uniqueness](../signed/SignedRebuildInput.lean#L25) compares fixed tables at the same contacts and unit, entry by entry.
* The [second criterion](../signed/SignedExactSingle.lean#L93) permits a different carrier. One table $U$ supplies its own [dual](../signed/SignedLiteralDual.lean#L10). It must pass the whole comparison and a [point test](../signed/SignedLiteralPoints.lean#L10) on reflected columns. A correspondence covers both carriers, matches the unit, respects contact on one of the two faces and separates names on the original scalar axis. The [forward proof](../signed/SignedExactSingle.lean#L61) transports both tables through that same correspondence and produces distinct contact rows on the new carrier. The [duplication example](../signed/SignedNameAlias.lean#L42) explains why one must allow repeated names away from the axis.

Neither test has been deduced from equality of before and after readings alone. The first test contains a geometric admission condition. The second includes a test of replies to the whole comparison.

## What the recorded geometry proves

The [geometry index](geometry.tsv) pairs all 125 outer conjuncts of [the geometric statement](../signed/SignedReport.lean#L32) with the corresponding arguments of its proof. These are parts of one conjunction. The references in the last column are literal signed names used in those arguments. A local hypothesis or previously constructed witness may have no such reference.

The [recording equivalence](../signed/SignedExactSingle.lean#L152) quantifies an arbitrary proposition $Z$. Existence of a two-table record of the axis condition, geometric statement, readback rule and $Z$ is equivalent to

$$
\operatorname{datum}(Q) \land Z .
$$

The forward proof recovers the named datum using the solution in the second conjunct of the geometry and the separate axis condition. The reverse proof first derives the geometry and readback rule, then records them with the supplied proof of $Z$. Thus a record includes the justification of its own readback rule, and any extra claim still needs a proof. A [closed instance](../signed/SignedExactSingle.lean#L168) constructs a carrier and a record of the geometry and rule without any parameters.

The [expansion theorem](../signed/SignedExactSingle.lean#L127) starts from the named datum. One presentation supports the six placements, the quarter turn, a response at $(3,2)$ at each point and responses at $(2^{k+1}+1,2^{k+1})$ for arbitrarily large $k$. Every nonempty finite batch admits a larger batch there. This is an existence assertion for extensions. A compulsory evolution would also have to specify which comparisons a realized history performs.

## Which finite extensions recover the datum?

Under the local laws the [extension criterion](../fold/FoldBatch.lean#L117) asks only about the relation. Every finite $S$ embeds by inclusion in a finite $T$. For each $x$ in $S$, some $y,u$ in $T$ have $Q(y,u)$, no point of $S$ touches $u$, and $x$ and $y$ agree at every probe aligned with $e$. For $S$ containing only $e$, a shared contact on the line and the new contact at $u$ recover the two-row pattern. Conversely, the [selected tables](../fold/FoldBatch.lean#L77) supply one such $T$ containing all outputs on old inputs on both faces. Each $u$ also misses all those outputs. The scalar readings of $x$ and $y$ agree on both faces in both orders. A [closed example](../fold/FoldBatch.lean#L143) records a strict extension rule and the readback law.

The [compact iteration](../fold/FoldGrowth.lean#L107) from the blank, reference and a scalar contacting the reference retains old points and strictly expands forever within the reference line. None of its stages can store the ordered comparisons for any stage of this iteration. Even the [two ordered pairs](../fold/FoldStore.lean#L78) of emissions $(o,o)$ and $(o,e)$ force a point off the line when stored. The [universal implication](../fold/FoldGrowth.lean#L163) from the specified local table laws and strict growth on every inhabited finite input to the named datum is equivalent to excluded middle. The proof assumes neither side. See the [construction and limitations](../fold/README.md#what-a-growing-record-has-to-reproduce).

## From a symmetry of the table to ordered comparisons

For a table passing whole comparison, the [unmarked symmetry test](../fold/FoldRecorded.lean#L31) is equivalent to the named datum on its contacts. When two answers are both live or both blank, one comparison in opposite orders must return two answers in the same orbit under paired symmetries of the entire table. At a given return the [unit-column version](../fold/FoldEcho.lean#L75) suffices. The [criterion for a general relation](../fold/FoldReproduce.lean#L57) retains the contact correspondence and distinction of scalar names.

The [orbit classification](../fold/FoldOrbits.lean#L42) uses both the dilation probes and the blank status in each position. For mixed pairs the two reversed answers cannot be in the same orbit. Nevertheless the [four exact readings](../fold/FoldReproduce.lean#L32) are reproduced for **every** pair of answers, with one new pair on both faces. This is consistent with the [older joint comparison](../../work-intrinsic-return-continuation/ReturnNextLaw.lean#L37), which asks about labels. The [proof guide](../fold/README.md#when-an-old-comparison-returns-as-a-new-pair) distinguishes the hypotheses of each result.

## What whole comparison adds

On a table $K$ passing the [whole comparison](../../work-native-total-comparison/NativeTotalCompare.lean#L46), the [row conditions](../signed/SignedExactAdmission.lean#L46) on its contacts already imply the named datum. Any solution on those contacts can be [returned to the actual mark](../signed/SignedExactAdmission.lean#L24) with $K$ and its own dual. The datum is equivalent there to the [reflected column test](../signed/SignedExactAdmission.lean#L60), to the [six placements at the returned unit](../signed/SignedExactAdmission.lean#L67), and to obtaining even [one reconstructed answer](../signed/SignedExactAdmission.lean#L75). Reconstruction still contains the marked chart condition.

The [finite comparison](../signed/SignedExactAdmission.lean#L100) tests one productive reply on all ordered pairs of old names. Its finite extensions contain the answers and store ordered probe comparisons. The [storage condition](../../work-intrinsic-growth-closure/ClosureStore.lean#L60) has real content. Both the [real example](../signed/SignedExactAdmission.lean#L195) and the [skew example](../signed/SignedExactAdmission.lean#L223) pass whole comparison, force exact unit scale both on answers and on the full graph, and preserve all old entries while strictly enlarging every nonempty finite batch. Neither has a solution on its contacts at any mark, even through a total contact correspondence. One retains the response at $(3,2)$ everywhere and loses the ordered product condition. The other retains the ordered products and loses the response at $(3,2)$. Neither is a counterexample to the joint selection theorem.

[Two positive models](../signed/SignedExactAdmission.lean#L253) satisfy the named datum on both faces but disagree on the question $r^3=e+e$ at their marked inputs. The [invariance proof](../signed/SignedPathModels.lean#L53) rules out every total, onto contact correspondence between any face of one and any face of the other. This is an internal obstruction to uniqueness of the underlying geometry. It is compatible with uniqueness of the ordered equations at a fixed admissible unit.

## Logical equality and equality of readings

For any solution, [the complete readings](../signed/SignedExactLogic.lean#L20) on opposite faces agree at every point exactly when $P\leftrightarrow R$. This works even when there is no supplied decision of either proposition. The same comparison holds at [independent recording endpoints](../signed/SignedExactLogic.lean#L39). If actual bits are present and the scalar names are distinct, [equality of their points](../signed/SignedExactLogic.lean#L83) also means precisely logical equivalence.

A context $C:\mathrm{Prop}\to\mathrm{Prop}$ [preserves agreement](../signed/SignedExactLogic.lean#L49) exactly when it preserves logical equivalence. If *all* contexts must preserve agreement, one may use $C(Z):=(P=Z)$. [Unrestricted substitution](../signed/SignedExactLogic.lean#L71) is therefore equivalent to the principle of propositional extensionality. The proof of this equivalence does not assume the principle.

In the [finite-deletion question](../signed/SignedExactLogic.lean#L118), a surviving failure makes the remaining universal and False read at precisely the same zero point. Their equality as propositions would require agreement for every context. The [historical literal equality](../logic/README.md) retains its separate status.

The [truth and division record](../signed/SignedExactTruth.lean#L91) gives three further equivalences on the selected pair.

| Requested operation | Equivalent principle |
|---|---|
| [Some point reads each proposition](../signed/SignedExactTruth.lean#L20) | Excluded middle |
| [The proposition is literally the unit test at its reading point](../signed/SignedExactTruth.lean#L34), for every proposition | Excluded middle together with propositional extensionality |
| [Function equality and pointwise equality have identical reading profiles](../signed/SignedExactTruth.lean#L56) for all small dependent functions | Dependent function extensionality at that universe |

These equivalences have empty axiom lists. Their stronger right-hand principles are not proved by the equivalences. A theorem with a proof can be recorded without a decision procedure for all propositions. The [division result](../signed/SignedExactTruth.lean#L70) gives literal point equality on the axis. With the zero convention, the quotient is zero exactly when either input is zero. For a nonzero denominator it is the unique solution of the multiplication equation.

## Proof search on the two tables

The [counting theorem](../core/RowCertificates.lean#L96) takes just a solution. It recovers the arithmetic report on both faces, including a checked cubic coefficient calculation and rejection of a wrong mixed coefficient. The [closed example](../core/RowExample.lean#L38) supplies the solution and records the report. The two tables disagree on contact of the unit with itself, even as their counting calculations agree.

The [unit comparison](../fold/README.md) now relates arithmetic proof search to reconstruction on one selected table. On the restrictions generated by true sentences the original unit and its neutral action survive. The [reconstruction of the unit](../fold/FoldUnitSearch.lean#L26) is equivalent to obtaining an accepted proof. The [current report](reflection-totals.tsv) and [additional declarations](reflection.tsv) extend the archived counts below.

For the larger search language, the [geometric endpoint](../ProbeLimits.lean#L68) separates double negation of a successful stage from exhibiting one. The [closed comparison](../core/Contact.lean#L101) identifies the missing implication for streams generated by supported closed formulas. The two [completeness claims](../core/SearchCore.lean#L1798) remain proposition definitions. The [proved equivalences](../core/SearchCore.lean#L2422) identify their strength. Neither claim is counted as a theorem.

The [input assembler](../core/replay_inputs.py) moves the local arithmetic syntax from `Drk.Logicality.NativeArithmetic` to `Concise.ReplayArithmetic` to keep the ban on archived external namespaces intact. The [coverage report](search-coverage.tsv) lists both names. In the [certificate translation](../core/Certificate.lean#L111) the equality tests coincide by reduction. This avoids a generic comparison proof whose transitive dependencies included the three standard axioms.

## Combined kernel audit

Lean 4.29.1 checked the [complete signed sources](signed-coverage.tsv) and [21 search and probe modules](search-coverage.tsv) in one standalone comparison assembled by the [verifier](../signed/verify_bridge.py). The [command reader](../signed/bridge-stream.txt) sends the combined proof body through Lean’s parser and elaborator one command at a time. It keeps the environment and releases command metadata after checking diagnostics. The receipt pins both the temporary driver and the input stream. Project modules are never compiled or imported as binaries. The verifier uses Lean's metaprogramming library to load the archived proof terms and inspect declarations. It supplies the pinned field normalization tactic during elaboration. Only the resulting terms and their dependencies can enter the proof replay. The diagnostic for a forbidden dependency reports the path from a checked declaration. For example, a generated pattern matcher in the [five-point construction](../signed/SignedShiftFive.lean#L25) reached `propext` through natural number bit operations. The checked version uses explicit option eliminators. It replays the proofs in a fresh kernel environment at trust level zero with no imported modules. It rejects axioms, quotient primitives, unsafe or partial declarations, and name conflicts. The kernel rejected a deliberately corrupted existence proof.

| Scope | Declarations | Theorems |
|---|---:|---:|
| Earlier archive | 14,313 | 11,278 |
| Additions including helpers | 2,395 | 1,810 |
| Combined replay | 16,708 | 13,088 |
| Explicit standalone declarations | 1,962 | 1,712 |
| Transitive dependencies including those declarations | 14,678 | 11,372 |

The last two rows are subsets of the combined replay. The 1,810 additional theorems comprise 1,464 signed results, 248 explicit search and probe results, and 98 helpers, including `Fin.isLt`. The premise inventory includes the helpers. The kernel also generated 121 additional recursors. For **every theorem in the combined replay**, the checker separately verified the proof at an arbitrary recording endpoint and the two VerifiedBit readings there. It checked the binders, the solution predicate, the original statement in the recording chain and the endpoint on both tables. This includes the recording rule itself. No dependency on propext, Classical.choice or Quot.sound entered these proofs. The computation of the audit relies on Lean software. It does not purport to derive Lean's inference rules from the comparisons.

The [premise inventory](../signed/standalone/bridge-premises.tsv) separates data from proposition arguments. The [receipt](../signed/standalone/bridge-receipt.json) includes the source and archived-term hashes, binder data, new dependency edges and replay counts. The [combined report](combined.tsv) reconciles these with the archived graph. The [signed coverage report](signed-coverage.tsv) distinguishes standalone checks from verification with all module imports.

## Rechecking the evidence

From the parent directory, run `python3 -B paths/combined.py` for the saved comparison. It validates the assembled source, compiler and archive fingerprints, recomputes the dependency closures and checks all five reports. It does not run Lean. To reproduce the kernel check on the configured host, `python3 -B signed/verify_bridge.py --run` uses the shared process lock and monitors the child RSS. It uses one worker, a 10 GB limit and no system-wide pressure test. The verifier stops on a competing Lean or Lake job, a failed process check or the RSS threshold. The original run used one worker and peaked at 967.6 MiB with a 2,048 MiB allocation limit and a 2,560 MiB RSS stop threshold.

From the parent directory, run `python3 -B paths/selection.py`. This verifies the hashes and source contents of both archived checks, compares every dependency edge to the saved cumulative graph, checks the declared premise counts and verifies that the first proof omits the formula calculations. The [uniqueness archive](../../work-intrinsic-return-row-area/Rigidity.zip) and [recovery archive](../../work-intrinsic-return-row-area/Recovery.zip) overlap. Their earlier independent kernel replays started at trust level zero. The Python audit reads those records without starting another Lean process.
