# The return datum in English

## The short version

> A state's relationships determine its rule of comparison. Applying that rule must return the same rule and a state that expresses it again, preserving the unit and every earlier answer.

The target is to derive the geometry from this requirement. Two claims need separate proofs.

* **Preservation.** If we know the rule and apply it, do all old answers survive exactly?
* **Recovery.** Can we reconstruct the rule from the resulting relationships themselves? In particular, what makes the reconstruction unique?

Merely carrying a copy of the old table forward would make the first claim easy. The second is the reason to study the reconstruction. The [original Lean condition](prior/ReturnSingleInput.lean#L8) remains fixed. It gives a precise mathematical target for the proposed wording. A new test for that condition only counts as a reformulation when both implications are proved, with any common hypotheses stated. It cannot supply a missing implication from the English principle.

## What is closed for the formal datum?

Start at either end.

* **Start with the relation.** The solution produces two faces of one comparison rule. Both reconstruct themselves. A trial on the original points recovers the blank and the shared unit. Starting from the contacts of either face and using that unit selects exactly the same ordered pair, entry by entry.
* **Start with the recorded solution.** Read just one fixed table, a trial on it and which contacts represent the original relation. [The reverse proof](fold/FoldClosure.lean#L74) recovers the formal datum without appealing to the assertion of recovery in the record. [A closed instance](fold/FoldClosure.lean#L108) proves that an admitted table and an actual output exist together.

Here a *trial* checks the constant row, the blank, paired symmetries on a reference line, the ability to move points onto that line and a compatible interchange of directions. It makes no prediction about the answer. [Reconstruction](signed/SignedRebuild.lean#L24) checks the geometric relationships of the table and computes its entries. These checks give the words “the state's relationships determine the rule” precise mathematical content.

There is one distinction about names. Giving a row two names away from the reference line can prevent the raw comparison procedure from returning any answer. [Lean verifies such an example](fold/FoldClosure.lean#L128). Using the distinct rows as points [preserves every input and output comparison on both faces](fold/FoldClosure.lean#L54). On that representation, [every finite sequence of full evaluations](fold/FoldHistory.lean#L71) preserves the answers and unit, and always allows a next evaluation. The theorem concerns the comparison rule. It does not require the realized history to grow at every step.

The uniqueness here is the [equation and its two tables at the recovered unit](signed/SignedExactSelection.lean#L55). [Different underlying relations](signed/SignedPointReport.lean#L105) can realize that equation.

## Proposed wording

> The relationships of a whole state express a rule of comparison. When applied to that state, the rule must return itself together with a state that expresses the same rule and permits it to be applied again. The original rule, the returned rule and the rule read from the successor must agree at every corresponding input, in the same unit. Each earlier comparison must keep its answer.

Exact agreement excludes a change of scale. Whether each usable state has a usable predecessor and whether the realized record must grow are questions for proof.

## Which statement is called the datum?

The [named Lean datum](prior/ReturnSingleInput.lean#L8) expresses specific conditions on a relation. It already implies the [row sentence](prior/ReturnRowInput.lean#L8). From that sentence the [earlier proof](../work-intrinsic-return-row-arithmetic/ReturnArithmeticNegation.lean#L412) recovers a simultaneous four-step motion on every nonblank row. At the unit its path is \(e\to i\to d\to j\to e\), where \(e+d=0\), \(d^2=e\) and \(i^2=d\). The half turn changes the points while preserving comparisons when applied to both inputs. Rescaling all answers by \(d\) would instead change the unit reading.

The [audit of the earlier proofs](paths/README.md) traces both the half turn and the joint placements to the same row geometry. The paragraph at the top of this page is a proposed shorter principle. Deriving the relevant relational clauses from that wording is a separate question. A local premise in a proof about arbitrary tables can already be a theorem of the named datum.

## What would it mean for the rule to reproduce its own relationships?

Take any two answers \(x,y\) produced by the table, even if the original questions had nothing to do with one another. Can a **single** comparison, evaluated in its two orders, produce answers \(u,v\) that stand in the same relationship?

There is now a [test stated entirely in terms of the one table](fold/FoldRecorded.lean#L31). Take any two live answers, or two blank answers. Require a paired symmetry of the table carrying \(x\) to \(u\) and \(y\) to \(v\). Such a symmetry must preserve every output exactly in both orders, throughout the table. The two movements can differ. They must act consistently on all comparisons.

On a table passing the earlier whole comparison, this test is equivalent to the named datum on its contacts. The [shortest version proved here](fold/FoldEcho.lean#L75) only checks each live answer from the unit column paired with the unit. Passing the test recovers the two faces and [allows every inhabited finite record to grow](fold/FoldReproduce.lean#L79). The record includes the justification for reading the proof back.

**What happens if exactly one answer is blank?** Reversing the inputs gives adjoint answers, so the two new answers are blank together or live together. A paired symmetry preserves blankness in each position. It cannot send a mixed pair to the two new answers. Yet [the same four comparisons still agree](fold/FoldReproduce.lean#L32). Evaluating \(x,y\) and \(u,v\) gives identical readings on either face, in either order. This holds for every output name and preserves the unit exactly.

The pairwise statement allows reuse of inputs. The [finite storage theorem](fold/FoldRecorded.lean#L66) applies the same symmetry test to the fresh rows in an ordered store. The [record theorem](fold/FoldReproduce.lean#L79) gives such a store for any nonempty finite input. Whether a history must build it is a separate question.

The distinction affects the English proposal. Reproducing comparisons can cover every answer pair. Demanding an actual symmetry between the two pairs in the mixed case would exclude the constructed solution. The [closed example](fold/FoldReproduce.lean#L108) verifies both statements together. The [iteration theorem](fold/FoldHistory.lean#L71) makes the recovery test precise for the formal datum. Reading the English wording more weakly, as preservation alone, omits the reconstruction test.

## What preservation and growth can tell us

Here is a [table with a fixed unit and strict growth](fold/FoldMatching.lean#L31). It illustrates why the word *determine* matters. Take one blank and pairs of points numbered \(0,1,2,\ldots\). The first point of pair 1 is the unit.

| Question | Answer |
| --- | --- |
| One input is blank | The unit |
| The inputs are the two different members of one pair | The blank |
| Both inputs are the same member of pair \(n\) | The first point of pair \(n+1\) |
| The inputs belong to different pairs | The unit |

The blank is the only constant row. Every point has a distinct contact row. The table itself tells us to exchange the two members of pair 0. They are the only nonblank inputs that return the unit when compared with themselves. This motion fixes every possible answer, and moving both inputs leaves every comparison unchanged.

From any nonempty finite record, add the answers to all questions about its points. A highest numbered pair present gives a new answer by self-comparison. If the record contains just the blank it gains the unit. Every earlier answer survives verbatim. This is the project's existing [finite expansion test](../work-intrinsic-return-energy/ReleaseReturn.lean#L23).

Yet each nonblank point has exactly one contact, its partner. Two distinct rows can never share a positive contact. [Both the named Lean condition and whole comparison require such a shared contact](fold/FoldRetention.lean#L81). **This table is inadmissible.** [The proof rules out every candidate predecessor](fold/FoldHistory.lean#L96) under the existing reconstruction rule. The example shows how weaker tests can pass while admission fails. It gives no counterexample to closure for the formal datum.

## What one column can check

For the specific return procedure in Lean, [one column suffices for the evaluation step](fold/FoldColumn.lean#L111). There are still two global checks. An allowed substitution must preserve positive contacts, and the old table must be recoverable from that column using the paired movements. The proof establishes an equivalence for the return equation on arbitrary tables, including partial ones. It neither assumes nor derives the full geometric tests in this step.

## Where does the null case enter?

[Another formulation](signed/SignedExactScan.lean#L10) starts from a binary relation with a blank and a reference name. Each name on the reference line must be recoverable by one contact or direction test. The relation must also pass the [joint movement tests](paths/SELECTION.md#a-binary-relation-and-one-recoverable-distinction). These restrictions still allow a one-point state.

Under these tests, [any two distinct names suffice](signed/SignedExactProbes.lean#L211) to recover the named datum. The two names need not be chosen in advance as zero and one. To find a unit direction, follow two placements that share a column and end at a point touching the reference. [Every middle point of such a path](signed/SignedExactProbes.lean#L71) gives a frame on the original line with the same blank. This part of the proof uses no scalar sum, multiplication or Hermitian pairing. Equivalently, [some table on this carrier can read True](signed/SignedExactNull.lean#L65). The proof uses that reading only to exclude collapse. It derives the two selected tables from the original relation.

The [one-point example](signed/SignedExactNull.lean#L41) can read False. This is why the mere ability to state a proposition cannot do the work of a true reading. The [recording theorem](signed/SignedExactNull.lean#L105) puts the initial probes, their returned versions on both faces, the geometry and the rule for reading proofs into one record.

## Can we derive the six placements?

Yes, from [a different test on the same binary relation](signed/SignedExactExchange.lean#L10). Choose a reference and a blank. Compare the two possible orders of any two paired movements, starting at the reference or at the blank. In each case every possible final answer has to be the same point. Require also that every live target on the reference line can be reached by applying some movement twice. Each target can have its own movement.

[Comparing the orders](signed/SignedExactExchangeProof.lean#L52) forces the two intermediate paths to agree at their common corner. It also forces different scalar names to be distinguishable. These steps recover the simultaneous placements. With the other [contact and symmetry requirements](paths/SELECTION.md#comparing-two-orders-at-two-names), the test is [equivalent to the named datum](signed/SignedExactExchangeProof.lean#L155).

On the scalar line, [multiplication and its inverse](signed/standalone/Actions.lean#L193) need only a blank, a single placement for each live scalar and agreement in both orders. Contact may even be directed. To see why the blank is special, allow the identity to send it to a second point with the same directions. A blank has no outgoing contact to violate. Comparing with the identity forces the two points to coincide. [The proof for all points](signed/SignedExactMultiplication.lean#L24) also uses symmetry and exclusion of universal alignment. This proves multiplication before choosing either kernel. The [field extension](signed/SignedExactSquareGap.lean#L20) shows why the extra repeated movement still matters for the full solution.

## Can one observable change supply several geometric conditions?

Yes. Begin with a symmetry of collinearity. Suppose one pair of points touches on a common ray. The images still touch, but now lie on different rays. This single observation gives a contact on a ray, provides a second direction and, with the other movement tests, [recovers a motion taking the blank to the reference](fold/FoldCenter.lean#L78). It is important that the motion preserve collinearity everywhere. If it preserved every contact, alignment would remain unchanged too.

The [equivalent test](fold/FoldTwice.lean#L124) also changes how we check the order of paired movements. Start at the reference or the blank. Applying \(H,A,H,A\) must give exactly the same final point as applying \(H,H,A,A\). This says that repeating a composition agrees with composing the repetitions. Lean derives agreement of the two orders from this test and the other conditions. The blank, symmetry of contact, turning onto the reference line and repeated access along it remain explicit.

## What if there is no supplied point outside the reference line?

Keep all other [exchange requirements](signed/SignedExactLocal.lean#L22). The reference line cannot contain every point, and for any given point we can [settle whether it lies on that line](signed/SignedExactLocal.lean#L66). We can also [construct a candidate unit](signed/SignedExactMiddle.lean#L24). At every candidate obtained this way, [existence of the two tables](signed/SignedExactMiddle.lean#L73) is equivalent to producing an actual point outside the line.

These local laws already [determine a scalar comparison](fold/FoldPairing.lean#L120) for every two points. Reversing the points takes its [adjoint](fold/FoldAdjoint.lean#L55). Comparing a point with itself gives a [squared length](fold/FoldAdjoint.lean#L87), which vanishes exactly at the blank.

There is a [test for the second direction](fold/FoldOrthogonal.lean#L47) that only mentions entries in the original relation. Find two rows that both answer yes at one probe and give different answers at a second probe. Under the local laws this is equivalent to finding two nonzero points whose scalar comparison is zero. It describes relationships within a state. It leaves the question of growth from one state to the next open.

At the [recovered unit](fold/FoldLevels.lean#L34), the compact face reports contact when the comparison equals minus one. The reciprocal face reports contact when it equals plus one. Both return the same scalar comparison for every pair of points, including the same [nonzero orthogonal pair](fold/FoldLevels.lean#L87).

For all possible states together, a rule always producing such a point would [give excluded middle](signed/SignedExactDecision.lean#L55). Conversely, excluded middle would justify this rule. The proof [varies the carrier inside one model](paths/SELECTION.md#what-an-outside-point-supplies). It proves the equivalence without assuming either side. This result concerns the shorter exchange test. We still have a verified model and selection theorem for the named datum.

There is also a [way to combine two requirements](signed/SignedExactQuiet.lean#L75). Exhibit a direction outside the reference line along which no point touches the reference. Together with the other movement conditions, this forces the existence of a contact between aligned points. The original exchange test produces just such a direction.

An [equivalent way to combine them](fold/FoldZero.lean#L20) uses the reference comparison itself. Find a point other than the blank for which the comparison with the reference accepts zero and rejects the unit. The remaining movement and symmetry tests then give both the contact on the reference line and a point off it. The zero and unit tests here are statements about the original relation.

## Can a return supply the missing direction?

Yes, when it reproduces a particular comparison. Let the blank row of a table always return the reference point. Along one direction, compare the contacts made by the blank with those made by its output. If the answers agree all along that direction, the direction must lie outside the reference line. Together with the remaining local conditions and agreement on which pairs are in contact, [this test characterizes the named datum](signed/SignedExactTableDirection.lean#L64). A [productive reply](signed/SignedExactTableDirection.lean#L91) already gives the comparison.

The distinction matters even when each retained pair has exactly the original reading and the unit stays fixed. In a [restriction of one actual model](signed/SignedExactTableSlice.lean#L153), the rule that always supplies the missing direction from these weaker conditions would decide every proposition. The restriction can change which points are available. The result leaves open what more can follow from preserving all old points through a specified change of state.

There is also a direct argument from [two entries of the reconstructed table](fold/FoldSparse.lean#L25). Fix a column and an answer. If the blank row gives that answer and the reference row does not, the direction used in reconstruction must be outside the reference line, with no contact to the reference along it. Otherwise the reconstruction would permit exchanging the two rows. The proof uses blankness and a placement test at that direction. At an actual return, [the unit column and the unit answer](fold/FoldSparse.lean#L48) already give this distinction.

## Can one table describe the datum?

Yes, with precise tests. [One formulation](signed/SignedExactSingle.lean#L41) asks for a table whose contacts are the given relation and which has a constant unit row. Reconstruct the table from the contacts and the unit using the geometric test and lengths. Every answer must agree with its reconstruction. A name on the scalar axis must be distinguishable from every other name by its full row of answers. Together these conditions are equivalent to the named Lean datum.

There is an [equivalent way to check the scalar names](signed/next/SignedExactScale.lean#L220). Keep the contact, constant row and reconstruction tests. Take one value from the unit column and use it to scale every scalar. Can each output come from only one input? If so, the [zero-displacement test](signed/next/SignedExactScale.lean#L189) returns every input with its original name. The converse also holds. This checks the action on all scalars at one position. The [record](signed/next/SignedExactScale.lean#L241) recovers the test and the datum together, and the [constructed example](signed/next/SignedExactScale.lean#L283) requires no outside hypothesis.

[A second formulation](signed/SignedExactSingle.lean#L93) computes the other face from one table and tests whole comparisons and reflected columns. It permits a change of names. The [proof guide](paths/SELECTION.md#recovery-from-a-single-table) states what must survive that change. In both formulations the return test does more than compare two copies of an arbitrary table for equality.

## How much of the unit must return?

The [one-entry criterion](fold/FoldUnit.lean#L51) starts with a table whose contacts give the relation and whose constant row returns the unit. Multiplying by that unit must return each scalar under its own name. The last check asks the geometric reconstruction for the unit at the blank compared with itself.

If that single answer is produced, the [reconstructed table](fold/FoldUnit.lean#L21) is a face of the selected pair. Repeating the reconstruction preserves the entire reconstructed table. The test still uses the chart inside the reconstruction. The original candidate could have errors elsewhere.

For the [arithmetic restrictions](fold/README.md), the old unit is present and multiplying by it preserves the input. Reconstructing that same unit from the restricted geometry is equivalent to producing a proof accepted by the arithmetic checker. It remains open whether the truth of every closed supported sentence suffices to reconstruct the unit.

## Which equation is selected?

The [earlier scale relation](../work-intrinsic-return-complex-states/ReturnComplexStep.lean#L53) can be written as

\[
\boxed{a=b(1+x)^3.}
\]

Here \(x\) is a scalar comparison. The source calls the input \(a\) and the output \(b\). In this display the input is \(b\) and the output is \(a\). Put \(h=h(u,v)\), the recovered pairing of the two points. In coordinates \(h=u_1\overline{v_1}+u_2\overline{v_2}\).

| Reading | Set | Solve for | Result |
|---|---|---|---|
| Compact | \(x=h,\ b=1\) | \(a\) | \(K(u,v)=(1+h)^3\) |
| Hyperbolic | \(x=-h,\ a=1\) | \(b\) | \(L(u,v)=1/(1-h)^3\) when \(h\ne 1\) |

The [two readings](../work-intrinsic-return-complex-states/ReturnComplexRead.lean#L109) reverse the direction and the sign of the pairing together. For \(h=1/2\), the compact reading is \(27/8\). The reverse equation is \(1=b/8\), giving \(8\). Both readings give \(1\) at \(h=0\). At \(h=1\) the [reverse equation has no solution](../work-intrinsic-return-complex-states/ReturnComplexOrient.lean#L48). The [full algebraic table](../work-intrinsic-return-row-arithmetic/ReturnArithmeticCubic.lean#L47) uses the blank row there. The open ball avoids this case.

The factor \(b\) is an input. Once the value for \(b=1\) is known, multiplying it by \(b\) determines the action for that input. Multiplying the entire kernel by a free constant would change its unit reading. The [simultaneous test](signed/SignedExactPowers.lean#L156) fixes the two scales and two exponents together.

On the original rows, the [same equation](signed/next/SignedExactSentence.lean#L143) gives both readings. At zero displacement it [preserves the entire contact row](signed/next/SignedExactScale.lean#L21). Once one nonempty scale action distinguishes all scalar inputs, [every displacement away from the pole](signed/next/SignedExactScale.lean#L118) gives a unique input for each scalar output.

The [restart argument](paths/DATUM.md#returning-from-either-face) explains how either face recovers the same unit and ordered readings.

At a fixed admissible unit the [earlier uniqueness theorem](../work-intrinsic-return-row-area/RowAreaResults.lean#L42) supplies one ordered pair of readings satisfying the observation rule. The [calculation](../work-intrinsic-return-row-area/RowAreaResults.lean#L64) identifies the two faces as \((1+h(x,y))^3\) and the reciprocal of \((1-h(x,y))^3\) with the blank convention at zero. The [audit](paths/SELECTION.md) separates this result from the open question of whether the shorter principle above determines the observation rule. The identification of either face with an external realization is unnecessary for equation selection.

## What is being compared

**State and kernel.** The state \(\Sigma\) consists of realized relationships. Write \(\mathcal K(\Sigma)\) for the comparison rule expressed by all of them. The kernel \(K=\mathcal K(\Sigma)\) is this rule. Its symmetry group consists of transformations preserving it. A list of symmetries alone can lose the scale of the readings.

**Operation.** Write \(T_K(\Sigma)=(K_{\rm out},\Sigma')\). The same rule has to determine which evaluations are possible and how they act. Copying a label onto the output of an unrelated operation would leave this requirement unexplained.

**Exact return.** Compare \(K\), \(K_{\rm out}\) and \(\mathcal K(\Sigma')\) directly. Their values must agree at every corresponding input. In particular, agreement only up to an overall multiplier does not suffice. If the record grows, identify the old names in the new state first. Each old answer must survive. The returned rule must also govern new comparisons. Agreement on a restricted sample by itself cannot establish equality of the full rules.

The [joint test](signed/SignedExactPowers.lean#L156) lets the two scale factors and two exponents vary independently. On either decoded face it recovers the original unit for both scales and the same three for both exponents. Repeating the observation also preserves the addition and multiplication graphs. The [arithmetic theorem](signed/SignedExactBits.lean#L204) interprets conjunction and disjunction by those graphs on the two truth values. It verifies the named datum on both tables.

## What the tables determine about measurement

The [geometry theorem](signed/SignedExactGeometry.lean#L158) uses the named Lean datum alone. Two points give a quadrance and a complementary spread precisely when both diagonal comparisons are nonzero. Two spanning pairs give a line spread when their two diagonal determinants are nonzero. Each answer has one name on the recovered scalar axis. The [same two tables](signed/SignedExactGeometry.lean#L93) force the same unit, the same origin and the same answers wherever they are defined.

For example, the [constructed model](signed/SignedExactGeometry.lean#L218) has a point at the unit boundary where the compact comparison can be normalized and the other comparison cannot. The [open ball](signed/SignedExactGeometry.lean#L139) is the largest region closed under the specified contractions where the reciprocal table avoids poles on every pair. Inside it the reciprocal works in both multiplication orders.

## When the sentence is the datum itself

The [existence proof](../work-intrinsic-return-one-contact/ReturnSingleLiteral.lean#L62) gives a relation satisfying the formal datum. On a particular solution we can also [recover the condition on that very relation](paths/DATUM.md). The geometry gives a solution at a unit. The recorded distinction between scalar names says that no other name has the same contact row as a point on that axis. [Together these facts imply the original datum](signed/SignedExactSelection.lean#L23). Neither requires a general theorem about searching for arithmetic proofs.

## Recording the recovery rule

In [one constructed realization](signed/SignedExactCommon.lean#L33), these same tables also record the statement describing the recovery. The statement includes the rule that a record on either face verifies exactly the proposition that was recorded. This remains true after any chain of recordings. Lean first proves the statement and then verifies its record. If a statement has a condition, that condition survives the recording.

The [logical calibration](signed/SignedExactTruth.lean#L91) separates recording a proved statement from giving every proposition a truth point. The latter is equivalent to excluded middle. Requiring literal equality between each proposition and its recovered unit test adds propositional extensionality. The proof establishes these equivalences without assuming either principle.

## What one unit reading fixes

In a table \(K(x,y,z)\), the name \(z\) represents an answer at \((x,y)\). Several names may represent the same answer. A constant row at \(o\) with answer \(e\) supplies a candidate unit. For a single-valued table write \(F(x,y)=z\).

Suppose the old and new tables both read \(e\) at one corresponding entry. Test a proposed rescaling \(G=cF\) using the project's [multiplication by a movement](signed/standalone/Exact.lean#L110). Any successful application of \(c\) also permits \(e\) to go to \(c\), since that is how the movement represents \(c\). The zero case is explicit in the definition. At the shared entry the new table must therefore read both \(c\) and \(e\). Its answer is unique, so \(c=e\). The identity movement retains every old reading.

Lean [proves](signed/SignedExactOverlap.lean#L63) that \(G=F\) pointwise and \(dF=F\) exactly when \(d=e\). With a [larger successor](signed/SignedExactOverlap.lean#L47), the label map need only distinguish the unit from other labels. The conclusion covers the compared old inputs. For [several names per answer](signed/SignedExactOverlap.lean#L19), the scale is fixed up to equality of contact rows under the stated unambiguity condition.

This result tests a proposed multiplier. One shared value by itself cannot show that arbitrary tables agree. A comparison at the unit also requires an actual reading, so the argument leaves the null case open.

### Comparing tables more generally

* [Exact equality preserves all unit names](signed/SignedBefore.lean#L22), even before we test validity.
* For two **valid** tables on the same names, [equality is equivalent](signed/SignedBefore.lean#L30) to agreement of all contacts and preservation of one old unit. With the contacts fixed, [one reading](signed/SignedBefore.lean#L102) of the old constant row at any chosen column suffices. A discrepancy anywhere then implies loss of the old unit.
* With an enlarged carrier, [the old entries](signed/SignedBefore.lean#L115) still carry their unit. If the successor table is valid and the old blank remains blank, this identifies the unit throughout the successor.
* If the contacts change, the two faces of the same pairing [already share a unit while giving different readings](signed/SignedBefore.lean#L48). If validity is dropped, [a damaged input](signed/SignedBeforeReport.lean#L43) can retain the contacts and the unit. In either case a discrepancy diagnoses failure of exact equality. Its cause needs the additional checks above.

## Which states qualify

The [earlier paper](../../papers/distinguished-reproducing-kernel/tex/main.tex) requires an admitted predecessor. The proposed wording treats this as a question about the range of the operation. Here “usable” means internally consistent for evaluation, without any restriction to rational numbers.

For the existing table reconstruction, a [usable input](signed/SignedPrior.lean#L22) has a coherent unit and the required contact geometry. A populated input may give no result. Another may give a repaired result different from itself. The proof identifies [valid tables with populated outputs](signed/SignedPrior.lean#L40). Each valid table has [a valid predecessor with precisely its own readings](signed/SignedPrior.lean#L56). This follows from idempotence. It supplies no earlier time, no smaller record and no distinct predecessor for the whole physical state.

## Why dimension enters before growth

The [checked comparison](signed/standalone/Exact.lean#L967) takes an old table \(F\), a successor \(G\), and an index \(o\) whose row and column are constant. Their intersection names the unit \(e=F(o,o)\). Assume the names do not all coincide, \(G(o,o)=F(o,o)\), and the proposed rescaling gives exactly the answers of \(G\). No external field, unit parameter or value of \(F(e,e)\) occurs in this test.

The contact relation is read from the table. Two inputs are in contact if evaluating them in either order gives the index of a constant row. A blank has no contacts. Two names are aligned if their contact rows agree or they have no common contact.

1. The [two-sided unit test](signed/standalone/Exact.lean#L810) forces \(o\) to be blank, rules out a blank unit, and excludes universal alignment. If all pairs were aligned, one could send all active rows and columns to the ends of a single contact at the unit. The blank can cover all other target names without violating a contact. This movement would fix the unit and send every answer to it. Exact agreement would then make the whole table constant.
2. The [joint placement condition](signed/standalone/Exact.lean#L125) strengthens this to \(\neg\forall t\,\mathrm{Aligned}(e,t)\). If every name were aligned with the unit, two successive placements could carry the unit to any nonblank target while preserving alignment with every other name. This would give the universal alignment just excluded. The proof uses the equal-target case of the simultaneous condition. It does not require an assumption that every such movement is itself a state transition.
3. A [separate checked route](signed/standalone/Exact.lean#L890) uses symmetry only at the unit, meaning \(F(i,j)=e\) implies \(F(j,i)=e\). It identifies contact with a zero reading in at least one order and proves that forward movements with columns fixed preserve contact rows. This route needs neither the placement test nor a supplied zero reading. It gives a double negation of existence of a zero reading. It does not exhibit one.

### Comparing every role in a relationship

The word “whole” matters when a name can occur as an input or as an answer. Write \(F(x,y)=z\) as a triple \((x,y,z)\). The following are three precise tests of reproduction. They keep the same old intersection, the agreement there, and the requirement that the names do not all coincide.

* **Answers only.** Rescaling \(z\) while holding \(x,y\) fixed determines the scale. It still permits a [four-name example](signed/standalone/Exact.lean#L1256) in which every name aligns with the unit. In that example a permitted movement takes \((o,e,e)\) to \((e,e,e)\), which is false in the old table.
* **One movement of a triple.** Require every movement representing the proposed scale to carry each true triple to a true triple of the successor. Require at least one such movement. Lean [excludes collapse along the unit direction](signed/standalone/Exact.lean#L1173) and recovers equality of contact rows exactly as agreement of all comparisons in both input positions. All three names move under the same correspondence.
* **All results of one coefficient.** Apply the internal multiplication by \(c\) to each of the three names. Take all resulting triples, allowing different witnesses for individual multiplications, and require exactly the successor graph. Lean [recovers the unit laws](signed/standalone/Exact.lean#L1100) up to identical contact rows. The left law holds on every name. The right law holds for every coefficient that acts. This test implies the previous exclusion without using any simultaneous placement hypothesis.

These are candidate formal readings of the return requirement. The third test makes an additional commitment about combining witnesses. An arbitrary operation preserving the kernel under one chosen transformation would not by itself justify it.

### Applying the comparison to its own rule

Write \(M_F(a,x,y)\) for the multiplication relation recovered using the contacts of \(F\). Write \(C_c\) for the third comparison above. Lean [proves](signed/standalone/Exact.lean#L1450), with equality interpreted entry by entry,

\[
  C_c(F)=G\quad\Longrightarrow\quad
  M_F=M_G,\qquad C_c(M_F)=M_G,\qquad C_c(C_c(R))=C_c(R)
\]

for every ternary relation \(R\), under the same two-sided unit and nontriviality conditions. This recovers the multiplication **relation** used in the comparison. It leaves open the full field laws, existence of an action for every candidate scalar and recovery of the logical rules themselves.

Even with the first test alone, Lean isolates [one decisive reading](signed/standalone/Exact.lean#L1503). The proposition \(M_F(o,e,e)\), informally \(0\cdot1=1\), is false. Rescaling only the answers in the multiplication table preserves its falsity exactly when universal alignment with the unit is impossible. The first test does not automatically give that preservation.

The [five-name example](signed/standalone/Exact.lean#L2392) has five distinct contact rows. Every paired movement preserves the readings, the third test returns both the graph and its recovered multiplication, and a nonunit acts as its own inverse. No scalar squares to that nonunit. The table fails the six placements, and its proposed opposite face gives two incompatible answers at the unit. Neither finite table is a model of the full compact-dual geometry.

### What the two faces add

If every paired movement preserves the comparisons, [each nonzero coefficient that acts](signed/standalone/Exact.lean#L1768) has a reciprocal, unique up to row equality. Applying the two actions in either order returns precisely the original row. This comparison alone does not establish that every proposed coefficient acts. The [earlier row theorem](../work-intrinsic-return-row-arithmetic/ReturnArithmeticAction.lean#L113) supplies totality on the scalar axis.

Now suppose two single-valued tables have the same constant unit row and column and more than one name. Each returns its entire graph at the unit. Each must [rebuild the other](signed/standalone/Exact.lean#L1621) using the intrinsic sum and reciprocal. If blank and nonblank rows can be distinguished on the first face, [the absence of a nonblank perpendicular pair is impossible](signed/standalone/Exact.lean#L2091). The result has a double negation. A [local version](signed/standalone/Exact.lean#L1875) constructs a witness when two inputs agreeing along one direction give the specified different readings.

With exact preservation under paired movements, the [six placements](signed/standalone/Exact.lean#L2262) amount to taking roots of two nonblank axial targets whose products in opposite orders agree. The [comparison proof of the cycle](signed/standalone/Exact.lean#L2285) needs only the repeated target \(d\). The [checked argument using the earlier row proof](signed/SignedExactBridge.lean#L143) explicitly obtains both roots, the common product and the opposite of the unit from the same marked presentation.

### What remains for dimension two

For the full row condition, the [earlier height theorem](../work-intrinsic-return-row-area/RowDepth.lean#L252) already supplies three strict contact cuts and excludes a fourth. The [bound](signed/SignedExactBridge.lean#L117) uses the checked return of multiplication and then invokes the placements together with the ability to turn contacts onto the unit direction and a symmetry of triples taking the origin to the unit. The conclusion would exclude four successive strict restrictions by contact rows.

For ordinary nondegenerate coordinate charts with contact \(h(x,y)=1\), dimension one has only one direction. In three or more dimensions, the first three coordinate rows impose three successive coordinate conditions, each strict. The blank gives a fourth strict restriction. The [triangular contact obstruction](signed/SignedBeforeBound.lean#L62) captures the necessary entries. The same argument uses negative coordinate values for contact \(h(x,y)=-1\). This leaves dimension two **within those charts**. The coordinate interpretation uses ordinary mathematical reasoning. The Lean theorem addresses the relational obstruction.

For the proposed shorter principle, it remains to justify the two-sided unit row and column, the scope of multiplication as a relation on answers, and the joint geometric conditions. The [test of multiplication](signed/standalone/Exact.lean#L390) makes the consistency issue precise. Even though the identity movement always retains each answer, multiplying by the unit must also produce no conflicting answers. Ordinary equality under a single chosen map alone supplies no such guarantee. The [stronger constructive test](signed/SignedUnitTrial.lean#L24) asks for an actual failed directional comparison. Excluding universal alignment does not in general provide such a witness constructively.

## When consistency forces growth

There is a precise sense in which adding relationships can supply the missing direction. Keep the local laws above. For any finite record, retain every old point and all its old relationships. For each old point \(x\), include a point \(y\) with exactly the same answers as \(x\) at **every probe on the reference line**. Also include a probe \(u\) that touches \(y\) and touches no old point.

Lean proves that the [possibility of this extension together with the local laws](fold/FoldBatch.lean#L117) is equivalent to the named datum. To see why the extension recovers a second direction, start with just the reference point. A probe on its line already touches it, so the new point shares that contact. The new probe distinguishes the two. This gives the two-row test above.

Going the other way, the [two recovered tables](fold/FoldBatch.lean#L77) allow one finite record to contain every answer from both tables on the old pairs, together with the new points and probes. The new probes miss even those answers. Each new point reproduces the corresponding old point’s scalar comparisons exactly on both faces, in either order. Agreement at every possible probe would contradict the new contact.

This distinction matters for evolution. [Repeatedly adding all compact answers](fold/FoldGrowth.lean#L107) to a particular initial record gives strict growth at every step, yet every stage stays on the reference line. Storing the [ordered comparisons](fold/FoldStore.lean#L103) of even two pairs requires leaving that line. It remains open why an actual history must perform the stronger operation.

The [joint result](signed/SignedExactSingle.lean#L127) derives the four-step motion, the six placements, the temperature responses and the possibility of enlarging every nonempty finite batch on one presentation of the named datum. It requires no previously given history.

On the recovered compact face, evaluating a positive scalar \(x\) against that same unit gives \((1+x)^3>x\). Starting with the unit, the first readings are \(1,8,729,389017000\). A [finite record containing the unit](signed/SignedUnitGrowth.lean#L80) that receives answers for all its current unit-column queries must receive at least one answer different from every old row. Retaining the old rows then forces strict growth.

This is a result about an evaluated finite record. It uses the recovered compact rule. The [whole carrier](signed/SignedUnitGrowth.lean#L97) already contains all these answers. The primitive principle still has to explain why the realized state must materialize the queries and why its existing contents cannot already be closed. This argument supplies no thermal evolution or absolute physical length.

The [real](signed/SignedExactAdmission.lean#L195) and [skew](signed/SignedExactAdmission.lean#L223) examples both retain old entries, force the exact unit scale and grow strictly at every nonempty finite step. Both fail the named datum at every mark. One supplies the specified fractional response and the other supplies the ordered products. The [positive result for pairs](signed/SignedExactAdmission.lean#L100) also requires storage of the ordered comparisons and one productive reply that agrees with every pair.

## Proof status

Lean checked the [standalone comparison](signed/standalone/Exact.lean) using only Init. The [inventory](signed/standalone/inventory.tsv) and [compiler output](signed/exact-check.txt) give empty axiom lists for all 85 theorems, 20 definitions and one structure, including both finite examples. This audit concerns proof dependencies. Hypotheses still appear in the statements. The [combined replay](paths/SELECTION.md#combined-kernel-audit) checked all 1,464 signed theorems alongside the earlier terms in an empty kernel environment at trust level zero. No axiom or quotient primitive occurs in the checked proof dependencies.

The [recording proof](signed/SignedExactSingle.lean#L152) recovers the original named datum from the geometry in the record and the rule distinguishing scalar names. Recording an additional proposition requires that proposition to hold. A [closed example](signed/SignedExactSingle.lean#L168) constructs the geometry and records its readback rule. This establishes equation selection under the formal conditions. [Two examples](signed/SignedExactAdmission.lean#L253) satisfy the datum on both faces and disagree about whether two has a cube root. Thus the intrinsic rule selects the equation without selecting a unique scalar system. The [substitution proof](signed/SignedExactLogic.lean#L71) distinguishes equality of observable readings from unrestricted equality of propositions. Deriving the rules of inference remains open.
