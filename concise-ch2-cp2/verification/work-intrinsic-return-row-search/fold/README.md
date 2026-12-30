# What does returning the unit require?

## Repeated evaluation on admitted tables

The [admission predicate](../signed/SignedFace.lean#L34) accepts either order of the two faces. Equivalently a table has at least one entry and [reconstructs itself at every position](../signed/SignedRebuild.lean#L108). The [reconstruction](../signed/SignedRebuild.lean#L24) looks for a coherent constant output and a geometric frame on the contacts, then computes the table from lengths in the order selected by the contact at the unit. This is a substantive test.

| Starting information | What Lean recovers |
| --- | --- |
| Admitted table and a [trial](../../work-native-total-comparison/NativeTotalBasis.lean#L43) | [The named datum on its links, unique unit and unique blank](FoldAdmitted.lean#L36). No answer from the procedure is needed. |
| Admitted compact table and one productive trial | [Whole comparison and the point test](FoldAdmitted.lean#L61). The diagonal contact at the unit distinguishes the two faces. |
| Admitted table of unspecified order and one [full reply](../../work-native-total-comparison/NativeTotalCompare.lean#L43) | [Agreement of links is equivalent to agreement of every entry](FoldAdmitted.lean#L76). The output is again admitted when they agree. |
| The original datum on any carrier | [A fixed table with a trial on those very points](FoldAdmission.lean#L106). Either face can supply the given relation. The converse holds. |
| The recorded solution | [The reverse proof](FoldClosure.lean#L74) reads the contacts, fixed table and trial. It does not project a stored claim that the datum holds. |

A trial checks symmetry and the marked rows. Productivity means the joint reading produced at least one answer. The [transfer proof](FoldAdmission.lean#L52) moves the trial from distinct rows back to the original names, preserving all three marks. For the selected compact table a productive reply on those original names exists [exactly when](FoldClosure.lean#L31) equal contact rows rule out unequal names. This is the constructive predicate [Thin](../../work-native-direction-recovery/NativeDirectionPanel.lean#L14), which uses double negation.

[Duplicating a transverse name](FoldClosure.lean#L128) can therefore prevent a raw reply even when the table has single-valued answers and passes admission. [Use the occupied rows as points](FoldClosure.lean#L54). One relation between old and new names preserves every comparison on both faces, including all possible output names. A reply then exists and every reply agrees.

[The iteration theorem](FoldHistory.lean#L32) expresses finite reachability by induction. The initial table is reachable and every full reply from a reachable table is reachable. The invariant is agreement with the initial table. Whole comparison transfers across that agreement, so a next reply always exists. Uniqueness of the second face and its unit then give both back at every stage. The converse uses just the initial table and one successor. [The version for the original relation](FoldHistory.lean#L71) specifies the correspondence of names and the distinction required on the reference axis. [An instance with no parameters](FoldClosure.lean#L108) produces a productive reply and records recovery on both faces.

## The return equation on one column

Fix an arbitrary table \(K\), reference \(e\), second direction \(f\) and candidate blank \(o\). The table may be partial and its answers may be ambiguous. Write \(J(x,y,z)\) for the existing [joint reading](../../work-native-total-comparison/NativeTotalCompare.lean#L33). It includes a stopping rule and a path. Write \(P(x,y,a)\) for the [paired probe test](../../work-native-total-comparison/NativeTotalProduct.lean#L33) that compares \(x,y\) with \(a,e\). An address for \(x\) means that \(P(x,e,b)\) holds for some \(b\).

The [first equivalence](FoldColumn.lean#L42) is unconditional. With \(A\) denoting existence of an address,

\[
J(x,y,z)\ \longleftrightarrow\
 A(x)\land A(y)\land \exists a\,\big(P(x,y,a)\land J(a,e,z)\big).
\]

A reading already contains a witness \(a\). [Comparing the same paired probes](FoldColumn.lean#L24) transfers the shifted entry to that representative. The stopping witness and the path are unchanged. Conversely the same witnesses give the reading at the original pair. [Every path](FoldColumn.lean#L55) ends on the reference line.

[The full return equation](FoldColumn.lean#L111) is therefore equivalent to these three checks together.

1. If an allowed substitution moves the first input of a positive contact, the contact persists. This includes substitutions of equal output roles and of inputs indistinguishable along both directions.
2. The old table has the same description as the displayed formula, with \(K\) in place of \(J\) and the condition that \(z\) lies on the reference line. This check concerns **all** entries of \(K\).
3. For \(a,z\) on that line, \(K(a,e,z)\) and \(J(a,e,z)\) agree.

Only the third test evaluates the joint reading. The [substitution argument](FoldColumn.lean#L93) uses symmetry to transport positive contacts in both directions. Along a chain this gives equal rows. Raw readings on equal rows coincide at **the very same** \(z\), so no new label can appear by closing under substitutions. The result is about the equation at specified marks. Whole comparison has additional requirements.

## Why preserving the unit and growing do not suffice

The [comparison example](FoldMatching.lean#L31) is a total symmetric table. Its constant row, unit, nontrivial motion and all contact rows can be recovered by examining the table. [The table in English](../DATUM-IN-ENGLISH.md#what-preservation-and-growth-can-tell-us) gives all four cases. In particular the motion fixes every emitted answer and preserves the result of comparing any two moved inputs.

The [finite expansion proof](FoldRetention.lean#L59) applies to any function for which self-comparison strictly increases a natural number rank. It uses [a maximal input](FoldRetention.lean#L30) in each nonempty finite batch and proves the project's existing expansion predicate. In the example, the rank of the blank is zero and each other point has its pair number as rank. No two different inputs can contact the same point. The [exclusion proof](FoldRetention.lean#L81) contradicts the two-row pattern for the named datum and the common contact of the two marks for whole comparison.

The [admission check](FoldHistory.lean#L96) shows this table has no predecessor under reconstruction. Its growth and symmetry illustrate the limits of the weaker checks. It cannot be used to challenge return on an admitted input.

## What the local comparisons determine

Write \(o\) for the blank and \(e\) for the reference. Start with [the local conditions](../signed/SignedExactLocal.lean#L22), which omit the demand for a point outside the line of \(e\). [One-sided reciprocity](FoldReciprocity.lean#L21) on that line suffices for symmetry throughout the state when the turning test uses contacts leaving \(e\). The proof first moves any point onto the line by a correspondence preserving the contact relation. Reversing a contact there and transporting it back gives the general rule.

For points \(x,y\), look for a scalar \(a\) such that every rescaling \(t\) of \(y\) gives

\[
     Q(x,t y)\quad\Longleftrightarrow\quad Q(a,t).
\]

This is the existing [pairing test](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticReading.lean#L39). In Lean it quantifies over every possible output of multiplication. The [new proof](FoldPairing.lean#L120) constructs exactly one such \(a\). Call the value \(P(x,y)\). The proof does not assume a field or a chart.

* For two points on the line, a paired motion takes \(e\) to the second live point. [Pulling back the first point](FoldPairing.lean#L70) through the partner gives the value. The blank case uses the zero multiplication law.
* Any input off the line [supplies the missing direction](FoldPairing.lean#L89). The old chart construction then evaluates the pairing at a recovered mark. The partner movement brings the value back to \(e\).
* A [scalar probe](FoldPairing.lean#L21) distinguishes a live scalar from every other scalar. This gives literal equality of answers. A [single value](FoldPairing.lean#L164) \(k\) then detects every contact by \(Q(x,y)\leftrightarrow P(x,y)=k\). Each individual contact is decidable.

The [adjoint](FoldAdjoint.lean#L21) of a scalar \(a\) is \(P(e,a)\). Taking it twice gives \(a\). [Reversing the points](FoldAdjoint.lean#L55) takes the adjoint of their value. In particular, the [squared length](FoldAdjoint.lean#L87) \(P(x,x)\) is self-adjoint and equals \(o\) exactly when \(x=o\). The proof of this last implication can refute a hypothetical contact of \(x\) using double negation of full exchange. It does not extract an outside point that way.

## A test on two rows

Given the local conditions, each of the following gives [full exchange](FoldOrthogonal.lean#L47), and full exchange gives all three.

1. Two distinct inputs share a [positive contact](FoldAdjoint.lean#L95).
2. Two nonblank points have pairing zero.
3. Two rows agree at a positive entry and differ at a second entry.

The third condition has a particularly small witness.

| Input | Probe \(t\) | Probe \(u\) |
| --- | --- | --- |
| \(x\) | yes | no |
| \(y\) | yes | yes |

If both inputs lay on the reference line, the common contact would force equal rows, contradicting the last column. Conversely, [the construction](FoldOrthogonal.lean#L24) takes \(x=e\), chooses a nonblank \(y\) orthogonal to \(e\), and finds both probes. This pattern describes one state. It does not assert growth between successive states.

The [restriction test](FoldOrthogonal.lean#L84) starts with full exchange and a proposition \(Z\) for which \(\neg\neg Z\) is available. Keep a point when it is on the reference line or \(Z\) holds. Every pairing on retained points has exactly its old value. Producing a nonblank orthogonal pair on that carrier is equivalent to producing \(Z\). Preserving all these scalar answers therefore leaves a genuine existence question in constructive logic.

## One pairing and two contact values

The [two-row criterion](FoldLevels.lean#L20) quantifies over a reference, blank and witnesses for the pattern. Combined with the local conditions it is equivalent to the named datum for the given relation.

The [return theorem](FoldLevels.lean#L34) starts with that datum. It obtains a normalized unit \(e\), the blank \(o\), the additive inverse \(n\) satisfying \(e+n=o\), and the selected tables \(K,L\). At this normalization the same pairing \(P\) determines the two contact relations.

\[
\begin{aligned}
  \operatorname{Links}(K)(x,y)&\iff P(x,y)=n,\\
  \operatorname{Links}(L)(x,y)&\iff P(x,y)=e.
\end{aligned}
\]

The compact table vanishes at \((n,e)\) because its shifted argument is \(e+n=o\). The reciprocal table has a contact at \((e,e)\). The pairing at each of these sample positions supplies the corresponding scalar. The single-value test extends those identifications to every pair of inputs.

Both decoded relations satisfy the local laws and the two-row test, and both reproduce the same \(P\) at **every** input pair. In particular there is one nonblank point \(f\) with \(P(e,f)=o\) on both. These equations give the binary contact relations. The full tables also contain the values away from those two levels. The [existing selection proof](../signed/SignedExactSelection.lean#L55) determines the compact cubic and its reciprocal partner.

The [closed instance](FoldLevels.lean#L87) uses the existing constructed model. It has no outer binders. The statement includes the common orthogonal pair, the two contact values and the rule for reading a recorded proposition on both faces. Reading the record preserves a proof already supplied to it. The stronger claim that the bare English return rule produces all the local laws remains open.

## When an old comparison returns as a new pair

There are two questions to distinguish.

1. Do the new inputs give exactly the old answers?
2. Is there a symmetry of the entire table that takes the old inputs to the new ones?

Here a [paired symmetry](../../work-native-total-comparison/NativeTotalPairs.lean#L33) acts on the two arguments by relations \(M,N\). Each acts everywhere, reaches every point and preserves its direction tests. Whenever \(M(x,u)\) and \(N(y,v)\), the output name \(z\) stays fixed.

\[
  K(x,y,z)\iff K(u,v,z),\qquad K(y,x,z)\iff K(v,u,z).
\]

The same \(M,N\) have to work at **every** input, in both orders. They may differ from one another. Once the return passes the reproduction test, [the second face obeys the same law](FoldRecorded.lean#L52) under those very movements.

### A single column determines the test

Fix a [returning table](../../work-native-total-comparison/NativeTotalCompare.lean#L38) with reference \(e\), second direction \(f\) and blank \(o\). For every answer \(d\ne o\) of the column \(K(x,e)\), ask whether some pair of inputs \(i,j\) gives answers \(u,v\) in the two orders and some paired symmetry sends \((d,e)\) to \((u,v)\). No square, arithmetic, sign choice or growth condition occurs in the question.

* [From the column to all probes](FoldEcho.lean#L32), combine any two old answers into the comparison of one column answer with \(e\). A successful probe guarantees this answer is live. The symmetry transfers that very success to two reversed outputs. This is the older probe condition for storing comparisons.
* [From all probes to actual symmetries](FoldEcho.lean#L49), recover a reversal whose first output squares to \(d\). Its second output is the adjoint of the first. Move the unit to the second output. The paired motion must then take \(d\) to the first output by cancellation. The proof even allows \(j=e\).

The [criterion](FoldEcho.lean#L75) is equivalent to the named datum on the contacts of that table. It does not follow just from having a returning table. The [earlier real and skew cases](../signed/SignedExactAdmission.lean#L195) separate those requirements. A [record of the result](FoldReproduce.lean#L79) recovers the same two faces, the possibility of enlarging every inhabited finite record, and the rule for reading a proof on either face. The [closed model](FoldReproduce.lean#L108) realizes the comparison and its record without any input hypothesis.

### Why blank answers matter

The [orbit theorem](FoldOrbits.lean#L42) proves a classification for every pair of scalar points on a returning table, before requiring any ordered storage. A paired symmetry sends \((x,y)\) to \((u,v)\) exactly when their dilation probes agree and each position keeps its blank status. For a live second argument the proof moves it to \(e\), where the first component is determined by the probes. If the second argument is blank, the first position can be matched directly by the scalar movements.

When \(u,v\) are the answers to one comparison in opposite orders, they are adjoints. They are therefore either both blank or both live. The [reversal theorem](FoldOrbits.lean#L90) gives the following consequences for an old pair of answers \(x,y\) reproduced with the same probe readings.

| Old answers | Same readings on both faces under the datum | Paired symmetry to the reversed outputs |
| --- | --- | --- |
| Both live | Yes | Yes |
| Both blank | Yes | Yes |
| Exactly one blank | Yes | Impossible |

The [proof for all pairs](FoldReproduce.lean#L32) uses the same new pair in both orders on both faces, at every output name. The [finite store result](FoldRecorded.lean#L66) decides when its **existing** representatives lie in the required symmetry orbit. It keeps their distinctness and freshness. It first assumes a store to analyze its contents. The [record theorem](FoldReproduce.lean#L79) obtains the existence of such stores from the column test, without assuming growth.

The [unmarked test](FoldRecorded.lean#L31) uses just the original table. For every two emitted answers with matching blank status, a paired symmetry must carry them to the answers of one comparison made in both orders. Under whole comparison this is equivalent to the named datum. The [one-table criterion for an arbitrary relation](FoldReproduce.lean#L57) keeps the contact correspondence and the requirement that it distinguish scalar names. The test concerns arbitrary pairs of emitted answers, including those produced at unrelated inputs.

## Which motion conditions can be recovered?

### Changing the center

The [two-point construction](FoldCenter.lean#L23) moves the blank and reference to any ordered pair of distinguishable rows using a symmetry of collinearity. The [contact construction](FoldCenter.lean#L40) finds two distinct contacting rows on a common ray and two contacting rows on different rays. Together they give [one change of center](FoldCenter.lean#L65) that preserves the selected contact and takes its endpoints from the first configuration to the second.

In reverse, such a change cannot take the blank to another blank. Collinearity with the blank is precisely alignment. A blank image would therefore preserve the alignment that changed. Using the turning and placement rules, [move the new center to the reference](FoldCenter.lean#L78). This recovers the formerly prescribed motion. The observation includes a transverse pair somewhere, without choosing an outside point at the reference. The motion preserves collinearity everywhere. It need only preserve the particular observed contact. A symmetry preserving the entire contact relation would preserve alignment too.

### Repeating a composition

Choose any two first legs \(H,A\) of paired movements. Compare two paths, writing steps in the order they are taken.

\[
             H\,A\,H\,A \qquad\text{and}\qquad H\,H\,A\,A .
\]

Require identical final names for all choices of intermediate points, starting at either the reference or the blank. The identity case [separates scalar names](FoldTwice.lean#L23). Equality at the reference then gives equality of the two composite movements on all rows. [Cancel the common first and last steps](FoldTwice.lean#L55) to recover commutation. The [converse](FoldTwice.lean#L96) uses the shared corner of the existing placement construction.

The [combined equivalence](FoldTwice.lean#L124) retains symmetry of contact, the blank, turning of neighbors of the reference onto its line and repeated access to live scalar names. It replaces the order comparison by the repetition test and the three geometric requirements by the one change of center. These are equivalent tests. Deriving them from the shorter English statement is still open.

### Two reconstructed entries

Let \(A\) be the joint reading closed under the allowed substitutions. If one column and output distinguish \(o\) from \(e\), then [the direction used by that reading](FoldSparse.lean#L25) is outside the reference line and the reference has no contact along it. This needs blankness of \(o\) and a placement test only at \(f\). The positive answer supplies a slide taking \(o\) to \(e\). If \(f\) were aligned with \(e\), comparisons along both directions would permit substituting \(e\) for \(o\). The negative answer rules that out.

For an actual return [the two entries are forced](FoldSparse.lean#L48). The blank row gives \(A(o,e,e)\). The singleton record containing \(e\) already forces its diagonal answer to differ from \(e\), giving \(\neg A(e,e,e)\). The [direct geometric proof](FoldSparse.lean#L76) combines an arbitrary such contrast with the remaining motion tests to recover exchange. Its hypothesis refers to the reconstructed entries, so this statement does not justify substituting two arbitrary cells of an unrelated table.

## What a growing record has to reproduce

Fix the contact relation \(Q\), the reference \(e\) and blank \(o\). The [local laws](../signed/SignedExactLocal.lean#L22) do not request a point off the reference line. There are several ways to ask for a new relationship. They have different consequences.

### Reproducing an old row on the reference line

The [finite extension criterion](FoldBatch.lean#L117) gives a form of the named datum involving only \(Q\). There must be a choice of \(e,o\) satisfying the local laws and the following rule.

> For each finite set \(S\) of available points there is a finite larger record \(T\) retaining all of \(S\). For every \(x\) in \(S\), there are points \(y,u\) in \(T\) such that \(y\) agrees with \(x\) at every probe on the reference line, while \(u\) touches \(y\) and touches no member of \(S\).

The extension is strict whenever \(S\) is inhabited. The old rows and all their relationships are retained on the same carrier. The extra row \(y\) copies the scalar readings of \(x\). Requiring it to copy *all* readings would contradict the new contact whenever \(x\) is in \(S\). The witnesses for two different inputs need not be distinct.

For the reverse implication, start with just \(e\). The local laws already give a probe \(t\) on its line touching \(e\). Agreement at \(t\) and novelty at \(u\) give the [two-row pattern](FoldLevels.lean#L20). This recovers the named datum. In the forward direction the [solution supplies the whole extension](FoldBatch.lean#L77) on its original carrier. It supplies more than the criterion requires.

* Keep the old points and include **every** answer of both ordered tables on old pairs. Call this intermediate set \(A\). It is [finite](FoldBatch.lean#L47) because scalar outputs have unique names.
* In one finite record containing \(A\), each old row has a copy \(y\) and a distinguishing probe \(u\). The probe touches no member of \(A\), even the newly computed answers. Thus \(y\) lies outside the ordinary set of answers as well as outside the old record.
* In both orders, the comparisons of \(x\) and \(y\) against each scalar agree exactly on both tables. This holds for every output name. It entails no identification of the two inputs.

The [construction](FoldRenew.lean#L61) projects the finite record onto its second coordinate, includes the blank and unit, then evaluates the compact unit column on these scalars. The [earlier growth theorem](../signed/SignedUnitGrowth.lean#L80) supplies an answer \(b\) outside this finite list. Use the first coordinate of \(x\) together with \(b\) to construct \(y\). A probe testing \(b\) in the second direction distinguishes \(y\) from the whole list at once. The [first coordinate](FoldRenew.lean#L24) preserves all scalar comparisons. [Finite insertion](FoldBatch.lean#L23) assembles the witnesses without a choice function.

The [closed instance](FoldBatch.lean#L143) records the finite growth statement and the readback law on the same two faces. The result supplies a possible next record for each finite input. A specific dynamics still has to explain which of these records it realizes.

### Repeating an exact zero

The [zero test](FoldZero.lean#L20) replaces two clauses of the exchange test at once. Keep symmetry, the blank, the turning rule, repeated placements, the order comparison and the motion of the blank. Require a nonblank \(f\) for which the raw reference pairing accepts zero and rejects the unit. The proof obtains both an actual transverse point and an aligned contact. An [equivalent test](FoldZero.lean#L71) requires two distinct inputs, each having exactly zero as its only possible pairing with the reference. These pairing tests use only the relation and paired movements. The proof uses no chart or field.

### Adding answers and storing their comparisons

Start from an actual compact table \(K\) satisfying return and exchange. Such a [table exists](../signed/SignedExactTableSlice.lean#L153). The following experiment can be run on the full carrier with \(Z=\mathrm{True}\), or on the restricted carrier above when \(\neg\neg Z\) holds.

1. Take the blank, the reference and a scalar touching the reference. The batch emits both the blank and unit.
2. Keep the batch and adjoin every answer of the compact table on pairs of its members. Repeat that operation.
3. The [run theorem](FoldGrowth.lean#L107) proves that every stage is finite, keeps every earlier comparison and gains a new row through a diagonal answer. Every point at every stage remains on the reference line. Two distinct inputs in such a stage cannot share any positive probe, even one outside the stage.

Now ask for the [ordered storage rule](../../work-intrinsic-growth-closure/ClosureStore.lean#L60). It assigns separate rows to ordered pairs of emitted values. Against one common endpoint, each row must reproduce the relevant probe comparisons. Already the pairs \((o,o)\) and \((o,e)\) require [a point off the reference line](FoldStore.lean#L103) in the target. If their two assigned rows and the four comparison outputs were all axial, each assigned row would touch the common endpoint. The [shared contact](FoldStore.lean#L67) would make the two rows equal.

Consequently **no stage of ordinary evaluation can store the required ordered comparisons for any of these stages**. With \(Z=\mathrm{True}\) a suitable larger finite store nevertheless exists on this very same carrier. More generally, the [existence of such a store](FoldGrowth.lean#L63) for the initial batch is equivalent to \(Z\). This distinction concerns which points the operation actually generates.

Even if the local table is total, has distinguishable scalar names and a constant unit row, retains every old entry and strictly grows on **every** inhabited finite batch, the universal implication from those conditions to the named datum is [equivalent to excluded middle](FoldGrowth.lean#L163). The proof establishes that equivalence constructively. It provides no rule for deciding arbitrary propositions.

## A smaller test for the datum

Let \(Q\) be a binary relation on a type \(X\). A table \(K(x,y,z)\) means that comparing \(x\) and \(y\) yields \(z\). Let \(B(K)\) denote the existing [geometric reconstruction](../signed/SignedRebuild.lean#L24). The [one-entry theorem](FoldUnit.lean#L51) proves that \(Q\) satisfies the named datum exactly when there is a table \(K\) with two names \(o,e\) satisfying these conditions.

1. Its contacts agree with \(Q\).
2. Row \(o\) has the constant value \(e\).
3. On the scalar axis through \(e\), every result of multiplying by \(e\) is the original input, with its original name.
4. The reconstructed table returns \(e\) at \((o,o)\).

The fourth test concerns one **output**. Its proof still has to supply a [marked chart](../../work-intrinsic-return-row-datum/ReturnRowBase.lean#L50). For example, one movement must carry the blank to the unit. A second direction must satisfy its contact test and be carried to the unit by a contact-preserving relation. The [placement condition](../../work-intrinsic-return-row-datum/ReturnRowBase.lean#L38) ranges over the entire scalar axis. The reconstruction also checks coherence of all unit rows and [reads lengths](../signed/SignedLengthReturn.lean#L23) with the appropriate orientation. A single observed numerical value does not certify these conditions.

The [proof](FoldUnit.lean#L21) uses any single output of the reconstruction. Coherence of unit rows and the third test force its unit to equal \(e\). Both geometric readings then come from the same marked chart. The reconstructed table is one of those readings. Reconstructing it again preserves every entry. At the recovered unit, the observation rule fixes the ordered pair entry by entry. The original candidate \(K\) could have wrong values elsewhere. The fixed point conclusion concerns \(B(K)\).

## From proof searches to restricted tables

The earlier arithmetic language has a [checker](../core/SearchCore.lean#L236) for finite proof trees. For a closed supported formula \(\varphi\), let \(b(n)\) be the Boolean result when all positive existential witnesses are bounded by \(n\). A true result at \(n\) produces an accepted proof with witness weight at most \(n\). The [compiler](FoldSearch.lean#L11) preserves every answer in a single finite test with one varying register. Once true, it stays true.

Fix one model, its reference line \(A\), and a table \(K\). The [construction](FoldReturn.lean#L26) uses the following subsets of this same model.

\[
 X_n=\{x\mid A(x)\lor b(n)=\mathrm{true}\},\qquad
 X_\infty=\{x\mid A(x)\lor \exists n,\ b(n)=\mathrm{true}\}.
\]

When the carrier increases, every contact between its earlier points is retained. An off-axis point requires evidence of a successful stage. The construction uses the arithmetic test to determine membership. It is a way to study the proof search inside an existing geometry. It does not derive this arithmetic language or the changing carrier from symmetry alone.

* The carriers increase by inclusion. Their union is exactly \(X_\infty\). There is at most one strict increase.
* On any finite stage the [local test](../signed/SignedExactLocal.lean#L22), which omits the witness of an outside point, already implies the full datum. The test \(b(n)\) is decidable.
* The full datum on the union is equivalent to a successful stage. The [first such stage](FoldReturn.lean#L81) is the smallest witness weight of an accepted proof. From every initial index the search reaches that unique fixed index.
* The [motion theorem](FoldReturn.lean#L110) locates this same index by the two signed comparisons. At its counting point \(x\), the step returns \(x\) itself with both readings exactly \(e\). This holds for every positive comparison target. The proof derives the local exchange conditions from the marked geometry and the axis distinction.

### A worked example

Consider the sentence “for each \(j\leq 3\) there exists \(k\) with \(k=2j+1\).” The four required witnesses are \(1,3,5,7\). The [finite checker](../core/finite_check.py) constructs the proof at budget seven. The following values were also checked directly for budgets zero through ten.

| Budget | Passes | Next index | Admitted points |
|---|---|---|---|
| 0 through 6 | No | Budget plus one | Reference line |
| 7 | Yes | 7 | Whole carrier |
| 8 through 10 | Yes | 7 | Whole carrier |

The numerical check covers the first three columns. The last column follows from the definition of \(X_n\). The example illustrates why a unique fixed index can be read once a witness is available. The general problem is to obtain a witness when there is no known budget.

## A unit that is present and a unit that is reconstructed

Assume \(\varphi\) is true in the original arithmetic interpretation. Write \(P\) for the existence of a proof accepted by the checker. [Truth implies](../core/SearchCore.lean#L2414) \(\neg\neg P\). Let \(U\) be the original table restricted to \(X_\infty\), and write \(a,b\) for the original unit and blank as points of the restriction.

[Every retained comparison](FoldTable.lean#L26) has exactly its old value. The original blank still outputs \(a\). [Multiplication by the unit](FoldUnit.lean#L66) is reversible at every scalar, using only the local conditions. The [precise calculation](FoldUnitSearch.lean#L26) is

\[
 B(U)(x,y,z)\ \longleftrightarrow\ U(x,y,z)\land P,\qquad
 B(U)(b,b,a)\ \longleftrightarrow\ P.
\]

In particular, a proof that the two tables disagree would lead to a contradiction. The proof of agreement itself needs an actual reconstruction. For a **given** \(U\) in this family, producing even one reconstructed entry supplies \(P\), fixes every entry and gives a [record of the datum and its reading rule](FoldTable.lean#L26).

## What remains open

The two historical completeness propositions are [equivalent](../core/SearchCore.lean#L1808). The new proofs give alternative formulations of their one outstanding implication.

* [Arithmetic](FoldSearch.lean#L31) — For a monotone finite one-register test, turn the impossibility of failure at every index into a successful index. Only tests representable by this syntax are involved.
* [Logical form](FoldSearch.lean#L57) — Produce an accepted proof when a single negatively expressed bounded universal over zero surrounds an existential with a finite body and the resulting closed sentence is true.
* [Geometric form](FoldReturn.lean#L62) — If the local test holds on the union, exhibit a stage where the local test holds.
* [Unit form](FoldUnitSearch.lean#L53) — For every true closed supported sentence, reconstruct the unit once at the original blank in its associated restriction.

[One constructed pair](FoldUnitSearch.lean#L67) records the last equivalence, the datum and the rules for reading the record again. This theorem has no outside hypotheses. Its record contains an equivalence. Neither side of that equivalence has been proved in general.

## Verification

The [receipt](../signed/standalone/fold-receipt.json) covers the earlier return and scale proof, the arithmetic extensions, the 25 Lean modules here, the historical [finite rules](../../work-intrinsic-return-history-lab/ReturnFiniteRules.lean), [mixed rows](../logic/MixedRows.lean) and the standalone portion of the [comparison](../logic/Comparison.lean). The [report](../paths/reflection.tsv) lists the additions and their direct dependencies. The lines for ComparisonCore refer to the [assembled excerpt](../logic/ComparisonCore.txt). The [totals](../paths/reflection-totals.tsv) include all earlier inputs once.

From the parent directory run `python3 -B paths/reflection.py` to check the saved inputs, prior proof dependencies, hypothesis lists and totals. The separate compiler command is `python3 -B signed/verify_bridge.py --run --fold`. It checks the assembled source with one Lean worker and replays the proof terms from an empty kernel environment at trust level zero. It uses the same 10 GB process budget as the earlier comparison. No Lake build is needed.

The [historical comparison](../logic/README.md) contains explicit logical premises. They are kept out of the geometric and arithmetic arguments. The audit also checks that the geometric and finite extension proofs use no arithmetic proof-search declarations. The two exact-zero criteria, the ordered storage implication and the proof that one column determines the axial comparisons have no dependency on a marked chart or a row solution. The audit checks that neither the change of center nor the composition argument uses a marked chart or a full solution. The two-entry implication and the exchange proof built from those entries also avoid the full return, the trial and the geometric spine. The full original Mathlib archive and per-module builds remain outside this verification.
