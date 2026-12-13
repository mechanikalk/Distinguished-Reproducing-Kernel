# From a comparison table to measurements and back

Let \(K(x,y,z)\) mean that comparing \(x,y\) gives label \(z\). All three places use the same point type \(X\). A table may initially omit entries or give several labels. Write \(K\simeq L\) for agreement on every triple. This lets Lean express exact reproduction without function or proposition extensionality.

## The fixed point theorem

[Rebuilt](NativeTransposeRepeat.lean) is an operator \(R\) on tables. It takes \(K\) alone. Its construction has two stages.

1. Find a unique constant row \(o\) with unique constant label \(e\). Draw an edge between \(x,y\) when \(K(x,y,o)\) or \(K(y,x,o)\). On this incidence, test candidate transverse marks \(f\) by generating a cubic table from projective movements. Use every passing frame to draw the two compact measurement graphs. This defines [Projects](NativeTransposeProjection.lean).
2. From any of these complete graphs recover incidence and the unit, check candidate frames again, and draw the table by movements. Include a triple if this procedure produces it for some graph. This is [FoldCells](NativeTransposeFold.lean) applied to MovementCell.

The first stage only consults \(K\) through the constant rows and occurrences of their index. In particular, the test of the generated table does not compare its remaining labels to the input. No selection function chooses a graph or a frame. Both stages use relations and existential witnesses.

For every \(K\), [project_rebuilt and repeat_ops](NativeTransposeRepeat.lean) prove
\[
  \mathrm{Projects}(K,A)\ \longleftrightarrow\ \mathrm{Projects}(R(K),A),
  \qquad R(R(K))\simeq R(K).
\]
The same stability holds for every operation read this way and for the inverse relation. The fixed point criterion is [rebuilt_datum](NativeTransposeRepeat.lean).
\[
  (\exists x,y,z\ K(x,y,z))\ \land\ K\simeq R(K)
  \quad\longleftrightarrow\quad
  \exists e,f,o\ \mathrm{Datum}(K,e,f,o).
\]
Here Datum is the [previous compact table test](../work-native-polar-transport/NativePolarTransportDatum.lean). [transpose_live](NativeTransposeState.lean) strengthens the right side to the recovered state with its arithmetic and symmetry conclusions.

[unique_measurement](NativeTransposeCommon.lean) fixes the scope of uniqueness. If \(K\) projects to even one complete graph \(A\), then \(R(K)\) is the unique fixed table projecting to \(A\), up to agreement on the given carrier. The weaker data of equivalent extracted contacts and a common unit also determine the reconstruction for passing frames. The empty relation is fixed. Nonemptiness here means a witnessed triple. Mere ability to write down a proposition does not supply that witness in this formalization.

## How quadrance and spread arise

The elementary data used by a drawing are incidences. Points are radial when equal or without a common neighbor. A pencil compares two rows on a radial line. A centred parallel is a total, onto relation fixing the origin that preserves and reflects agreement on every active pencil.

* The [shift](../work-native-translation/NativeTranslationDraw.lean) from \(o\) to \(a\) transports the input along the pencil. Its output on \(x\) gives \(a+x\). Centred parallels carrying \(e\) to \(a\) give \(ax\) and the zero case is explicit.
* To read \(p(x,y)\), test a radial candidate \(z\) against every centred parallel taking \(e\) to \(a\) and \(y\) to \(b\). Require \(Q(z,a)\leftrightarrow Q(x,b)\). No coordinate field or inner product is an input.
* The compact form has value \(H(x,y)=e+p(x,y)\). The other form solves \(p(x,y)+H(x,y)=e\). [ReadGram](../work-native-translation/NativeTranslationMeasure.lean) uses four readings and two equations, with spread denoted by \(t\) in this development.

\[
 d=H(x,x)H(y,y)\ne o,\qquad c=H(x,y)H(y,x),
 \qquad t\,d=c,\qquad t+q=e.
\]

[ReturnsCells.values](NativeTransposeAnchor.lean) proves a unique compact pair \((q,t)\) for every \(x,y\) before the commutation argument. For the partner the existence condition is exactly FreePair. The compact measurement theorem does not assert totality across the poles of the other sign.

The two full graphs retain the point indices \(x,y\). A list of unlabeled numbers or one observation lacks this information. [Reconstructs.two](NativeTransposeChoices.lean) proves that the graphs are distinct and exhaust the live fixed readings returning a given reconstructed table. The [decoder](NativeTransposeRead.lean) does not need a flag telling it which of the two it received. A value observed somewhere and absent throughout another row identifies contacts by [Flow.Contact](../work-native-intrinsic-limits/NativeFlowChannel.lean). The diagonal and missing values identify the unit. The frame test requires a unique such unit. The proof recovers this property for either generated graph.

[Decoded](NativeTransposeArithmetic.lean) gives both signed tables, both compact measurements, addition, subtraction, multiplication, powers indexed by generated successors, AND and OR on the two idempotents, and a unique two-sided inverse for each nonzero axial scalar. The partner uses the reciprocal of the cubed second form with its zero case specified. The powers theorem concerns the generated indices. Arbitrary scalar exponents are outside its scope.

## Which hypotheses were recovered

A [slot reversal](NativeTransposeExchange.lean) is total and onto. For \(D(x,u)\) and \(D(y,v)\) it requires
\[
                 K(x,y,z)\ \longleftrightarrow\ K(v,u,z)
\]
for every label \(z\). Two reversals compose to a label-preserving transport. If one reversal exists, every transport factors into two after closing outputs under equal incidence rows. This retains the labels of the table. Knowing its group alone would lose that information.

[MarkedCells](NativeTransposeLabel.lean) uses a label occurring in the table but absent on its own row and column. It requires double-negated separation of equal rows, separation on specified reachable probes, coverage of the pivot column, and one-way consistency of observed labels with the movement recipe. It also requires enough pairs of slot reversals to exchange the axes while fixing the specified diagonal rays, and to send each point into the pivot orbit. [CellMotions.moves](NativeTransposeMotions.lean) derives the corresponding incidence motions and fibre condition. For a complete table, [SymmetryTest.direction](NativeTransposeLabel.lean) recovers the directed occurrence \(K(x,y,o)\) from the unordered contact. This argument applies to the distinguished contact label.

[MovementCell](NativeTransposeCells.lean) shifts a pairing by the unit and performs two centred products. Thus the cubic recipe is specified. A cell returning the origin forces a zero shift output by [zero_product](NativeTransposePivot.lean). Conjugating this movement gives the pivot move used to derive the reversible slide on incidence rows. The [pivot column](NativeTransposeAnchor.lean) supplies the contact level. An exact transport of the full table fixes the origin. Translation is obtained by preserving pencil comparisons.

The second route, [StripTest](NativeTransposePartial.lean), uses a partial table with the earlier incidence tests, a full pivot column and an incidence correspondence sharing prescribed labels on one strip. Three translated cubic comparisons distinguish a scalar by [three_cubes](NativeTransposeCubes.lean). They [identify the adjoint](NativeTransposeStrip.lean). It reverses product order while the transported centred motion acts on the left. Together these force [commutation](NativeTransposeOrder.lean). The correspondence then [reverses every cell on both signs](NativeTransposeExtend.lean). In particular the old loop test is derived. [StripTest.unique](NativeTransposeCompletion.lean) proves uniqueness of the completion over the same incidence. Maximality uses inclusion and needs no maximal-element axiom.

## What remains to be established

The operator has mathematical content beyond reproduction. [SelfFrame](NativeTransposeRead.lean) tests contact consistency and MarkedCells on the generated table. Lean proves it equivalent to Start. Deriving the required reach of the symmetries, the separation tests and the cubic recipe from a more primitive datum remains open. These proofs do not select one carrier or relate arbitrary unrelated measurement graphs. Full complex realization, coverage and settling also remain separate obligations.

The [report](NativeTransposeReport.lean) carries the implications into the [supported solution](NativeTransposeSolution.lean). The supported predicate remains equivalent to Three. [Closure](NativeTransposeDual.lean) retains its explicit Cover and Settled hypotheses where used. The proof inventory is axiom-free in Lean's dependency sense, including the absence of propext, Classical.choice and Quot.sound. Formation rules, inductive declarations and kernel inference remain part of the verification system. Internal recovery of the report does not discharge the checker itself.
