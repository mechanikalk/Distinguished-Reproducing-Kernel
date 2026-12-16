# Recovering arithmetic from a projective relation

Start with a binary incidence relation \(Q\) on a type \(X\) and a candidate unit \(e\). [Pointed.bootstrap](NativeRelationalFramePointed.lean) proves the following conditional statement. If the joint tests below hold for some transverse point \(f\) and origin \(o\), then either complete compact measurement graph on \(X\) recovers both measurements, seven arithmetic relations, and the full compact table. All admissible choices of the auxiliary points give the same labels. Agreement means equivalence of relations at every tuple.

The measurement graphs are derived. The hypothesis about a complete graph is needed when asking what can be recovered from a reading. To generate a reading one takes the quadrance graph or the spread graph of \(Q,e\) itself. The comparison with that graph is then reflexive.

## How an incidence becomes arithmetic

For \(x,y\) on the scalar axis, addition and multiplication are first expressed as motions. A slide in the direction specified by \(f\) taking \(o\) to \(x\) takes \(y\) to the sum. A paired motion fixing the origin and taking \(e\) to \(x\) in its first component takes \(y\) to the product. The zero case is explicit. Both components act on the whole table. For any related rows and columns the set of labels must agree pointwise. The components can differ.

[Responds.operations](NativeRelationalFrameDecoder.lean) identifies these relations and their consequences with the geometric operations on the incidence plane. [Responds.measures](NativeRelationalFrameDecoder.lean) proves that exactly one pair of readings exists for every pair of points, and [Responds.metric](NativeRelationalFrameDecoder.lean) identifies that pair with the projective definition. In arithmetic notation let \(P\) be the recovered pairing and \(H(x,y)=1+P(x,y)\). The compact convention in this project is

\[
 t(x,y)=H(x,y)H(x,y)^*\big(H(x,x)H(y,y)\big)^{-1},
 \qquad t(x,y)+q(x,y)=1.
\]

The code calls \(t\) spread and \(q\) quadrance. In particular \(t(x,x)=1\). This totality result concerns the compact sign. A denominator that vanishes on the other side requires separate treatment.

For example the two comparisons \((o,e)\) and \((e,f)\) have spread \(1/2\) and \(1/4\), respectively. A value that transfers to the unit through both has to be \(8\). The [previous proof](../work-native-projective-balance/projective-balance.md) derives these relations in the geometry. In the response rule `Walk`, start both coordinates at the unit, update together by \((x,y)\mapsto(x+ax,y+y)\) for the tested pairing \(a\), and require a positive number of steps and transfer of the second coordinate to the unit. This yields the cubed shifted comparison. The rule uses the internally defined relation `Ratios` for the transfer. It relies on specific tests and simultaneous iteration. A derivation of this choice from primitive symmetry remains open.

## Exactly what must hold

[Mask](NativeRelationalFrameMask.lean) constructs a ternary table from \(Q,e,o\). It places \(o\) at incidences and \(e\) where either argument has an empty incidence row. [Presents](NativeRelationalFramePresentation.lean) applies the following tests to that mask. [Pointed](NativeRelationalFrameRestore.lean) quantifies over \(f,o\).

1. [Trace](NativeRelationalFrameAccess.lean) asks for a silent origin, active unit and symmetric incidence. The response has an occupied unit column and the only constant value on its origin row is the unit, which occurs throughout that row. Visible images of the unit under paired motions distinguish radial points by incidence. Silence on the two pencils implies silence everywhere. Incidence admits an exchange of the two axes fixing the specified corner rays, and the homogeneity condition moving each point to the unit axis with the stated preimage test.
2. [Overlap](NativeRelationalFrameContact.lean) asks for one incidence at which the response returns the origin. Under a paired frame it is equivalent to the normalization previously obtained from reflection on a whole axis.
3. [DetectsZero](NativeRelationalFrameDensity.lean) on the response asks that each radial point silent to all visible unit images be an origin. This gives double-negated visibility of active points. The proof uses [axis equality](NativeRelationalFrameDecision.lean) and [commutativity](NativeRelationalFrameDensity.lean) before deriving actual reach.

These are joint constraints. [Trace.spine](NativeRelationalFrameSpine.lean) and [Trace.reach](NativeRelationalFrameSeparation.lean) recover the incidence structure and axis reach. On the mask with an incidence spine, [incidence_frame_iff](NativeRelationalFrameIncidence.lean) reduces existence of the paired frame to a single witnessed hit on the unit row. [scale_pair](NativeRelationalFrameScaling.lean) uses the radial contact level \(\delta\) to choose a compensating factor \(k\) with \((a\delta)k=\delta\), before commutativity or calibration. Mere negation of an empty unit row only supplies the double-negated version of the existence argument.

[Responds.datum](NativeRelationalFrameResponse.lean) proves the compact conditions for the output. For arbitrary tables [responds_iff](NativeRelationalFrameMatching.lean) characterizes this test by reach together with the existence of a compact datum on the same incidence relation with those marks. [Generates](NativeRelationalFrameNames.lean) tests exact return of a labelled input, and [generates_iff](NativeRelationalFrameRecognition.lean) proves its equivalence to the earlier datum.

## What one complete graph determines

[Responds.decode](NativeRelationalFrameDecoder.lean) and [Presents.bootstrap](NativeRelationalFrameBootstrap.lean) compare the operations read from either graph with those on the input geometry and the output. The decoder receives a graph on the same points. It does not need the channel name. The conclusions are statements about graphs of relations.

| Operation | Geometric description | Scope |
| --- | --- | --- |
| Addition | Translate the second argument by the first | Scalar axis |
| Subtraction | Solve the addition equation | Scalar axis |
| Multiplication | Use the paired motion of the unit, including the zero case | Scalar axis |
| Exponentiation | Iterate the product starting at the unit | Exponents marked by successive unit steps from the origin |
| AND | Multiply two idempotents | The two bit points |
| OR | Add the bits and subtract their product | The two bit points |
| Reciprocal | Solve the product equation at the unit | Two-sided inverse of a nonzero scalar |

A pair of idempotent points does not supply arbitrary propositions of Lean. Full complex exponentiation and a choice of values by an executable algorithm are outside the theorem.

## How many labels have to survive?

For a ternary table, incidence means that some output at that cell indexes a constant row. [Residue](NativeRelationalFrameResidue.lean) keeps precisely those entries and the entries making up constant rows. For a datum this leaves the incidences labelled by the origin and the single origin row labelled by the unit. It discards even the unit value at the reversed cell \((e,o)\), retained by the previous extraction.

* [residue_minimum](NativeRelationalFrameResidue.lean) proves that a subtable preserves all incidences exactly when it contains this residue. [residue_action and residue_return](NativeRelationalFrameMinimum.lean) prove preservation of all paired actions and return of the original table both by the marked response and by unmarked recovery.
* [Fits](NativeRelationalFramePartial.lean) tests that a constant row supplies a unit, that the incidence is pointed there and that the partial labels are contained in the reconstruction. This is equivalent to existence of a completion with exactly that incidence. The completion is unique.
* [Fits.interval](NativeRelationalFrameInterval.lean) proves that every table between the residue and the restored table by inclusion is compatible and gives the same reading, and conversely. [Fits.gap](NativeRelationalFrameInterval.lean) proves these endpoints differ. By [maximal_iff](NativeRelationalFrameOrder.lean), maximal compatible tables at fixed incidence are exactly the recovered data.

This minimality concerns deletion of entries while preserving the given incidence rule. An external incidence relation with a marked unit can represent the same information directly.

## Which selection questions remain?

[RealizesTable.unit](NativeRelationalFrameRestore.lean) proves that any two realizations on one incidence relation agree precisely when their units agree. The transverse witness can vary. The residue internally identifies its unit by the constant row. A proof that bare unmarked incidence forces a single unit remains open.

[competing](NativeRelationalFramePointed.lean) constructs, from any datum, its uncubed shifted comparison. It has the same paired motions and both readings. The response returns the correct compact table, yet the uncubed input fails compatibility. This locates an exact distinction between recovering the response and justifying every original label.

[RelationalFrameReport](NativeRelationalFrameReport.lean) includes the earlier results and these conditional implications. [The support proof](NativeRelationalFrameSolution.lean) attaches the report at every checked level. Its converse reads the prior conditions from a supplied level-zero run. [The drawing bridge](NativeRelationalFrameDual.lean) still takes coverage and settling on the represented plane. Deriving those, selecting the response and its tests from primitive relational reproduction, and uniquely realizing the full complex compact dual remain open. Proof membership under those premises does not itself establish the premises or derive the logic used by the checker.
