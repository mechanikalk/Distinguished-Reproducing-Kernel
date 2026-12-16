# What a whole table determines

Write \(I(x,y)\) for the binary incidence relation called `Q` in Lean, reserving \(q\) for quadrance. Write \(K(x,y,z)\) when the comparison at \((x,y)\) has value \(z\). This lets the values live on the same carrier as the points. All equivalences of tables below mean agreement at every tuple.

[unmarked_iff](NativeStateSymmetryRecovery.lean) gives the central result. For any fixed \(I\), the joint tests below are equivalent to existence of a reconstructed complete state to which every other complete state on \(I\) corresponds. That correspondence simultaneously carries the two inputs, the output, both signed comparisons, their domains, both measurements and the arithmetic graphs.

## How the unit appears

[Admissible](NativeStateSymmetryTests.lean) takes just \(I\). Its three clauses are simultaneous.

1. [WeakSketch](NativeStateSymmetrySketchCore.lean) asks for some pivot \(e\), transverse point \(f\) and origin \(o\). An origin has an empty row. The pivot has a row that cannot be empty. Its axis consists of the pivot and points sharing no neighbour with it. The test requires reversal of incidences from the axis, distinction of axial points by their rows, detection of an empty row by the two axes, a symmetry exchanging axes and fixing corner rays, homogeneity, a slide taking \(o\) to \(e\), and an axial representative of every restriction to the pivot axis. Parallels fixing \(o\) must reach every active axial point from the pivot and preserve absence of a common neighbour with the moving pivot. A parallel covers both sides and preserves which pairs have identical restrictions to each active axis.
2. [Commute](NativeStateSymmetryCommute.lean) requires that origin-fixing parallels commute up to equality of incidence rows. It can be tested without choosing a pivot. With the geometry from the first clause this gives commutation of the scalar products.
3. [ContactUnit](NativeStateSymmetryInversion.lean) asks for some point incident to its image under a parallel fixing an origin, squaring to the identity on rows, and acting nontrivially on rows. This point need not be the pivot in the first clause.

The proof first recovers the earlier incidence geometry [Spine](NativeStateSymmetrySketchWeak.lean). This suffices to analyze the parallel in the third test. In scalar notation its image \(a\) of the temporary unit satisfies \(a^2=1\). The proof compares \(a(1+a)\) to \(1+a\). If \(1+a\) is nonzero, cancellation forces \(a=1\) and then every row is fixed. Hence \(1+a=0\). [half_iff](NativeStateSymmetryTurn.lean) identifies the union of these parallels with the opposite relation \(x+y=o\). Consequently the third test expresses incidence with one's own opposite.

[start_pivot](NativeStateSymmetryStart.lean) uses the three tests together to obtain a suitable unit on the original axis. More generally an eligible point is precisely one in contact with its opposite whose axis is distinguished by rows. The proof gives existence without choosing a point canonically. [Start.recovers](NativeStateSymmetryStart.lean) recovers the stronger pivot motion, the paired frame on the two-label mask, the response and the full labelled datum.

## From geometry to measurements and back

The [earlier construction](../work-native-relational-frame/relational-frame.md) expresses addition by a slide and multiplication by the action taking the unit to a prescribed scalar, with zero handled separately. These operations allow the comparison ratio to be expressed geometrically. With recovered pairing \(P\) and compact shifted comparison \(H(x,y)=1+P(x,y)\), the convention here is

\[
t(x,y)=\frac{H(x,y)H(x,y)^*}{H(x,x)H(y,y)},\qquad q(x,y)+t(x,y)=1.
\]

Here \(t\) is called spread. Thus the compact diagonal has \(t=1\), \(q=0\). The [complete state](NativeStateSymmetryRecovery.lean) includes existence and uniqueness of the compact pair at every cell and uniqueness of the dual partner up to agreement. The other sign retains its denominator domain.

For example, the recovered spreads at \((o,e)\) and \((e,f)\) are \(1/2\) and \(1/4\). In the [response construction](../work-native-projective-balance/projective-balance.md) those two transfers together take \(8\) to the unit. The simultaneous iteration doubles one entry while multiplying the other by the shifted comparison. The transfer condition selects the cubed comparison. This explains where the specified iteration enters. A derivation of this particular iteration from primitive invariance is open.

[read_solution](NativeStateSymmetryDecoder.lean) proves that *either* complete compact graph, on the same points, recovers the two measurements, the labelled table and the operations on the table and its least incidence-preserving subtable. No second measurement or channel tag is required. [ReadsBack](NativeStateSymmetryReadingTest.lean) tests a candidate graph against its own contact incidence, unit mark, starting motions and projected ratios. [ReadsBack.recovers](NativeStateSymmetryDecoder.lean) derives the unit uniquely and returns a state satisfying the starting tests again. One numerical sample would be insufficient input to this theorem.

| Graph | Meaning here |
| --- | --- |
| \(+,-,\times\) | Scalar-axis operations, with subtraction determined by the addition equation |
| \(x^n\) | Iterated products with exponents marked by successive unit steps |
| AND and OR | Product and sum minus product on the two idempotent points |
| Reciprocal | Two-sided multiplicative inverse for a nonzero scalar |

There is no assertion of arbitrary complex exponentiation or an identification of all Lean propositions with bits. The proof constructs relations and proves their properties. Its order of dependence matters. Incidence first supports enough arithmetic to define ratios. The complete ratios then suffice to recover those operations again.

## When is the fixed point unique?

For two realizing tables, [same_symmetry](NativeStateSymmetryEquivalence.lean) gives equivalent tests on a particular relation \(D\) covering both sets of points.

* \(D\) carries the full comparison table, so for \(D(x,u), D(y,v), D(z,w)\) one has \(K(x,y,z)\leftrightarrow L(u,v,w)\).
* \(D\) carries incidence and relates the two units.
* \(D\) carries the least incidence-preserving subtable.
* \(D\) carries the full compact quadrance graph.
* \(D\) carries the full compact spread graph.

[coherent_iff](NativeStateSymmetryAlignment.lean) includes all seven operations and both signs. The correspondence can move the output itself. If output values are to be fixed externally, that is a stronger convention. [Corresponds.inverse](NativeStateSymmetryGroup.lean) returns the starting row after reversing a correspondence. [separated_unique](NativeStateSymmetryUniqueness.lean) gives exact pointwise inverse laws when different points have different rows.

[classify_all](NativeStateSymmetryUniqueness.lean) distinguishes three conclusions.

1. Fixing incidence and the unit fixes the table. For two realizing tables, equality of the sets of values of constant rows is necessary and sufficient for pointwise agreement.
2. Forgetting the unit permits distinct tables. [two_fixed](NativeStateSymmetryOpposite.lean) constructs a second self-reproducing table on the same incidence using the opposite unit. The constant row shows how to distinguish these tables.
3. All such solutions on the fixed incidence are related by simultaneous correspondence. Between two realized incidences the existence of any incidence bridge suffices for existence of a full correspondence. The proof may adjust the original bridge to line up the units.

The remaining classification question is whether different admissible incidences must themselves be related. This proof gives no such bridge in general.

## What returns under repetition?

[ReturnLaws](NativeStateSymmetryLaws.lean) packages existence, the geometric equivalences, the opposite, stabilization, unit selection, classification, motion transport and decoding. [repeat_iff](NativeStateSymmetryRepeat.lean) proves that admissibility is equivalent to recovery of equivalent incidence and these laws throughout the closure under four steps. The steps take incidence of the built table, incidence of its least subtable, contact of a complete reading, or incidence after decoding that reading. Each step permits a fresh eligible unit. The conclusion concerns equivalence of the incidence and return of the laws.

The [supported solution](NativeStateSymmetrySolution.lean) includes the [conditional report](NativeStateSymmetryReport.lean) at every accepted level. Its membership agrees with the preceding solution, and its support is equivalent to the earlier three conditions. [Start.solution](NativeStateSymmetryDual.lean) keeps coverage and settling explicit for the lifted plane. The converse from closed drawings also returns a complete state and its laws.

Proving a conditional law inside the solution does not discharge its premise. The open work includes deriving the starting tests and response rule, selecting the underlying incidence across carriers, establishing the required completion and recovering the full complex compact dual. Empty Lean axiom lists do not establish a derivation of Lean's inference rules from the datum.
