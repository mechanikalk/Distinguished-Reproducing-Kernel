# How the point movements give the arithmetic

The geometry starts with a binary incidence table \(Q\) on points and three marks \(o,e,f\). The first two become zero and one. The transverse mark \(f\) distinguishes the scalar axis. In this note \(q\) and \(t\) stand for quadrance and spread in the project's convention.

## What the geometric test requires

Two points are radial when they coincide or have no common incidence neighbor. A pencil reading at \(k\) is the restriction of an incidence row to points radial to \(k\). A centred parallel is a total, onto relation fixing \(o\) that preserves and reflects agreement of readings at every nonzero pencil. The orbit used for a mark includes \(o\) and its images under these centred parallels.

[MotionCore](../work-native-polar-return/NativePolarReturnMotion.lean) requires all five conditions together.

1. The origin row is empty.
2. Incidence reverses at images of the pivot.
3. An incidence correspondence exchanges \(e,f\) and fixes the specified diagonal rays.
4. Each point can be carried into the pivot orbit by an incidence correspondence. The indicated target fibre satisfies double-negated uniqueness.
5. Each pivot reading has an orbit representative. Any point silent on the specified transverse probes with that reading equals the representative.

[MarkedMove](NativeTranslationGeometry.lean) adds one total movement \(M\) taking \(e\) to \(o\) and \(o\) to \(a\), with \(Q(a,e)\). It preserves agreement at every nonzero pencil in the forward direction and keeps each transverse reading unchanged. This suffices for the following measurement result.

[MotionTest](NativeTranslationBalance.lean) asks for \(Q(a,z)\) for **all** labels of closed paths at the seed. Start with \((e,f,e)\). A centred parallel may move either of the first two entries if it moves the third entry along with it. The [least relation closed under these rules](NativeTranslationLoops.lean) is defined by quantifying over all stable relations. A returning triple has the form \((e,f,z)\). The seed itself gives \(Q(a,e)\). All such \(z\) are radial, and the shared incidence with \(a\) forces \(z=e\). A four-move path followed through the two inverse correspondences gives the scalar commutation condition used in the single-graph decoder. Necessity of this extra condition for every possible decoder remains open.

## Deriving a slide and the scalar operations

[The round-trip argument](NativeTranslationRound.lean) uses a point with nonempty row at the displacement, the exchange of axes and rotation of probes to show that a compatible return fixing \(o\) fixes each complete incidence row. [PivotMove.slide](NativeTranslationOnto.lean) constructs two return movements. One supplies surjectivity on rows, and the other reflects agreement of readings.

The theorem concerns the relation obtained by admitting every representative of each output row. It does not assert surjectivity of the original relation on arbitrarily named points. [PivotMove.graph](NativeTranslationLaws.lean) identifies the resulting relation with addition by the unique displacement \(a\). [by_slides](NativeTranslationAddition.lean) identifies all point sums in terms of slides. The [sum laws](NativeTranslationGroup.lean) use row agreement for associativity, commutation and cancellation. On the marked scalar axis, matching pivot readings force equality of points.

[The raw scalar graphs](NativeTranslationDraw.lean) specify what to do with \(x,y\) on the axis.

| Output | Geometric instruction |
| --- | --- |
| \(x+y\) | Move \(o\) to \(x\) along the transverse pencil and read the image of \(y\) on the axis. |
| \(xy\) | Fix \(o\), move \(e\) to \(x\) by a parallel correspondence and read the image of \(y\). For \(x=o\) use the constant origin output. |
| \(x-y\) | Find the displacement \(z\) for which \(y+z=x\). |
| \(x^{-1}\) | Find \(y\) for which \(xy=e\). For nonzero \(x\), reversing the parallel correspondence gives the other equation and the same unique inverse. |
| \(x^n\) | Start at the point pair \((o,e)\). Advance the index by the pivot and the value by multiplication by \(x\). Take the least closed relation. |
| AND, OR | On idempotents use \(xy\) and \(x+y-xy\). [motion_bit_cases](NativeTranslationOps.lean) proves that the idempotents are exactly \(o,e\). |

The exponent is a generated point index. The result does not supply exponentiation for every arbitrary scalar exponent.

## Reading the measurements without a supplied metric

[ReadPair](NativeTranslationDraw.lean) determines the axial pairing \(p(x,y)\). For every centred parallel sending \(e\) to \(a\) and \(y\) to \(b\), the candidate \(z\) must satisfy
\[
Q(z,a)\ \longleftrightarrow\ Q(x,b).
\]
These comparisons determine the pairing without a coordinate field or a supplied conjugation operation. Form \(H(x,y)=e+p(x,y)\) on the compact side and \(H(x,y)=e-p(x,y)\) on its partner.

[ReadGram](NativeTranslationMeasure.lean) uses the four readings in order. Write
\[
d=H(x,x)H(y,y),\qquad c=H(x,y)H(y,x).
\]
It asks for a nonzero \(d\) and solves
\[
t d=c,\qquad t+q=e.
\]
Equivalently \(q d=d-c\). The order of the factors matters in the proof. For example, a vanishing cross product gives \(t=o\) and \(q=e\) whenever \(d\) is nonzero. The [measurement theorem](NativeTranslationGeometry.lean) proves unique compact outputs for every pair. For the partner, existence is equivalent to the earlier FreePair condition. The proof does not turn a pole into an inverse of zero.

## Returning from one complete graph

Given just the compact quadrance graph or just the compact spread graph \(A\) on the same carrier, [the decoder](../work-native-intrinsic-limits/NativeFlowChannel.lean) detects labels attained somewhere but omitted from some entire row. It declares contact at a cell when such a label occurs there. The diagonal and omitted labels, together with nonempty contact at the unit, identify \(e\).

[redraw_arithmetic](NativeTranslationDecode.lean) proves pointwise recovery of \(Q\) and uniqueness of the unit. It proves that the recovered relation again passes MotionTest and that the same graph qualifies there. Redraw quantifies over passing frames on the recovered relation. All such frames with the detected unit give exactly the same arithmetic graphs. The unit, transverse mark, origin and choice of channel are absent from the decoder inputs. This requires a complete graph with point-valued labels. No claim here reconstructs the plane from a sample, or from the partial partner graph alone.

[MotionState](NativeTranslationState.lean) also reconstructs both signed tables and reproduces the tests after iterated column decoding. [Regenerates](NativeTranslationDecode.lean) is a test on \(A\) alone. Its equivalence with being a graph of some qualifying geometry proves closure under this recovery procedure. It leaves existence and uniqueness across all carriers open.

## Full table and the remaining selection problem

The full table \(K\) records the labels. Its exact symmetries preserve every comparison. [table_motion](NativeTranslationLaws.lean) proves they fix the origin and preserve intrinsic addition. A movement sending \(e\) to \(o\) cannot itself be such an exact symmetry. The remaining problem is to derive the required movement and its compatibility from the joint structure of the table.

There are two alternative characterizations. [LocalTest](NativeTranslationTwo.lean) uses the motion core, one inhabited generated cell and tests on the labels of two cells. [TableTest](NativeTranslationCycle.lean) uses a flat row, the generated pivot column, checks on accessible labels, reversal, exchange, rotation and agreement on the two pencils for observed cells. This second route recovers the empty row and the resolution rule. It still uses the recording construction. Its equivalence to the earlier marked Datum and its uniqueness result require care about the marks. Uniqueness compares passing tables on a shared carrier with a shared pivot and equivalent incidence.

[The two-point example](NativeTranslationExample.lean) has an occupied edge, reversible addition, recognition and an inhabited generated pivot column. Yet no required slide exists. It uses coincident marks and a self-edge. It tests the weaker conditions only and supplies no competing compact-dual geometry.

[The supported report](NativeTranslationReport.lean) places these conditional deductions at each supported level. Support remains equivalent to Three. Recovery there retains Sweep and table agreement. The lifted closed drawing uses Cover and Settled. The [audit](README.md) checks that the proofs use no Lean axiom declarations. Deducing a conditional result and recovering its statement inside a solution leave open the existence of that solution and the justification of the inference rules used to verify it.
