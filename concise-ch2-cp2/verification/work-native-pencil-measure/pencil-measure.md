# From the table to projective geometry and back

Write K(x,y,z) for the statement that the comparison of x and y can carry label z. Labels are points. The entire relation can be invariant even though individual points move. Retaining the relation preserves more information than its symmetry group alone.

## Starting point

[PencilFixed](NativePencilPanels.lean) has three requirements.

1. Read incidence Q by [Participation](../work-native-role-return/NativeRoleSupport.lean). This extends constant-row detection symmetrically and allows substitution of realized labels with identical profiles. Require [PencilSite](../work-native-role-return/NativeRoleReturn.lean) on Q at marks o, e, f. This specifies an origin, weak separation, axis exchange, pinning, centred readings and motion on one pencil.
2. Require one entry of K.
3. Require that K consist exactly of the entries common to every table closed under the given inference rule. The rule moves a shifted comparison together with the shifted unit diagonal. Its terminal observation comes from a scan of motions preserving the entire table or from a unit diagonal already admitted by the table under construction.

The incidence interpretation and choice of rule are explicit. Deriving them from bare invariance remains open. The [earlier result on emptiness](../work-native-role-return/NativeRoleExistence.lean) distinguishes contradicting emptiness from constructing a positive entry.

## Eliminating the sum test

Previously a column move searched for a scalar multiple and added it by an incidence-defined sum. [PencilColumn](NativePencilMotions.lean) uses just points. Choose the origin or an image of the second point under a parallel correspondence fixing the origin. Move that image by a pencil shift taking the origin to the first point. The endpoint is the new first point.

An occupied consequence supplies the required slide before the comparison with arithmetic. The site and the entry then supply the geometry needed to show that this motion has exactly the earlier effect. The equivalence extends to synchronized tracks, to the consequence relation and finally to [the original formal datum](NativePencilSource.lean).

## Quadrance and spread

[RowProjection](../work-native-complete-sweep/NativeCompleteProjection.lean) matches two point scalings to the same endpoint. To measure x and y, project the unit from x toward y and back. Call the resulting point s. Find the axial point q taken to the unit by a pencil shift sending o to s. Neither construction requires an arithmetic table.

[The measurement proof](NativePencilMeasure.lean) gives existence and uniqueness of both values for every pair. In this project `Projective.spread` denotes the normalized overlap, also called complementary spread. Quadrance is q. After recovering addition, [PencilOutput](NativePencilSolution.lean) verifies that s + q = e using the sum drawn from either graph.

## Drawings from either graph alone

The decoder is given all the cells of one measurement graph L. Tests on equal labels and on motions of L identify incidence, the centre and the unit. [These drawings](NativePencilAxis.lean) then need no transverse axis.

| Operation | Construction on the recovered unit ray |
| --- | --- |
| Addition | Move y by a shift carrying o to x. |
| Subtraction | Solve for the second summand by exchanging slots. |
| Multiplication | Take the image of y under a parallel correspondence fixing o and carrying e to x. A zero multiplier gives o. |
| Reciprocal | Solve for a product equal to e. A nonzero input has a unique two-sided solution. |
| Power | Start with exponent o and value e. Move the exponent by the unit while multiplying the value by the base. |
| Conjunction and disjunction | On the two multiplicative idempotents use the product and the sum minus the product. |

[The field identities](NativePencilLaws.lean) and [unique-output results](NativePencilTotal.lean) apply on the recovered scalar axis. Powers use generated exponent points. [draw_truth](NativePencilTruth.lean) checks all eight Boolean outputs. For example the pair of unit inputs has both conjunction and disjunction equal to the unit. The proof of disjunction in this case draws the sum of two units and cancels one copy of the unit.

## Recovery of the input

[Reconstruction](NativePencilRecover.lean) searches inside the detected incidence for an admissible transverse mark. It takes the entries shared by all returning candidates at those marks. An existence test guards against empty families. Agreement of the incidence and unit makes the choice of admissible transverse mark immaterial.

If two marked solutions on the same point type share one complete measurement graph, they agree on every comparison. This also works when the decoder has no tag telling it which of the two measurement graphs it received. [The prior counterexample](../work-native-role-return/NativeRoleContrast.lean) explains why merely preserving all the same motions would allow excess labels.

## Dependency boundary

The raw definition replays include the input and output, reconstruction, measurements, operation drawings and laws. They exclude the earlier sum, product and metric predicates. The proofs comparing the drawings with prior results still use those earlier definitions. In particular the proof of `PencilFixed.arithmetic` uses `IntrinsicSum` and the geometric tests derived from the fixed point. The input supplies neither of them as a separate premise.

The [report](NativePencilReport.lean) carries these implications at accepted proof levels. The [support criterion](NativePencilBook.lean) still requires a twin representative, coverage and settling alongside a candidate. Existence and uniqueness across arbitrary geometries, a full complex realization and recovery of the host logic remain open. Lean still supplies its kernel rules.
