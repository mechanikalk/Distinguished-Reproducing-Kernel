# What the whole comparison table determines

## Start with the geometry

The point type and marks are fixed. Write \(K(x,y,z)\) for a comparison of two points with label \(z\). This permits more than one label in a cell. The same point type serves as the type of labels.

1. [Role](NativeRoleProfile.lean) relates identical points, or realized labels occurring in exactly the same cells. An unused label retains its identity.
2. [Participation](NativeRoleSupport.lean) begins with the edges detected by a comparison whose label has a constant row. It includes the reverse edges and allows substitution of equal realized profiles in either point position. `AdmitsRoles.least` proves this is the least incidence with these properties. Reading the labels as points in this way is a choice of interpretation.
3. [PencilSite](NativeRoleReturn.lean) fixes the origin \(o\), unit \(e\) and transverse mark \(f\). Its tests are origin, weak row separation, axis exchange, pinning at zero and the unit, centred parallel readings, and incidence motions for points in one pencil. The proof of [WeakSite.spine](NativeRoleSite.lean) uses a slide and a live unit. These appear when a real entry unfolds in the expansion.
4. [StepTable](NativeRoleInference.lean) propagates a shifted comparison in parallel with the shifted unit diagonal. A terminal label can come from the whole-table return scan, or from the unit diagonal of a table already under construction. The scan uses relations preserving all labels and geometrically defined round trips. The rule specifies how observations count as evidence.
5. For fixed incidence and input table, `Derives` takes all consequences common to every table closed under that rule. Monotonicity proves closure and exact fixedness. The full input `Founded` requires the pencil tests on the recovered incidence, an actual entry, and pointwise equivalence of \(K\) to its derivable entries.

The last item distinguishes two fixed point questions. A least consequence table exists for each fixed rule. Agreement of that table with the input used by the rule is a further property. [Founded.all_rules](NativeRoleGround.lean) records the resulting membership statement. [derives_nonempty](NativeRoleExistence.lean) proves that agreement alone contradicts emptiness. With the pencil tests present, positive occupancy is equivalent to stability under double negation at the single cell \(K(o,e,e)\).

## Two measurements and arithmetic

Let \(Q\) denote the recovered incidence, \(P_{xy}\) the [row projection](../work-native-complete-sweep/NativeCompleteProjection.lean) from \(x\) to \(y\), and \(e\) the unit. The following formulas abbreviate relations, with existence and unique output proved in [ProjectedLaws](NativeRoleArithmetic.lean).

\[
 s(x,y)=P_{yx}(P_{xy}(e)),\qquad
 q(x,y)\text{ is the axial point satisfying }\operatorname{IntrinsicSum}_Q(s(x,y),q(x,y),e).
\]

The projection balances row factors by geometric scaling. The sum test is a relation defined by incidence probes. Thus it is possible to construct the complement before identifying that relation with scalar addition. The [two projection graphs](../work-native-complete-sweep/NativeCompleteCompare.lean) are `Returned` and `Residual`. The development calls the normalized overlap `Projective.spread`. In the complementary-spread convention it is \(s\), with \(q+s=e\). This naming matters when comparing conventions for spread.

The arithmetic proof does more than relate two outputs for one pair. It reconstructs an incidence and unit from tests on an entire measurement graph. Reading projective operations there agrees with the independently constructed shear operations on the original incidence. The proof verifies the sum of the two measurements by each of the three readings. The same decoding supplies

- addition, subtraction and multiplication with unique axial outputs,
- a unique two-sided reciprocal at each nonzero axial input,
- iterated powers at generated exponent points and conjunction and disjunction on idempotents,
- both signed kernels and the signed metric relations, retaining the opposite metric's denominator condition.

[Founded.arithmetic](NativeRoleArithmetic.lean) works directly from the marked table. The proof reconstructs the geometric tests and uses the prior projective comparison theorems. Those comparisons contain the definitions of the arithmetic being recognized. No operation table is a parameter of `Founded`. A single reported pair of numbers would be insufficient data for the graph decoder.

## Why the order of multiplication is forced

[Expansion.edges](NativeRoleEdges.lean) identifies the recovered incidence before the proof of commutativity. A closed panel move transports a label through every occupied cell. [Expansion.every_collision_iff](NativeRoleCollision.lean) identifies the obstruction. If a product changes when the factors are swapped, every occupied nonzero value has a different label with the same profile and disjoint, nonempty incidence support. Conversely the existence of such collisions at all those entries implies an order conflict.

One incident realized label whose incidence survives every equal-profile substitution rules this out. Participation ensures that substitution property. [Founded.order](NativeRoleGround.lean) proves commutativity without the prior confirmation test or a prescribed degree. It follows that allowing previously derived diagonal entries adds no new results beyond the scan. The occupied fixed point is equivalent to the earlier formal `Datum`. For the older rule on bare constant-row edges, [independent_ordinary_iff](NativeRoleSingle.lean) exhibits exactly where compatibility with relabeling enters.

## Which entries are necessary

For one fixed incidence and set of marks, [diagonal_iff_union](NativeRoleUnion.lean) identifies diagonal-closed inputs with nonempty unions of positive generated powers of the same row factor on a tested plane. The diagonal determines the set of degrees. [union_return_iff](NativeRoleSelection.lean) says that one successful return requires and suffices for inclusion of the third degree. Here the third degree is identified using successive geometric additions of the unit.

This allows a precise counterexample to uniqueness under the weaker condition. On any such plane the union of squares and cubes has the same incidence and all the same label-preserving motions as the cubic table. It is generated from its diagonal and passes a return. Yet the union has an extra entry. [extra_alternative](NativeRoleContrast.lean) verifies the strict inclusion.

Three results go further.

- [Founded.all_alternatives](NativeRoleGround.lean) characterizes every entry by membership in all returning alternatives that reproduce the marked incidence. The cubic table is least by inclusion. Irredundancy, defined by the inability to delete entries and remain admissible, selects exactly this table.
- [Founded.all_witnesses](NativeRoleObligations.lean) permits arbitrary extra entries. Each competitor need only include the propagation of one geometric exhaustion witness. The intersection is unchanged. This is a separate use of the geometric exhaustion predicate after the scan has been justified.
- [Derives.result and derivation_idempotent](NativeRoleIntersection.lean) send every diagonal-closed input at this incidence to the same solution, and a second application preserves it. [necessary_arithmetic](NativeRoleArithmetic.lean) recovers the laws on the intersection assuming existence of an alternative. Existence prevents a vacuous universal condition.

## What still has to be recovered

The remaining work starts before the pencil tests. An arbitrary preserved table has yet to supply the interpretation of active labels, the marked pencil, a positive entry and the particular propagation and scan rules. Simultaneous constraints have reduced the choices at fixed incidence. Uniqueness across carriers, a full complex realization and the older unrestricted multivalued regeneration question remain open.

[role_exists](NativeRoleBook.lean) gives the exact additional tests for a supported orientation together with sweep. Along with an alternative at some origin it requires a bijective representative of the twin relation fixing the transverse mark, coverage and settling. The report internalizes the stated implications at accepted levels. It does not establish their premises for every starting relation or justify the rules of Lean itself.
