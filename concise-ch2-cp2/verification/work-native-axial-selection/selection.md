# Testing axial symmetry and orientation

Let $Q$ be binary incidence, let $e,f,o$ mark the candidate frame and let $A$ be either of the derived compact comparison tables. The first ray carries the scalars. Write $A(x,y)$ for its unique point label once this has been proved. The Lean definitions use ternary relations and compare labels by equality.

## What can be read before commutativity

On the scalar ray, record two entries for a point $x$.

$$
(A(o,x), A(x,e)).
$$

[marks_iff](NativeAxialSelectionRead.lean) proves that two points give the same readings precisely when both $xx^*$ and $x+x^*$ agree. The order of the factors is fixed. The first observation recovers the ordered norm. The second determines the directed product $(1+x)(1+x^*)$ because the diagonal responses are already known. Subtracting the common terms leaves the trace.

A particularly informative observation is

$$
A(o,e) = A(o,x) = A(x,e).
$$

[EquilateralAt](NativeAxialSelectionEquilateral.lean) uses just these equalities. The first one forces $xx^*=1$. At the origin and unit, the spread $t$ satisfies $t(1+1)=1$. Applying that same spread to the new denominator $(1+1)(1+1)$ gives $1+1$ for the directed product. This forces $x+x^*=0$. The converse is proved using the same balances. Hence the observed point has norm one and its adjoint is its opposite.

[phase_image_iff](NativeAxialSelectionRotation.lean) proves the geometric interpretation. A ray-preserving incidence correspondence takes $e$ to $x$ and, on a second step, takes $x$ to the half-turn image of $e$. Neither this proof nor the measurement calculation depends on scalar commutativity, central norms, or the earlier generator definition.

## The two restrictions on the full state

[PhaseTests](NativeAxialSelectionTriangle.lean) retains the [seven plane conditions](../work-native-intrinsic-tests/tests.md) and adds two requirements on incidence.

1. **RadialProbe.** For a ray-preserving incidence correspondence sending a nonzero axial point $x$ to $y$, some *one* dilation hits both diagonal comparisons. More precisely, it sends $x$ to a point incident with $x$ and $y$ to a point incident with $y$. The dilation may depend on the correspondence and the point.
2. **TwoPhases.** The possible first images of the unit in the quarter-turn test are exactly two distinct points. The condition counts images, allowing multiple correspondences.

The first condition is equivalent to preservation of the origin labels along the unit ray by those correspondences. [radial_reciprocity](NativeAxialSelectionReciprocity.lean#L38) upgrades this to label symmetry for every pair in the table. The reverse implication holds too. The comparison may also be restricted to inputs on the two distinguished rays by [cross_iff](NativeAxialSelectionCross.lean).

The proof uses [a Cayley transform](NativeAxialSelectionCayley.lean) to pass from norm-one scalars to skew scalars. A skew scalar has adjoint equal to its negative. [Expansion at the unit](NativeAxialSelectionMixed.lean) then shows that fixed and skew scalars commute. For fixed $u,v$, the difference $w=uv-vu$ is skew. Hence $w$ commutes with both $u$ and $v$, and $wu$ is skew as well. Commuting $wu$ with $v$ forces $uv=vu$ by cancellation if $w$ is nonzero. If $w$ is zero the equality already holds. [The resulting proof](NativeAxialSelectionBracket.lean) makes all norms central without using either orientation.

## How two possibilities force commutation

[phase_forces](NativeAxialSelectionTurns.lean#L32) has a direct proof from incidence. Write $i,j$ for the two images. For each nonzero scalar $b$, the probe condition makes $i$ commute with $b^*b$. The change of scale $bi=yb$ therefore [gives another quarter turn](NativeAxialSelectionChange.lean), so $y=i$ or $y=j$.

Suppose $bi=jb$. The same alternatives hold for $b+1$ and the zero multiplier is handled directly. If $(b+1)i=j(b+1)$, subtraction gives $i=j$. In the other case $(b+1)i=i(b+1)$ already gives $bi=ib$. Thus $i$ commutes with every scalar. [orbit_collapse](NativeAxialSelectionOrbit.lean) implements this argument.

The probe argument and [the fixed and skew decomposition](NativeAxialSelectionSplit.lean) make norms central. Traces are central by expanding the norm of $1+x$. The identity

$$
(i-i^*)x = \operatorname{tr}(ix) - i^*\operatorname{tr}(x)
$$

then makes every scalar central by cancellation. [centre_abelian](NativeAxialSelectionTrace.lean) proves this step. The earlier test over all dilation triples and the existence of a generator are now consequences. [phase_tests_iff](NativeAxialSelectionTriangle.lean#L36) also proves the converse.

## An alternative using just one double reading

Assume the comparison is reciprocal on the two axes. [short_centre](NativeAxialSelectionBound.lean) proves that an axial scalar commutes with every scalar precisely when at most two axial points give its pair of readings. This yields two criteria.

* Requiring the bound everywhere characterizes commutativity even when the adjoint fixes every scalar.
* Finding **one** pair of readings with exactly two distinct axial points forces commutativity and a nontrivial adjoint. [double_iff](NativeAxialSelectionBound.lean#L82) proves both directions. No quarter-turn witness is needed here.

Once commutativity holds, two points with matching observations are either equal or adjoints. [axial_orbits](NativeAxialSelectionStabilizer.lean) identifies these classes with the orbits of whole-table symmetries fixing the unit. [axial_action](NativeAxialSelectionAction.lean) uses addition to exclude a mixture of the two actions on different scalars when the adjoint is nontrivial. The reflection realizing conjugation reverses both directed kernels and preserves all compact measurement labels.

## What remains assumed

For a table supplied as input, [BoundedReading and PhaseReading](NativeAxialSelectionReading.lean) both require the earlier origin tests, including the calibration of rows on a ray and propagation to the remaining rows. For the phase criterion one equilateral point must exist and two distinct ones must be opposites. Lean constructs the other point. With the binary incidence input, the two comparison tables are constructed and all of these observation tests are proved.

The proof for [closed drawings](NativeAxialSelectionDual.lean#L34) recovers both phase images as the supported generators from the earlier drawing, survey, coverage and settling hypotheses. Choosing a preferred orientation would require further information. This construction supplies no proof of global selection from arbitrary nonempty invariant states, of analytic completeness from the phase tests alone, or of the rules of Lean inside the recovered solution.
