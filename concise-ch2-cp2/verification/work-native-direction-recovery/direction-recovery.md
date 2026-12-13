# The geometric half and the arithmetic it generates

Take an origin \(o\) and the marked unit \(e\). Ask for compact
quadrance and spread between these two points. Write \(h\) for their
common reading. The first example proved in
[NativeDirectionHalf.lean](NativeDirectionHalf.lean) is

\[
q(o,e)=s(o,e)=h,\qquad h+h=e,\qquad
(e+e)h=h(e+e)=e .
\]

If \(x+x=e\), then \(x=h\). The point \(h\) is therefore a half relative
to the unit. No literal for one-half appears in this construction.
The same proof gives a geometric test for the unit locus. Whenever the
compact reading at \((o,x)\) exists,

\[
q(o,x)=s(o,x) \quad\Longleftrightarrow\quad
\exists v\ (v+x=o\ \land\ Q(v,x)).
\]

Here \(Q\) denotes incidence. The sum in this last test is the
[intrinsic sum](../work-native-frame-recovery/NativeFrameTranslateProbe.lean)
on points. It can be tested before a scalar coordinate is assigned.

## What is given

The principal theorem is `PlaneData.recover` in
[NativeDirectionGeometry.lean](NativeDirectionGeometry.lean). Its free
data are a type of points, a binary incidence relation \(Q\), and frame
marks \(e,f\). [PlaneData](NativeDirectionPlane.lean) has four conditions.

1. [Incidence](../work-native-projective-closure/NativeSeedLinesGrid.lean)
   supplies an origin, a nonzero unit, a normal frame, projection, grid
   coverage, a coordinate strip, consistency of grid labels, reversal on
   axes, calibration and concurrence.
2. The moves witness reversible shifts and dilations taking the unit to
   each target on its line. These are conditions on relations between
   points. They carry substantial algebraic content.
3. A relabelling fixes the two frame marks and obeys the mirror test on
   the first line. It can be used at the origin without designating an
   imaginary unit. That use of the origin does not produce a quarter-turn.
4. For each \(x\) an incidence-preserving correspondence relates \(x\) to
   some point \(y\) on the first line. Both projections of the correspondence
   cover the carrier. In the fibre over \(y\), no point can be proved
   distinct from \(x\). This is the double negation of point equality.
   The argument avoids converting double negation into equality.

The [panel argument](NativeDirectionPanel.lean) derives global symmetry
of incidence and excludes a rectangle with distinct opposite sides.
If one starts instead with the earlier reciprocal panel,
[geometry_iff](NativeDirectionGeometry.lean) gives an exact criterion.
Only the column with the same first-line comparisons as \(e\) has to
move to the line. This is `Sweep`. Every chosen correspondence must
preserve incidence on the **whole** table. It may depend on the point
being moved.

## Why the measurements exist

On a ray containing a normalized point, the diagonal pairing of \(x\)
is a scalar norm and vanishes exactly at the origin. Under the panel,
pulling the unit back along a correspondence supplies such a point.
The column contains the points with coordinates \((1,v)\). Their
diagonals \(1+N(v)\) are therefore represented norms and are nonzero.
The [column proof](NativeDirectionCover.lean) uses this fact to close
the norm image under sums, exclude self-incidence and obtain
three-coordinate definiteness. The converse constructs a pairing
motion to the line. This proves the equivalence with the earlier
[centering criterion](../work-native-projective-basis/NativeBasisDefinite.lean)
without taking any limits.

Write \(P(x,y)\) for the incidence pairing and \(H(x,y)=1+P(x,y)\).
In scalar notation the compact measurement graphs give

\[
s(o,x)=\frac{1}{1+P(x,x)},\qquad
s(x,y)=\frac{N(H(x,y))}{H(x,x)H(y,y)},\qquad
q(x,y)+s(x,y)=1 .
\]

Spread here is the point-line spread used in the
[projective construction](../work-native-frame-recovery/NativeFrameCalculus.lean).
The formula is shorthand for relations with witnesses, including an
inverse of the denominator. For the compact sign the proof produces
one and only one pair of readings at every pair of points. The
hyperbolic formula requires the corresponding nonvanishing domain.
From the origin the equations give \(q=P(x,x)s\). Since \(s\ne0\),
\(q=s\) tests exactly \(P(x,x)=1\). This proves the geometric example
at \(e\).

## Recovering arithmetic from one table

The forward construction uses incidence definitions of sum, product,
pairing, conjugation and inverse to define the measurement graphs.
This order matters. A second argument recovers those graphs from
**either** compact reading with its tag, unit and original incidence
relation removed. This proves agreement around the reconstruction.

[Repeatability](NativeDirectionRange.lean) says that a reading at a
nonincident pair occurs in every row. The exceptional label occurs
somewhere and is missing from a row. It detects incidence. The diagonal
and omitted labels then distinguish quadrance from spread and identify
the unit. [Observed](NativeDirectionRead.lean) requires total data whose
recovered incidence satisfies the plane tests, with all entries correct
for one of the two measurement graphs. It is a recognition condition.
A table of arbitrary values need not pass.

* [Counting](NativeDirectionCount.lean) starts at the recovered origin
  and takes the closure under adding the unit. Quantification over
  predicates on points gives induction. Successor is total on this
  closure, single-valued, injective, and cannot return to zero.
* [Computation](NativeDirectionArithmetic.lean) recovers addition,
  subtraction, multiplication and a unique two-sided inverse on nonzero
  scalars. Applying the inverse and then the scalar restores the input.
  Powers use counted exponents. The [two exponent laws](NativeDirectionPower.lean)
  give \(x^{u+v}=x^u x^v\) and \(x^{uv}=(x^u)^v\).
* The idempotent scalars are zero and the unit. On these two points,
  multiplication and \(x+y-xy\) give the full AND and OR tables.
  The proofs already use Lean's propositions, equality and logical rules.

## Exact labels and the two signs

Two points have the same origin reading precisely when one can move
to the other by a [whole-table symmetry](NativeDirectionRadius.lean).
A single correspondence can serve both signs for that pair. The
[comparison theorem](NativeDirectionSigns.lean) proves that the kernels
\((1+P)^3\) and \((1-P)^{-3}\), with the reciprocal table returning the
origin at a pole, have identical reconstructed incidence, actions,
selected motions and orbits. **They disagree on a diagonal entry.**
The pole test separates them. Thus their common symmetry data leave
a real ambiguity even in this geometric setting.

For a supplied signed relation \(K\), [Raw](NativeDirectionTable.lean)
requires totality, the plane tests on the recovered incidence, and two
conditions on labels. A value at \((x,y)\) must occur at \((P(x,y),e)\).
On the unit line the entries must obey one of the two signed formulas.
These conditions imply exact agreement with the reconstructed table
at every entry and recover the constant-row unit and the sign. The
formula on the line is an explicit calibration condition.

## Returning to the earlier solution

If a central table action of genuine period four exists, its value at
the recovered unit is unique and determines the turning mark. The
[orientation proof](NativeDirectionSelect.lean) gives precisely two
possible selected relations up to pointwise equivalence. Each is the
reverse of the other. The [stream comparison](NativeDirectionReturn.lean)
still requires a selected action, coverage, and the selected-limit
conditions at its unit image. Together these tests are equivalent to
the previous centered table criterion.

[Returning the report](NativeDirectionSolution.lean) attaches proven
implications at each accepted level. The result agrees pointwise with
the earlier accepted predicate. Reading the first level returns the
earlier joint conditions. The attached report keeps the geometric test
as a premise. It cannot supply that premise simply by containing an
implication. [Returns.solution](NativeDirectionDual.lean) combines the
two arguments when the joint tests hold.

The open selection problem is to obtain the required plane, motions,
calibration and stream tests jointly from a more primitive description
of the datum, or determine which tests require independent input.
The kernel checks verify the conditional proofs within Lean's type
theory. They do not establish unconditional existence or uniqueness of
a full complex model, or derive the underlying proof calculus.
