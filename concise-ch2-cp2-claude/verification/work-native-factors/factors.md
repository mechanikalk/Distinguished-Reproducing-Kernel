# From projective comparisons to arithmetic

## Three relations on one carrier

Write $K(x,y,z)$ when the comparison of $x$ with $y$ has label $z$.
A motion preserves all such comparisons. Its action on the two arguments
has to preserve each label, including at pairs away from any selected
column. The family of preserving motions and the labelled table have
different roles.

For a proposed origin $o$ the relation $Q(x,y)$ holds when either
$K(x,y,o)$ or $K(y,x,o)$ holds. A second table $H$ is drawn directly from
$Q$. It reads the response of $x,y$ to every parallel map centred at $o$,
then carries that response along a pencil taking $o$ to the proposed
unit $e$. The other mark $f$ gives the transverse direction.
`DrawFactor` specifies this using only relations.

The input tests on $H$ are joint.

* Its zero contacts reproduce $Q$, and the row at $o$ is uniform.
* A transport exchanges $e,f$. At each specified diagonal contact some
  exchange preserves that contact. The witness may vary with the contact.
* For every point a transport takes the reachable part of the transverse
  ray outside its contact row.
* On the pivot column, equal labels together with matching transverse
  comparisons locate the same row, imply double negation of equality,
  and give actual equality on the specified zero fibre.
* The column covers every point and every radial label, and agrees with its
  incidence drawing.

[Recovery](NativeFactorsRecover.lean) derives a common exchange, rotation,
the projective framework and its normalization. The comparison tests
remain real hypotheses. Preserving a table under the identity map alone
would supply none of this selection.

## The two readings

Call the recovered row factor $h(x,y)$. At a regular point it is the
scale that takes a shifted row back to the original row. The empty row
gets the unit and contact gets zero. The proof identifies this factor
with $H$ and with the compact form. In the following equations the
arithmetic symbols describe the *proved interpretation* of geometric
relations. The definitions use point shifts and scales.

For each point pair draw the four factors with arguments $xx,yy,xy,yx$.
The construction in [PointBalance](../work-native-rechart/NativeRechartMeasure.lean)
finds $d,c,t,q$ satisfying

$$
d=h(x,x)h(y,y),\qquad c=h(x,y)h(y,x),\qquad
d\ne 0,\qquad t\,d=c,\qquad t+q=1.
$$

Here $q$ is quadrance and $t$ is the complementary spread reading in
this development. The order in $t\,d=c$ matters before commutativity.
For example, in the compact construction a contact makes the cross
product zero, giving $(q,t)=(1,0)$. On the diagonal the products agree,
giving $(0,1)$. The proof of [PlaneArithmetic](NativeFactorsArithmetic.lean)
establishes existence and uniqueness on the compact side. Reversing
the shift gives the opposite sign. Its readings are unique wherever
defined, precisely when neither point satisfies `ContactUnit`.
This result by itself does not select a complex hyperbolic ball.

## Why transport detects exactly contact

A shifted row $u$ determines probes $v$ corresponding to the original
incident probes $t$. A centred parallel map sends $u$ back to $x$.
To lift a direction $w$, [ContactLift](NativeFactorsLift.lean) tests
the prospective output against $t$ and the transported $w$ against $v$,
under every centred parallel map. The empty row acts as identity on
comparisons. [Detection](NativeFactorsDetect.lean) shows why probes on
one active contact row suffice. [Direction](NativeFactorsDirection.lean)
and [Area](NativeFactorsArea.lean) recover the earlier first-order
equation. No derivative or cubic expression occurs in this input rule.

Two transported directions supply the exterior label. The construction
uses the least relation containing $(e,f,e)$ closed under the specified
scales and shears. A missing chart uses the collapsed pair. These choices
remain part of the construction. [Rank](NativeFactorsRank.lean) proves
that a zero exterior label implies the existence of an active probe
silent on both columns. Reversing the chart arguments gives an adjoint
deflection. Pulling the silent probe back would annihilate both reference
directions. At a regular pair this forces the probe itself to be zero,
a contradiction. Thus [FactorGeometry.contact](NativeFactorsSample.lean)
proves, even before commutation,

$$
\operatorname{LiftTable}(Q,e,f,o)(x,y,o)\ \longleftrightarrow\ Q(x,y).
$$

This is also a reason to keep track of the other labels. The coefficient
table and the returned volume table can reproduce the very same binary
relation. [FactorsState.different](NativeFactorsState.lean) proves that
they differ on a solution.

## How the scalar operations are read

1. Compare the factor at a probe with a pivot-column factor. A shared
   probe reading $y$ at $e$ and $z$ at $x$ defines $xy=z$.
2. For nonzero $x$, choose $u$ with $xu=y$. Read $v$ in the pivot column
   at $u$. The column takes one unit step, so $v=1+u$. Now $xv=x+y$.
   The construction includes the zero case directly.
3. Solve $y+z=x$ for subtraction. Generate powers from the pair $(0,1)$
   by stepping the exponent and multiplying the value by the base.
   This describes the generated exponents.
4. The points satisfying $x^2=x$ are exactly $o,e$. On these two points,
   multiplication gives AND and $x+y-xy$ gives OR.
5. For each nonzero point of the scalar ray the same point solves
   $xy=e$ and $yx=e$. Any solution of either equation equals it.

The [multiplication](../work-native-rechart/NativeRechartScalar.lean),
[addition](../work-native-rechart/NativeRechartSum.lean) and
[other operations](../work-native-rechart/NativeRechartOps.lean) are
graphs on the original carrier. The [boundary check](check_boundary.py)
excludes commutation and the cubic kernel from the dependency closure of
`FactorGeometry.arithmetic`.

## Which return condition does the work?

A bound on row $j$ says only that every occurring label in the row is $b$.
Initially an empty row also satisfies this. For the lifted table the cell
$(j,o)$ contains every label generated on the reference pair. It includes
$e$. A bound therefore forces every reference label to be $e$.
The prior shear argument then forces commuting scales.
[Seed](NativeFactorsSeed.lean) proves that $j=o$ and $b=e$ as well.

Write $R$ for [Regrow](NativeFactorsPass.lean). It tries all marks with
a bounded input row and the required factor geometry, collecting all lift
outputs. If the next pass has even one entry then the first pass has a
bounded row. The preceding argument applies to every contributing frame.
[Settle](NativeFactorsSettle.lean) gives $R^2K=R^3K$ for every input,
where equality means agreement on every triple. If $R^2K$ is occupied,
$RK$ is already a solution. Empty input remains fixed.

For a measurement graph $A$, recover contact by looking for labels which
occur somewhere and are missing from an entire row. A candidate unit is
an active diagonal or missing label. The [reader](NativeFactorsMeasure.lean)
tries all compatible frames. A live graph returns if it agrees with its
quadrance or spread reconstruction and the collected lifted table has a
bounded row. No frame or operation is passed separately to this decoder.
[Return](NativeFactorsReturn.lean) proves that the surviving candidates
agree on origin and unit.
[Operations](NativeFactorsOperations.lean) proves the two readings,
both signed tables, the operations and inverses are recovered.
[State](NativeFactorsState.lean) classifies the readings for a fixed
solution. A common surviving graph determines the entire labelled table
up to agreement. Uniqueness across unrelated graphs remains open.

## Scope of membership

The [report](NativeFactorsReport.lean) is carried at every supported
level. Its fields retain their hypotheses. In particular, closed drawings
still use coverage and settling. The empty-environment check still uses
Lean's formation, inference and reduction rules. Internal recovery of a
represented statement does not discharge those rules. The remaining
mathematical question is whether the more primitive relational datum
itself forces the joint tests on $H$ and the chosen generation rules.
