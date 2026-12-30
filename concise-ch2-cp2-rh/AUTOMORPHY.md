# Exact motion and the common unit

Suppose two points can be connected in two ways. One motion preserves the positive form and the other preserves the negative form. They can be chosen independently. What would it take for one motion to carry the first point to the second while preserving both original comparison tables?

**It suffices that the two motions have the same scale magnitude at this one move.** That magnitude must then be one. Only the endpoints and the magnitude have to agree. The two chosen motions can act differently elsewhere.

The [joint statement](RHAutomorphyReturn.lean#L24) and its [derivation from the datum](RHAutomorphyReturn.lean#L76) use the recovered relations. The formulas below use scalar notation for those relations. Equality of rows is sufficient in the common unit argument.

## Why the unit is forced

Write \(r_x=\langle x,x\rangle\) for squared radius. The two diagonal entries before cubing or taking a reciprocal are \(1+r_x\) and \(1-r_x\). A [chart lift](RHChartLift.lean#L23) of \(x\mapsto y\) means that the image of \((1,x)\) has the form \(a(1,y)\) with \(a\ne0\). Its squared scale is \(a\bar a\).

Let \(p,m\) denote the squared scales of the positive and negative lifts of the same move. [Form preservation](RHChartDomain.lean#L39) gives
\[
 p(1+r_y)=1+r_x,\qquad m(1-r_y)=1-r_x.
\]
When \(p=m=n\), [adding the equations](RHCommonFactor.lean#L31) gives \(2n=2\). This proof uses neither division by \(1-r_y\) nor positivity of that entry. It applies even when the entry vanishes. The first equation now gives \(r_x=r_y\). The [common action theorem](RHCommonFactor.lean#L50) uses the recovered action on a fixed radius to realize \(x\mapsto y\) while preserving both tables. Conversely any such action gives [a pair of lifts](RHCommonFactor.lean#L70) with equal squared scales. The definition of [the two lifts](RHCommonFactor.lean#L64) contains no table action.

## Which motions exist

The [reflection construction](RHMovingLift.lean#L36) starts with \(O=(1,0)\) and a point with positive signed diagonal \(D\). Choose a positive \(a\) with \(a^2D=1\), using the [internal square root](RHMovingLift.lean#L23). Then \(V=a(1,x)\) has unit signed norm. The vector \(N=O+V\) has squared norm \(2(1+a)\). Reflection in its line sends
\[
 A\longmapsto \frac{\langle A,N\rangle}{1+a}N-A.
\]
It exchanges \(O,V\). Composing such moves proves [transitivity](RHChartDomain.lean#L66) on the whole positive chart and on the negative open ball. For the negative form every everywhere-defined homogeneous isometry has an [affine image at every ball point](RHChartDomain.lean#L31) and [preserves ball membership](RHChartDomain.lean#L49) wherever the chart image exists.

For example take the origin to a point of squared radius \(1/2\). Then \(p=2/3\) and \(m=2\). The compact and partner diagonals change from \(1,1\) to \(27/8,8\). [Lean constructs this example](RHChartExample.lean#L38) and proves that each motion has an affine input sent to infinity and that neither chart action preserves either original table. Being able to make both moves is therefore insufficient.

## When a given motion preserves the tables

Fix an everywhere-defined homogeneous relation preserving one signed form. Its affine part is defined wherever the first coordinate of the image is nonzero. In this setting the following conditions are equivalent.

- The affine part is defined at **every** point of the affine chart.
- It fixes the origin, up to equality of rows.
- The same homogeneous relation preserves both forms.
- The chart factor is a single constant of unit magnitude, up to equality of rows, on the entire chart.
- The affine part acts on the original compact table, or equivalently on the original partner table.

The [preimage of infinity](RHChartStabilizer.lean#L33) is used to [derive the fixed origin](RHChartStabilizer.lean#L48) from the full domain. The [phase calculation](RHChartStabilizer.lean#L67) then yields the [exact action criterion](RHChartAction.lean#L62). Preserving the other form is proved by the [two-sign criterion](RHDualStabilizer.lean#L86). A [single unit test at the origin](RHChartUnit.lean#L41) also detects the fixed origin. In the converse direction, every exact compact table action [admits such a lift](RHChartAction.lean#L89) for either sign. A motion on the open ball alone need not have full affine domain.

## What survives when the chart factor varies

For lifts \(x\mapsto u,\ y\mapsto v\) with factors \(a,b\), put \(w=a\bar b\) and \(D_\pm(x,y)=1\pm\langle x,y\rangle\). The [mixed comparison](RHChartCovariance.lean#L23) is \(D_\pm(x,y)=wD_\pm(u,v)\) for the preserved sign, including zero entries. The [compact law](RHChartCovariance.lean#L51) and [partner law](RHChartCovariance.lean#L64) have opposite directions,
\[
 K(x,y)=w^3 K(u,v),\qquad L(u,v)=w^3 L(x,y).
\]
Each equation uses its own sign and motion. The partner formula here requires ball inputs. Factors [multiply under composition](RHChartLift.lean#L86) at defined intermediate points. The [projective readings](RHAutomorphyRead.lean#L32) and [four-point comparisons](RHChartInvariants.lean#L21) are preserved. On a [closed walk](RHChartInvariants.lean#L44) the endpoint phases of normalized entries cancel. This gives invariance of the closed product even when an individual unnormalized entry changes.

The [recovery theorem](RHAutomorphyReturn.lean#L69) works in every shared presentation. The [model theorem](RHAutomorphyReturn.lean#L87) supplies a witness separately. Neither theorem identifies the internal scalars with an externally specified complete field.
