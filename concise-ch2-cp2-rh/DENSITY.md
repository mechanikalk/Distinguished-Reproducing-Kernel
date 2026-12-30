# The cubic from two columns

The [construction from contacts](RHAreaSelection.lean#L63) gives a determinant on the recovered plane and determines its power. The [comparison with the two returned tables](RHAreaSelection.lean#L68) comes afterwards. This order matters because a proof that starts by cubing the pair reading cannot explain the exponent.

## Vary the first point

Write \(e\) for the scalar unit and \(e,f\) for the two recovered coordinate directions. Fix a second point \(y\) and a sign \(\epsilon\). In scalar notation write
\[
 \phi(u)=\epsilon\langle u,y\rangle,\qquad
 D=1+\phi(x),\qquad Dp=x .
\]
For a change \(x\mapsto x+tu\), ask that the constant and linear coefficients of
\((D+t\phi(u))(p+tv)\) agree with those of \(x+tu\). This defines the
[first response](RHFirstResponse.lean#L22) by \(Dp=x,\ Dv+\phi(u)p=u\), with \(D\ne0\).
There is an [exact remainder identity](RHFirstResponse.lean#L58)
\[
 (D+t\phi(u))(p+tv)=x+tu+t^2\phi(u)v .
\]
It even holds for a step ending at a pole. For two regular endpoints the
[finite change](RHChartDifference.lean#L73) satisfies \(D'(p'-p)=Dv\) for \(t=1\).
The [mixed form](RHChartDifference.lean#L48) reads
\[
 D^2\langle v,k\rangle=D\langle u,k\rangle-\phi(u)\langle x,k\rangle .
\]
All three identities are algebraic. No limit, measure, logarithm or analytic Hessian enters them.

## Why the power is three

Solving the coefficient equations backwards gives
\(Bv=D(v+\phi(v)x)\). The [inverse relation](RHFirstResponse.lean#L27)
is proved in both directions. The backward formula can also be evaluated at \(D=0\).

1. The [two unscaled columns](RHChartArea.lean#L22) of \(I+x\phi\) have determinant \(1+\phi(x)=D\). In coordinates the two terms containing the product of both components of \(x\) cancel.
2. Each column acquires one further factor of \(D\). The [column computation](RHChartWeight.lean#L55) gives \(\det B=D^3\) on both signs. The proof uses the recovered operation of taking powers.
3. At \(x=y=e\) on the positive sign the base is \(1+1\). The [single calibration](RHChartWeight.lean#L81) proves that a power of this base agrees with the determinant exactly when its exponent is \(1+1+1\). This selects within the internal powers. It makes no uniqueness claim about arbitrary functions interpolated through the calibration point.

The [compact table](RHAreaSelection.lean#L21) is the positive backward determinant. The [partner](RHAreaSelection.lean#L24) takes the reciprocal of the negative backward determinant with the table's zero convention. Consequently
\[
 K(x,y)=(1+\langle x,y\rangle)^3,\qquad
 L(x,y)=(1-\langle x,y\rangle)^{-3}
\]
where the latter denominator is nonzero. The [forward response](RHChartReturn.lean#L28) exists uniquely on rows exactly away from the pole. Write \(J_\epsilon\) for its determinant there. Then \(J_\epsilon\det B=1\). A zero assigned at a pole of the table supplies no forward response.

## Read the density and the weights

For a table \(A\), write \(U_A(x,y)\) for its entry divided by the two positive diagonal square roots. The [radial identity](RHRadialDensity.lean#L49) gives
\[
 J_+(x,x)=|U_K(x,0)|^2=1/K(x,x),\qquad
 J_-(x,x)=L(x,x)=1/|U_L(x,0)|^2
\]
with the second statement on the open ball. These are determinants in two scalar directions. A real four-dimensional volume and integration of this density are separate questions.

The [weight laws](RHWeightTower.lean#L32) start from the signed positive-face base and the reciprocal of the negative-face base. The [initial amplitudes](RHWeightTower.lean#L63) exist everywhere on the compact chart and on ball pairs for the other face. Addition of weights multiplies raw entries and normalized amplitudes. Taking a weight commutes with squared norms and with [finite products along a path](RHWeightPower.lean#L83), including closed paths. The compact mixed entry may vanish.

## Return from a single table

For a supplied table \(K\) and direction \(e\), a [frame on its contacts together with the six height conditions](RHChartReturn.lean#L21) is equivalent to the single-table test. The [unit version](RHAxisHeight.lean#L103) replaces the six conditions with an orbit source and one inclusion at \((e,e)\). These are alternative criteria. Neither a second freely chosen table nor a first reply has to be supplied. The [reverse construction](RHChartReturn.lean#L77) gives the same chart laws on those contacts and on the computed partner.

For a general contact input the [presentation](RHAxisHeightReturn.lean#L29) retains the bridge to occupied rows, separation there, and uniqueness of the original axial names. The [two directions](RHAxisHeightReturn.lean#L63) connect this presentation to the original datum. The [forward construction](RHChartReturn.lean#L85) records that equivalence together with the chart laws. A [closed example](RHChartReturn.lean#L99) supplies a model. Recording a proved conditional statement retains its conditions.

The determinant construction uses the recovered signed affine chart. The comparison proves agreement with the existing exact return at that frame. The proof does not classify all possible coordinate choices, ordered fields or analytic realizations.
