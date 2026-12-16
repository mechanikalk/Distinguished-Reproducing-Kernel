# Orthogonal projection from the recovered chart

[Projection from the input](ReturnHomogeneousRecovery.lean#L39) and [invariance from the input](ReturnHomogeneousInvariance.lean#L76) have one premise each, the standalone return datum. They recover the same kind of chart and a relation carrying its points. The calculations use the recovered radial axis, multiplication, addition and adjoint.

A [homogeneous vector](ReturnHomogeneousSlots.lean#L36) is a triple of radial labels. For either sign the [pairing](ReturnHomogeneousSlots.lean#L52) is

\[
H(A,B)=a_0 b_0^* \pm (a_1 b_1^*+a_2 b_2^*).
\]

[On the affine chart](ReturnHomogeneousForm.lean#L89), a point with grid labels \((a,b)\) lifts to \((e,a,b)\). Its pairing agrees with the existing chart form. The homogeneous calculation includes triples with zero first coordinate.

## Projection

Write \(u=H(A,A), v=H(B,B), a=H(A,B), b=H(B,A)\). A [projection](ReturnHomogeneousProjection.lean#L38) is specified by three equations

\[
  H(U,B)=0,\qquad W=kB,\qquad W+U=A.
\]

For \(v\ne0\), the vectors \(U,W\) and coefficient \(k\) exist uniquely. Lean [derives](ReturnHomogeneousNorms.lean#L63)

\[
 \begin{aligned}
   kv&=a,& H(U,W)&=H(W,U)=0,\\
   H(A,W)&=H(W,A)=H(W,W)=m=kb,&
   H(A,U)&=H(U,A)=H(U,U)=r,\\
   m+r&=u,& m^*&=m,\quad r^*=r.
 \end{aligned}
\]

Thus the retained and discarded quantities are the actual signed norms of vectors. There is no positivity claim on the hyperbolic side.

## Measurements

The [measurement definition](ReturnHomogeneousMetric.lean#L37) asks for a projection and the normalized component norms \(qu=r,\ tu=m\), with both original norms nonzero. On chart lifts this is [equivalent to the recovered metric](ReturnHomogeneousMetric.lean#L68), including its exact domain. For arbitrary homogeneous vectors the [Gram calculation](ReturnHomogeneousGram.lean#L37) gives

\[
 \operatorname{read}(A,B,q,t)
 \iff uv\ne 0\ \land\ t+q=e\ \land\ t(uv)=ab.
\]

The [two readings](ReturnHomogeneousInvariance.lean#L40) therefore exist uniquely on the non-null domain and are self-adjoint. Spread vanishes precisely at incidence. When \(U\) is itself non-null, [projecting along it](ReturnHomogeneousSwap.lean#L60) exchanges the two readings. The proof swaps the two components and uses the unit as the new coefficient.

Both measurements survive [independent nonzero rescalings](ReturnHomogeneousRescale.lean#L98) of the two vectors. They also survive [any transposition of the Gram block](ReturnHomogeneousGram.lean#L67). [Coordinatewise adjoint](ReturnHomogeneousGram.lean#L84) supplies a concrete involution with this property.

These are relational versions of the homogeneous projection and measurement arguments in the historical QuadranceSpread development. They do not identify the scalar axis with the analytic complex numbers, assert values outside the non-null domain, or establish the old literal Mathlib signatures. The general exterior pairing and determinant expressions are separate questions.
