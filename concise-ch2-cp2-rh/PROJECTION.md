# Quadrance to a polar

The [datum theorem](RHProjectionLaws.lean#L96) gives both signed projection formulas, the minimum of compact quadrance on a polar, and the spread of two sides measured by their poles. It records the conjunction on the same two tables. The [existence theorem](RHProjectionLaws.lean#L104) realizes the whole statement with no parameters or hypotheses. The proof uses the independent branch.

## Which distance is minimized?

Write \(h\) for a recovered homogeneous pairing, linear in the first slot. For \(X=(a,x)\) and \(P=(b,y)\) put
\[
 I=h(X,X),\quad J=h(P,P),\quad B=h(X,P),\quad
 \Delta=IJ-Bh(P,X).
\]
The two signs give \(a\bar b\pm\langle x,y\rangle\). The scalar coordinates lie on the recovered axis. On \(IJ\ne0\), the two readings are
\[
 t=\eta(X,P)=\frac{Bh(P,X)}{IJ},\qquad q=1-t.
\]
Here \(q\) is point quadrance. For a point compared with the polar of \(P\), the spread is \(t\). For two sides, the spread is the quadrance between their poles.

On the **compact** face, the [least-value theorem](RHNearest.lean#L58) proves
\[
 \boxed{t=\min_{\substack{h(Z,P)=0\\h(Z,Z)\ne0}} q(X,Z).}
\]
The theorem characterizes the scalar by two requirements. A point must attain it, and every competing quadrance must be the scalar plus a square of a self-adjoint scalar. The proof derives that square on the recovered axis. There is no assumed minimizer, order on an external real line, or compactness principle.

## Proof and exceptional cases

1. For \(J\ne0\), [split the vector](RHProjectionLaws.lean#L35) as \(X=R+V\) with \(R=(B/J)P\) and \(h(V,P)=0\). The split is unique up to identical comparison rows. Orthogonality gives \(h(X,V)=h(V,V)=\Delta/J\), even for a null input \(X\).
2. For \(I\ne0\) as well, the [two norm ratios](RHOrthogonal.lean#L147) are \(h(R,R)/I=t\) and \(h(V,V)/I=q\). If \(h(V,V)\ne0\), comparison of \(X\) with \(V\) exchanges the readings. In particular \(q(X,V)=t\).
3. Take any admitted \(Z\) incident with \(P\). Then \(h(V,Z)=h(X,Z)\). [Project again](RHProjectionGap.lean#L39), writing \(W=V-h(V,Z)Z/h(Z,Z)\). Subtracting the removed norms gives
   \[
   q(X,Z)-t=\frac{h(W,W)}{I}.
   \]
   The calculation never divides by \(h(V,V)\).
4. On the compact face the [gap is a square](RHProjectionGap.lean#L109). It vanishes precisely when \(V\) is a multiple of \(Z\). For \(V\ne0\), the minimizing ray is represented by \(V\). If \(V=0\), every admitted \(Z\) on the polar minimizes. A [coordinate construction](RHIncidentPoint.lean#L22) supplies such a point. Thus the zero projection case also gives genuine attainment.
5. [Uniqueness of the value](RHNearest.lean#L58) follows by comparing any two proposed minima at each other's witnesses. Their two square gaps sum to zero. Both gaps vanish and the recovered axis separates the labels.

The signed norm identities apply on the other face too. Neither nonnegativity of the last ratio nor the compact minimum is asserted there.

## Source correspondence

| Historical item | Statement on the recovered plane | Scope |
|---|---|---|
| 121 | [Projection and residual norm](RHProjectionLaws.lean#L25) | Only the pole norm must be nonzero. |
| 122 | [Quadrance to the projected point](RHOrthogonal.lean#L130) | Normalization requires both input norms. The exchanged reading requires the residual norm as well. |
| 123 | [Both ratios](RHOrthogonal.lean#L147) and [compact attainment](RHNearest.lean#L32) | The internal distance is quadrance. An identification with the sine squared of an external Fubini–Study distance would require a metric comparison. |
| 133 | [Exterior readings and polar spread](RHProjectionLaws.lean#L60) | The recovered plane supplies the poles, both incidences on each side and both self-determinants. The mixed determinant equals the pairing in reverse order. The normalized graphs agree even when empty. |

The [orthogonal splitting proofs](RHOrthogonal.lean#L25) adapt lines 54–204 of the earlier search study's SignedProjection.lean. The current base supplies the exterior determinant identities. The new two-step calculation and least-value proof use only these internal constructions. This establishes statements for the recovered coordinates. No correspondence with arbitrary externally supplied Hermitian spaces, volume forms or analytic metrics is assumed.

[Projective descent and the volume convention](PROJECTIVE.md) extend item 133. The proof derives independence from the choice of spanning vectors and from either of two nonzero alternating volumes on the recovered coordinates.

The [application register](verification/native/applications.tsv) distinguishes theorems used on the constructed frame from their remaining inputs. In particular, a nonnull denominator is a condition on a reading. It is never a premise for the existence of the model.
