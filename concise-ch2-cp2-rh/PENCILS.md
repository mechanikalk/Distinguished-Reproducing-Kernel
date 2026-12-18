# A line and the pencil through its pole

Four points on a projective line give a scalar. Each point has a polar line, and the four polar lines meet at the original line's pole. Such a family of lines through one point is called a pencil. **The pencil value is the adjoint of the line value.** On the recovered scalar axis this gives a geometric reading of the full adjoint graph.

The [forward theorem](RHPencilLaws.lean#L131) has one premise, the contact datum. It records the [laws](RHPencilLaws.lean#L98) in the same pair of tables as the signed projective and bisector results. The [model](RHPencilLaws.lean#L142) has no arguments. The calculations below use ordinary coordinate notation for the corresponding relations on rows.

## An explicit reading for every scalar

On either face let \(E=(1,0,0)\) and take
\[
 A=(0,0,1),\quad B=(0,1,0),\quad C=(0,r,1),\quad F=(0,1,1).
\]
For \([X,Y]=\det(E,X,Y)\), the [line cross-ratio](RHCrossVolume.lean#L25) is
\[
 X_E(A,B;C,F)=\frac{[C,A][F,B]}{[C,B][F,A]}
             =\frac{r\cdot(-1)}{(-1)\cdot1}=r.
\]
The [calculation](RHPencilChart.lean#L44) includes \(r=0,1\). The [pencil reading](RHPencilChart.lean#L60) gives \(s\) exactly when \(s=r^*\). In particular the [quarter-turn example](RHPencilChart.lean#L93) constructs \(i\) with \(i^2=-1\) and proves that both pencils read \(-i\ne i\). This distinguishes conjugation from an unchanged reading.

The construction gives an internal characterization of the recovered adjoint. The signed pairing used to form the polars already uses the recovered scalar operations. This test does not supply a separate foundation for those operations.

## What is independent of the representatives

The [fraction](RHCrossFraction.lean#L25) uses multiplication with a nonzero denominator. The [domain theorem](RHCrossVolume.lean#L38) excludes exactly the two vanishing denominator brackets, and the [value is unique](RHCrossVolume.lean#L63). The numerator is allowed to vanish.

- [Changing the alternating volume](RHCrossVolume.lean#L94) multiplies each bracket by a common nonzero scalar. Both products gain its square. The scale itself comes from the [volume classification](RHVolumeClass.lean#L103).
- On a plane spanned by \(G,H\), [each bracket](RHTransverse.lean#L25) factors as the minor of the two coefficient columns times \(\det(E,G,H)\). [Changing the transverse vector](RHTransverse.lean#L56) to any other with nonzero determinant preserves the reading. This covers plane brackets represented by nonzero multiples of the coefficient minor.
- [Applying a matrix](RHCrossVolume.lean#L107) to all five columns multiplies each bracket by its determinant. A nonzero determinant suffices, with no metric condition.
- In the quotient by \(E\), replacing a lift \(A\) by \(aA+bE\), \(a\ne0\), [preserves the join](RHQuotientLift.lean#L98). More generally the [four-lift theorem](RHQuotientLift.lean#L72) requires only equality of the corresponding incidence sets. The [scale of each bracket column](RHQuotientLift.lean#L29) follows from that equality. The numerator and denominator acquire the same product of four scales.

## Why the pencil gives the adjoint

Take the signed pairing linear in the first slot. Let \(D=h(E,E)\ne 0\), \(h(E,A)=0\), and write \(R(A)\) for the signed pole of the join of \(E,A\). It satisfies \(h(Y,R(X))=\det(E,X,Y)\). The [mixed Gram determinant](RHComplement.lean#L32) gives
\[
 \det(E,Y,R(A)) =
 \begin{vmatrix}h(E,E)&h(E,A)\\h(Y,E)&h(Y,A)\end{vmatrix}
 =D\,h(Y,A).
\]
This holds for **every** probe \(Y\). Consequently the join of \(E,R(A)\) is [exactly the polar of \(A\)](RHComplement.lean#L61). The [nonzero proof](RHComplement.lean#L44) works for nonzero isotropic points as well. It uses a probe with a nonzero evaluation. No division by \(h(A,A)\) occurs.

Putting \(Y=R(B)\) and interchanging the labels gives the [bracket identity](RHComplement.lean#L96)
\[
 \det(E,R(A),R(B))=D\,\det(E,A,B)^*.
\]
Both products in the ratio acquire \(D^2\). The [pencil definition](RHPencil.lean#L25) allows any lifts satisfying the four incidence tests. The [proof](RHPencil.lean#L73) constructs the lifts and cancels the common factor. For any defined line reading, [the graph theorem](RHPencilLaws.lean#L63) supplies exactly its adjoint. On the common domain of two readings, [pencil agreement](RHPencilLaws.lean#L85) is equivalent to line agreement.

## Exact normalization

For a nonzero volume \(\nu=\lambda\det\), put \([X,Y]_\nu=\nu(E,X,Y)\). The [constant construction](RHPencilLaws.lean#L44) supplies \(j=1/(\lambda D)\) and \(\kappa=j/\lambda^*\) once for the whole plane. With \(\rho(A)=jR(A)\), Lean proves
\[
 [Y,\rho(A)]_\nu=h(Y,A),\qquad
 [\rho(A),\rho(B)]_\nu=\kappa[A,B]_\nu^*.
\]
The [evaluation](RHNormalizedComplement.lean#L39), [span](RHNormalizedComplement.lean#L71) and [conjugation](RHNormalizedComplement.lean#L100) proofs use the same constants. The span of \(\rho(A)\) is precisely \(E^\perp\cap A^\perp\) for nonzero \(A\). In the coordinate convention here \(D\) may be negative. The case \(D=0\) is excluded only where nondegenerate polarity is required.
