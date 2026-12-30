# Two-point bounds on the returned tables

Choose two points \(x,y\). For the compact table \(K\) they can be anywhere on the affine plane. For the partner table \(L\) take both in the open ball. For either table \(H\) form the four readings
\[
 \begin{pmatrix} i & a\\ b & j \end{pmatrix}
 =
 \begin{pmatrix} H(x,x)&H(x,y)\\H(y,x)&H(y,y)\end{pmatrix}.
\]
The diagonal entries are positive and \(b=a^*\). Two different comparisons identify the same point row.
\[
 G=ij-ab\ge 0,\qquad D=i+j-a-b\ge 0,
 \qquad G=0\ \Longleftrightarrow\ D=0\
 \Longleftrightarrow\ x\sim y .
\]
Here \(x\sim y\) means the points have the same incidence row. The [definition of the second comparison](RHTableGap.lean#L22) uses the four raw readings and addition. It asks for a value whose addition to the mixed sum gives the diagonal sum. The [proof](RHTableGap.lean#L63) supplies existence, uniqueness, nonnegativity and the equality case. No assumption about equality of the two diagonals is needed.

## How the two faces give the same inequalities

For the compact **form**, project the first vector onto the span of the second. If the second vector has nonzero diagonal, the [Gram determinant](RHFormBound.lean#L22) is that diagonal times the squared length of the residual. It vanishes precisely on the span. For affine vectors the first homogeneous coordinate is one, so proportionality reduces to [agreement on rows](RHFormBound.lean#L37). Mixed entries may vanish.

For the partner **form**, put \(i_0=h_-(x,x), j_0=h_-(y,y), a_0=h_-(x,y)\). The sign of the determinant reverses. In fact
\[
 |a_0|^2-i_0j_0=i_0\|x-y\|^2+|a_0-i_0|^2 .
\]
The [mixed trace](RHBallBound.lean#L28) exceeds the diagonal sum by \(\|x-y\|^2\). [Completing the square](RHTraceBalance.lean#L22) gives the displayed identity. The [inequality for the form](RHBallBound.lean#L51) requires only the first point to lie in the ball.

[Cubing](RHCubeBound.lean#L44) preserves these comparisons and their equality cases for nonnegative inputs with positive upper endpoint. [Inverting](RHCubeBound.lean#L61) two positive inputs reverses the comparison and multiplies its gap by the product of their inverses. At two ball points the [mixed entry has a genuine inverse](RHKernelBound.lean#L58). Thus the [compact cube](RHKernelBound.lean#L37) and the [partner inverse cube](RHKernelBound.lean#L67) both give \(G\ge0\).

For either returned table the [balance identity](RHTraceBalance.lean#L39) is
\[
 \boxed{iD=G+|a-i|^2.}
\]
The proof represents the squared difference by the diagonal of the difference vector. Both terms on the right are nonnegative. [Consequently](RHTableGap.lean#L40), even the weak comparison \(a+b\ge i+j\) forces equal rows. If a reversal carries \(x\) to \(y\), the diagonal values coincide and the test becomes \(\Re a\ge i\). Real parts here abbreviate a comparison of sums that needs no division by two.

## Which pairs can occur

For compact homogeneous vectors of unit diagonal, [every mixed entry in the closed disk occurs](RHTwoPoint.lean#L22). Given \(a\) and \(r^2=1-aa^*\) with \(r=r^*\), use \((a,r)\) and \((1,0)\) with the scalar axis embedded in the vector space. The [unit orbit](RHTwoPoint.lean#L41) consists of exactly the entries with the same squared modulus, including zero. A [unit change of representative](RHTwoPoint.lean#L65) realizes the change while preserving the diagonal.

For two ball points the [normalized pair reading](RHBallRange.lean#L22) is at least one. [Every value \(t\ge1\) occurs](RHBallRange.lean#L43) against the origin. Use a point on the scalar axis with squared length \(1-1/t\). Its signed diagonal is \(1/t\) and its pairing with the origin is one. These ranges concern the internal ordered scalars and the normalized form.

## Recovering normalized kernel entries

Let \(\psi\) be the form entry divided by its two positive diagonal roots. Let \(\Phi\) use the corresponding entries and roots of the returned kernel. [The original pair reading](RHShell.lean#L33) is \(\eta=\psi\psi^*\). Normalization commutes with [cubing](RHShellCube.lean#L31) and, when the mixed entry is nonzero, with [taking reciprocals](RHShellInverse.lean#L31).

| Domain | Normalized kernel | Squared modulus |
|---|---|---|
| [Compact affine plane](RHOverlap.lean#L22) | \(\Phi=\psi^3\) | \(\Phi\Phi^*=\eta^3\) |
| [Open ball](RHOverlap.lean#L33) | \(\Phi=\psi^{-3}\) | \(\Phi\Phi^*=\eta^{-3}\) |

This is a statement about the individual oriented entry, including orthogonal compact pairs where no nonzero [cycle phase](CYCLES.md) exists. Each inverse is certified by multiplication to the recovered unit.

[The theorem from the datum](RHBoundLaws.lean#L68) supplies one frame and records [the laws](RHBoundLaws.lean#L20) on its returned tables. The [model theorem](RHBoundLaws.lean#L76) has no arguments. These two-point proofs do not establish positivity of arbitrary finite kernel matrices, analytic continuation or any zeta-zero assertion.
