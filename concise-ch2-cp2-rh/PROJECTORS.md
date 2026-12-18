# What pair measurements leave out

Take three affine points in the recovered compact chart. Keep \(O=(0,0)\) and \(X=(2,1)\) fixed. Choose the last point as either \(Y=(1,-1)\) or \(Z=(-1,-1)\). The compact form on affine lifts is \(h((1,x),(1,y))=1+\langle x,y\rangle\). The two Gram matrices are
\[
 B_\pm=\begin{pmatrix}1&1&1\\1&6&\pm2\\1&\pm2&3\end{pmatrix}.
\]
Here the subscript distinguishes two triangles on the **same** compact face.

| Reading | \(O,X,Y\) | \(O,X,Z\) |
|---|---:|---:|
| Pair moduli in cyclic order | \(1/6,2/9,1/3\) | \(1/6,2/9,1/3\) |
| Normalized product around the triangle | \(1/9\) | \(-1/9\) |
| Normalized Gram determinant | \(1/2\) | \(1/18\) |
| Characteristic polynomial at \(\lambda=1+u\) | \(u^3-13u/18-2/9\) | \(u^3-13u/18+2/9\) |

The two cubics differ by a nonzero constant. **They have no common root**, even though every pair modulus is the same. The [point construction](RHPhaseWitness.lean#L20) uses the frame, the unit, addition and additive inverses. The [witness](RHPhaseWitness.lean#L52) proves the opposite nonzero cycle values and identical pair readings. Lean proves [unequal determinants](RHPhaseExample.lean#L44) and [separation at every argument](RHPhaseCubic.lean#L83). The table evaluates this example in ordinary rational notation. Exact matrix tests in [the independent test suite](test_native.py) check the displayed numbers.

## How a closed path becomes a trace

Work on either signed homogeneous carrier. Write \(h\) for the form, linear in its first input, and \(d_A=h(A,A)\). A pole \(A\) is allowed when \(d_A\ne0\). The input \(x\) can be null. The graph of
\[
 P_Ax=\frac{h(x,A)}{d_A}A
\]
is the [projector](RHProjector.lean#L20). The proof [identifies its image](RHProjector.lean#L37) with the component removed by orthogonal decomposition. It is [idempotent](RHProjector.lean#L93), [self-adjoint](RHProjectorAction.lean#L63) and [independent of the representative](RHProjectorAction.lean#L111). The [covariance law](RHProjectorAction.lean#L127) compares the images of the pole, input and output under the same signed isometry.

The [trace definition](RHCarrierTrace.lean#L24) evaluates an operator on the three coordinate directions of the homogeneous carrier. It adds the three diagonal entries, reading the last two from the recovered plane frame. It uses no cycle data. [Expanding the image vector in the same frame](RHCarrierTrace.lean#L55) proves
\[
 \operatorname{tr}(x\mapsto h(x,A)C)=h(C,A).
\]
In particular [the trace of a projector is one](RHDyadProjector.lean#L72).

Each directed edge \(A\to B\) contributes the projector \(P_A\). The [ordered product](RHProjectorWord.lean#L44) applies later projections after earlier ones. [Every nonempty finite word has such a product](RHProjectorWord.lean#L68). In the induction step, if the operator so far is \(x\mapsto h(x,A)C\), the next projection replaces \(C\) by \(P_BC\). Testing against a new endpoint \(D\) gives
\[
 h(P_B C,D)=h(C,B)\frac{h(B,D)}{d_B}.
\]
[Closing the word](RHProjectorWord.lean#L108) therefore yields
\[
 \operatorname{tr}(P_{A_m}\cdots P_{A_1})
 =\prod_{j=1}^{m}\frac{h(A_j,A_{j+1})}{d_{A_j}},
 \qquad A_{m+1}=A_1.
\]
The trace exists with value zero if a mixed entry vanishes. The [earlier phase product](CYCLES.md) applies precisely on the [nonzero part of this trace](RHProjectorPair.lean#L83). Rescaling the representatives independently preserves the [entire operator graph and trace](RHProjectorGauge.lean#L86).

## Why one third occurs

Let \(M_A=P_A-jI\). The three coordinate columns contribute \(j+j+j\) to the trace of the subtracted map. Consequently [the trace test](RHCenterTrace.lean#L64) is
\[
 \operatorname{tr}M_A=0\quad\Longleftrightarrow\quad 3j=1.
\]
The [existence and uniqueness proof](RHCenterPair.lean#L21) constructs the same self-adjoint \(j\) for every pole and either sign. With this choice, \(M_A\) is [self-adjoint](RHCenterProjector.lean#L77). Its quarter-turn \(iM_A\) is [skew-adjoint](RHCenterProjector.lean#L113) and [traceless](RHCenterTrace.lean#L108) on either face. These calculations use graph identities for the recovered form. No external Lie algebra is imported.

For two poles put \(\eta=h(A,B)h(B,A)/(d_A d_B)\). The [two-projector trace](RHProjectorPair.lean#L62) is \(\eta\). The [centered trace](RHCenterPair.lean#L82) is \(\eta-1/3\). This use of three counts the homogeneous directions. The power in the kernel is derived separately by [the determinant of the first response](DENSITY.md).

## Spread from two orders of projection

Form the [actual difference](RHProjectorBracket.lean#L24) \(D=P_A P_B-P_B P_A\). The alternating four-step products have trace \(\eta^2\), while the two products with consecutive repeated projections have trace \(\eta\). The [trace calculation](RHProjectorBracket.lean#L73) applied to the square of the difference gives
\[
 2\eta+\operatorname{tr}(D^2)=2\eta^2 .
\]
Define \(\kappa\) by \(2\varepsilon\kappa+\operatorname{tr}(D^2)=0\), where \(\varepsilon=1\) on the compact face and \(-1\) on its partner. The [commutator spread theorem](RHBracketSpread.lean#L46) and [existence proof](RHBracketSpread.lean#L67) recover a unique reading up to row equality,
\[
 \kappa=\varepsilon\,\eta q,\qquad q=1-\eta.
\]
Here \(q\) is the projective quadrance. The derivation includes orthogonal and coincident lines. The commutator spread vanishes in both cases, so it cannot by itself recover the pair modulus.

## The three-point determinant and cubic

For a signed triangle let \(B_{ij}=h(A_i,A_j)\), \(d_i=B_{ii}\), \(G_{ij}=B_{ij}/d_i\). With nonzero diagonals, even if the matrix is singular, [row normalization](RHGramNormalized.lean#L59) gives
\[
 \mathcal D=\det G=\frac{\det B}{d_1d_2d_3}.
\]
Put \(S=\eta_{12}+\eta_{23}+\eta_{31}\), \(\Omega=G_{12}G_{23}G_{31}\), \(\Xi=\Omega+\overline\Omega\). The [three-projector trace](RHProjectorPair.lean#L76) reads \(\Omega\). The [determinant identity](RHGramTriangle.lean#L57) and [characteristic calculation](RHGramCubic.lean#L98) give
\[
 \mathcal D=1-S+\Xi,\qquad \det(\lambda I-G)=u^3-Su-\Xi,\quad u=\lambda-1 .
\]
The scalar cubic and the determinant are [defined independently](RHCenteredCubic.lean#L19). [At zero](RHGramConstant.lean#L46) the characteristic value is \(-\mathcal D\). [At fixed pair readings](RHGramTriangle.lean#L84), equality of determinants is equivalent to equality of \(\Xi\). Reversing the loop conjugates \(\Omega\), so its orientation need not be determined by the determinant.

The [rescaling proof](RHGramSpecialization.lean#L23) works for either sign. With **positive diagonals**, the [amplitude theorem](RHGramSpecialization.lean#L36) constructs unit representatives and proves the same formulas for the Hermitian matrix \(B_{ij}/\sqrt{d_i d_j}\). The outgoing normalization above also applies when the nonzero diagonal signs differ. In that case we make no assertion that the outgoing matrix is Hermitian.

## Recovery and scope

[Gram recovery](RHGramReturn.lean#L102) and [projector recovery](RHProjectorReturn.lean#L20) take the contact datum alone and record the resulting laws on the shared tables. Their [closed Gram model](RHGramReturn.lean#L110) and [closed projector model](RHProjectorReturn.lean#L29) separately construct examples. The general result retains the domains of its universal statements, including nonisotropic poles for projectors. It does not infer the truth of an arbitrary proposition merely from the ability to write it.

The cubic here is the characteristic polynomial of a three-point matrix. Neither the degree of this polynomial nor its roots identify zeta zeros.
