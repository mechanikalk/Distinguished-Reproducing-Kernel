# Recovering the two tables from curvature

The [first trace](RHCurvatureWeight.lean#L86) gives the same coefficient three on both faces after taking account of their opposite signs. The proof uses a change of the metric, with no determinant calculation. The [second trace](RHCurvatureWeight.lean#L57) distinguishes the faces. Two [comparisons of first traces](RHRicciColumns.lean#L67) with the origin recover an inverse column. Taking the area of two such columns returns the two tables.

## What is given

The input is the contact datum on a relation \(Q\). The [forward proof](RHCurvatureReturn.lean#L68) recovers a marked plane with unit \(e\), origin \(o\), second coordinate direction \(f\) and the operations used below. In the formulas \(u,v\) are tangent inputs, \(j,l\) are the directions against which they are evaluated, and \(x,y\) are the two chart points. We keep \(x\) and \(y\) independent until specializing to the diagonal.

Fix a sign \(\epsilon\). Write
\[
 \phi(w)=\epsilon\langle w,y\rangle,\qquad
 D=1+\phi(x),\qquad
 B w=D(w+\phi(w)x).
\]
Here \(B\) is a linear operator, distinct from the scalar denominator. At a regular pair \(D\ne0\), the [first coefficient](DENSITY.md#vary-the-first-point) of the chart gives \(G=B^{-1}\). The metric is the [pairing](RHTangentForm.lean#L22)
\(g(u,j)=\langle Gu,j\rangle\). Interchanging the points and the directions gives the [adjoint](RHTangentForm.lean#L63).

These are coefficient equations for rational maps. The result compares with the algebraic formulas of the signed curvature section of the manuscript. The proofs require neither a topology nor the introduction of an external real or complex field. Analytic differentiation of a logarithm, global manifolds and an identification with an external geometry remain separate.

## Which points give a positive metric?

The [test](RHMetricDomain.lean#L22) asks for a positive reading for every nonzero direction. The existence requirement matters at a pole. The test contains no ball condition.

Choose a [nonzero perpendicular](RHMetricDomain.lean#L25) \(v\) to \(x\). On the diagonal, \(Bv=Dv\) and
\[
 g(Dv,Dv)=D\langle v,v\rangle .
\]
The first equality uses the vanishing of the correction. The second uses the reality of \(D\). The [converse](RHMetricDomain.lean#L51) divides by the positive length of \(v\) and recovers \(D>0\). Together with the forward positivity proofs this gives the [exact domains](RHMetricDomain.lean#L69). Every compact point passes. On the negative face precisely the open ball passes.

For example, on the negative face take \(x=2e\) and \(v=f\). Then \(D=-3\) and \(g(Df,Df)=-3\). Testing the radial direction alone would give \(g(e,e)=1/9\) and miss the obstruction.

## From a column change to the curvature operator

Change the first point by \(u\). The [first variation](RHBackVariation.lean#L22) \(A_u\) of the backward map has the exact expansion
\[
 B(x+u,y)w=B(x,y)w+A_u w+\phi(u)\phi(w)u,
 \qquad A_u w=\phi(u)(w+\phi(w)x)+D\phi(w)u .
\]
The [remainder](RHBackVariation.lean#L48) holds even if one endpoint is singular. On a regular pair define \(C(u)v=A_u(Gv)\). This is the negative of the connection matrix in the convention \(G^{-1}\partial G\). The [cleared equation](RHBackVariation.lean#L80) gives
\[
 D C(u)v=\phi(u)v+\phi(v)u.
\]

Now vary the second point by \(j\). Put \(\psi(w)=\epsilon\langle w,j\rangle\). Define the [mixed change](RHConnectionChange.lean#L69) \(r\) by the linear coefficient equation
\[
 D r+\psi(x)C(u)v=\psi(u)v+\psi(v)u .
\]
For \(N=1+\epsilon\langle x,y+j\rangle\) and regular endpoints, the [exact secant](RHConnectionChange.lean#L100) is \(N(C'-C)(u)v=D r\). This tests the coefficient against the actual connection at the second point.

The chart equation gives \(DGu+\phi(u)x/D=u\). Evaluating this identity against \(j\) and substituting it twice proves the [unique solution](RHCurvatureOperator.lean#L69)
\[
 r=\psi(Gu)v+\psi(Gv)u .
\]
Lowering the last index gives the [four-direction formula](RHCurvatureTensor.lean#L79)
\[
 R(u,\bar j,v,\bar l)=g(r,l)
   =\epsilon\bigl(g(u,j)g(v,l)+g(v,j)g(u,l)\bigr).
\]
The result holds for all regular pairs, so it does not require moving a point to the origin. At a positive diagonal the [bisectional formula](RHCurvatureTensor.lean#L99) contains \(|g(v,u)|^2\). The [sectional calculation](RHCurvatureTensor.lean#L106) proves the denominator is nonzero for a nonzero direction and gives \(2\epsilon\) in complex-index normalization.

## Two contractions and a weight

The [first contraction](RHCurvatureTrace.lean#L21) takes the two readings \(R(u,\bar j,Be,\bar e)\) and \(R(u,\bar j,Bf,\bar f)\) and adds them. In the response coordinates the [operator](RHCurvatureOperator.lean#L84) acts by
\[
 q\longmapsto\psi(Gu)q+\psi(q)Gu.
\]
Its identity term contributes two copies of \(\psi(Gu)\). The [remaining two diagonal components](RHPlaneTrace.lean#L43) contribute one more in total by expanding \(Gu\) in the recovered frame. The [second contraction](RHCurvatureTrace.lean#L27) uses the same inverse columns. Thus
\[
 \operatorname{Ric}(u,\bar j)=3\epsilon\,g(u,j),
 \qquad \operatorname{Scal}_{\mathbb C}=6\epsilon .
\]
The [regularity theorem](RHCurvatureTrace.lean#L72) proves that a scalar trace exists exactly off the pole. The two signs give disjoint scalar readings, even at different regular pairs.

At the origin \(Ge=e\). The question which \(k\) satisfies
\(\operatorname{Ric}(e,\bar e)=\epsilon k\) on this chart has the [unique answer](RHCurvatureWeight.lean#L31) \(k=1+1+1\). Independently, the [area computation](DENSITY.md#why-the-power-is-three) determines \(k\) by \(2^k=\det B_+(e,e)\). The [agreement theorem](RHCurvatureWeight.lean#L47) equates these tests. The Ricci coefficient is derived first. Comparing it with a power uses the recovered arithmetic and the area test.

## Reading the chart backwards

At fixed \(x,y\), test the candidate inverse column \(p\mapsto u\) using just
\[
 \operatorname{Ric}_{x,y}(u,\bar j)=\operatorname{Ric}_{o,o}(p,\bar j),
 \qquad j=e,f.
\]
Each equality asks for a common reading. The [cancellation proof](RHRicciColumns.lean#L41) uses positivity of the recovered three. The two coordinates separate rows and therefore determine \(Gu=p\). When the trace at \(e,e\) is absent, [the comparison rule](RHRicciColumns.lean#L93) uses a zero column. The [equivalence](RHRicciColumns.lean#L97) proves that this gives precisely \(Bp=u\) everywhere, including poles.

Use the determinant on the compact face and the reciprocal determinant with the existing zero convention on the partner. For [any shared solution](RHCurvatureReturn.lean#L52) the resulting relations agree with every entry of its two tables. The [recorded return](RHCurvatureReturn.lean#L63) includes shared geometry. Its [reverse implication](RHCurvatureReturn.lean#L76) reads that geometry to recover the contact datum. The two numbers \(+6,-6\) alone could never encode all the input relations. Recovery here uses the family of Ricci pairings on the marked plane.

## Audit boundaries

| Statement | Outer proof input | Dependencies including the statement |
|---|---|---:|
| [Ricci coefficient](RHCurvatureWeight.lean#L86) | Contact datum | 2,566 |
| [Two-column comparison](RHRicciColumns.lean#L67) | Marked frame | 682 |
| [Reconstruction of an existing pair](RHCurvatureReturn.lean#L52) | Shared geometry | 1,173 |
| [Construction of the recorded pair](RHCurvatureReturn.lean#L68) | Contact datum | 3,468 |
| [Closure](RHCurvatureReturn.lean#L83) | Contact datum | 3,475 |
| [Model](RHCurvatureReturn.lean#L98) | None | 6,626 |

The [independent inventory](verification/native/inventory.tsv) counts the transitive dependencies of statements and proofs together. The [auditor](replay.py) rejects a Ricci coefficient proof that depends on a determinant, the old kernel tables, the internal power relation, the existence example or core natural numbers. The later reconstruction deliberately compares with the old formulas. The existence example uses core natural numbers. The proofs run inside Lean's type theory. The kernel audit addresses declared axioms and the dependency graph of these statements. It cannot establish completeness of an unrelated proof system or justify a change of foundational logic.

The [closure theorem](RHCurvatureReturn.lean#L83) records the datum, the return, their equivalence and the reconstruction rule. A [model without outer arguments](RHCurvatureReturn.lean#L98) instantiates them. Recording presupposes a proof of the recorded statement and preserves any conditions inside it.
