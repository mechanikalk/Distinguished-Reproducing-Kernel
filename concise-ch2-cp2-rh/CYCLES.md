# Closed walks on the two returned tables

Starting with a point \(P=[a:b:c]\) on the compact face with \(a\ne0\), take \(O=[1:0:0]\) and its coordinate mirror operation \(P\mapsto P^*\). Compare two walks.

\[
  O\longrightarrow P\longrightarrow O,
  \qquad
  O\longrightarrow P\longrightarrow P^*\longrightarrow O.
\]

The [insertion theorem](RHMirrorTriangle.lean#L74) says that the longer walk exists with the **same oriented product** exactly when \(q(P,P^*)=0\). The [definition](RHMirrorTriangle.lean#L69) uses the two products. It asks for neither a quadrance nor a reality condition. The [two examples](RHCycleLaws.lean#L22) give opposite answers for \([1:1:1]\) and \([1:1:i]\) in the same frame.

## What is multiplied

Write \(b_{ij}=h_\varepsilon(A_i,A_j)\) for the signed form, linear in the first slot, and \(d_i=b_{ii}\). A [directed edge](RHCycleEdge.lean#L26) reads the unique \(x\) such that \(x d_i=b_{ij}\), with both \(d_i\) and \(b_{ij}\) nonzero. For a closed walk \(W\), put
\[
 C(W)=\prod_{i\to j\text{ in }W}\frac{b_{ij}}{d_i}.
\]
The [word](RHWord.lean#L28) starts with one edge and can append an edge at the current endpoint. It can be evaluated with different edge labels while keeping the same incidences and multiplicities. Closing identifies the endpoints. No order on the vertex set, distinctness of visits or bound on the length is required.

For aligned homogeneous representatives, [existence](RHCycleWalk.lean#L32) tests only visited entries and [uniqueness](RHCycleWalk.lean#L60) holds for each word. [Compact affine points](RHSpokeGauge.lean#L69) need only the mixed tests. [Points in the open ball](RHSpokeGauge.lean#L52) need none. A vanishing mixed entry gives no phase reading. This matters even when all diagonals are positive.

[Rescaling](RHCycleScale.lean#L92) each representative by a nonzero \(\lambda_i\) multiplies the edge by \(\lambda_j^*/\lambda_i^*\). These factors [cancel](RHTelescope.lean#L55) around any closed walk. A [signed reversal](RHCycleWalk.lean#L67) conjugates the whole reading when applied to every vertex. A reversal need only be given as a relation on the corresponding representatives.

## Two edges, three edges and their products

The [two-edge](RHCycleTriangle.lean#L24) and [three-edge](RHCycleTriangle.lean#L71) values are
\[
 \eta(i,j)=\frac{b_{ij}b_{ji}}{d_i d_j},\qquad
 \Omega(i,j,k)=\frac{b_{ij}b_{jk}b_{ki}}{d_i d_j d_k}.
\]
With positive diagonals, the [norm identity](RHCycleNorm.lean#L55) and [based triangles](RHBasedTriangles.lean#L24) give
\[
 C(W)C(W)^*=\prod_{i\to j}\eta(i,j),\qquad
 \prod_{i\to j}\Omega(r,i,j)=C(W)\prod_{i\to j}\eta(r,i).
\]
The second formula requires nonzero spokes from \(r\). Its extra multiplier is positive, so the triangles determine the phase. Each spoke separately [determines a unique unit](RHSpokeGauge.lean#L26) making it positive. No choice of a simultaneous gauge or argument function enters the product identity.

For the mirror, \(O\) is fixed and reversal preserves \(\eta\), hence \(\eta(P^*,O)=\eta(O,P)>0\). If \(\Omega(O,P,P^*)=\eta(O,P)\), the [triangle norm](RHCycleNorm.lean#L71) gives
\[
 \eta(O,P)^2=\eta(O,P)^2\eta(P,P^*).
\]
[Cancellation](RHTriangleTest.lean#L51) forces \(\eta(P,P^*)=1\). Conversely, zero compact quadrance makes \(P^*\) a nonzero rescaling of \(P\). [Inserting this representative](RHTriangleTest.lean#L29) preserves the full product. If \(P\) and \(P^*\) are orthogonal the inserted walk is undefined and the existential test fails. The [mirror quadrance](REVERSAL.md) is then one.

## From the form to the kernels

For a table \(H\) with positive diagonal, define
\[
 \Psi_H(i,j)=\frac{H_{ij}}{\sqrt{H_{ii}}\sqrt{H_{jj}}}.
\]
[Positive roots](RHCycleNormalize.lean#L33) come from the recovered normalization. Each occurrence of a vertex contributes an incoming and an outgoing root. The [root product](RHCycleNormalize.lean#L74) equals the product of the diagonals. For the form itself this gives [the same closed product](RHNormalizedWord.lean#L81). On the actual returned tables the [compact](RHKernelCycle.lean#L26) and [partner](RHKernelCycle.lean#L50) formulas are
\[
 \prod_W\Psi_K=C_+(W)^3,\qquad
 \prod_W\Psi_L=C_-(W)^{-3}.
\]
Here the compact walk has nonzero mixed entries and the partner vertices lie in the open ball. The inverse identity is proved by multiplying back to the unit. The insertion theorem compares the underlying form products directly. It never infers equality of two numbers from equality of their cubes.

## Proof boundary

[Recovery from the datum](RHCycleLaws.lean#L77) produces one frame and records [the cycle laws](RHCycleLaws.lean#L30) on its tables. The [model theorem](RHCycleLaws.lean#L85) has no arguments. Conditions on a particular walk stay inside the universal statement. In particular the datum supplies the measurement and its equality criterion. It does not force an arbitrary selected point to pass. The [independent audit](NATIVE.md#one-model-for-the-theorem-inventory) covers these proofs without any spectral module.
