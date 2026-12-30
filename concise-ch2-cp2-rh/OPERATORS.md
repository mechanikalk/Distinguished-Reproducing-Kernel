# One column tests the projection

Choose two homogeneous columns \(A,B\) with \(h(A,B)\ne0\) on either recovered face. Use the form linear in its first argument. The [graph](RHOblique.lean#L22) is defined by the equation
\[
       R U=c A,\qquad c\,h(A,B)=h(U,B).
\]
The [return theorem](RHOperatorReturn.lean#L41) takes the contact datum alone. It recovers both tables, the unit and the turn, and proves the operator and finite matrix laws on that same frame. The [model theorem](RHOperatorReturn.lean#L50) constructs a relation satisfying the datum. It uses the inherited arithmetic construction. The forward proof does not require a model or a number system as an additional premise.

## What follows from the mixed entry

The graph is [defined](RHOblique.lean#L37) on admissible inputs and its outputs are [unique up to rows](RHOblique.lean#L45). It respects [addition](RHOblique.lean#L107) and [scalar multiplication](RHOblique.lean#L126). Since \(R A=A\), it fixes its range. The [idempotence proof](RHOblique.lean#L73) gives equality of graphs under composition in both directions. The [trace measured in the recovered frame](RHOblique.lean#L99) is one.

[Swapping the columns](RHObliqueAdjoint.lean#L41) gives the adjoint. The operator is [self-adjoint](RHObliqueAdjoint.lean#L62) exactly when the two columns have the same polar. Idempotence alone allows different polars.

## The compact norm test

Take the positive form and set \(V=R B\). By construction \(h(V,B)=h(B,B)\). Hence \(V-B\) is orthogonal to \(B\) and the [residual calculation](RHObliqueBound.lean#L28) gives
\[
    \|R B\|^2=\|B\|^2+\|R B-B\|^2 .
\]
An upper bound by \(\|B\|^2\) forces equality and \(R B=B\). Now \(B\) lies on the line of \(A\). In the reverse direction, a self-adjoint idempotent splits each input into the image and an orthogonal residual. The [single-column theorem](RHObliqueCriterion.lean#L89) thus proves
\[
 \boxed{\ \|R B\|^2\le\|B\|^2
 \ \Longleftrightarrow\ R=R^*
 \ \Longleftrightarrow\ \forall U,\ \|R U\|^2\le\|U\|^2.\ }
\]
[Contractivity](RHObliqueBound.lean#L22) means the difference of the two diagonal readings is a real square in the recovered arithmetic. This formulation needs neither a supremum nor a norm on an infinite operator space.

Write \(q\) for compact quadrance and \(\eta=1-q\) for the normalized pair reading. The [joint calculation](RHObliqueLaws.lean#L40) uses two actual traces,
\[
 r=\operatorname{tr}(R^*R),\qquad z=\operatorname{tr}((R-R^*)^2).
\]
It proves \(r\eta=1,\ 2r+z=2,\ r\ge1\) and
\(z=0\iff r=1\iff q=0\iff R=R^*\).
In particular the composition with the adjoint detects a difference that the positive powers of \(R\) alone miss.

## Finite matrices and walks

The [finite sum](RHIndexSum.lean#L31) starts with an empty set of labels and inserts one fresh label at each step. An index type can have other elements outside this set. The law quantifies over every such construction. It requires no numbering of the labels. The [package](RHIndexLaws.lean#L64) proves the following results.

* [Exchange of two sums](RHIndexExchange.lean#L54) and [positivity of the diagonal pairing](RHIndexPair.lean#L51) support a direct derivation of [self-adjoint action](RHHermitianAction.lean#L58) from conjugate symmetry of entries. Each row has a unique value. Any supplied nonzero eigenvector has a [real eigenvalue](RHHermitianAction.lean#L84) and eigenvectors for distinct eigenvalues are [orthogonal](RHHermitianAction.lean#L92).
* [Positive powers and walk weights](RHIndexWalk.lean#L51) start with one edge and advance by separate rules. Their [diagonal sums agree](RHIndexWalk.lean#L115). For a total Hermitian matrix the [power traces are real](RHIndexConjugate.lean#L113). For a raw table with positive diagonals, each normalized [closed walk](RHIndexRoutes.lean#L174) contributes its raw product divided by the product of the departing diagonals. The [closed phase](RHNormalizedCross.lean#L41) and [cross ratio](RHNormalizedCross.lean#L63) are unchanged where defined.
* For any finite square matrix \(N\) with entries on the recovered axis, [Newton's second identity](RHIndexNewton.lean#L76) gives
\[
 (\operatorname{tr}N)^2=\operatorname{tr}(N^2)
   +2\sum_{\{i,j\}}\big(N_{ii}N_{jj}-N_{ij}N_{ji}\big).
\]
The sum takes each unordered pair of distinct labels once. The proof also covers the empty set. It needs no Hermitian hypothesis.

These results leave eigenvector existence, a full spectral decomposition and the higher Newton identities open here. The [three-point Gram computation](PROJECTORS.md) treats the cubic in its own frame.
