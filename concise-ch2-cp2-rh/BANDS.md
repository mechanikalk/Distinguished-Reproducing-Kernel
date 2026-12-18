# Central weights on the compact grid

The [proof from the datum](RHBandReturn.lean#L75) and [closed model](RHBandReturn.lean#L84) place the following finite calculations on the same recovered table. They use the arithmetic branch alone. The formulas for labels and for the two scale actions specify which expressions we evaluate. The proof derives their consequences, including the exact order and divisibility tests.

## Reading the labels

Fix a recovered count \(\ell\) and take \(0\le r,s\le\ell\). Put \(u=\ell-r,\ v=\ell-s\). The two labels and their central weight are
\[
 a=r-2v,\qquad k=r+v,\qquad w=2a+k=3(r+s-\ell).
\]
The [grid calculation](RHBandGridLaws.lean#L110) proves existence and uniqueness of the labels and recovers a cell from its labels at fixed level. The involution \((r,s)\mapsto(v,u)\) sends \((a,k)\) to \((-a-k,k)\) and reverses the weight. The only cell with \(k=0\) is \((0,\ell)\).

The [finite count](RHBandGridSize.lean#L94) gives \((\ell+1)^2\) cells and total \(\sum(k+1)=(\ell+1)^3\) on a single enumeration. Pairing each cell with its transpose replaces \(k+1\) by its partner \(2\ell-k+1\). Their sum is \(2(\ell+1)\). The [same count](RHBandSum.lean#L53) includes the triangular sum.

For example, at level one the weights at the four cells \((0,0),(0,1),(1,0),(1,1)\) are \(-3,0,0,3\). The contributions \(k+1\) are \(2,1,3,2\), totaling eight.

For any two labels and \(0\le j\le\min(k,l)\), the [tensor label calculation](RHBandTensorLaws.lean#L89) constructs
\[
 (a+b+j,\ k+l-2j).
\]
Its central weight is the sum of the two original weights for every allowed \(j\). This proves arithmetic identities for the candidate labels. A decomposition of representation spaces would additionally have to construct the spaces, maps and multiplicities.

## The six phases

[Scale the three columns](RHBandMatrix.lean#L59) of a determinant-one frame by \(z^2\), and the two columns of a determinant-one plane frame by \(z^3\). [Both determinants](RHBandMatrix.lean#L85) read \(z^6\). They agree for all \(z\). Requiring their common reading to stay one is the stronger test \(z^6=1\). An [invertible plane frame](RHBandMatrix.lean#L41) also gives a three-column frame of determinant one by adjoining the inverse determinant. These statements describe the displayed actions. They do not classify all possible scale actions.

The [construction](RHSixUnit.lean#L25) produces \(u+v=uv=1\). The six phases \(1,u,-v,-1,-u,v\) are [distinct](RHSixList.lean#L29) and [exhaustive](RHSixList.lean#L52). The [signed power](RHSixAction.lean#L22) uses an equality of products for a difference of counts. Its value is unique and multiplication adds the weights. Testing every phase gives
\[
 \big(\forall z,\ z^6=1\Rightarrow z^m=1\big)
 \quad\Longleftrightarrow\quad 6\mid m .
\]
The [divisibility proof](RHBandDescent.lean#L67) uses a constructed primitive phase. For a grid cell the [test reduces to parity](RHBandDescent.lean#L93) of \(r+s-\ell\). At level one exactly the two weight-zero cells pass. A compensating weight changes the integer being tested to the sum of the two weights.
