# Can the quadratic chart measure generator steps?

**The chart gives no such distance.** Its ultrametric cannot encode all shortest generator distances even after an arbitrary uniform relabeling. Its full determinant cannot be a nonconstant translation-invariant quantity for a group of prime order greater than three. A readout from a single anchor needs a separate argument.

Let \(G\) generate a cyclic group of prime order \(n>3\), with identity \(O\). For [NIST P-256](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21) the cofactor is one and this group is the full group of rational points. We distinguish it from the chart of torsion operators. The bijection from the earlier work takes coordinates \(w=a+b\delta\), with \(a,b\in\mathbb Z_3\) and \(\delta^2=-3\), to operators \(C_w\) in one marked orientation. This bijection supplies no assignment of rational points to coordinates. The results below even allow an arbitrary such assignment.

## Test 1. A single rule for all pairs

For \(n\ge7\), the undirected generator distances among \(O,G,3G\) are \(1,2,3\). For any three points in an ultrametric, two of the three distances coincide. Otherwise the unique largest side exceeds the maximum of the other two. A common function of a single distance preserves equality, even if the function is nonmonotone. Thus no placement of the three points and no uniform relabeling of the chart ultrametric realizes their generator distances. This test needs no group action on the chart.

## Test 2. Retaining the complete quadratic determinant

Write \(Q(a,b)=a^2+3b^2\), \(d_w=1-3Q(a,b)\). In the basis \(1,\delta\), put \(D\) equal to multiplication by \(\delta\), \(S\) equal to conjugation, \(C=(D-I)/2\), \(G_w=I+\delta w S\), and \(C_w=G_w C G_w^{-1}\). Here elements of the quadratic ring in matrix expressions act by multiplication. The identity
\[
 \mathrm{adj}(G_v)(C_w-C_v)G_w=3(w-v)S
\]
follows by expanding \(G_w\) and using \(S\delta=-\delta S\). Taking determinants gives
\[
 d_w d_v \,\Delta(w,v)=-9\,Q(a-c,b-d),
 \qquad v=c+d\delta,\qquad \Delta(w,v)=\det(C_w-C_v).
\]
Both denominators are units. Thus translation invariance of the pulled-back determinant implies translation invariance of every divisibility test on the quadratic difference. In fact these tests alone suffice.

Suppose \(w(x)=a(x)+b(x)\delta\) is any assignment to chart coordinates. Modulo three, the quadratic difference vanishes exactly when the first coordinates agree. This partitions the source group into at most three classes. If equality of these residues is invariant under simultaneous translation, the class containing zero is a subgroup and the classes are its cosets. Because \(n\) is prime and greater than three, there can be only one class.

We can therefore write \(a(x)=a(O)+3u(x)\). Then
\[
 Q(a(x)-a(y),b(x)-b(y))=
 3Q(b(x)-b(y),u(x)-u(y)).
\]
The new pair \((b,u)\) inherits the same divisibility invariance. Repeating twice removes one ternary digit from each coordinate. All coordinates agree at every precision and are equal in \(\mathbb Z_3\). The determinant is identically zero.

This conclusion applies to the raw determinant if it is itself translation-invariant. It also applies if an injective relabeling of the determinant is translation-invariant. An arbitrary many-to-one function of the raw determinant need not satisfy this implication.

## Test 3. Only distances from the identity

At torsion level \(3^r\) the chart has two coordinates modulo \(3^{r-1}\). The first nonzero digit of a difference can be in one of \(2(r-1)\) positions in base \(\delta\), plus the case of equal coordinates. There are at most \(2r-1\) ultrametric readings from one anchor. For instance 729-torsion gives 59,049 coordinates but at most 11 such readings. A complete unsigned step count from \(O\) would need \((n+1)/2\) readings. Thus a single truncated valuation would require \(r\ge\lceil(n+3)/4\rceil\). This is a precision bound for this observable alone.

The full determinant from the chart center is \(-9Q(w)/(1-3Q(w))\). Distinct coordinates of the same norm give the same reading. For example \(1,-1,(1+\delta)/2\) all have norm one. This does not prove collisions on every chosen subset. The chart itself gives no rule relating these anchored norms to generator steps. An arbitrary encoding could put step counts into the coordinates by construction, which would presuppose the information being sought.

## Lean verification

* [PrimeUltrametric](PrimeUltrametric.lean) proves that a translation-invariant ultrametric is constant off the diagonal on a group of prime order.
* [PrimeUltrametricTriangle](PrimeUltrametricTriangle.lean) checks the three-point obstruction and the counting inequality given the number of available readings.
* [PrimeQuadraticDistance](PrimeQuadraticDistance.lean) proves constancy of both coordinates under divisibility invariance and of the raw determinant under the displayed identity and translation invariance.

The determinant identity and the chart precision count are inputs to these three files. The previous family project supplies their matrix and coordinate calculations. This package requires only the pinned Lean and Mathlib v4.29.1 dependencies. Run the following in the extracted directory.

~~~sh
lake exe cache get
lake build
~~~

