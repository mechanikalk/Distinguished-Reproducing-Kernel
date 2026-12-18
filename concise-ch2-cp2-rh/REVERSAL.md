# One quadrance tests two relative phases

Take three scalars \(a,b,c\) on the recovered axis with \(a\ne0\). Regard \(P=[a:b:c]\) as a point of the compact plane and \(P^*=[a^*:b^*:c^*]\) as its coordinate mirror. The [measurement](RHMirrorReading.lean#L25) is the compact quadrance \(q(P,P^*)\). It is [defined](RHMirrorReading.lean#L30) for every such triple. The [same value](RHMirrorReading.lean#L56) results from every choice of representatives and every nonzero common scale, including a nonreal one.

The [equivalence](RHMirrorReading.lean#L36) in the recovered geometry reads
\[
 \boxed{q(P,P^*)=0\quad\Longleftrightarrow\quad
       b/a=(b/a)^*,\qquad c/a=(c/a)^*.}
\]
Both conditions on the right must hold. The [table formulation](RHTranspose.lean#L60) tests each ratio at the original and doubled inputs. It uses both cubic tables. It needs neither an argument function nor a choice of cube root.

## Why the test works

1. Zero compact quadrance gives [equality of the full polar columns](RHCompactColumn.lean#L44). The [column theorem](RHPolarRows.lean#L85) gives one nonzero multiplier carrying the point to its mirror. The [coordinate proof](RHMirrorPoint.lean#L27) transports that multiplier to the three coordinates.
2. The first entry forces this multiplier to be \(\lambda=a^*/a\). For each of the other entries the [same calculation](RHMirrorPoint.lean#L62) gives \(\lambda b=b^*\) exactly when \(b/a\) is self-adjoint. It also applies at \(b=0\).
3. The reverse proof uses that same multiplier for both entries. The resulting [column identity](RHMirrorRay.lean#L25) holds for either sign, including at signed null points. The quadrance used to decide it is compact throughout. A normalized reading on the negative face requires its own diagonal test.

For example, \([1:1:1]\) has quadrance zero. For \([1:1:i]\) the third entry changes sign while the first two stay fixed. [Both outcomes](RHReversalLaws.lean#L25) occur on the very same recovered frame. In ordinary complex coordinates the second quadrance is \(8/9\).

## The size of the discrepancy

Put \(d=H(P,P)\) on the compact face, and write \(N(x)=xx^*\). The [exterior calculation](RHWedgeEnergy.lean#L31) and [equal diagonal proof](RHWedgeEnergy.lean#L44) give
\[
 \begin{split}
 d^2 q(P,P^*)={}&N(bc^*-cb^*)+N(ca^*-ac^*)+N(ab^*-ba^*).
 \end{split}
\]
The three minors are the coordinates of \(P\wedge P^*\). Their sum of norms is the Gram determinant. This proves the identity without choosing a phase for \(a\). The Lean statement keeps \(d^2\) as a nonzero multiplier and uses the graph of each arithmetic operation.

## The signed four-point reading

Write \(H_{ij}=H(P_i,P_j)\), linear in the first variable. The [four-point graph](RHGramCross.lean#L28) reads
\[
 X(P_1,P_2,P_3,P_4)=\frac{H_{13}H_{24}}{H_{14}H_{23}}.
\]
[Its exact domain](RHGramCross.lean#L41) only requires \(H_{14}\) and \(H_{23}\) to be nonzero for represented points. [Independent rescalings](RHGramScale.lean) of all four representatives cancel. In fact arbitrary nonzero row and column factors cancel. This last assertion applies to the entries actually rescaled. Equality after cubing or reciprocal cubing alone would require a separate argument to infer equality of the original ratios.

* [All scalar values occur](RHGramReverse.lean#L59) on both homogeneous faces. The representatives \((r,e),(e,e),(e,o),(o,e)\) give the four entries \(r,\varepsilon,\varepsilon,1\). Here the second coordinate denotes a vector on the marked axis. This witness can be isotropic on the negative face and makes no surjectivity claim for the open ball.
* [Swapping the two ordered pairs](RHGramReverse.lean#L26) conjugates the value. [Any reversal of the signed pairing](RHGramReverse.lean#L49) does the same. The [recovered mirror](RHGramReverse.lean#L77) is involutive on rows and its conjugate linearity follows from the signed rigidity proof.
* [Repeated arguments](RHGramCross.lean#L71) give the pair reading \(X(A,B,B,A)=1-q(A,B)\). For \(A=P,B=P^*\), the [unit test](RHGramCross.lean#L82) is exactly the zero quadrance test above.

The [datum theorem](RHReversalLaws.lean#L68) supplies the mirror, its action, the measurement and the examples on the returned tables. The [model theorem](RHReversalLaws.lean#L76) supplies a carrier without arguments. These are internal results on a recovered frame. They do not identify the carrier with the external complex numbers or make every point a fixed ray.
