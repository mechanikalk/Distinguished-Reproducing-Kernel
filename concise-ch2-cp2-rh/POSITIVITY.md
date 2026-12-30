# What self-adjointness gives at 2 and 5

The [joint theorem](RHPositiveReturn.lean#L49) starts from the contact datum. The [closed model](RHPositiveReturn.lean#L58) constructs a carrier and a relation. In both cases a single recovered frame, unit, turn and pair of tables support the following comparisons.

## Three operators

1. The [frame return](RHFrameReturn.lean#L20) gives a skew-adjoint turn \(J\) with \(J^2=-I\). Multiplication by the scalar turn \(i\) gives a self-adjoint involution \(iJ\). It acts on the recovered plane. In ordinary coordinates an eigenvalue of that involution has square one.
2. The **quarter-turn energy** uses a matrix \(L\) on a finite string of coordinates. With real weights \(d_j\) its closed energy is
   \[
   E(v)=\sum_{j<r}|d_jv_j+v_{j+1}|^2+|d_rv_r+i v_1|^2.
   \]
   The [arbitrary-length proof](RHQuarterRoute.lean#L109) shows that this is nonnegative and vanishes exactly when all coordinates vanish. Each vanishing term propagates a real multiple of the first coordinate. The closing term would make \(i\) a real scalar if the first coordinate were nonzero. The argument includes the one-coordinate cycle, repeated values and zero weights.
3. The **two deletion columns** \(A,B\) define orthogonal projectors \(P_A,P_B\). Each is self-adjoint. The [product calculation](RHProductAdjoint.lean#L52) gives \((P_AP_B)^*=P_BP_A\). On a compact pair with nonzero pairing, put
   \[
   \eta=\frac{|B^*A|^2}{\|A\|^2\|B\|^2},\qquad q=1-\eta,\qquad R=\frac{AB^*}{B^*A}.
   \]
   The [same-pair proof](RHProductAdjointLaws.lean#L41) gives \(P_AP_B=\eta R\) and \(q^*=q,\ \eta^*=\eta\). It also gives
   \[
   R^*=R\ \Longleftrightarrow\ (P_AP_B)^*=P_AP_B\
   \Longleftrightarrow\ P_AP_B=P_BP_A\ \Longleftrightarrow\ q=0 .
   \]
   The last equivalence uses the nonzero pairing. Orthogonal lines would otherwise give a zero product.

The [simultaneous example](RHSelfAudit.lean#L42) takes \(U_n=-1,V_n=-n\) for \(n=2,5\). Both shifts are real. Both orthogonal projectors and both scalar measurements are self-adjoint, and \(R^2=R\) with trace one. Yet \(R^*\ne R\) and \(q\ne0\). In ordinary coordinates the calculation uses \(p=1+i,\ k=2+i\),
\[
 A=(1,-1/p,-1/k),\qquad B=(1,-2/p,-5/k).
\]
The mixed entry is three and the squared norms are \(17/10,8\). Thus \(\eta=45/68\) and \(q=23/68\). This example tests independent local splits. The [partner example](RHObliqueWitness.lean#L82) on the same table gives equality.

## The exact place where the common shift enters

For two positive norms the [matrix calculation](RHQuarterAction.lean#L63) identifies the energy with the quadratic form of \(H=L^*L\). The [shifted determinant theorem](RHQuarterTrace.lean#L59) realizes the earlier two-step trace at **every** common scalar shift using a single matrix. At 2 and 5 the matrices are
\[
 L=\begin{pmatrix}\sqrt2&1\\i&\sqrt5\end{pmatrix},
 \qquad H=\begin{pmatrix}3&\sqrt2-i\sqrt5\\\sqrt2+i\sqrt5&6\end{pmatrix}.
\]
The two off-diagonal contributions coincide in the two-step cycle and must be added. The squared modulus is seven, so
\[
 \det(H+zI)=(3+z)(6+z)-7=z^2+9z+11.
\]
If \((H+zI)v=0\) for \(v\ne0\), then \(z=-E(v)/\|v\|^2<0\). The [finite trace proof](RHDoublePass.lean#L80) obtains the same sign constraint at every length by two passes through the transfer. Its [line theorem](RHDoublePass.lean#L89) uses \(z=(2s-1)^2\). The general determinant expansion is given in [ordinary coordinates](LOOPS.md#what-the-quarter-turn-selects).

Now write \(A_n(s)=n^s+n^{1-s}\) and \(\delta_n=A_n-(n+1)\). With both local shifts the determinant becomes
\[
 F(s)=\det(H+\operatorname{diag}(\delta_2,\delta_5))=A_2(s)A_5(s)-7.
\]
At a zero the null vector gives only
\[
 |v_1|^2\delta_2+|v_2|^2\delta_5=-E(v).
\]
The imaginary parts can cancel. A single common exponent still allows that cancellation, as the first disk below proves.

The exact operator question can be stated without a determinant. Put \(D(s)=\operatorname{diag}(\delta_2(s),\delta_5(s))\). Since \(H^*=H\),
\[
 (H+D(s))^*=H+D(s)
 \quad\Longleftrightarrow\quad D(s)^*=D(s)
 \quad\Longleftrightarrow\quad \delta_2(s),\delta_5(s)\in\mathbb R .
\]
This is the [internal mirror test](RHDefectBound.lean#L32) on the two coefficients once they represent those defects. It is an equality condition on the specific shift. The existence of the unshifted form is already established.

## Two disjoint tests of the proposed transfer

These external calculations use elementary analysis and a [rational bounds checker](check_mixed.py). They are separate from the Lean replay. All decimal inputs in this section denote exact rationals.

| Center and radius | Zero inside | Exclusion throughout the closed disk |
|---|---|---|
| \(0.987116258757153+70.81646559872468i,\quad 10^{-8}\) | \(F\) | \(\Re\zeta>1/2\). The two defects have opposite, nonzero imaginary parts. |
| \(1/2+14.13472514173469i,\quad 10^{-3}\) | \(\zeta\) | \(\Re F>1\) and \(\Re\det(H+(2s-1)^2I)>600000\). |

In particular neither of the two determinants at this fixed pair vanishes at every zeta zero. This leaves open a transfer to a different family of traces, a limit, or a test on the two coefficients separately.

### How close is the first center to its zero?

The radius \(10^{-8}\) was chosen to establish uniqueness and exclusions on a neighborhood. It is distinct from both the numerical enclosure of the determinant and the error in the printed center. Write \(c\) for the first center and \(s_*\) for its exact root. The checker encloses \(F(c)\) with absolute error less than \(2\cdot10^{-22}\). For \(T(s)=s-F(s)/18\) and the contraction bound \(k\) below, the triangle and reverse triangle inequalities give
\[
 \frac{|F(c)|}{18(1+k)}\ \le |s_*-c|\ \le\frac{|F(c)|}{18(1-k)} .
\]
Using rational lower and upper bounds for the residual, the checker obtains \(5\cdot10^{-15}<|s_*-c|<8\cdot10^{-15}\). The distance from the critical line exceeds \(0.487\) throughout the larger disk.

### How the enclosures work

For a map \(T\) on a closed disk of center \(c\) and radius \(r\), bounds \(\sup|T'|\le k<1\) and \(|T(c)-c|<(1-k)r\) suffice. Integrate along straight segments to see that the map sends the disk into itself and contracts distances. The iterates are Cauchy by the geometric series and converge to its unique fixed point.

The script uses rational real and imaginary parts and a radius enclosing absolute error. It rounds each center to a rational grid, adds the displacement to the error bound and rounds that bound upward. It bounds \(\log n\) by the positive series for \(2\operatorname{atanh}((n-1)/(n+1))\) with a geometric tail. For the exponential Taylor polynomial of degree \(d\) at an argument of modulus at most \(b<d\), the tail bound is
\[
 \frac{b^{d+1}}{(d+1)!}\frac1{1-b/(d+2)}.
\]
Argument error costs at most nine times its radius where the real part stays below two. Some arguments are divided by a power of two, followed by repeated squaring. No sampled values or floating point operations enter the bounds.

On the first disk take \(T=s-F(s)/18\). At its center the script verifies \(|F(c)|<10^{-11}\) and \(|F'(c)-18|<2\). Throughout the strip \(0<\Re s<1\), one has \(|A_n^{(j)}|\le2n(\log n)^j\). Thus \(|F''|\le40(\log 2+\log 5)^2<360\), giving \(k<1/8\). The individual derivative bounds keep the imaginary parts of \(A_2,A_5\) strictly negative and strictly positive, respectively.

### Zeta and its derivative

Write \(N=32,\ \sigma=\Re s,\ f(x)=x^{-s}\). Trapezoidal summation gives
\[
 \zeta(s)=\sum_{n<N}n^{-s}+\frac12 N^{-s}+\frac{N^{1-s}}{s-1}
 +\int_N^\infty \frac{u(1-u)}2 f''(x)\,dx,\qquad u=x-\lfloor x\rfloor .
\]
This follows by two integrations by parts on each unit interval for \(\sigma>1\). The remainder converges locally uniformly for \(\sigma>-1\), giving the continuation used here. On the first disk the finite terms through the half weight have real part greater than \(5/4\). The pole term has modulus below \(2/70\). The integral is bounded by \(72^2/(8\cdot512\cdot(9/5))\), since \(\sigma>4/5\). Subtraction gives the first exclusion.

For the second disk write \(u(1-u)/2=1/12-B_2(u)/2\), where \(B_2(u)=u^2-u+1/6\). Take \(B_4(u)=u^2(1-u)^2-1/30\), so \(B_4''=12B_2\), \(B_4'\) vanishes at both endpoints and the endpoint values of \(B_4\) agree. Integrating twice more gives the approximation
\[
 G(s)=\sum_{n<N}n^{-s}+N^{-s}
 \left(\frac12+\frac{N}{s-1}+\frac{s}{12N}
 -\frac{s(s+1)(s+2)}{720N^3}\right)
\]
with remainder \(-\int_N^\infty B_4(u)f^{(4)}(x)\,dx/24\). Since \(|B_4|\le1/30\), \(14<|s+j|<15\) for \(0\le j\le3\), and \(\sigma>2/5\),
\[
 |\zeta-G|\le E=\frac{15^4}{720\cdot 2^{17}\cdot(17/5)},\qquad
 |\zeta'-G'|\le E\left(\frac4{14}+4+\frac5{17}\right).
\]
The derivative bound follows by differentiating under the absolutely convergent integral. The four factors contribute at most \(4/14\), and integrating the extra \(\log x\) contributes \(\log N+1/(\sigma+3)\). With these errors the script verifies \(|\zeta(c)|<r/3\) and \(\sup|1-\zeta'|<2/3\). Apply the fixed point argument to \(T=s-\zeta(s)\). Direct evaluation with disk bounds excludes both determinants throughout this same disk.

## What remains for the two defects

Here is a test that uses products and conjugation directly. If \(U_nV_n=n\ne0\), cancellation gives
\[
 V_n=\overline{U_n}\quad\Longleftrightarrow\quad U_n\overline{U_n}=n.
\]
Lean [proves this test](audit/DatumSuppliers.lean#L90) on the recovered axis. For the external powers \(U_n=n^s,\ V_n=n^{1-s}\), the right side says \(n^{s+\bar s}=n\), hence \(s+\bar s=1\) for any \(n>1\).

**Why simultaneous reality at 2 and 5 suffices for nonreal \(s\).** At either norm, reality of \(\delta_n\) makes the sum and product real. Conjugation permutes the two roots. The [exact split](RHDefectPair.lean#L51) gives two possibilities. Conjugation exchanges the roots, or it fixes both. Exchange at either norm settles the norm test. If it fixes both at both norms, then \(x^s=x^{\bar s}\) for \(x=2,5\), hence for every \(x=2^a5^b\) with integral \(a,b\).

In ordinary positive real coordinates this subgroup is dense. Indeed the distinct values of \(2^j\) reduced by integral powers of 5 into \([1,5)\) include arbitrarily close pairs by finite subdivision. Their ratios give group elements \(h>1\) arbitrarily close to one. Consecutive integral powers of \(h\) bracket each positive number with relative gap tending to zero. By continuity the two power functions agree everywhere. Their derivatives at one are \(s,\bar s\), contrary to nonreality. This last argument concerns the external realization. It makes no completeness assumption about the recovered axis.

There is also an [ordering-independent test](TWO-FIVE.md#two-intervals-and-one-norm-comparison). Lean [splits each quadratic](RHIntervalRoots.lean#L24) on the recovered scalar axis. The [coefficient calculation](RHIntervalRoots.lean#L88) proves \(L_n\ge1\) with equality exactly at adjoint partner roots. The [joint calculation](RHIntervalReturn.lean#L73) shows that \(L_2+L_5-2\) is nonnegative and vanishes exactly when the normalized deletion operator is self-adjoint, for every ordering. The open implication in this form is the vanishing of that nonnegative excess at every nontrivial zeta zero. The [audit of earlier results](SUPPLIERS.md) separates this issue from the existence of a self-adjoint operator.
