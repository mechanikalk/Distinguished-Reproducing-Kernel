# Zeros of the closed prime transfer

For any nonempty ordered path with prime norms \(n_1,\ldots,n_d\), set
\[
 M_n(z)=\begin{pmatrix}z+1+n&-1\\ n&0\end{pmatrix},\quad
 B=M_{n_d}\cdots M_{n_1},\quad \tau=\operatorname{tr} B,\quad N=\prod_j n_j.
\]
The [earlier cube reading](RHCubeDiagonal.lean#L20) is precisely this trace at length three. From length four on, the order may change the polynomial. **Every individual finite trace retains strict negativity of its roots in \(z\)**. This remains true when prime factors repeat.

## The square-root-free proof in Lean

In flux coordinates the same step is
\[
 (u,h)\longmapsto(x,j),\qquad j=h+zu,\qquad x=nu+j .
\]
The [two columns](RHColumns.lean#L21) start at \((1,1)\) and \((0,1)\) and finish at \((U,H)\) and \((V,G)\). The product in the usual flux basis is therefore
\[
 F=\begin{pmatrix} U-V&V\\ H-G&G\end{pmatrix},
 \qquad \tau=U-V+G,\qquad N=UG-VH .
\]

1. The first step takes \((0,1)\) to \((1,1)\). [Each further step](RHLoopEnergy.lean#L22) preserves a balance \(h\overline u=A+zB_0\) with \(A>0\), \(B_0\ge0\). In fact
   \[
     j\overline x=n\,h\overline u+zn|u|^2+|j|^2 .
   \]
   The new coefficients are \(nA+|j|^2\) and \(nB_0+n|u|^2\). [Positivity of \(n\)](RHLoopEnergy.lean#L40) comes from the prime recovered from that very edge.
2. If \(\tau=0\), then \(V=U+G\). To run the transfer a second time on \((V,G)\), combine the original columns with coefficients \(V,-U\). Those coefficients give \((V,V-U)=(V,G)\) at the start. At the end they give
   \[
    V(U,H)-U(V,G)=(0,VH-UG)=(0,-N).
   \]
   [Linearity along every edge](RHLinearStep.lean#L38) and the [two-pass calculation](RHDoublePass.lean#L57) certify this using the original readings. No additional prime path or periodic denominator is assumed.
3. The final amplitude vanishes. Consequently \(A+zB_0=0\). Strict positivity of \(A\) excludes \(B_0=0\). The [energy argument](RHDoublePass.lean#L80) proves that \(z\) is self-adjoint and cannot be a square of a self-adjoint scalar. [Order trichotomy](RHLoopRoots.lean#L19) then gives a positive scalar \(a\) with \(z+a=0\).
4. For the shifted Casimir \(z=c+1=(2s-1)^2\), [the line theorem](RHDoublePass.lean#L89) gives \(s+s^*=1\) and \(s\ne s^*\). [An explicit first example](RHLoopRoots.lean#L33) uses \(p=1+i\), \(n=2\) and \(z=-3\). The empty transfer has trace two and is excluded in the proof.

The [joint statement](RHTraceLaws.lean#L29) sits inside [the theorem from the datum](RHReturn.lean#L127) for either turn. The theorem applies to any zero represented internally. It makes no assumption that every external polynomial root has a representative on the axis. Nor does it use the choice of a square root of \(N\) or a theory of infinite operators.

### The full four-step return

For the same columns Lean [recovers the ordinary flux matrix](RHFluxMatrix.lean#L21) and proves
\[
 \tau=0 \quad\Longleftrightarrow\quad F^2=-NI
 \quad\Longleftrightarrow\quad (rF)^2=-I,
 \qquad r>0,\quad r^2N=1.
\]
The [positive scale](RHNormScale.lean#L26) is unique. Both directions of the [matrix test](RHFourCycle.lean#L70) hold on all scalar pairs. At zero trace [every nonzero pair has exact period four](RHFourCycle.lean#L27) under the scaled matrix. This describes the action of the completed path on two coordinates. It imposes no return of the sequence of denominators.

### A factorization on the doubled word

There is a polynomial form of the same calculation. Write \(P=(n_1,\ldots,n_d)\), \(R=(n_2,\ldots,n_d)\) and \(U\) for the [open continuant](DIAMOND.md#which-quantity-enters-the-third-step). The second column starts at \((0,1)\). One step resets it to \((1,1)\). Its first entry after a full traversal is \(V=U(R)\). A second traversal makes this entry
\[
 VU+(G-V)V=V\tau(P).
\]
Consequently, with concatenation denoted by juxtaposition,
\[
 \boxed{U(RP)=U(R)\,\tau(P)} .
\]
This polynomial identity requires no division, even at roots of \(U(R)\). Lean uses only the specialization of the two-pass calculation at a trace zero.

For ordinary positive real norms this also proves **simplicity**. Each open continuant of length \(j\) is monic of degree \(j\). At every root of \(U_{j-1}\), the value of \(U_j\) equals \(-n_{j-1}U_{j-2}\). Starting with \(U_0=1\) and \(U_1=z+1+n_1\), induction gives alternating signs at those roots. At the rightmost one the sign is negative and at the leftmost it is \((-1)^{j-1}\), opposite to the respective signs at infinity. Thus \(U_j\) has one simple root in each intervening interval and one on each exterior side. All are negative because the update \(H'=H+zU,\ U'=nU+H'\) stays positive for \(z\ge0\). The trace is a factor of \(U(RP)\), so its \(d\) roots are simple and disjoint from the roots of \(U(R)\). This argument concerns the ordinary polynomial interpretation.

## What the quarter turn selects

The [finite energy theorem](RHQuarterRoute.lean#L109) proves the vanishing criterion for the closed sum of squares at any length. For two steps Lean [identifies the shifted determinant with the trace](RHQuarterTrace.lean#L59). The [comparison at 2 and 5](POSITIVITY.md) explains why shifting the two diagonal entries separately changes the zero test. The following general determinant argument uses ordinary complex coordinates. Let \(|\eta|=1\). Define \(L_\eta\) by the rows
\[
 (L_\eta v)_j=\sqrt{n_j}v_j+v_{j+1}\quad(j<d),\qquad
 (L_\eta v)_d=\sqrt{n_d}v_d+\eta v_1.
\]
This convention adds coincident entries for short cycles. The determinant is
\[
 \det(zI+L_\eta^* L_\eta)=
 \tau(z)+(-1)^{d-1}\sqrt{N}\,(\eta+\bar\eta).
\]
For \(d\ge3\), a nonzero term of the determinant either pairs disjoint neighboring vertices or traverses the entire cycle in one direction. Pairing neighbors gives \(-n_j\) on edge \(j\). The matchings avoiding the closing edge sum to the open continuant. The others give minus the final norm times the interior continuant. Their sum is the [trace](DIAMOND.md#why-the-correction-has-this-form). The two directed cycles give the displayed phase term. For \(d=2\), the off-diagonal modulus squared is \(n_1+n_2+\sqrt{N}(\eta+\bar\eta)\). For \(d=1\) the scalar is \(z+|\sqrt{n_1}+\eta|^2\). Both give the same formula.

For positive norms, **exact equality with the trace within this family of unit twists holds precisely for \(\eta=\pm i\)**. The two orientations give the same determinant. One also has
\[
 \det L_\eta=\sqrt N+(-1)^{d-1}\eta,\qquad
 |\det L_{\pm i}|^2=N+1.
\]
Thus \(L_{\pm i}^*L_{\pm i}\) is positive definite. In ordinary complex coordinates any nonzero null vector of \(zI+L^*L\) gives \(z=-\|Lv\|^2/\|v\|^2<0\). This also works for nonnegative real weights with a zero entry, although selection of a twist then disappears. The Lean argument uses actual positive prime readings.

### The weighted corners

For the open matrix with upper entries \(n_j\) and lower entries \(1\), write \(W_j=\prod_{k<j}n_k\), \(D=\operatorname{diag}(\sqrt{W_j})\). The symmetric matrix is \(D J D^{-1}\). For the proposed cyclic corners \(-i n_d,+i\), weighted self-adjointness would require \(n_d=W_d\). For example \((2,5,2)\) requires \(2=10\). In the same gauge, the correct closing contributions for \(\eta=i\) are
\[
 J_{1d}=-i\sqrt N,\qquad J_{d1}=i\sqrt N/W_d .
\]
The two-pass proof avoids this radical. There is also an integer matrix check on twice as many real coordinates. Extend the norms periodically over \(2d\) slots and set the weights \(W_j\) as above. For \(\epsilon=\pm1\), set \(\delta_d=-\epsilon\) and all other \(\delta_j=1\). Define the Gram matrix \(G_\epsilon\) by
\[
 x^{\mathsf T}G_\epsilon x=
 \sum_{j=1}^{2d-1}W_{j+1}(x_j+\delta_j x_{j+1})^2+
 (N x_{2d}+\epsilon x_1)^2.
\]
Taking real and imaginary parts of \(L_{\epsilon i}\) and scaling coordinate \(j\) by \(\sqrt{W_j}\) gives this form. Thus
\[
 \det(G_\epsilon+z\operatorname{diag} W)=
 \left(\prod_{j=1}^{2d}W_j\right)\tau(z)^2 .
\]
The determinant identity follows for real \(z\) from the real representation of a Hermitian matrix, hence as a polynomial. All entries of the last pencil are integral for integer norms.

## Where the symmetric core loses the root property

Take four copies of any norm \(n>0\). With \(x=z+n+1\),
\[
 \tau=x^4-4nx^2+2n^2,\qquad
 C_4=\tau+2n^2 z=x^4-4nx^2+2n^2x-2n^3 .
\]
At the genuine Gaussian prime \(1+i\) of norm two these are
\[
 \begin{aligned}
 \tau&=z^4+12z^3+46z^2+60z+17,\\
 C_4&=z^4+12z^3+46z^2+68z+17.
 \end{aligned}
\]
A polynomial \(f\) with only real roots \(r_j\) satisfies
\[
 (f')^2-ff''=f^2\sum_j (x-r_j)^{-2}\ge0
\]
away from its roots, by differentiating the logarithmic derivative. At \(x=0\) the core gives \(-12n^4\). Since \(C_4\) is negative there and tends to positive infinity at both ends, it has exactly two real roots and one nonreal conjugate pair. This failure occurs for a single repeated prime where there is only one prime order. [Taking the coefficientwise maximum](DIAMOND.md#a-characterization-of-the-symmetric-polynomial) before equating the labels changes the polynomial even in this case.

## The two coefficients of the local Euler factor

Set \(A=z+n+1\) and let \(X\) be a formal prime variable. Directly,
\[
 D_n(X,z)=\det(I-XM_n)=1-AX+nX^2=(1-X)(1-nX)-zX .
\]
Let \(U_k\) be the open amplitude on \(k\) repetitions of that prime, with \(U_0=1\). The continuant recurrence gives \(U_k=A U_{k-1}-nU_{k-2}\) for \(k\ge2\). Consequently
\[
 \boxed{\frac1{D_n}=\sum_{k\ge0}U_kX^k},\qquad
 \boxed{-X\frac{\partial_X D_n}{D_n}=\sum_{k\ge1}\operatorname{tr}(M_n^k)X^k}.
\]
Indeed the second numerator is \(AX-2nX^2\). Its \(k\)-th coefficient after division is \(U_k-nU_{k-2}\) for \(k\ge2\), exactly the interior correction for a repeated prime. Equivalently,
\[
 \log\prod_{\mathfrak p}D_{N\mathfrak p}(X_{\mathfrak p},z)^{-1}
 =\sum_{\mathfrak p}\sum_{k\ge1}
    \frac{\operatorname{tr}(M_{N\mathfrak p}^k)}{k} X_{\mathfrak p}^k .
\]
The open amplitudes give the local series coefficients. The closed traces give the logarithmic coefficients after multiplying by \(k\). Mixed-prime monomials in the product come from multiplying the open coefficients for the individual prime powers. A mixed ordered trace does not appear in this logarithm. For example, at two distinct primes the product coefficient is \(A_n A_m\), while the two-step trace is \(A_n A_m-n-m\).

At \(z=0\) the local series coefficient is \(1+n+\cdots+n^k\) and the trace is \(1+n^k\). Under the substitution \(X_{\mathfrak p}=N(\mathfrak p)^{-\sigma}\), write \(\zeta_K\) for the ideal series of \(K=\mathbb Q(i)\). In the region of absolute convergence,
\[
 \prod_{\mathfrak p}D_{N\mathfrak p}(X_{\mathfrak p},0)^{-1}
     =\zeta_K(\sigma)\zeta_K(\sigma-1),\qquad
 \mathcal Z_C(\sigma,0)=\zeta_K(\sigma)+\zeta_K(\sigma-1)-1.
\]
The second expression uses the [symmetric core with its unit term](DIAMOND.md#what-divisor-inversion-contributes). Nonmultiplicativity of its coefficients alone gives no conclusion about the location of its zeros.

### The removable value

With \(E_N=\prod_{\mathfrak p}(1-n_{\mathfrak p}X_{\mathfrak p})^{-1}\), differentiating the [three-channel identity](DIAMOND.md#what-divisor-inversion-contributes) coefficientwise at \(z=-1\) yields
\[
 \mathcal Z_C(-1)= E_N
 -E_N\sum_{\mathfrak p}\frac{X_{\mathfrak p}}{1-n_{\mathfrak p}X_{\mathfrak p}}
 +\sum_{\mathfrak p}X_{\mathfrak p}.
\]
Here \(E_P(-1)=E_N\), and the derivative of \(E_W\) at \(w=0\) keeps only single primes. The last sum therefore runs over primes alone. Each prime coefficient is \(n\), as the one-step formula requires. With \(z=c+1\), the value \(z=-1\) has \(c=-2\). The Casimir origin is \(z=1\).

These are formal identities. For the three Dirichlet series a sufficient common region is \(\Re\sigma>2\) and \(|1+z|+2<2^{\Re\sigma}\). The second inequality bounds every local geometric ratio strictly below one. The first gives summability by grouping Gaussian integers into square shells of radius \(k=\max(|a|,|b|)\), each with \(8k\) points and norms at least \(k^2\). At unrestricted \(z\), the norm-two ratio can exceed one even when \(\Re\sigma>2\).

### Testing the identification of the two variables

Fix \(n>1\) and substitute \(X=n^{-\sigma}\). A local denominator zero would require
\[
 z=n^\sigma+n^{1-\sigma}-(n+1)
   =2\sqrt n\cosh((\sigma-\tfrac12)\log n)-(n+1).
\]
For real \(\sigma>1\) this is positive. For \(\sigma=\tfrac12+i\gamma\) it belongs to the negative interval
\([-(\sqrt n+1)^2,-(\sqrt n-1)^2]\).
The right side is unchanged by \(\sigma\mapsto1-\sigma\). That symmetry allows off-line solutions.

For a fixed complex \(z\), the ratio of the reciprocal product to its \(z=0\) specialization has factors
\[
 \left(1-\frac{z\,n^{-\sigma}}{(1-n^{-\sigma})(1-n^{1-\sigma})}\right)^{-1}.
\]
On compact subsets of \(\Re\sigma>1\), the fractions inside the parentheses are uniformly \(O(n^{-1-\epsilon})\) for some \(\epsilon>0\). The shell estimate gives an absolutely convergent nonzero tail. Finitely many factors can still have poles. For example \(n=2,\ \sigma=3,\ z=21/4\) gives a zero denominator directly. Thus a blanket assertion of holomorphy for arbitrary shifts even in \(\Re\sigma>2\) would fail.

In particular, impose \(\sigma=s\) and \(z=(2s-1)^2\). At the norm-two prime the denominator multiplied by \(2^s\) is
\[
 g(s)=2^s+2^{1-s}-3-(2s-1)^2 .
\]
One has \(g(7)=-44+1/64<0\) and \(g(8)=28+1/128>0\). Its derivative is positive throughout this interval since \(\log 2>1/2\) and \(2^s-2^{1-s}\ge128-1/64\). The unique root there is approximately \(7.7274928591\). For every \(n\ge3\) on this interval,
\[
 0<1-D_n(n^{-s},(2s-1)^2)\le (n+226)n^{-7}<1 .
\]
The shell bound makes these deviations summable, uniformly also on a small complex neighborhood with a slightly weaker exponent. Thus the remaining product is finite and nonzero there locally. All norm-two generators are associates. The reciprocal product has a **simple pole** at the indicated root. This is a pole of the proposed coupled expression, with no implication for the zeros of an analytically continued zeta function.

## One global parameter and two local shifts

The [original diamond](RHPrimePaths.lean#L20) passes the same \(z\) to both edges. The [two tables](RHPrimeCells.lean#L22) are fixed. They determine \(\bar p\) and \(1/p\) on the edge from \(a\) to \(pa\). In the [packet experiment](RHPrimePacket.lean#L23), the unscaled flux and amplitude become
\[
 h'=(h+zu)/p,\qquad u'=\bar p\,u+h'.
\]
Multiplying each output by the new denominator gives \(H'=H+zU\), \(U'=nU+H'\), with \(U=au,\ H=ah,\ n=p\bar p\). This explains the term \(n\). The unit term in \(A_n=n+z+1\) comes from the coefficient of \(H\) in \(H'\). The initial pair is \((1,1)\). The [radial prefix](RHRadial.lean#L28) starts with flux two and uses other weights. The [packet root](RHPrimePacket.lean#L35) sets \(z=c+1\). A bare diamond allows any aligned shift.

### Matching a local factor

Write \(Z=(2s-1)^2\) for the shifted Casimir and \(\delta_n\) for the scalar supplied to an individual edge. Matching
\[
 (1-X)(1-nX)-\delta_nX=(1-aX)(1-uX)
\]
as polynomials in \(X\) means \(au=n\) and \(a+u=n+1+\delta_n\). Lean [expresses coefficient matching](RHLocalFactor.lean#L18) in the recovered arithmetic and proves the [unique shift](RHLocalFactor.lean#L47)
\[
 \boxed{\delta_n=-(a-1)(u-1)}.
\]
[Zero shift](RHLocalFactor.lean#L61) means that one root is the unit. For \(u=a^*\) the [local defect](RHLocalLaws.lean#L20) is minus the squared distance from \(a\) to that unit.

### What survives composition

[Two independent shifts](RHLocalPath.lean#L19) use the same cells and pass the entire first output to the second step. Equal shifts recover the original definition by [reflexivity](RHLocalPath.lean#L23). Put \(A_n=n+1+\delta_n\) and \(A_m=m+1+\delta_m\). The [two-order theorem](RHLocalDiamond.lean#L57) supplies both paths and proves the offsets for every realization. The companion product is
\[
 M_m M_n=\begin{pmatrix} A_m A_n-n & -A_m\\ m A_n & -m\end{pmatrix}.
\]
Thus \(T=A_nA_m-n-m\), \(U_{p\to q}=T+m\), \(U_{q\to p}=T+n\). Each shift stays attached to its own prime under reversal. The fixed-shift energy argument above has no automatic extension to this experiment.

Suppose the roots are \((a,u)\) at \(n\) and \((b,v)\) at \(m\). Expanding the trace gives a [second exact comparison](RHMixedGap.lean#L21)
\[
 ab+uv-T=(a-b)(u-v).
\]
For adjoint pairs this becomes
\[
 \boxed{(ab)+(ab)^*-T=N(a-b)}.
\]
The [equality test](RHMixedGap.lean#L63) requires \(a=b\) on the recovered axis. Distinct norms therefore force a positive gap. A [witness](RHLocalDiamond.lean#L84) uses two actual recovered primes and their adjoints. It supplies no analytic powers. A choice of generator matters for this witness, since multiplying \(p\) by a unit may change \(p+p^*\).

For example choose \(a=1+i\), \(b=2+i\). Their norms are 2 and 5, their shifts are \(-1,-2\), and \(A_2=2,\ A_5=4\).

| Quantity | Value |
|---|---:|
| Coefficient of the mixed monomial in the product of the two reciprocal factors | 8 |
| Open amplitudes in the two orders | 6 and 3 |
| Trace of the two-step matrix | 1 |
| Sum of the two paired products | 2 |
| Squared distance \(N(a-b)\) | 1 |

### How much can multiplication alone select?

There is a way to keep the unit ambiguity out of the local roots. It also shows a remaining freedom. In ordinary Gaussian arithmetic, for nonzero \(p\) and any integer \(k\) consider
\[
 a_k(p)=\sqrt{N(p)}\left(\frac{p}{p^*}\right)^{2k}.
\]
Multiplying \(p\) by a Gaussian unit \(\eta\) multiplies this expression by \(\eta^{4k}=1\). Each assignment is multiplicative, takes conjugates to conjugates and has \(N(a_k(p))=N(p)\). For \(p=1+i\), \(a_0=\sqrt2\) and \(a_1=-\sqrt2\) give opposite band edges. These examples test just those three constraints. A single analytic parameter for all norms would require more. This family is an algebraic calculation outside Lean.

### The analytic specialization outside Lean

Taking \(a=n^s,\ u=n^{1-s}\) makes the required shift a function of the same global \(Z\) evaluated separately at each norm. With \(\ell=\log n\), the formula is
\[
 \delta_n(Z)=2\sqrt n\sum_{k\ge1}
   \frac{(\ell/2)^{2k}}{(2k)!}(Z^k-1).
\]
Indeed the even series is the difference of two hyperbolic cosines. This makes the symmetry \(s\leftrightarrow1-s\) exact. At \(Z=1\) the shift vanishes. At \(Z=0\) it equals \(-(\sqrt n-1)^2\). For complex \(s\), zero shift for one norm allows \(s=2\pi i k/\ell\) or \(1+2\pi i k/\ell\), \(k\in\mathbb Z\). In the continuous limit \(\ell\to0\) the quotient \(\delta_n/\ell^2\) tends to \((Z-1)/4\). No prime norms approach 1.

On \(s=\tfrac12+i\gamma\), the shift is \(2\sqrt n\cos(\gamma\ell)-(n+1)\). Its bands for norms 2 and 13 are disjoint because \(\sqrt{13}-1>\sqrt2+1\). No common numerical shift works even for these two primes. Moreover
\[
 (nm)^s+(nm)^{1-s}-T=|n^s-m^s|^2\ge(\sqrt n-\sqrt m)^2 .
\]
This compares the trace with a sum of products of corresponding roots. The coefficient of the mixed monomial in the Euler product is the product of sums of roots.

At fixed \(s\) the actual paired Euler product, taken over prime ideals, satisfies
\[
 \prod_{\mathfrak p} D_n(n^{-\sigma},\delta_n(Z))^{-1}
 =\zeta_K(\sigma-s)\,\zeta_K(\sigma+s-1)
 \quad\text{for }\Re\sigma>1+\max(\Re s,1-\Re s).
\]
This follows by multiplying the two absolutely convergent products. At \(\sigma=1\) each local denominator equals \(-\delta_n/n\). For an adjoint pair this is \(N(1-a^{-1})\), the squared distance of the reciprocal to the unit. The two zeta arguments are then \(1-s\) and \(s\), with no common region of absolute convergence. Reading the right side there requires continuation. The divergence of a defining prime sum does not prove a natural boundary.

There are two independent choices to justify. The first is a coherent assignment of local roots to the unordered prime data. The second is how their eigendirections are identified along a path. For example, for a chosen ordering of the roots let
\[
 C_n=\begin{pmatrix}1&0\\u&1\end{pmatrix},
 \qquad C_n^{-1}M_n C_n=\begin{pmatrix}a&-1\\0&u\end{pmatrix}.
\]
Multiplying these triangular matrices produces the sum of the corresponding root products as trace. In the original coordinates this inserts \(C_m C_n^{-1}\) between successive edges and a corresponding transition at closure. The original packet passes its coordinates unchanged. Neither the local powers nor these extra transitions have been derived from its return law.

## What a zeta zero gives

There are two ways to carry a zero into the **continued product**. The mixed-prime trace correction above is irrelevant to this step. The logarithm of the Euler product uses only powers of one matrix at a time. A singularity in that logarithm does not require a vanishing coefficient.

### With the prime-dependent shifts

[Two rigorous enclosures](POSITIVITY.md#two-disjoint-tests-of-the-proposed-transfer) show that even a common complex exponent in the open strip allows a zero of the two-step local trace away from the line. Conversely, both two-step determinants can be nonzero at an actual zeta zero.

At \(\sigma=1\) and \(\delta_n(s)=n^s+n^{1-s}-(n+1)\), the local identity is
\[
 D_n(1/n,\delta_n(s))=(1-n^{-s})(1-n^{s-1}).
\]
Each factor on the right is nonzero in the open critical strip, since both powers have modulus less than one. Multiplication first in the common convergence region in \(\sigma\), followed by continuation to 1, gives \(\zeta_K(1-s)\zeta_K(s)\) for the product of the **reciprocals**. Every nontrivial Riemann zero gives a zero of this continued function by the [Gaussian factorization](https://openmaths.org/courses/NT-ADL/NT-ADL-10.html) \(\zeta_K(s)=\zeta(s)L(s,\chi_{-4})\). The other factors are holomorphic in that strip. This does not identify the value at 1 with a convergent product of the original local terms.

Changing the sign of a generator need not preserve the local shift obtained from the generator and its adjoint. [Lean constructs two associates](RHUnitShift.lean#L21) at the first prime with different shifts. This ambiguity concerns the generator construction. The analytic substitution above is a function of the norm.

There is a smaller test for the local construction. At **one** norm \(n>1\), the following conditions on \(s\) are equivalent.
\[
 \Re s=\tfrac12
 \quad\Longleftrightarrow\quad n^{1-s}=\overline{n^s}
 \quad\Longleftrightarrow\quad
 \delta_n(s)\in[-(\sqrt n+1)^2,-(\sqrt n-1)^2].
\]
Indeed the two roots have product \(n\). They are conjugate precisely when both have modulus \(\sqrt n\). Their sum then belongs to the real interval \([-2\sqrt n,2\sqrt n]\). Conversely a sum in this interval gives a nonpositive discriminant for the real quadratic with constant coefficient \(n\), including the two double-root cases. The modulus of \(n^s\) is \(n^{\Re s}\). Thus deriving this band condition for one prime at every nontrivial zeta zero would suffice. Treating the roots as adjoints from the outset would assume the desired condition.

**Two norms remove the band inequalities.** For \(s=x+it\) with \(t\ne0\),
\[
 \Re s=\tfrac12 \quad\Longleftrightarrow\quad
 \delta_2(s)\ \text{and}\ \delta_5(s)\ \text{are both real}.
\]
Indeed \(\Im\delta_n(s)=(n^x-n^{1-x})\sin(t\log n)\). Away from the line, simultaneous reality requires \(t\log 2=k\pi\) and \(t\log 5=l\pi\) with nonzero integers \(k,l\) of the same sign. This would give \(2^{|l|}=5^{|k|}\). Either norm alone admits spurious heights. The norms come from \(1+i\) and \(2+i\). For example \(t=\pi/\log 2\) makes the first defect real for every \(x\), while the second is real at that height only for \(x=1/2\).

The nonreal qualification covers the entire target. For real \(0<x<1\), the [alternating series expression](https://dlmf.nist.gov/25.2.E3) has a positive numerator by pairing consecutive terms, and \(1-2^{1-x}<0\), so \(\zeta(x)\ne 0\).

The [Taylor coefficient calculation](TWO-FIVE.md) extracts both values directly from the zero and gives a second test using the diamond. This gives a precise joint target. Show independently that the two finite-place defects are real at each nontrivial zero. A self-adjoint realization would suffice if it applied to the zero and returned exactly those eigenvalues. A self-adjoint operator without this identification does not imply the two equalities.

### With one shared shift

There is also an exact continuation argument keeping the **same** number \(Z(s)\) on every edge, including the choice \(Z(s)=(2s-1)^2\). Take \(\sigma=1+s\) and put
\[
 B_n(s)=(1-n^{-1-s})(1-n^{-s}),\qquad
 C_n(s)=1-\frac{Z(s)n^{-1-s}}{B_n(s)}.
\]
Then \(D_n(n^{-1-s},Z(s))=B_n(s)C_n(s)\). Consequently
\[
 P(1+s,Z(s))=\prod_{\mathfrak p}D_n(n^{-1-s},Z(s))^{-1}
   =\frac{\zeta_K(1+s)\zeta_K(s)}{\prod_{\mathfrak p} C_n(s)} .
\]
The prime product defining \(P\) starts in \(\Re s>1\), away from local poles. The quotient continues it meromorphically to \(\Re s>0\) for the indicated polynomial shift. Indeed, on any compact set there \(\Re s\ge\epsilon>0\), \(B_n\) is uniformly bounded away from zero and \(C_n-1=O(n^{-1-\epsilon})\). The shell estimate above gives normal convergence and a nonvanishing tail.

Fix a nontrivial Riemann zero \(\rho\). Only finitely many prime ideals can have \(C_n(\rho)=0\). Omit precisely that finite set \(E\) from the defining product. Its continuation becomes
\[
 P_E(1+s,Z(s))=\zeta_K(1+s)\zeta_K(s)
     \frac{\prod_{\mathfrak p\in E}B_n(s)}
          {\prod_{\mathfrak p\notin E} C_n(s)} .
\]
The extra quotient is holomorphic and nonzero near \(\rho\), as is \(\zeta_K(1+s)\). Thus \(P_E\) has exactly the zero order of \(\zeta_K\) there. The unmodified product may have a cancellation if \(E\) is nonempty. This construction permits a different finite omission at each target. The same argument works for any holomorphic shift on the half-plane for which no local factor vanishes identically. It supplies no restriction on the real part of a zero.

In particular take the constant shift \(Z=0\). There are no omissions and the product vanishes at \(1+\rho\). Every finite word at that shift has trace \(1+\prod_j n_j>0\). This refutes a general implication from a continued product zero to a finite trace zero at the same shift. The specific coupling \(Z=(2s-1)^2\) needs an additional argument.

### What the finite theorem can use

At \(\sigma=1\) the cleared denominator is \(d=nD_n(1/n,z)=n+1-A_n=-z\). [Lean proves](RHTraceLimit.lean#L23) that **any** finite word with zero trace at a shared shift \(z\) forces \(d>0\). For a one-step trace zero, \(A_n=0\) gives \(D_n=1+1/n\). In the reverse direction a local denominator zero gives \(z=0\) and hence positive trace for every word. This statement concerns the local evaluation at 1.

An exact finite representation would require \((2\rho-1)^2\) to be a root of a monic integer polynomial whose roots are all strictly negative. A weaker sufficient condition is [approximation by finite trace roots](RHTraceLimit.lean#L40). For every positive tolerance \(a\), require a genuine finite word with root parameter \(r\), shift \(z=(2r-1)^2\), and \(4N(s-r)<a\). The word can vary. An [exact root](RHTraceLimit.lean#L47) suffices. The definition uses the [compact measurement](NATIVE.md#recovering-distance-from-projective-measurements) and contains no critical-line test.

For every such \(r\), the [finite theorem](RHDoublePass.lean#L89) gives \(r+r^*=1\). Put \(x=s-r\). The [distance identity](RHLineBound.lean#L19)
\[
 4N(x)=(s+s^*-1)^2+N(x-x^*)
\]
shows why this works. If the first square were positive, using that square as the tolerance would be impossible. Hence [the limit satisfies](RHTraceLimit.lean#L59) \(s+s^*=1\). This is an implication about points already present in the recovered scalar axis. Neither completeness nor an analytic zeta function is a premise of the Lean result.

Externally, holomorphic approximants converging locally uniformly to a function with an isolated zero would have nearby zeros by [Rouché's theorem](https://www.math.univ-toulouse.fr/~thomas/course_notes/course_notes_adv_complex_analysis_v3.pdf#page=16). One would have to show that these zeros are admissible trace roots and justify their representation in the scalar system, or prove the corresponding closure argument in the external field. Finite reciprocal Euler products have no zeros wherever holomorphic. They cannot alone give such approximants near an isolated zero.

### How restrictive is approximation?

For the ordinary complex matrices, take the set of all nonempty finite words on the allowed prime norms, including repetitions. Its root parameters for the **shared** shift \(Z=(2s-1)^2\) have closure exactly
\[
 \left\{\tfrac12+it:\ \text{some allowed }n\text{ satisfies }
           \big|\,2|t|-\sqrt n\,\big|\le 1\right\}.
\]
Here the norm set consists of integers greater than one. This is a statement about the external polynomials.

Indeed, at a root let \(y=2|t|\). In the quarter-turn factorization write \(L=D+U\), with \(D=\operatorname{diag}(\sqrt{n_j})\) and \(U\) the unitary cyclic shift. Take a singular pair \(Lv=yu,\ L^*u=yv\), where \(y>0\). Then
\[
 \begin{aligned}
 \|v\|^2+\|u\|^2
 &=\|Dv-yu\|^2+\|Du-yv\|^2\\
 &=\sum_j(\sqrt{n_j}-y)^2(|v_j|^2+|u_j|^2)
       +2y\sum_j\sqrt{n_j}|v_j-u_j|^2 .
 \end{aligned}
\]
Some norm must meet the bound. The union of these closed intervals is locally finite. Conversely, for \(k\) repetitions of a single norm the two eigenvalues at a trace zero are \(\sqrt n\,e^{\pm i\theta}\), with \(\theta=(2j+1)\pi/(2k)\), \(0\le j<k\). The values \(y^2=n+1-2\sqrt n\cos\theta\) become dense in the entire corresponding interval of squared values.

Changing to the **local** substitution gives a different density calculation. At one fixed prime the repeated trace is \(n^{ks}+n^{k(1-s)}\). Its zeros are \(1/2+i(2j+1)\pi/(2k\log n)\) for integral \(j\) and positive \(k\). They are dense on the critical line itself. Thus asking that all nontrivial Riemann zeros be limits of these local parameters is already equivalent to RH. Neither density statement puts an arbitrary Riemann zero in the required set.

## Scope of verification

The two-pass proof through strict negativity, the shifted line condition, the normalized matrix equivalences and the first example are in Lean. The local splitting, two-order offsets, norm gap, positivity of the cleared denominator and closure of the critical-line implication under measured approximation also have Lean proofs. The complex determinant representation, quartic counterexample, formal series calculations and coupling test are separate mathematical arguments. [Exact checks](test_continuants.py) verify the doubled Gram determinants for both turns on 343 words, the local power identities through twelve repetitions for four norm choices, the cleared denominator, the shared correction, the distance identity and the coupled sign change. The proof of negativity for each individual word does not imply negativity of zeros after summing the polynomials, and the passage from a continued product zero to an admissible trace root or limit remains open.
