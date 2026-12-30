# Prime paths, cyclic traces and the symmetric core

The [Lean result from the datum](RHReturn.lean#L127) includes [the composite laws](RHComposite.lean#L23) on the same walk, for either orientation. This note separates three things the calculation compares. They are the image of a denominator, the succession of prime images used to reach it and the two coordinates transported along that succession.

## Which quantity enters the third step?

Write \(z=c+1=(2s-1)^2\) and \(A_n=z+n+1\). The [prime transfer](RHPrimePacket.lean#L23) uses unit amplitude and unit flux at the start. These initial data and the recurrence are a proposed spectral test. The kernel cells determine both multipliers. A proof that the datum uniquely selects this test is absent.

Let the current denominator be \(a\). Multiply the amplitude and flux by \(a\) to obtain \(U,H\). On an edge of prime norm \(n\), [the scaled update](RHPrimeOrder.lean#L35) is

\[
 H'=H+zU,\qquad U'=nU+H'.
\]

Define \(D=U-H\). Then \(D'=nU\) and \(U'=A_n U-D\). The transformation between the two coordinate systems is its own inverse.

\[
 S=\begin{pmatrix}1&0\\1&-1\end{pmatrix},\qquad
 S\begin{pmatrix}n+z&1\\z&1\end{pmatrix}S
 =M_n=\begin{pmatrix}A_n&-1\\n&0\end{pmatrix}.
\]

The initial pair in the new coordinates is \((1,0)\). The [finite-path proof](RHChain.lean#L30) carries each actual cell step into this recursion. Its addition-only formulation is \(D+H=U\), \(U'+D=A_n U\), \(D'=nU\). Thus \(D_1=n\), \(D_2=mA_n\) and \(D_3=kU_{n,m}\). The product \(nm\) appears in the determinant of the first two matrices. The multiplier of \(A_n\) in the third update is exactly \(m\).

For norms \(n_1,\ldots,n_d\) the [local identity](RHContinuant.lean#L34) gives the continuant recursion
\[
 U_0=1,\quad U_1=A_{n_1},\quad
 U_j=A_{n_j}U_{j-1}-n_{j-1}U_{j-2}\quad (j\ge2).
\]
Expansion of the last row gives the same recursion for the tridiagonal determinant with diagonal \(A_{n_1},\ldots,A_{n_d}\), upper diagonal \(n_1,\ldots,n_{d-1}\) and lower diagonal all ones. This identifies the determinant, including its signs. The separate [radial prefix](RHRadial.lean) has different initial data and weights.

## What is common to the two orders?

For \(p,q\) of norms \(n,m\), the [two-step formula](RHCubeFormula.lean#L44) and [comparison](RHDiamond.lean#L20) give
\[
 U_{n,m}=A_nA_m-n=T_2+m,\qquad
 T_2=(n+z)(m+z)+2z+1.
\]
Consequently \(U_{n,m}-U_{m,n}=m-n\). The [equivalence for actual paths](RHDiamond.lean#L71) includes repeated factors. At \(z=0\) the [trace](RHDiamond.lean#L62) is \(nm+1\). The [two-sample proof](RHTraceReturn.lean#L62) recovers the unordered pair of norms from this value and any one nonzero shift. If the product is given, [one nonzero shift suffices](RHTraceReturn.lean#L31).

At \(z=-1\) [the gap belongs to the second prime](RHDiamond.lean#L39),
\[
 U_{n,m}(-1)=nm-n=n(m-1).
\]
The reverse order gives \(m(n-1)\). In this convention \(z=-1\) means \(c=-2\), with ordinary complex parameters \(s=(1\pm i)/2\). The Casimir origin \(c=0\) gives \(z=1\) at \(s=0,1\). At the midpoint \(s=1/2\) one has \(z=0,c=-1\).

The [independent-shift calculation](LOOPS.md#one-global-parameter-and-two-local-shifts) keeps the same offsets when each edge takes its own scalar. It also shows exactly how the mixed trace differs from multiplying corresponding roots.

## The six paths to a three-factor product

For \(p,q,r\) of norms \(n,m,k\) write \(P_3=A_n A_m A_k\). For the path \(1,p,pq,pqr\), the [three-step proof](RHCubeFormula.lean#L65) gives
\[
 U_{n,m,k}=A_k U_{n,m}-mA_n=P_3-nA_k-mA_n.
\]
Define \(T_3=P_3-nA_k-mA_n-kA_m\). [Rotation and reversal](RHTripleReading.lean#L62) preserve this scalar. The [cube theorem](RHTripleReading.lean#L100) constructs one endpoint and a common \(T_3\) for all six orders. Every realization of each order has the indicated scaled amplitude.

| Intermediate marks | Ordered norms | Scaled amplitude |
|---|---|---|
| \(p,pq\) | \(n,m,k\) | \(T_3+k A_m\) |
| \(q,qp\) | \(m,n,k\) | \(T_3+k A_n\) |
| \(p,pr\) | \(n,k,m\) | \(T_3+m A_k\) |
| \(r,rp\) | \(k,n,m\) | \(T_3+m A_n\) |
| \(q,qr\) | \(m,k,n\) | \(T_3+n A_k\) |
| \(r,rq\) | \(k,m,n\) | \(T_3+n A_m\) |

Write \(e_1=n+m+k\), \(e_2=nm+mk+kn\), \(e_3=nmk\). Expansion yields
\[
 T_3=z^3+(e_1+3)z^2+(e_1+e_2+3)z+e_3+1.
\]
The coefficients therefore recover the polynomial \((x-n)(x-m)(x-k)\). The coefficient of \(z\) in the remainder \(kA_m\) gives the last norm. Subtracting it from the constant coefficient leaves \(km\), which recovers the middle norm since \(k\ne0\).

Swapping the first two steps changes the amplitude by \(k(m-n)\). Swapping the last two changes it by \((k-m)(z+1)\). At \(z=-1\) the last two orders agree for fixed first prime, with value \(n(mk-m-k)\). At \(z=0\) the trace is \(nmk+1\).

The three cyclic rotations already give \(2T_3+P_3\) on summing the amplitudes. The reversed cycle gives the same sum. This proves \(\sum_{\sigma\in S_3}U_\sigma=4T_3+2P_3\) for labelled permutations. Coincident paths are still counted with their permutation multiplicity. A single order also recovers the trace without division by subtracting \(kA_m\).

## Why the correction has this form

Here is a matrix deduction for any length. Let \(B=M_{n_d}\cdots M_{n_1}\), \(T_d=\operatorname{tr}B\). The first column of \(B\) is the state from \((1,0)\), so \(B_{11}=U_{n_1,\ldots,n_d}\). The second column starts with \(M_{n_1}(0,1)^{\mathsf T}=(-1,0)^{\mathsf T}\). The last row of \(M_{n_d}\) is \((n_d,0)\). Hence, for \(d\ge2\),
\[
 \boxed{T_d=U_{n_1,\ldots,n_d}-n_d U_{n_2,\ldots,n_{d-1}}}.
\]
The empty interior gives \(1\). This explains both the two-step constant and the three-step linear correction directly.

The product determinant is \(\prod_j n_j\) for all shifts. At \(z=0\), \((1,-1)M_n=(1,-1)\), so \(1\) is an eigenvalue of every product and \(T_d(0)=1+\prod_j n_j\). In the flux coordinates this follows immediately from upper triangularity.

Full permutation symmetry of the trace ends at length three in general. In the flux coordinates the difference of the two middle products in a four-step word is
\[
 F_c F_b-F_b F_c=(c-b)\begin{pmatrix}0&1\\-z&0\end{pmatrix},\qquad
 F_x=\begin{pmatrix}x+z&1\\z&1\end{pmatrix}.
\]
Multiplying by \(F_d\) on the left and \(F_a\) on the right, then taking the trace, gives
\[
 T_{a,b,c,d}-T_{a,c,b,d}=z(c-b)(d-a).
\]
For \(2,5,9,13\) this difference is \(44z\). Here \(a,b,c,d\) denote norms. The determinant and the trace at zero retain their order independence.

## What all path orders can agree on

The [two-column construction](RHColumns.lean#L64) follows exactly the packet's cell readings. It starts the two columns in flux coordinates at \((1,1)\) and \((0,1)\). Their determinant is \(UG-VH\), and the diagonal trace in companion coordinates is \(U-V+G\). The [determinant proof](RHColumns.lean#L87) identifies the oriented area with the endpoint norm. The second column [resets to the unit pair](RHInterior.lean#L20) at the first reading. Its amplitude just before the last reading computes precisely the [interior correction](RHInterior.lean#L77). This also identifies the [old cube reading](RHCubeDiagonal.lean#L20) with the trace on those three edges.

For two primes of distinct norms \(n,m\), use the orders \(p,p,q,q\) and \(p,q,p,q\). Their images and even their final representatives coincide. The [four-step difference](RHFourSwap.lean#L22) becomes \(z(m-n)^2\). The [witness](RHTraceSwap.lean#L54) obtains these primes from the recovered arithmetic. At zero shift the trace is [one plus the endpoint norm](RHTraceZero.lean#L37), including for [different names of the same image](RHTraceZero.lean#L53). This proves
\[
 \boxed{\text{all traces at each endpoint agree}\ \Longleftrightarrow\
 z=0\ \Longleftrightarrow\ s+s=1}
\]
for the [shifted Casimir](RHMidpoint.lean#L33). The quantifier covers **all** endpoints. Some individual words, including powers of a single prime, give no obstruction at any shift.

This selects the midpoint of the unit. The critical line has the weaker condition \(s+s^*=1\). A [finite packet root](RHMidpoint.lean#L57) is nonreal and cannot have universal agreement of these traces. Thus extracting a single scalar for each image while retaining other parameters requires some additional operation on the path data.

## A characterization of the symmetric polynomial

Write \(w=1+z\). Reserve \(C_d\) for the proposed symmetric core and \(\tau_\sigma\) for a trace in an individual order. For nonempty words the polynomial is
\[
 C_d=w^d+e_d+z\sum_{k=1}^{d-1}e_k w^{d-1-k}.
\]

**Claim.** In the polynomial variables \(z,n_1,\ldots,n_d\), with the occurrences still labelled, \(C_d\) is the least coefficientwise upper bound of all the ordered traces. This compares integer coefficients before specializing the variables. A different order may realize the maximum for each monomial.

To see it, split each companion matrix into two rank-one terms
\[
 M_n=B_0+n B_1,\quad
 B_0=\binom10(w,-1),\qquad B_1=\binom11(1,0).
\]
For a subset \(S\) of labelled occurrences, take \(B_1\) at its members and \(B_0\) elsewhere. The trace of this product is the coefficient of \(n_S=\prod_{i\in S}n_i\). Cyclic contraction of the rows and columns gives the following factors in traversal order.

| Transition | \(0\to0\) | \(1\to0\) | \(0\to1\) | \(1\to1\) |
|---|---:|---:|---:|---:|
| Factor | \(w\) | \(z\) | \(1\) | \(1\) |

With \(k=|S|\) and \(r\) the number of transitions from selected to unselected, this gives
\[
 [n_S]\tau_\sigma=z^r w^{d-k-r}.
\]
The pure terms have coefficients \(w^d\) and \(1\). For a mixed subset, \(r\) counts its contiguous runs around the circle. Grouping the selected occurrences together achieves \(r=1\). Increasing the count from \(r\) to \(r+1\) subtracts \(z^r w^{d-k-r-1}\), whose coefficients in \(z\) are nonnegative. Hence the largest possible coefficient polynomial is \(z w^{d-k-1}\), attained precisely by a single run. Summing these maxima gives \(C_d\). Every upper bound must dominate each maximum, proving minimality.

Through degree three every mixed subset is contiguous. At four steps the two opposite pairs have two runs, giving
\[
 \tau_{a,b,c,d}=C_4-z(ac+bd),\qquad
 \overline{\tau}_4=C_4-\tfrac13 z e_2.
\]
For the repeated norms \(2,2,5,5\), the two orders \(2,2,5,5\) and \(2,5,2,5\) lose \(20z\) and \(29z\). Their difference is \(9z\). After specializing the norms even the larger trace falls short of the specialized core coefficientwise. The labelled maximum has to be taken first. This characterization uses the chosen polynomial basis and coefficient order. Whether the datum selects that operation remains open.

### Comparison with permutation averaging

In the open tridiagonal determinant, every nonidentity permutation that contributes is a product of disjoint adjacent transpositions. An edge at position \(j\) contributes \(-n_j\) and an unmatched vertex contributes \(w+n_i\). There are \(\binom{d-r}{r}\) ways to place \(r\) disjoint edges, by compressing each chosen pair to one slot. Closing the trace adds the wraparound edge. For \(r\ge1\) it contributes \(\binom{d-r-1}{r-1}\) additional placements by the interior correction. The total is \(\frac{d}{d-r}\binom{d-r}{r}\). At \(d=2\) the two directed edge choices contribute separately.

For each matching, choose \(k-r\) more norm factors from the \(d-2r\) untouched slots. Averaging the resulting squarefree monomial over labelled orders gives \(e_k/\binom dk\). Thus the common summand for the open average is
\[
 (-1)^r \frac{\binom{k}{r}\binom{d-k}{r}}{\binom{d}{r}}
 e_k w^{d-r-k},\qquad 0\le k\le d,\quad 0\le r\le\min(k,d-k).
\]
Multiplying each summand by \(d/(d-r)\) gives the cyclic average. Both weights in the proposed calculation follow. Uniformly averaging distinct unlabelled necklaces can change those weights when repeated factors have different rotational stabilizers.

At three steps the corrected split formula is
\[
 2C_3=\sum_i A_{n_i} C_2(n_j,n_k)-P_3,
 \qquad \{i,j,k\}=\{1,2,3\}.
\]
Indeed the sum is \(3P_3-2(e_1w+e_2)\). Subtracting \(2P_3\) gives twice the intended correction. The unsymmetrized boundary formula already recovers the trace with no division.

## Computing the core without division

Let \(P=\prod_i(w+n_i)\), \(N=\prod_i n_i\), \(W=w^d\). The Lean files write \(t\) for \(w\). The variable \(H\) in this section is an auxiliary polynomial, independent of the earlier flux. Start \((P,H,V,W)=(1,0,0,1)\). The [commuting update](RHCorePath.lean#L21) is
\[
 (P,H,V,W)\mapsto\big((w+n)P,\ P+nH,\ W,\ wW\big),\qquad C=P-H+V.
\]
The two successive updates of \(H\) give \((w+n+m)P+mnH\) in either order. [Local interchange](RHChannels.lean#L61) and [moving an arbitrary prime occurrence to the end](RHCommutePaths.lean#L82) prove [global uniqueness](RHCorePath.lean#L58) under association. The [cell definition](RHCoreReading.lean#L21) supplies neither primes nor a factorization. The [equivalence](RHCoreReading.lean#L26) converts in both directions between its readings and the arithmetic path. The [existence and uniqueness theorem](RHCoreReading.lean#L41) gives one value on each nonzero image, even for repeated factors and \(w=0\).

Induction gives \(P=N+wH\). For nonempty words \(V=w^{d-1}\), so [the three channels](RHCoreReading.lean#L83) satisfy
\[
 \boxed{wC=zP+W+N}.
\]
The empty state has \(C=1\) and \(V=0\), and requires separate treatment. On one prime [the value is \(w+n\)](RHCoreReading.lean#L92). For any prime divisor of norm \(n\) at degree \(d\ge2\), [the recurrence](RHCoreReading.lean#L112) reads
\[
 C(\mathfrak a)=(w+n)C(\mathfrak a/\mathfrak p)
        -n w^{d-2}-N(\mathfrak a/\mathfrak p).
\]
The prefix and the whole may have been computed in unrelated orders. At \(z=0\) the [core](RHCoreZero.lean#L18) and the trace both equal \(1+N\) on nonunits. At \(z=-1\) the boxed identity alone reduces to \(0=0\). The division-free update still gives \(C_1=n\) and \(C_d=e_d-e_{d-1}\) for \(d\ge2\). These formulas use \(z=c+1\), so the latter evaluation has \(c=-2\).

The \(w\)-coefficients of \(C_d\) after its leading one are \(e_1,e_2-e_1,\ldots,e_d-e_{d-1}\) for \(d\ge2\). Their successive partial sums recover all elementary symmetric functions. Thus the polynomial determines the multiset of norms. Equal norms can still conceal distinct prime images.

## Counting composites and counting paths

The [arithmetic correspondence](RHEuler.lean#L107) identifies finite assignments of prime multiplicities with nonzero denominator images up to units. Each image contributes one index. Distinct orders of the same factors give the same index. For multiplicities \(d_1,\ldots,d_r\) summing to \(d\), the number of ordered words of classes is \(d!/\prod_j d_j!\), obtained by choosing the positions of each class. An ordinary commutative Euler expansion also counts each assignment once. An unrestricted sum over words instead counts orderings. The formal logarithm of an Euler product separates prime powers and does not enumerate mixed words.

For the ordinary Gaussian integers, let \(\pi=2+i\). The three principal ideals of norm 25 have generators \(\pi^2,\pi\bar\pi,\bar\pi^2\) up to units and respectively one, two and one ordered factorizations into prime classes. Their norm sequences coincide. At norm 65, choosing a conjugate above each of 5 and 13 gives four principal ideals, all sharing the same unordered norm pair. These are different principal ideals within a single ideal class. The [class and norm results](NATIVE.md#from-independently-chosen-counts-back-to-one-image) distinguish these levels without assuming a classification by congruence classes.

## What divisor inversion contributes

Cutting a **single word** and alternating the products of the block continuants gives \(-n_1\) at length two and zero at every length at least three. Indeed, a fixed matching survives a cut precisely when the cut set avoids its edges. The alternating sum over all such sets vanishes unless the matching covers every edge of the path, which is impossible once two edges touch.

For the **divisor poset**, let \(F=P,W,N\) in turn. Its Euler product and reciprocal, with independent formal variables \(X_{\mathfrak p}\) for distinct prime images, are
\[
 E_F=\prod_{\mathfrak p}(1-F(\mathfrak p)X_{\mathfrak p})^{-1},\qquad
 E_F^{-1}=\prod_{\mathfrak p}(1-F(\mathfrak p)X_{\mathfrak p}).
\]
Take the coefficient of any nonconstant monomial in \(E_F^{-1}E_F=1\). It gives
\[
 F(\mathfrak a)=-\sum_{1\ne\mathfrak d\mid\mathfrak a}
 \mu(\mathfrak d)F(\mathfrak d)F(\mathfrak a/\mathfrak d).
\]
Every nonzero summand before its sign has the same value \(F(\mathfrak a)\). If the support has size \(s\), the sum of the signs is \(1-(1-1)^s=1\). This proves the multiplicity once a multiplicative function is given. It cannot by itself identify which function to use.

The missing boundary term for a nonempty block \(a\) and a possibly empty quotient \(b\) can be obtained without choosing a last prime. Write \(H_a\) for the auxiliary coordinate above. Iterating its update gives \(H_{ab}=H_aP_b+N_aH_b\), by induction on the length of \(b\). Also \(V_{ab}=V_aW_b\). Therefore a division-free split is
\[
 \boxed{C_{ab}=P_aP_b-H_aP_b-N_aH_b+V_aW_b.}
\]
It works even for \(b=1\). Each squarefree divisor can now supply this entire expression in the alternating sum. The resulting sum has multiplicity one. The simpler one-prime recurrence already computes the same value without enumerating subsets.

Writing \(E_C=\sum_{\mathfrak a} C(\mathfrak a) X^{\mathfrak a}\) with \(X^{\mathfrak a}=\prod_{\mathfrak p} X_{\mathfrak p}^{v_{\mathfrak p}(\mathfrak a)}\) and \(C(1)=1\) gives
\[
 \boxed{w E_C=z E_P+E_W+E_N-1.}
\]
The final minus one corrects the constant coefficient. At \(w=0\) one can compute coefficients directly by the recurrence. The expression is a linear combination of products after multiplication by \(w\). In general \(C\) itself fails multiplicativity already on two distinct primes, where \(C_2=A_nA_m-n-m\). All products here are formal. No convergence or zero correspondence is being used.

[Zeros of the closed transfer](LOOPS.md) proves strict negativity for each ordered trace, explains why the core loses it already at norm two, and compares the two Euler constructions.

## Verification boundary

The linked Lean statements cover [the trace calculation](RHTraceLaws.lean#L29), [the commuting recurrence and its unique image reading](RHSymmetric.lean#L21), and the earlier [finite arithmetic correspondence](RHEuler.lean#L107). The rank-one coefficient argument, the polynomial recovery argument, block splitting and formal Euler identities above are mathematical derivations outside Lean. [Exact polynomial tests](test_continuants.py) check all labelled subsets through length nine, core identities through length eight on four norm choices, and squarefree splits for four labels with exponents zero through three. No proof yet forces the choice of the symmetric polynomial from the datum or relates a zero of an analytic zeta function to a finite packet root.
