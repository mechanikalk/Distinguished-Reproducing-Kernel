# When do all orders of one multiset agree?

Fix the prime restrictions and vary their order. Require **one value of the shift** to give the same trace for every permutation. This is an external matrix calculation using the [scaled step](../RHPrimeOrder.lean#L20) and [trace convention](../DIAMOND.md#why-the-correction-has-this-form). The classification below has no Lean proof here. It concerns equality of traces, which can hold even when their common value is nonzero.

Take a word $W=n_1\ldots n_m$ of integer norms $n_j\ge2$, allowing repetitions. For $z\in\mathbb C$ put

$$
F_n=\begin{pmatrix}z+n&1\\ z&1\end{pmatrix},\qquad
P(W)=F_{n_m}\cdots F_{n_1},\qquad
T(W)=\operatorname{tr}P(W),\qquad
\binom{U(W)}{H(W)}=P(W)\binom11.
$$

The empty product is the identity. Distinct Gaussian primes may supply the same norm. Multiplicities here count occurrences of the **norm**.

## Classification

| Multiset of norms | Shifts giving agreement of all orders |
|---|---|
| At most three steps | Every $z$ |
| $m\ge4$ and at least $m-1$ copies of one norm | Every $z$ |
| Odd $m\ge5$ and exactly $m-2$ copies of some $x$, with the other two entries different from $x$ | $0$ and $-1-x$ |
| All remaining multisets | $0$ only |

For example, three copies of $2$ together with $5$ and $9$ give the extra shift $-3$. In the convention $z=(2s-1)^2$, any such extra shift gives $s=(1\pm i\sqrt{1+x})/2$. **Adding any single restriction breaks this extra agreement** when we permute the enlarged multiset. The new length is even and no norm occupies all but one position. Adding two further copies of $x$ to the original multiset restores agreement. Extending just two selected paths by a common suffix asks a different question.

## Proof

At $z=0$ all factors are upper triangular, so $T(W)=1+\prod_j n_j$. Assume henceforth that $z\ne0$. Cyclic rotation preserves the trace. With $D=\operatorname{diag}(z,1)$, each $F_n$ satisfies $F_n^tD=DF_n$. Thus $P(W^{\rm rev})=D^{-1}P(W)^tD$ and reversal also preserves the trace. These operations exhaust all orders through length three. Rotation alone suffices when there is at most one exceptional entry.

### Two exceptional entries

Let $m\ge4$ and write the word cyclically as $y\,x^u\,r\,x^v$ with $u+v=m-2$, where $y,r\ne x$ may equal each other. Write $F=F_x$, $e=(1,0)^t$, $E=ee^t$ and $A_j=(F^j)_{11}$. Expand $F_y=F+(y-x)E$ and $F_r=F+(r-x)E$. The terms with zero or one $E$ are independent of the order by cyclicity. The remaining term is

$$
(y-x)(r-x)\operatorname{tr}(EF^u EF^v)=(y-x)(r-x)A_u A_v.
$$

By exchanging the two gaps we may take $u\le v$. For $v\ge u+2$,

$$
A_u A_v-A_{u+1}A_{v-1}
=\det\left(\begin{pmatrix}e^t\\ e^t F^{v-u-1}\end{pmatrix}
 F^u\begin{pmatrix} e&Fe\end{pmatrix}\right)
=x^u z(F^{v-u-1})_{12}.
$$

For even $m$, choose $v-u=2$. The last entry is $F_{12}=1$, so the traces differ. For odd $m$, choose $v-u=3$. Agreement forces $(F^2)_{12}=z+x+1=0$. Conversely, at this shift $F^2=-xI$. Every relevant $v-u-1$ is even, so all displayed differences vanish. Moving one copy of $x$ at a time from the longer gap to the shorter one connects every split to the balanced split.

### Four places and a common tail

All remaining multisets have maximum multiplicity at most $m-3$. We use the adjacent swap

$$
T(abcdL)-T(acbdL)
=z(c-b)\big[d\,U(L^{\rm rev})-a\,U(L)\big].
$$

Indeed $F_cF_b-F_bF_c=(c-b)J$ with $J=\left(\begin{smallmatrix}0&1\\-z&0\end{smallmatrix}\right)$. If $P(L)=\left(\begin{smallmatrix}X&Y\\Z&V\end{smallmatrix}\right)$ then $\operatorname{tr}(F_a P(L)F_dJ)=d(zX+Z)-az(X+Y)$, which gives the identity by reversal.

Whenever the four places admit $a\ne d$ and $b\ne c$, apply the identity both as written and with $a,d$ exchanged. Agreement of all orders requires $dU(L^{\rm rev})=aU(L)$ and $aU(L^{\rm rev})=dU(L)$. Since $a^2\ne d^2$, both amplitudes vanish. At length four this contradicts $U(\varnothing)=1$.

For $m\ge5$ with at least three distinct norms, reserve five occurrences with no norm used more than twice. This is possible by taking five distinct norms, four distinct norms and a repeat, or three distinct norms and repeats of two of them. In the three-norm case the multiplicity bound ensures that at least two norms repeat.

Put all unreserved entries in a fixed order $W$. Pick either of two distinct reserved norms $x,y$ as the last entry of $L$, after $W$. Sort the other four reserved entries and pair the first with the third and the second with the fourth. Each pair has different norms since none occurs more than twice. Consequently $U(Wx)=U(Wy)=0$. Subtracting the two equations $U(Wn)=(z+n)U(W)+H(W)$ forces $U(W)=H(W)=0$. This is impossible because $\det F_n=n\ne0$ and the starting vector is nonzero.

### Two norms with at least three copies each

Only this case remains. Take two copies of each norm $x,y$ for the four places. We can arrange the tail as $Wxy$ or $Wyx$, so $U(Wxy)=U(Wyx)=0$. Their difference is $(y-x)H(W)$ by the same matrix commutator. Hence $H(W)=0$ and $U(W)\ne0$. The first order now gives

$$
0=U(Wxy)/U(W)=(z+x)(z+y)+z.
$$

But $H(W)$ is an integer polynomial in $z$ with constant term $1$, by the update $H(Wn)=zU(W)+H(W)$. If the displayed monic quadratic is irreducible over the rationals, it must divide this polynomial. Monic division gives an integer quotient, impossible since the quadratic has constant term $xy>1$. If it factors over the rationals, its roots are integers. An integer root of $H(W)$ must be $1$ or $-1$. The quadratic is positive at $1$ and at $-1$ its value is $(x-1)(y-1)-1>0$ for distinct integers $x,y\ge2$. This exhausts the multiplicity patterns.
