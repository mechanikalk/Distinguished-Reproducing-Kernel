# Can we keep the comparison odd while splitting a restriction?

**Yes.** Compare two paths with seven restrictions. Replace two occurrences of one mark by its factors, in opposite orders. The new comparison still has odd length and the same Gaussian endpoint. At the mark's own extra shift, every proper splitting breaks the original agreement.

This is an **external matrix argument**. It gives a conditional test for irreducibility. Requiring agreement to persist when we change how a mark is split is an additional choice. The [datum](../polarization/RHPolarSelection.lean#L46) has yet to select this comparison.

## A local reading and an immediate step

Fix a nonzero Gaussian nonunit $q$ of norm $N=q\bar q$. The [local probe](../prime-selection/RHProbeSelection.lean#L35) can read a composite mark. The [one-step root](../RHPrimeRoot.lean#L37) uses its norm and reciprocal. Neither operation needs irreducibility. We keep the same mark, the same unit and the same shift

$$
z=-(N+1)
$$

throughout the comparison. The [scaled update](../RHPrimeOrder.lean#L20) at a factor of norm $n$ and the resulting product in chronological order are

$$
F_n=\begin{pmatrix}z+n&1\\z&1\end{pmatrix},\qquad
P(C)=F_{n_k}\cdots F_{n_1},\qquad
\binom{U(C)}{H(C)}=P(C)\binom11
$$

for $C=(n_1,\ldots,n_k)$. The empty product is the identity.

The [original walk](../prime-selection/RHProbeWalk.lean#L25) requires a Gaussian prime at each edge. In the alternative geometric description, [a cover](../RHDepth.lean#L46) has no strictly intermediate image and yields a prime multiplier under the stated hypotheses. Here we are comparing local readings of arbitrary nonunit factors before imposing that condition. In particular a composite mark read in one slot does **not** describe one original walk edge.

## The seven-step comparison

Use the [adjacent swap](../trace-agreement/ALL-ORDERS.md#four-places-and-a-common-tail) between $(a,b,c,d,W)$ and $(a,c,b,d,W)$ with $b\ne c$, $a\ne d$. For example take $(2,5,9,13)$ or just $(2,2,5,5)$. Write $W^R$ for the reversed tail. The difference of traces is

$$
D(W)=z(c-b)\big[d\,U(W^R)-a\,U(W)\big].
$$

For palindromic $W$ this is $z(c-b)(d-a)U(W)$. At our fixed shift, $F_N^2=-NI$ and $U((N))=0$. Every odd run of $N$ therefore gives agreement. In particular $D((N,N,N))=0$.

Suppose $q=q_1\cdots q_k$ with $k\ge2$ and each $q_j$ a nonunit. Let $n_j=q_j\bar q_j$, so $n_j\ge2$ and $\prod_j n_j=N$. Use the same factorization for both paths. Replace the first $q$ by its factors, leave the middle $q$ intact, and replace the final $q$ by the same factors in reverse order.

$$
(q,q,q)\quad\longrightarrow\quad
(q_1,\ldots,q_k,\;q,\;q_k,\ldots,q_1).
$$

The product is still $q^3$ since Gaussian multiplication commutes. Both paths now have $5+2k$ steps. Their tail of norms $W=(C,N,C^R)$ is palindromic. We will prove $U(W)>0$, so $D(W)\ne0$.

For example $2=(1+i)(1-i)$ has $N=4$, $z=-5$ and $C=(2,2)$. The seven-step tail $(4,4,4)$ gives amplitude zero. The nine-step comparison uses $(2,2,4,2,2)$ and gives amplitude $24$. With the original four norms the gap becomes $44(-5)\cdot24=-5280$.

## Why every proper splitting works

Write $U_j$ for the amplitude after the first $j$ factors of $C$. The [continuant recurrence](../RHContinuant.lean#L34) at the fixed shift becomes

$$
U_0=1,\qquad U_1=n_1-N,\qquad
U_j=(n_j-N)U_{j-1}-n_{j-1}U_{j-2}.
$$

For each prefix put $B_j=\prod_{i=1}^j(N-n_i)$ and $w_j=(-1)^jU_j/B_j$. Each $n_i\le N/2$, hence $B_j>0$. The recurrence gives

$$
w_0=w_1=1,\qquad
w_j=w_{j-1}-\delta_j w_{j-2},\qquad
\delta_j=\frac{n_{j-1}}{(N-n_j)(N-n_{j-1})}\le\frac2N .
$$

For $1\le j\le k$ induction gives $1\ge w_j\ge1-2(j-1)/N\ge1/2$. Indeed $N\ge2^k\ge4(k-1)$ for $k\ge2$, and each step subtracts a nonnegative quantity of at most $2/N$. The very same proof applies to any ordering, keeping the original $N$ in every factor. Consequently every prefix amplitude has strict sign $(-1)^j$.

Let $C^-$ be $C$ with the last occurrence removed. Write $(u,h)=(U(C),H(C))$. The last update gives $h-u=-n_kU(C^-)$. The center step sends $(u,h)$ to $(h-u,h-u-Nu)$. The first row of $P(C^R)$ sums to $U(C^R)$ and its second entry is $U((C^-)^R)$ because $F_{n_k}(0,1)^t=(1,1)^t$. Thus

$$
U(C,N,C^R)
=-n_k U(C^-)U(C^R)-N U((C^-)^R)U(C)>0.
$$

Both products on the right have factors of opposite signs. This proves the strict inequality for every proper decomposition, including one all the way down to primes.

**Conditional conclusion.** If the chosen swap must remain tied under every such paired refinement at the fixed one-step root, $q$ must be irreducible. Conversely an irreducible $q$ gives the original odd ties and has no proper splitting into nonunits. The converse uses the absence of a refinement. The forward implication exhibits a concrete failure for every available refinement. Ordinary repetition of $q$ alone never compares the two encodings of $q^3$.

## Five and nine steps suffice

We can also let the test determine the shift. Keep the four base norms fixed with $b\ne c$ and $a\ne d$. For any nonzero Gaussian nonunit $q$ the following two statements are equivalent.

1. $q$ is irreducible.
2. There exists a **single nonzero** $z$ at which the five-step comparison with tail $(N)$ agrees and the nine-step comparison with tail $(A,B,N,B,A)$ agrees for every proper split $q=rs$ into two nonunits, where $A=r\bar r$ and $B=s\bar s$.

The five-step gap is $z(c-b)(d-a)(z+N+1)$, forcing $z=-(N+1)$. The seven-step tie follows automatically. For the nine-step test the strict signs already follow from

$$
(N-A)(N-B)=N(A-1)(B-1)\ge N>\max(A,B).
$$

Indeed $U((A,B))=(N-A)(N-B)-A>0$ and the reverse amplitude is positive too, while $U((A))=A-N<0$. The paired formula gives a strictly positive amplitude, excluding every proper split. If $z=0$ is allowed, it always works and the test loses its ability to distinguish irreducibility.

## Two useful checks on the scope

**Changing just one slot.** For the five-step comparison, replacing its only $q$ by $C$ changes the length to $4+k$, even when $k$ is even. For the original choice $(a,d)=(2,13)$ the same bound gives

$$
(-1)^k\big[13U(C^R)-2U(C)\big]\ \ge\ (13/2-2) B_k>0.
$$

Thus even a full prime refinement breaks the five-step tie. The paired construction above keeps the total length odd for every $k$ and needs only $a\ne d$.

**Testing just the trace of the mark.** A two-factor split with norms $A,B\ge2$ at $z=-(AB+1)$ gives $\operatorname{tr}(F_BF_A)=(AB+1)(AB-A-B)$. This vanishes exactly when $(A-1)(B-1)=1$, or $A=B=2$. In that exceptional case $F_4$ and $F_2^2$ have equal trace zero and determinant four. Their squares both equal $-4I$, so all powers have identical traces. Yet their actions on the two columns differ, which is why the nine-step comparison above separates them.
