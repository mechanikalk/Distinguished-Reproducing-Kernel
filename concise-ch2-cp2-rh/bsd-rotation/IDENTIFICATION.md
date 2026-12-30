# What can the coefficients tell us about rational directions?

Fix a positive integer $d$ and use $E_d\colon Y^2=X^3+d^3$. At a prime $p\nmid6d$, read the coefficient $a_p(d)$ given by the local count. Choose primes admitting a nontrivial cube root of one. In ordinary coordinates these are the primes $p\equiv1\bmod 3$, by cyclicity of the units of a finite field.

For each positive divisor $g$ of $3d^2$, ask whether
$$
3\mid 1+p-a_p(d) \qquad\text{and}\qquad 3\mid 1+p-a_p(dg)
$$
have the same truth value. The prime is retained for both curves since $p\nmid 6dg$. Call agreement a zero bit and disagreement a one bit. [The Lean comparison](BTLocal.lean) says that the bit is zero precisely when $g$ is a square modulo $p$. It also proves the product rule for these bits, and the [return theorem](BTPoints.lean) relates changes to rational generation.

Here we give an **ordinary interpretation outside Lean**. We show that a finite list of such comparisons distinguishes all rational classes relevant to the rank. We need the rational points to specify which divisors actually occur. We use the coefficients of auxiliary members $E_{dg}$ as well as $E_d$.

## The coefficient actually changes sign

Let $\chi$ be the quadratic character with $\chi(0)=0$. Count the ordinates above each abscissa and substitute $x=gt$. This gives
$$
a_p(dg)=-\sum_{x\bmod p}\chi(x^3+d^3g^3)
       =\chi(g)a_p(d).
$$
At the selected primes [bt_live](BTLive.lean) excludes zero. In fact $1+p-a_p(d)$ is zero or one modulo three and $1+p$ is two modulo three. Thus disagreement detects exactly a sign reversal. At other retained primes cubing permutes all residues, so the character sum is zero. The distinction between the two types of primes is essential.

For the same reason, **all prime coefficients for this family are fixed by the unit member, the omitted indices, and these bits**. Before restricting to divisors represented by points, take $g=d$ at every selected prime. Use $a_p(d)=\chi(d)a_p(1)$ for retained indices. The [prime updates](../bsd-twists/BYCounts.lean) then determine the sequence. This sign interpretation uses the ordinary character sum. The internal comparison uses only remainders and equality of the two answers.

## Which divisors occur?

Use the [two cubic equations and paired rank calculation](../bsd-reversal/IDENTIFICATION.md#count-the-different-answers-to-a-return-question). Write $J=3d^2$.

* On the first cubic use the live distance $R=X+d$. [bt_original](BTOriginal.lean) gives a divisor $g$ of $J$ with $R=g b^2$ for a nonzero rational $b$. Exchange with the partner $J/R$ multiplies its square class by three. Use only primes at which $3\mid 1+p-a_p(3)$. This precisely removes the effect of that exchange.
* On the companion the two live positions have product $-J$. Use the positive position, whichever one it is. [bt_companion](BTCompanion.lean) gives $g\mid J$ for that position in the same way. Exchange multiplies the rational class by $-3$. Each pair of classes has exactly one positive member, so keep **all** the selected primes here.

Include the zero vector on each side for infinity and the anchor. [BTLine](BTLine.lean) proves that a different representation of the same position gives the same bit, on either cubic. On the original cubic it also proves that, when all three distances are nonzero, the bit at the third intersection is the sum of the first two modulo two. The next calculation proves that no other distinctions are lost.

## Choose indices from the rotation itself

We can read all the required bits using one **coefficient index** per distinct prime factor of $3d$. The indices can be composite. This construction uses the same expression $h^2+h+1$ as [bt_supply](BTSupply.lean). The argument in this section takes place outside Lean.

Let $S$ be the distinct prime factors of $3d$. For any $N=h^2+h+1>1$ coprime to $6d$, every prime $p\mid N$ has $h^3=1$ and $h\ne1$ modulo $p$. The latter follows because $p\ne3$. Thus $a_p(d)\ne0$. In fact $|a_p(d)|<p$ since the column $x=-d$ has one hit and every other column has at most two. The [prime-power rule](../bsd-product/BXRule.lean) gives
$$
a_{p^j}(d)\equiv a_p(d)^j\pmod p,\qquad
a_{p^j}(dg)=\left(\frac{g}{p}\right)^j a_{p^j}(d).
$$
The second identity follows by induction since the sign squared is one. The product over the full prime powers now gives
$$
a_N(d)\ne0,\qquad a_N(dg)=\left(\frac{g}{N}\right)a_N(d).
$$
Here the Jacobi symbol means the product of the signs at prime factors **with multiplicity**. The sign reversal at $N$ is exactly the sum modulo two of the prime changes. In particular there is no assumption of nonvanishing at composite indices.

### Remove the effect of exchange

Put $h=m^2-1$ for $m\ge2$. Then
$$
N=f(m)=m^4-m^2+1.
$$
At each prime factor $p$, $m$ is a unit and $(m+m^{-1})^2=3$ modulo $p$. This directly makes three pass. Thus all the prime comparisons contributing to this index are valid on the original cubic as well as on the companion.

We need one small fact about $f$. **For every prime $r\ge5$ some $x$ makes $f(x)$ a nonsquare modulo $r$.** To see this, let $S_c$ consist of those $y$ for which $y^2-c$ is a square, including zero. Write $n_c$ for the number of roots of $y^2=c$. For $c=3,4$ count $y^2-z^2=c$ by putting $y=(u+c/u)/2$, one pair for each $u\ne0$. Counting pairs, then summing their squared first coordinates, gives
$$
2|S_c|-n_c=r-1,\qquad
2\sum_{y\in S_c}y^2-cn_c\equiv-c/2\pmod r.
$$
Indeed the sum of the squares of the nonzero elements vanishes, since doubling permutes them and $4\ne1$. Thus in the sum of $(u+c/u)^2/4$ only the constant $c/2$ contributes, giving $(r-1)c/2$. If three is a nonsquare then $S_4$ is larger than $S_3$. Otherwise the sizes agree but the two sums are $3c/4$ for different $c$. In either case take $y$ in $S_4$ outside $S_3$. The polynomial $x^2-yx+1$ has a root, necessarily nonzero. Now $f(x)=x^2(y^2-3)$ is a nonsquare.

### Read each factor

Use the Chinese remainder theorem, [quadratic reciprocity](https://crypto.stanford.edu/pbc/notes/numbertheory/quadrecip.html) and [the supplement at two](https://crypto.stanford.edu/pbc/notes/numbertheory/gausslemma.html). In the following choices $N$ avoids $6d$.

* For $\ell\in S$ with $\ell\ge5$, take $m$ divisible by four and by every odd factor in $S$ except $\ell$. Choose $m$ modulo $\ell$ by the preceding calculation. Then $N\equiv1\bmod8$, $N$ is a nonsquare at $\ell$ and one at all other odd factors. By reciprocity the coefficient changes exactly when $\ell$ occurs to odd exponent in $g$.
* If $2\in S$, take $m=6$ times the product of the factors in $S$ greater than three. Now $N\equiv5\bmod8$ and $N$ is one at every odd factor. The change reads exactly the parity at two.
* Only the companion needs the factor three. Use $h=6$ times the product of the factors greater than three directly. Then $N=h^2+h+1\equiv7\bmod12$ and $(3/N)=-1$. After accounting for the already known parities, this one additional answer determines the parity at three.

Thus for positions on the original cubic the coefficient answers coincide precisely when the product of their divisors, or three times that product, is square. On the companion they coincide precisely when the product of the positive representatives is square. In particular a live point fails the return test up to exchange exactly when some relevant comparison detects it. [bt_sample](BTSample.lean) proves existence of an eligible prime at which three passes. The full separation argument here still uses ordinary arithmetic.

At $d=217$ one can use smaller choices by checking their signs directly. For the first two indices $m=9,6$ respectively. For the last use $h=26$. The [independent tests](test_rotation.py) obtain these coefficients from counts and the prime-power rule.

| $N$ | $a_N(217)$ | $a_N(217\cdot7)$ | $a_N(217\cdot31)$ | $a_N(217\cdot3)$ |
| --- | ---: | ---: | ---: | ---: |
| $6481$ | 82 | −82 | 82 | 82 |
| $1261=13\cdot97$ | −28 | −28 | 28 | −28 |
| $703=19\cdot37$ | −80 | −80 | −80 | 80 |

## One prime per factor suffices

There is also a prime-only version using a stronger theorem. Choose one prime $p_\ell$ outside $6d$ for each $\ell\in S$, with $p_\ell\equiv1\bmod3$, such that
$$
\left(\frac{r}{p_\ell}\right)=
\begin{cases}
-1 & r=\ell,\\
+1 & r\ne\ell
\end{cases}
\quad(r\in S).
$$

Here is an explicit choice of progressions. Use [quadratic reciprocity](https://crypto.stanford.edu/pbc/notes/numbertheory/quadrecip.html) and [the supplement at two](https://crypto.stanford.edu/pbc/notes/numbertheory/gausslemma.html).

| Factor to distinguish | Residue of the new prime modulo 24 | Residues modulo the factors $r\ge 5$ in $S$ |
| --- | --- | --- |
| $\ell\ge 5$ | $1$ | A nonzero nonsquare at $\ell$, one elsewhere |
| $2$ | $13$ | One everywhere |
| $3$ | $7$ | Minus one everywhere |

For the last row, $p\equiv3\bmod4$ changes the reciprocity sign for precisely the $r\equiv3\bmod4$. The value of $(-1/r)$ cancels that change. Also $(3/p)=-1$ and $(2/p)=1$. The other rows have $p\equiv1\bmod4$. The Chinese remainder theorem gives a reduced progression in each case. [Dirichlet's theorem on primes in progressions](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf#page=7) supplies primes. Only the displayed signs matter, so one may use smaller primes satisfying them.

The bit at $p_\ell$ now reads the parity of the exponent of $\ell$ in $g$. Thus on the companion two vectors agree exactly when the product of the two positive representatives is square. On the original we discard just $p_3$. Two vectors there agree exactly when the product or three times the product is square. Both choices of indices therefore distinguish exactly the same rational classes.

## Count patterns separately

Let $A$ and $B$ be the numbers of distinct vectors actually attained on the first and second cubics respectively. The two maps to square classes in [Tate's two-isogeny formula, §2](https://www.cmi.ac.in/~siddhi/Rank.pdf#page=2) give groups. On each side identifying the two positions of an exchange divides the image size by two. The calculation above identifies the resulting two groups with the attained vectors under bitwise addition. It follows that
$$
\operatorname{rank} E_d(\mathbb Q)=\log_2 A+\log_2 B.
$$
This shows why it is necessary to keep the two copies of the measurements separate. Counting every divisor whether or not it comes from a point would instead give the size of the ambient set of possible vectors.

### Two checks with rank two

For [217](../bsd-directions/ORDER.md), $7$ and $31$ represent the original distances $175=7\cdot5^2$ and $1519=31\cdot7^2$. Here are actual prime coefficients.

| $p$ | $a_p(217)$ | $a_p(217\cdot7)$ | $a_p(217\cdot31)$ |
| --- | ---: | ---: | ---: |
| 97 | −14 | 14 | −14 |
| 37 | 10 | 10 | −10 |

Each change reverses exactly one of the two signs. The chord gives third distance $217/9$ and changes both signs. Both primes pass the test at three. The vectors are independent. Together with the earlier exclusions on the companion this gives $(A,B)=(4,1)$.

For [37](../bsd-directions/THIRTY-SEVEN.md), the original distance is $37/4$. The companion position $-111/4$ has positive partner $148$. Both give $g=37$. At 13 the coefficient changes from $-2$ to $2$. Counting this change just once would miss a direction. With the earlier bounds the two sides give $(A,B)=(2,2)$. The [tests](test_rotation.py) compute the coefficients directly by counting residues.

## What still has to be proved?

[The divisor scans](../bsd-order/README.md) give a way to ask for central order using only coefficients of the original member. The [ordinary calculation](../bsd-order/IDENTIFICATION.md#why-the-divisor-scan-detects-multiplicity) identifies each successive threshold with one order of vanishing.

Write $D_d$ for the series of the coefficients of the **original** member, with the same omissions. The [order identification](../bsd-directions/IDENTIFICATION.md#identify-the-order-reading) uses modularity and the nonvanishing of the finite omitted product at the center. The rank conjecture for this family therefore asks whether
$$
\operatorname{ord}_{s=1}D_d(s)=\log_2 A+\log_2 B.
$$

An **attained** nonzero vector on either side forces central vanishing in ordinary mathematics. Attaining two distinct nonzero vectors on one side or one on each forces vanishing of the first derivative too. These are the [previous implications](../bsd-reversal/IDENTIFICATION.md#which-vanishing-follows) using [Gross–Zagier and Kolyvagin, Theorem 3.1](https://publicacions.iec.cat/repository/pdf/00000275/00000096.pdf#page=7). The tests give no general upper bound on the order. A proof must relate the size of the attained responses to the order of the full series in the analytic variable. The finite comparison does not assume that relation.

## What would a simple identification require?

The [paper's rank argument](../../papers/bsd-compact-dual/tex/main.tex#L614) uses the [common span](../../papers/bsd-compact-dual/tex/main.tex#L324). To apply it one would have to show that each direction counted above contributes exactly one order of vanishing and that no further vanishing remains. Even for matrices on the same one-dimensional space, the entries $h$ and $h^2$ have identical kernels at zero and different determinant orders. Knowing just the space or its nullity at one point misses this distinction.

More precisely, put $h=s-1$ and $r=\log_2 A+\log_2 B$. It would suffice to identify the continued series near the center in the form
$$
D_d(1+h)=h^r U_d(h),\qquad U_d\text{ holomorphic near zero},\qquad U_d(0)\ne0.
$$
This is an equivalent target. No such factor occurs in the Lean hypotheses. The [example at two](../bsd-product/ORDER.md) gives an independent nonvanishing check for $d=2$. Matching the location of the zero alone leaves the factor $U_d(0)$ undecided.
