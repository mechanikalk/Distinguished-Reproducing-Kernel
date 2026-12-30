# Which information survives the two readings?

**[BUBSD](../bsd-general/BUClaim.lean#L26) is still open.** The review found a precise loss of information. Two deletions on the same equation can have the same effect on every retained prime count, while only one supplies a free direction. The original [scan](../number-theory/CountDivisorRead.lean#L19) already distinguishes them in its second output.

The estimates below control a part of the signed total at every depth. They also show why it is possible to recover the coefficient row exactly using only prefixes that already satisfy a bound.

## Where the choices enter

Start at [polar_select](../polarization/RHPolarSelection.lean#L46). Fix the same positive diagonal, the resulting origin, unit and two tables. The short cubic, closure under lines and comparison of double totals at scale $n^2$ enter through the question in [BUClaim](../bsd-general/BUClaim.lean#L20). These are choices of what to read. The proof does not claim that exact return singles out this question.

| Candidate | What the simultaneous tests determine |
| --- | --- |
| One rational pair | [bu_detect](../bsd-general/BUDetect.lean#L21) identifies the curve test with the retained probes applied to that fixed pair. |
| One equation and normalized coefficient | [BIvJoint](../bsd-inversion/BIvJoint.lean#L24) fixes the coefficient row up to row agreement. One common prime reading then fixes the depth. [bgd_same](../bsd-grids/BGdSame.lean#L42) checks the equation against two cells in range and the depth against three totals. |
| One mark after a common earlier list | The first output of the grid scan records a loss of one. [ba_identify](../bsd-tail/BAIdentify.lean) recovers the pair from the second output across primes. The original [coefficient](../bsd-general/BULocal.lean#L26) uses the count. |
| One common cofactor in the two weighted scans | [brm_detect](BRmDetect.lean#L22) forces every positive entry, even when the scans are compared only on the restricted prefixes described below. |
| Two specified families of marks | [brm_marks](BRmMarks.lean#L23) fixes both families before varying the prime or endpoint. Its two [grid paths](../bsd-grids/BGdPath.lean#L21) each require [BUFree](../bsd-general/BUSpan.lean#L41) at every step. The equality of signed counts alone would omit that condition. |

The rank statement quantifies over possible choices of points. Whether a particular mark works and whether **some** mark works are different questions. A proof recovering a mark from both grid outputs must still show how the required existence follows from the original growth test.

## Compare two marks on the very same equation

[BMkResult](marks/BMkReturn.lean#L21) takes any positive count $k$. Write $A=k(4k+1)$ and $B=0$. The equation is nonsingular. It has the two points

$$
O_0=(0,0),\qquad P=\left(\frac14,\frac{8k+1}{8}\right).
$$

Here $O_0$ is an affine point. Put $s=1/2$, $x=s^2$, $l=4k$, $t=l+s$. [bmk_square](marks/BMkPoint.lean#L21) derives $t^2=l(l+1)+x$. Multiplying by $x^2$ gives $(tx)^2=x^3+Ax$. [bmk_point](marks/BMkPoint.lean#L37) exhibits the point along with the fact that $2(2x)=1$. The [existing descent](../bsd-poles/BPoFree.lean#L68) makes $x$ free over the empty span. [bu_example](../bsd-general/BUExample.lean) closes the origin back on itself. No ordering can turn its single mark into an independent choice.

[bmk_cells](marks/BMkCells.lean#L21) separates the two cells at **every** prime retained by the original mask. It suffices that $p$ misses two. If the first coordinate of $P$ reduced to zero, $4x=1$ would make $p$ divide the unit. Both ordinates can also be read because their denominators divide eight.

[bmk_compare](marks/BMkCompare.lean#L21) uses one grid, one initial count $c$ and one initial index sum $u$. Removing cells $i$ and $j$ separately gives

$$
a+1=b+1=c,\qquad r+i=z+j=u,\qquad i\ne j.
$$

Consequently $a=b$ and $r\ne z$. For the actual first divisor pass $H$ of the original coefficient, [bmk_count](marks/BMkRead.lean#L37) gives $a+H(p)=b+H(p)=p$. Both deletions fit the same depth and use exactly the same weight at every retained prime. The index sum would distinguish the deletions, but adding it to the definition of fading would change the target.

For $k=1$ the cubic is $y^2=x^3+5x$. At $p=11$ it has 11 affine hits with index sum 686. The first deletion removes cell 1 and leaves sum 685. The second removes cell 92 and leaves sum 594. Both leave 10 hits. With $r=10$ and $n=100$ the weighted sum described below goes from 62,771 to 60,542 for either deletion. [two_marks.py](two_marks.py) checks 67 retained grids and 303 prefixes for $k=1,2,6$.

This comparison rules out inferring freedom of a **specified** mark from the retained counts. It gives a witness of independence at depth one for every curve in this family. It does not give a counterexample to BSD or decide fading for that family.

## Which part of the signed total is small?

Use $F=\mathrm{BUCoeff}(A,B,h)$ for any nonsingular equation, $G=D^iF$ and $H=DG$, with $D$ the [existing divisor pass](../bsd-order/BOScan.lean#L52). For a row $J$ write

$$
P_J(n)=\sum_{d=1}^n J(d),\qquad T_J(n)=\sum_{a=1}^n P_J(a),\qquad
A_p(J;n)=\sum_{pd\le n,\ d>0}(n+1-pd)J(d).
$$

For $n\le r^2$ every spacing through $n$ contains at most one prime $p>r$, once. The [grouping proof](../bsd-smooth/BSmGroup.lean#L47) includes **every multiple** of that prime. Write $V$ for the sum of $A_d(G;n)$ over spacings whose prime divisors are all at most $r$, including 1. Then

$$
T_H(n)=V+X,\quad X=\sum_{r<p\le n} A_p(H;n),\quad U=\sum_{r<p\le n}|A_p(H;n)|.
$$

At each $p$ use the existing division $n=pq_p+s_p$ with $0\le s_p<p$. [brm_parts](BRmParts.lean#L31) splits the same scan exactly,

$$
A_p(J;n)=pT_J(q_p-1)+(s_p+1)P_J(q_p).
$$

Use the zero total if the quotient vanishes. The coefficient on the final block includes the endpoint. The proof of [brm_data](BRmParts.lean#L48) makes both parts independent of the representatives chosen in division.

**Unconditional bound.** For each actual row $J=D^iF$, each positive $m$ has a cutoff $b$ giving

$$
m\sum_{r<p\le n}|(s_p+1)P_J(q_p)|\le n^2
\quad\text{for all }r,n\ge b,\quad n\le r^2.
$$

1. [bcv_first](../bsd-collisions/BCvFirst.lean#L69) supplies $P_J(q)=o(q^2)$ at every depth, including zero. [brm_weight](BRmWeight.lean#L22) controls even a single term with another factor $p$ when its quotient is sufficiently large.
2. [brm_point](BRmPoint.lean#L21) bounds $2m|P_J(q)|$ by the all-ones triangle $T_1(q)$ plus $cq$, with one constant covering small quotients. [brm_price](BRmPrice.lean#L22) multiplies by $s_p+1$ and bounds the result by $A_p(1;n)+cn$.
3. [brm_budget](BRmBudget.lean#L21) adds the triangles using disjoint multiples. Their sum is at most $n^2$. [bqr_sparse](../bsd-square-grids/BQrSparse.lean#L18) gives $c$ times the number of large primes at most $n$ eventually. [brm_absolute](BRmAbsolute.lean#L22) combines the bounds. It needs no cancellation between different primes.

[brm_join](BRmJoin.lean#L22) puts the signed pieces back together. At the returned square $n=r^2$, [brm_square](BRmSquare.lean#L22) and [brm_result](BRmReturn.lean#L110) give

$$
\mathrm{BOFades}(F,i+1)
\ \Longleftrightarrow\
V(r,r^2)+\sum_{r<p\le r^2}pT_H(\lfloor r^2/p\rfloor-1)=o(r^4).
$$

For $A=-1,B=1,i=0,r=10,n=100$ the identity is $-80=-1965+1287+598$. At $A=-7,B=10,i=0,r=16,n=220$ the signed last blocks total 1,874 while their magnitudes sum to 2,218. [readings.py](readings.py) checks 2,148 finite decompositions.

## How much exact recovery needs

Fix any $j$. On all prefixes $n\le rj$ inside the square, a large prime spacing only reads entries up to $j$. Thus [brm_short](BRmShort.lean#L43) proves $mU\le n^2$ eventually for every $m$ in this range. It uses the earlier [fixed support proof](../bsd-finite-support/BFsOrder.lean#L54) on a restriction of $H$ that agrees with every entry being read. The cutoff may depend on $j$.

Let $L_G(I)=\sum_{r<p\le n}(p-G(p)) A_p(I;n)$ and define $L_H(I)$ likewise. [brm_detect](BRmDetect.lean#L22) fixes $m>0$. If a single trial row $I$ satisfies $L_G(I)=L_H(I)+X$ for all sufficiently late prefixes with $mU\le n^2$, then it agrees with $H$ at every positive position. The converse holds too.

To recover entry $a$, take $j=a+1$ and then a sufficiently late $r=p-1$ with $p$ prime. The position $n=pa$ is at most $rj$ and at most $r^2$. Prefixes up to $r$ give zero automatically. The remaining prefixes through $pa$ pass the bound. [Taking two differences](../bsd-smooth/BSmUnscan.lean#L41) at $pa$ isolates the single cofactor at $a$. For $p=11,a=7$ on the first example above, the changes at 75, 76 and 77 are 1,018, 1,051 and 1,081. All three pass at magnification four. The second difference is $-3=H(7)$.

Exact recovery allows a new cutoff for each entry. At the returned square the quotient can grow with $r$. Substituting $j=r$ into a bound whose cutoff depends on $j$ would reverse the required order of quantifiers.

## Remaining proof obligations

[bu_step](../bsd-general/BUClaim.lean#L37) requires the bound for $T_F$ at depth zero. For each following depth it requires both directions between an actual free extension and the bound on the remaining signed expression above. The simultaneous restrictions identify the rows and the contribution of each deletion. No argument here derives growth from the free extension or recovers an independent selection from growth.

[review_remainders.py](review_remainders.py) follows definition bodies and theorem types separately from proof terms. In the replay of the estimate, 117 RH statements or definitions reach both **BUIndependent** and **BOThin**. Removing those that reach a further joint statement leaves the [same eight definitions and four theorem types](../bsd-finite-support/README.md#which-conjunctions-were-checked). All ten theorem types directly mentioning **BUBSD** have it on one side of an equivalence. This is an index for reviewing the arguments. It cannot rule out further consequences.

The proof terms of **brm_absolute** and **brm_square** reach neither **BOThin** nor **BUFree**. The square comparison uses **BWnSquare**. Applying it to **BOFades** happens in **brm_result**. The proof of **brm_marks** reaches **BUFree** through the ordered path. The proofs of **brm_short** and **brm_detect** reach **BOThin** on the fixed restriction described above.

## Verification

From the project root run

~~~sh
python3 -B bsd-remainders/check_remainders.py --build
python3 -B bsd-remainders/check_remainders.py --replay
python3 -B bsd-remainders/test_remainders.py -v
python3 -B bsd-remainders/review_remainders.py
python3 -B bsd-remainders/marks/check_marks.py --build
python3 -B bsd-remainders/marks/check_marks.py --replay
python3 -B bsd-remainders/marks/test_marks.py -v
python3 -B bsd-remainders/readings.py
python3 -B bsd-remainders/two_marks.py
~~~

The independent [mark comparison](marks/BMkReturn.lean#L83) uses the earlier pole and grid proofs. The [estimate](BRmReturn.lean#L130) uses the earlier grouping proof. Both start from the original input and have separate closed instances. Both checkers accept the flag `--inventory` for a saved evidence check. The finite examples supply no inputs to Lean.


The [first replay](../verification/bsd-remainders/replay.txt#L6359) compiled 1,595 sources. It checked 7,176 declarations including 5,760 theorems in the general proof and 10,428 declarations including 8,201 theorems with the closed instance. The guard discarded nine interrupted outputs and the retries passed. All 23 new theorems and three definitions reported no axioms. The 12 [evidence tests](test_remainders.py) passed. The printer abbreviates the tail of the type of **brm_marks**. Its test checks the replayed source hash, the type dependencies, the two exact paths in the source, and the complete printed type of the direct supplier **bsm_pair**.

The [mark replay](../verification/bsd-remainders/marks/replay.txt#L4766) compiled 1,120 sources. It checked 6,213 declarations including 4,967 theorems in the general proof and 9,465 declarations including 7,408 theorems with the closed instance. The guard discarded 23 interrupted outputs and the retries passed. All nine new theorems and one definition reported no axioms. The nine [evidence tests](marks/test_marks.py) passed. For the abbreviated final conjunct of **bmk_compare**, the tests also compare the recorded source and the full type of **bmk_count**.

Both kernel runs verified the input against **polar_select** and rejected a corrupted proof. The two saved inventories agree on **BUCount**, **BUCoeff**, **BUFree**, **BUIndependent**, **BOFades** and **BUBSD**. Both general proofs exclude Lean natural numbers and the concrete field model. The closed instances use the existing tower. The original statement and proofs still rely on Lean's inherited logical declarations and kernel.

The seven datum tests and 134 thermal tests passed. Directions, RHViews and RHPolarSelection matched the reference at `4fe8bb34e` byte for byte.
