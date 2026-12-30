# What do the two returns count?

Read the existing cubics in ordinary rational coordinates for a positive integer $d$. Use $R=X+d$ on the first cubic, $V$ on the second and write $A=3d$, $J=3d^2$.
$$
Y^2=R(R^2-AR+J),\qquad B^2=V\big((V+A)^2-4J\big).
$$

The [Lean comparison](BWArithmetic.lean) gives the two chord images, the partner tests, and the result of taking a chord measurement in both directions. [The residue comparison](BWRemainders.lean) uses the equation obtained after two measurements. [The three-position test](BWTriple.lean) also proves the comparison on the original cubic when the three distances are nonzero. The extensions to all points, to class counts and to analytic vanishing below are ordinary mathematics outside Lean.

[The coefficient test](../bsd-rotation/README.md) now detects failed returns using the same prime counts. [A finite choice of indices](../bsd-rotation/IDENTIFICATION.md#choose-indices-from-the-rotation-itself) distinguishes every pair of different classes under the ordinary interpretation.

## Count the different answers to a return question

Call a point covered if the opposite chord measurement can produce the point or its partner. On the first side the partner has distance $J/R$, and on the second it has position $-J/V$. Include the anchor and infinity as covered. For all live distances the [two tests](BWFrom.lean) read as follows.

| Starting side | Recovered by a chord | Covered after allowing exchange |
| --- | --- | --- |
| Original | $R$ square | $R$ or $3R$ square |
| Companion | $V$ square | $V$ or $-3V$ square |

The second column requires the actual ordinate difference as well as the position. An original chord outputs $(V,B)$. A companion chord outputs $(4R,8Y)$ before rescaling. There is a geometric way to compare two arbitrary live points on one side. Points over the same position agree. At distinct positions draw the joining line. The points agree if the third intersection is covered. To compare with the anchor or infinity use the coverage test directly.

Here is why this defines classes. On either side write the equation as $y^2=t(t^2+at+b)$, and the line as $y=mt+h$. Its three intersections have positions $r,s,t$ with $rst=h^2$. If $h\ne0$, the third position and $rs$ differ by the square $(h/(rs))^2$. If $h=0$ and the inputs are live, the third is the anchor and $rs=b$. Thus agreement is precisely equality of nonzero square classes after allowing the factor $b$. The two possible values of $b$ have classes $3$ and $-3$. This also proves transitivity. The comparison uses no chosen sign of the ordinate.

There is a particularly short test on the first cubic. Take two inputs and a third abscissa satisfying the line rule [BJThird](../bsd-lines/BJRule.lean), and any point over that abscissa. If all three positions are live, then [bw_triple](BWTriple.lean) identifies three failed returns with the earlier [two-point exclusion](../bsd-directions/BNRead.lean). Given those failures, for each proposed seed the proof gives a family containing the anchor and that seed, closed under the line rule, yet missing at least one of the original two points. At repeated contact the first two distances agree, so their product is a square and the three failures are impossible. The conventions at zero and infinity and the analogous line comparison on the companion use the ordinary interpretation.

Let $A_d$ and $B_d$ be the two numbers of classes including the covered class. They are exactly the counts in the [earlier identification](../bsd-directions/IDENTIFICATION.md). In particular, [Tate's identity in §2 of Dixit, Murty and Pathak](https://www.cmi.ac.in/~siddhi/Rank.pdf#page=2) gives
$$
A_dB_d=2^{\operatorname{rank}E_d(\mathbb Q)}.
$$
This use of Tate is an external identification. The equations, images and iteration are already present before making it.

## What survives at a prime?

There are two separate comparisons here. First [bw_local](BWLocal.lean) compares **each original cell** with the second discriminant evaluated on the same inputs after scaling. It works at odd primes. [bw_scaled](BWLocal.lean) also allows any positive modulus when its scale is changed. Second, the following short finite-field argument shows that **the first companion itself** has the same total number of points as the original. This second assertion is an ordinary proof.

Suppose $p\nmid 6d$. Write $\chi$ for the quadratic character with $\chi(0)=0$. For each $R\ne0$, the slope $m=Y/R$ satisfies
$$
m^2=R-A+J/R.
$$
There is also one point at $R=0$. Hence the original affine count is
$$
p+\sum_{R\ne0}\chi(R-A+J/R).
$$
At any $V$ the number of live $R$ with $V=R-A+J/R$ is $1+\chi((V+A)^2-4J)$. Indeed the quadratic has nonzero constant $J$, and completing its square gives this count even at a double root. Group by $V$. Since $\sum_V\chi(V)=0$, the answer becomes
$$
p+\sum_V\chi\big(V((V+A)^2-4J)\big).
$$
This is the companion's affine count. Add one on both sides for infinity. At two there is just one ordinate at every position on each cubic. At the other primes dividing $6d$, both equations in $R,V$ reduce to the cube, where the affine count is $p$ by the parametrization $(t^2,t^3)$ with inverse $y/x$ away from zero. These counts refer to the displayed equations, including their singular reductions.

Consequently either cubic supplies the same sequence when the same factors are omitted. The class distinction over the rationals survives precisely because having the same total count does not identify the individual rational points produced by a chord. In particular it would be incorrect to count only the rational chord image on the companion.

## Which vanishing follows?

Let $D_d(s)$ be the Dirichlet series of the common coefficients, continued as in [the order identification](../bsd-directions/IDENTIFICATION.md#identify-the-order-reading). The finitely many omitted denominators are nonzero at 1. Combining the paired count with [Gross–Zagier and Kolyvagin, Theorem 3.1 in Rivero-Salgado](https://publicacions.iec.cat/repository/pdf/00000275/00000096.pdf#page=7) gives the equality $A_dB_d=2^{\operatorname{ord}_{s=1}D_d(s)}$ whenever the analytic order is zero or one. Without any assumption on the order we get the following implications.

* If a point on either cubic is uncovered, then $A_dB_d\ge 2$ and $D_d(1)=0$. Otherwise the order would be zero and the rank zero.
* If two uncovered points on one side disagree, or both sides have an uncovered point, then $A_dB_d\ge 4$ and $D_d(1)=D'_d(1)=0$. Indeed the counts are powers of two, so three classes on one side already give at least four. Analytic orders zero and one would each give rank at most one.

For [217](../bsd-directions/ORDER.md) the first cubic supplies the two disagreeing points. For [37](../bsd-directions/THIRTY-SEVEN.md) each side supplies one. The independent sign arguments there establish the nonzero second derivative in both cases. The lower bounds above require no numerical sign test.

The open comparison for arbitrary $d$ is still
$$
\operatorname{ord}_{s=1}D_d(s)=\log_2(A_dB_d).
$$
Vanishing of $D_d(1)$ and $D'_d(1)$ gives order at least two, with no upper bound from this implication. Recovering the coefficient sequence, the rational classes and the operation of iterating their chords leaves this equality to prove. Even this family is only part of the classical BSD problem.

