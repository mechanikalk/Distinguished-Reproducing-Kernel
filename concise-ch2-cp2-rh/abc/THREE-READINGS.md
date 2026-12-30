# Three ways to read the same Gaussian height

**What is already identified?** The [least positive multiplier](IDENTIFICATION.md) is the distinct-prime radical. The [original uniform comparison](AbcPoint.lean#L79) is ordinary abc in the recovered counts. There is a smaller family of tests on the [quarter-turn output](FULL-RETURN.md) $N(x)=x^2+1$ that is exactly equivalent to this comparison. All equalities here mean row agreement.

The [symmetric construction](SYMMETRIC.md) uses the same family of squares. It lets the output cover only one representative per selected original height and preserves the unit coefficient on descent.

## Which heights have to meet a return?

Take a coprime sum $a+b=c$ of positive counts, ordering the terms so that $b$ is odd. The [Gaussian square](SQUARES.md) gives

$$
L=a+c,\qquad z=a^2+c^2,\qquad
i=(bL)^2,\quad j=(2ac)^2,\quad i+j=K=z^2 .
$$

The new sum is coprime and its height divides a full return. Write $s=\operatorname{rad}(ijK)$. [Select the height](AbcTriTest.lean#L32) at index $k$ if **some such lift** at $K$ satisfies $s^{k+1}<K^k$. Both the radical and the height come from that lift. The [decision procedure](AbcTriPrefix.lean#L57) tests the two original summands below $K$ and handles all representatives of each row.

[One output per index](AbcTriUniform.lean#L49) suffices. In symbols,

$$
\mathrm{AbcUniform}
\quad\Longleftrightarrow\quad
\forall k>0\;\exists x\;\forall K\text{ selected at }k,\quad K\mid N(x).
$$

From left to right use the [full return for all attainable selected heights](AbcReturnMaximum.lean#L68). Conversely, at index $p$ take the output $n=N(x)$ supplied at $k=4p+3$. For each starting sum the comparison on its own lift either holds with coefficient one or the lift is selected. In the second case $K\mid n$ gives $K\le n$. In both cases $K^k\le n^k s^{k+1}$. [Descent](AbcTriUniform.lean#L76) yields the common coefficient $2^{p+1}n^k$ for every starting sum. The index and the output precede both summands.

## How small an input would suffice?

[Lean proves a second equivalence](AbcTriShort.lean#L56). For every positive $k$ ask for a threshold $Z$ such that

$$
\forall H>Z\;\exists x\le H\;\forall K\le H^2\text{ selected at }k,\quad K\mid N(x).
$$

The input may change at every cutoff. A common input gives this directly once $H$ exceeds it. For the converse, a [square $z^2$ with $z>1$ can only divide $N(x)$ when $x>z$](AbcTriShort.lean#L21). When $x=0$ or $x=z$ it would divide the unit. When $0<x<z$, the two strict inequalities $x^2<xz<z^2$ give $x^2+1<z^2$.

Consequently a selected $K=z^2$ with $z>Z$ would fail the test at $H=z$. Every selected lift is therefore within $Z^2$, where [one output exists unconditionally](AbcReturnPrefix.lean#L59). The threshold can be chosen positive. [Allowing the index to vary](AbcTriUniform.lean#L98) gives selected lifts above every cutoff.

For example, order $8+1=9$ with the unit second. Its lift is $17^2+144^2=145^2$. Here $K=21025$ and $s=14790$. At $k=28$ we have $s^{29}<K^{28}$. The return $2482^2+1=293K$ works for this height. No input through $145$ does. The example illustrates the test and supplies no proof input.

## What the three readings force

[Split the radical](AbcTriViews.lean#L25) as $s=A_1A_2A_3$ using the radical of each term of $i+j=K$. Say a count is supported on $u$ if every prime dividing the count divides $u$. Repetitions are unrestricted.

| Factor dividing $u$ | Counts supported on $u$ | How they give $K$ |
| --- | --- | --- |
| $A_1$ from $i$ | $b^2,L^2$ | $b^2+L^2=2z$ and $z^2=K$ |
| $A_2$ from $j$ | $a^2,c^2$ | $a^2+c^2=z$ and $z^2=K$ |
| $A_3$ from $K$ | $K$ | Read the count directly |

Each row gives a way to reconstruct $K$ from at most two supported counts. The support alone need not determine those counts. This is why the [bound on supported counts](SMOOTH.md) enters the proof.

Fix a count $k$ and any positive counts $t,A$. The [public theorem](AbcTriLaws.lean#L19) supplies a threshold. For **every** larger cutoff $Y$ it constructs one positive $V$ with $V^3<Y$. This has two consequences.

* For each $0<R\le Y^A$ there are [at most $V$ distinct pairs](AbcTriCount.lean#L20) $(K,d)$ with $K\le Y$ from a lift, $d>0$, and some $q>0$ satisfying $s\mid Rq$ and $(d^3q)^{k+1}<K^k$. The width is chosen before $R$. Taking the support and the label to be one and $q=s$ includes every original selected lift.
* [One input $x<Y^V$](AbcTriReturn.lean#L26) hits all the selected lifts through $Y$ simultaneously. Multiply the distinct selected heights once each, obtaining $u\le Y^V$. The empty product is the unit. A full return through $u$ exists, and reducing its input modulo $u$ preserves every required divisibility.

The first assertion counts heights with labels. It counts neither the possible decompositions at one height nor a union over different supports. The [earlier square-root bound](QUIET.md) concerns all selected heights of arbitrary sums. The cube-root estimate uses the narrower, still equivalent, test on lifts.

### Why a cube occurs

[Remove the shared support](AbcTriSmall.lean#L19) by successive gcds and cancellation. From $s\mid Rq$ we get $q=q_1q_2q_3$ with $A_i\mid Rq_i$. This works even when $R$ shares factors with $q$. At a ceiling $H\ge Y$ choose $S$ with $(S^3)^{k+1}=H^k$. The [strict comparison](AbcTriFit.lean#L22) forces

$$
(dq_1)(dq_2)(dq_3)=d^3q<S^3 .
$$

Thus for some $i$, $u=dq_i\le S$. Both the label and one row of the table are supported on $Ru$. The label also satisfies $d\le u$. A [single width $B$](AbcTriScale.lean#L21) covers the supported counts through $2H$ for each such $Ru$, since $Ru\le H^{A+1}$ and $2H\le H^{A+1}$ at this scale. [Three intervals](AbcTriCodes.lean#L74) of width $B^2$ cover the three ways to recover the height. [Pack the label](AbcTriPool.lean#L21) in another factor of $B$ and pool the $S$ possibilities for $u$. Agreed codes determine both rows, regardless of which decomposition was used.

[Choose the exponents](AbcTriCube.lean#L20) with $m=t+4$ and

$$
S=B^{mk},\qquad V=B^{mk+4},\qquad H=B^{3m(k+1)}.
$$

These give the required [equality of powers](AbcTriPowers.lean#L18). For $B>4$ the cost $3B^3S$ fits within $V$. The exponent of $H$ exceeds that of $V^3$ by $3t$. The [ceiling lemma](AbcSparse.lean#L57) uses this gap to give $V^3<Y\le H$ for every sufficiently large $Y$.

## Remaining implication

At $Y=H^2$ the construction gives an input below $Y^V$, with $V^3<Y$. The equivalent test needs an input at most $H$. The count estimate permits sparse selected squares at arbitrarily large heights. It supplies no last selected height at a fixed index. An internal proof of the small input at every sufficiently large cutoff would prove the original uniform assertion.

The [general proof](AbcReturn.lean#L33) derives these results before recording them. The [closed instance](AbcModel.lean#L18) uses the same public result. The proof imports the recovered count development through the existing abc package. The coding choices and the scale parameter are auxiliary witnesses. No external arithmetic or result from a parallel branch is used.
