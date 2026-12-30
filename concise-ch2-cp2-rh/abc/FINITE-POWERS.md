# Which power tests change the answer?

The [quarter-turn identification](IDENTIFICATION.md#what-the-quarter-turn-return-identifies) asks for one positive input at each index. We can already find a least input up to each cutoff. This page identifies exactly what the [simultaneous tests](PRIME-POWERS.md) on those inputs select. At a fixed cutoff, a finite calculation determines one row whose divisors are **all** the passing products. The growth of that row across cutoffs remains open.

## What a single large degree sees

Use the recovered counts throughout. Write $S_j$ for the heights $c$ admitting a positive coprime sum with $c^j>\operatorname{rad}(abc)^{j+1}$. Write $X_j(W)$ for the [least positive input](FIRST.md) whose square is divisible by every $c\in S_j$ through $W$.

Let $Y$ be positive, $r=2^t>Y^2$ and $j+1\ge 2r$. For **every odd positive** $B$, [the exact reading](AbcLateRange.lean#L51) is

$$
 B^r\mid X_j(Y^{2r})
 \quad\Longleftrightarrow\quad
 \text{every prime power dividing }B\text{ is at most }Y.
$$

For example, at $Y=9$ take $r=128$, $j=255$. The powers $9$ and $5$ both fit. Hence $45^{128}$ divides this input even though $45>9$. The factor $27$ prevents $135^{128}$ from dividing it. These numbers illustrate the general result and supply no proof data.

### Why a large degree accepts each odd candidate

Fix odd $1<a\le Y$ and take $r\ge a^2$. Set $T=2r$ and $c=a^T$. For the sum $1+b=c$, [repeated squaring](AbcLateGap.lean#L19) gives $T\mid b$. At each step the predecessor of the square factors as the preceding gap times the successor of an odd count. This supplies another factor of two.

Write $b=2rq$. All primes of $b$ divide $2q$ and all primes of $c$ divide $a$. The [least multiplier](AbcLateRadical.lean#L19) $R$ therefore divides $2aq$. In particular

$$
 aR\le 2a^2q\le 2rq=b<c.
$$

Raise the strict comparison to $T$ and cancel $a^T=c$. This gives $R^T<c^{T-1}$. Hence [the height $c$ is selected](AbcLateSelect.lean#L20) for every $j+1\ge T$. Since $c=(a^r)^2\le Y^T$, [the input contains $a^r$](AbcLateOdd.lean#L19). The unit case holds by divisibility. Apply this to the greatest power of each prime in $B$ and [combine the multiplicities](AbcLateProduct.lean#L17).

### Why one large degree rejects an oversized prime power

Suppose $a=p^s\mid B$ with $s>0$ and the input contains $B^r$. The [odd exponent reading](PRIME-POWERS.md) gives a selected height through $Y^T$ divisible by $p^{sT-1}$. Consequently

$$
 a^T\le pY^T\le aY^T,\qquad a^{T-1}\le Y^T.
$$

If $a>Y$, the [growth comparison](AbcLayerLimit.lean#L18) gives $(T-1)Y^{T-1}\le Ya^{T-1}$. Cancel $Y^{T-1}$ to get $T-1\le Y^2$, contradicting $T-1\ge r>Y^2$. [This direction](AbcLateUpper.lean#L18) works for even products too. The positive odd restriction enters the construction in the other direction.

## One row from finitely many tests

Fix $V\ge2$, $h\ge0$ and $Y>0$. A product passes when all its primes are one modulo $V$ and

$$
 B^r\mid X_j(Y^{2r})\qquad
 \text{for all } r=2^t,\quad j+1\ge2r(h+1).
$$

[Construct the row](AbcLateRow.lean#L49) $z=z(h,V,Y)$ as follows.

1. [Scan](AbcLateScan.lean#L42) the positive counts $a\le Y$. [Test the prime condition](AbcLateClass.lean#L21) by divisibility of each prime's predecessor by $V$. This excludes two and is equivalent to requiring all divisors to be one modulo $V$.
2. For each surviving $a$, test only $r=2^t<a^2$ at $j+1=2r(h+1)$. [Each decision](AbcLateDecide.lean#L22) uses one existing least input. Scanning $t<a^2$ suffices because $t\le 2^t$. Larger indices keep a successful reading. For $r\ge a^2$, $a^{2r}$ itself supplies the reading when $a>1$. [This proves both directions](AbcLateFinite.lean#L28), including equality at the threshold.
3. Start at the unit and form the [least common multiple](AbcLateJoin.lean#L19) with each passing candidate. Every prime power of a join comes from one of its two inputs, so the join still passes.

The [definition](AbcLateRow.lean#L20) specifies $z$ by which positive counts are divisible by it. It uses only the finite candidate tests. [Any two results agree as rows](AbcLateRow.lean#L63). For every positive $B$, with no restriction on its size,

$$
 B\mid z(h,V,Y) \quad\Longleftrightarrow\quad B\text{ passes}.
$$

For the [reverse implication](AbcLateRow.lean#L30), every prime power of a passing $B$ lies through $Y$ and inherits its tests. All those powers divide $z$, so $B$ divides $z$. In the [forward direction](AbcLateRow.lean#L70), passing descends to divisors.

## The remaining quantifier

[The finite row equals the unit](AbcLateNine.lean#L18) for $Y\le V$. At any cutoff it satisfies $z\le Y^{\omega(z)}$ with $\omega(z)V<Y$ by the [prime count](AbcLayerSize.lean#L22). The exponent here depends on the row.

[Ordinary abc is equivalent](AbcLateLaws.lean#L47) to the following [eventual bound](AbcLateTest.lean#L19).

* Choose **one** positive $E$.
* For every positive $K$, choose $V=4\cdot2^s$ and positive $h,Z$ with $KV\le h+1$.
* For **all** $Y>Z$, require $z(h,V,Y)\le Y^E$.

In one direction, [apply the earlier bound](AbcLateTest.lean#L27) to $z$ itself. In the other, fix $k$ and put $K=2^{3E+1}(k+1)$. Every selected $c$ at $k$ [forces a cutoff](AbcLateForce.lean#L40) $Y\ge c$ at which $z>Y^E$. The proposed bound would then give $c\le Z$, which [supplies](AbcLateTest.lean#L43) $C_k=Z^k$.

The word “eventual” matters. [Using $1+8=9$ at $k=5$](AbcLateNine.lean#L42), each $E$ gives a scale $K$ at which every allowed choice of $V,h$ has **some** cutoff with $z>Y^E$ and $\omega(z)>E$. This permits a last such cutoff for each choice. Proving the eventual bound or showing that violations persist with the required quantifiers is the unresolved step.

[The public result](AbcReturn.lean#L33) and [closed instance](AbcModel.lean#L18) include these identifications. The construction uses the previously recovered relationships and no outside arithmetic supplier.
