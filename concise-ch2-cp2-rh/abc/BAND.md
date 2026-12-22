# Two prime factors on opposite sides of a cutoff

**Ordinary abc remains open.** The [public laws](AbcBandLaws.lean) give a lower bound for the first base in the [four residue tests](WINDOW.md), an unbounded family where both prime factors matter, and a reduction to cube heights. The uniform estimate for those cubes is the remaining question.

## The lower bound

Fix a positive coprime sum $a+b=c$, and write $r=\operatorname{rad}(abc)$. For a cutoff $m$, take any positive $B$ whose prime factors are exactly the primes through $m$. The [prefix construction](AbcFoldPrefix.lean) supplies one. Take a [simultaneous return exponent](AbcWindowClock.lean) $t$ covering $c$. Call the reading of $B^t$ modulo $c$ **mixed** if it is neither zero nor one.

[The split](AbcBandSplit.lean) proves the following equivalence.

$$
B^t\bmod c\text{ is mixed}
\quad\Longleftrightarrow\quad
\text{there are primes }q\le m<p\text{ with }q\mid c,\ p\mid c .
$$

The two consecutive gcds split $c$ into coprime factors. A mixed reading makes both factors nonunits. A prime from each factor gives the two witnesses. Conversely $p$ excludes a zero reading and $q$ excludes a unit reading. This works for all multiplicities and fixes the result independently of the choice of $B$ and $t$.

If all primes of $c$ are at least $D$, [every successful positive base](AbcBandLower.lean) $s$ satisfies

$$
D(m+1)\le qp\le r\le s .
$$

Indeed [the two distinct primes](AbcBandPair.lean) give $pq\mid r$ and even an isolated return at any positive exponent forces $r\mid s$. In particular $c^k\le[D(m+1)]^{k+1}$ suffices for coefficient one in the abc estimate at $k$.

The [first-mark result](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/fe8b724b12f5a8f1963a34989a81b03f012052b8/concise-ch2-cp2-rh/odd-perfect-landau/OPFirstRatio.lean) in *Explain the special RH case* asks what a small cofactor forces for a selected return. Here the second prime gives an exact answer to a related question. If the reading is mixed and $c\le D^2m$, write $c=pw$. Then $w<D^2$ and $q\mid w$. A further prime in $w/q$, including another copy of $q$, would give $w\ge D^2$. Hence [$c=pq$](AbcBandShort.lean), $c\mid r$ and $c^k\le r^{k+1}$ at every index. No file from the other thread supplies a premise.

For a boundary check, take $m=4$, $D=2$, $B=6$ and $c=20$. At any covering exponent, $6^t$ gives zero modulo four and one modulo five. The prime divisors are two and five. The larger coefficient $D^2+1$ would allow $c=(D^2+1)m$, yet $c\ne2\cdot5$. This arithmetic example tests the proposed change to the cofactor argument. It supplies no Lean premise.

## Why two primes make a difference

For **every** prime $d$, positive index $k$ and requested multiplicity cutoff $L$, [the construction](AbcBandFamily.lean) produces a prime $p>d$ and an index $j>L$ with

$$
c=d^j p,\qquad \operatorname{rad}(c)=dp,\qquad
p^{k+1}<c^k\le(dp)^{k+1}.
$$

Choose a prime above $d+(d^k)^L$. Its [leading digit in base $d^k$](AbcBandRange.lean) supplies consecutive powers with $d^{(j-1)k}\le p<d^{jk}$. Raising $c=d^j p$ and $c=d^{j-1}(dp)$ gives [the strict and weak comparisons](AbcBandRangeBound.lean). At $m=p-1$ the reading is mixed, with $D=d$ and $D(m+1)=dp$. The [multiplicity of $d$ is exactly $j$](AbcBandMultiple.lean).

Every coprime decomposition at this height satisfies the estimate with coefficient one since $\operatorname{rad}(c)\mid r$. The proof supplies one decomposition with a unit summand. It makes no claim that every height has this form.

For example, take $k=2,d=2,p=17$. Then $16\le17<64$, $j=3$ and $c=136$. Here $17^3=4{,}913<18{,}496=136^2<39{,}304=34^3$. The short-cofactor hypothesis fails because $136>4\cdot16$. The two-prime lower bound still works.

## The remaining question on cubes

It suffices to obtain a common coefficient at every index for just the coprime sums satisfying

$$ c=m^3,\qquad \text{every prime factor of }abc\text{ is at most }m . $$

The height and the prime cutoff use **the same $m$**. The coefficient precedes $m$ and both summands. [The equivalence](AbcBandTransfer.lean) includes arbitrary multiplicities. In particular, the prime cutoff is no upper bound on the powers of those primes in the product.

Here is [an equivalent test](AbcBandTest.lean) at a single predetermined base for each cube. For each positive $k$ find a positive threshold $h$ common to all cubes $c=m^3>h$.

1. Before choosing a summand, take $B$ to be [the product of the distinct primes through $m$](AbcFoldBase.lean), and choose a simultaneous exponent $t$ covering $c$.
2. For each positive $a+b=c$ test $B^t\equiv0$ modulo each of $a,b,c$ and $a^t\equiv1$ modulo $b$.
3. Whenever all four readings hold, require $c^k\le\gcd(B,abc)^{k+1}$.

[One gcd gives the first base](AbcBandReading.lean). A hit forces coprimality and $r\mid B$. The gcd contains $r$, and [inherits the multiplicity cap one](AbcBandGcd.lean) from $B$. Its row is therefore exactly $r$. Conversely every coprime sum of the indicated kind gives a hit. The ordinary bound gives a threshold by increasing the exponent. In the reverse direction the coefficient $h^k$ covers the smaller heights, after which the transfer below gives one coefficient for all sums at the requested index.

## How every input reaches a cube

Take the [power transformation](FOLD.md) at cutoff zero and degree twelve. At cutoff zero no prime is discarded. The two endpoints are $u^{12},v^{12}$ for positive $u<v$. Write $z=v^{12}$, $m=v^4$ and $y=z-u^{12}$. Two differences of squares followed by the [sum of two cubes](AbcBandCube.lean) give

$$
y=(v^3-u^3)(v^3+u^3)(v^2+u^2)
   \bigl(v^4-u^2(v^2-u^2)\bigr).
$$

[Every factor is at most $m$](AbcBandFactors.lean). For the larger sum of cubes, $v=u+g$ with $u,g\ge1$ gives $v^4=u v^3+g v^3\ge u^3+v^3$. The sum of squares is smaller still. The last factor comes from a [nonnegative difference](AbcBandCube.lean). The endpoint primes divide $u$ or $v$, so [the same cutoff covers the full product](AbcBandLimit.lean). No step requires the four factors to be pairwise coprime.

The [image](AbcBandTransfer.lean) keeps the entire original product as a divisor of $y$ and never decreases the height. The [transfer of the coefficient](AbcFoldReturn.lean) uses the previous index and cost construction with fixed degree twelve. The restriction to cubes is a sufficient test chosen for this argument. The datum imposes no preferred exponent twelve.

For an arithmetic check take $u=1$ and $v=2$. Then $m=16$, $z=4096$, and the factors of $4095$ in the display are $7,9,5,13$. The prime product through $16$ is $30030$, and $\gcd(30030,4095\cdot4096)=2730$. The coefficient-one estimate holds at $k=19$ and fails at $k=20$. The proposed threshold may cover this particular height.

Even here [a linear bound fails](AbcBandLinear.lean). Given $K$, start from $1+b=c$ with $12Kr<c$. Raising the endpoints directly to degree twelve gives a radical $s\le12r c^{11}$, hence $Ks<c^{12}$. The same four factors keep every prime through $c^4$. This refutes any attempt to replace the open power estimate by a common fixed linear ratio on these cubes.

The quantifiers matter here. The first-mark theorem supplies selected inputs beyond each bound. The cube estimate must hold for **every** covered decomposition above a single threshold. On the very cubes that need attention, the prime cutoff $m$ already covers the entire product. The reading of $B^t$ at $c$ is then zero. Applying the mixed test would require a different cutoff and a large enough lower bound there. At prime-power heights there is no cutoff splitting the primes of the height at all.

The [general proof](AbcReturn.lean) derives the laws before recording them. The [closed model](AbcModel.lean), [foundation inventory](FOUNDATIONS.md) and [verification report](README.md#verification) cover the construction. None of the equivalences supplies the outstanding threshold.
