# Counting all labels

Fix a height cutoff $Y$ and a positive exponent $k$. For each coprime positive sum $a+b=c\le Y$, put $r=\operatorname{rad}(abc)$. Compare two ways of counting the positive labels $j$,

| Entries | Comparison |
| --- | --- |
| [Actual height](AbcMass.lean#L21) | $jr^k<c^k$ |
| [Common ceiling](AbcCeilingMass.lean#L20) | $jr^k<Y^k$ |

Both observations use the same sum and radical. The first is [contained in the second](AbcCeilingMass.lean#L29). Comparing with the ceiling is an auxiliary choice. A test on the smallest sum below shows precisely what this change costs. All estimates use the [internal listing bound](AbcCensus.lean#L22), with ordered pairs and distinct labels counted up to row agreement.

**[The unrestricted count](AbcFullCount.lean#L38)** supplies, for every positive $k,u$ and all sufficiently large $Y$, one bound $W$ on both counts with

$$ W^u < Y^{ku+5}. $$

This includes all positive labels meeting the corresponding strict comparison and all prime multiplicities. For $k=1$ it gives a bound below $Y^{1+\epsilon}$ for any fixed positive exponent loss, in the usual reading of the power inequality. The formal statement uses only count powers. The degree still grows with $k$. **Ordinary abc remains open.**

## An exact comparison for one sum

Hold the two powers $x,y$ fixed. [AbcCapacity](AbcCapacity.lean#L20) tests any listing of distinct positive $j$ with $jy<x$. For positive $y$ the [exact criterion](AbcCapacity.lean#L30) for capacity at most $W$ is

$$x\le (W+1)y.$$

If this fails, the first $W+1$ positive counts all qualify. Conversely, if it holds, each qualifying $j$ has a predecessor below $W$. Equal predecessors force equal labels, so [the count comparison](AbcPigeon.lean#L20) applies. This includes the cases of equality and $W=0$.

[Applying the same criterion twice](AbcCapacityLaws.lean#L18) shows that a bound on the full listing forces $c^k\le (W+1)r^k$ at every pair. For the ceiling listing it forces $Y^k\le (W+1)r^k$. In particular, on $1+1=2$ the original test admits no label, while the relaxed test already needs $Y^k\le (W+1)2^k$. [At $k=2d$](AbcCeilingObstruction.lean#L18), every $Y>4$ admits all labels through $Y^d$ on that single pair. No fixed degree can suffice for the larger listing at every exponent.

## How a large label reduces the cost of the sum

The [earlier count](MASS.md) reserves enough places for all radicals through the height ceiling, even at the largest allowed label. Here the leading position of $j$ itself lowers that ceiling.

Fix $k,u>0$. The [constructed indices](AbcBucketIndices.lean#L24) are

$$F=3k,\quad N=F-2,\quad m=Nu+5,\quad v=ku,\quad d=m-u.$$

The construction gives $0<v<m$ and $d>0$. For labels satisfying $j^m\le Y^v$, the [count theorem](AbcBucketSparse.lean#L30) gives a sublinear bound even with the common ceiling. For every $L$ and all sufficiently large $Y$ there is a bound $W$ with $LW<Y$. For instance $k=1$ allows $j^{u+5}\le Y^u$, and $k=2$ allows $j^{4u+5}\le Y^{2u}$.

1. **Choose one base.** Put $q=3m$, $\ell=2q+F+3$, $t=m\ell$, $x=u\ell$ and $h=3t=q\ell$. Take the least $B$ with $Y\le B^h$. As in the [height comparison](AbcSparse.lean#L57), the threshold makes $B$ greater than $h$ and $2$ and ensures $LB^{h-1}<Y$.
2. **Read the label first.** Put $R=B^F$. [Scaling the label test](AbcBucketLength.lean#L64) by $3\ell$ gives $j\le R^x$. Its leading position $z$ in base $R$ satisfies $R^z\le j<R^{z+1}$, so $z\le x\le t$. Write $p=t-z$. The [radical comparison](AbcBucketRadical.lean#L31) uses
   $$R^z r^k\le jr^k<Y^k\le (B^{3t})^k=R^z(B^{3p})^k.$$
   Thus $r\le B^{3p}$ suffices as the new ceiling. The two orders of taking powers agree in the [common factor](AbcBucketRadical.lean#L17).
3. **Pay for the label with the shorter description.** The [two columns](CENSUS.md#two-columns-suffice) now need $K=2(p+q)+4\ell+1$ places. Each increase of $z$ costs $F$ places for $j$ and saves two on the columns. The [choice of $\ell$](AbcBucketLength.lean#L21) gives $2q+4\ell+F+3=5\ell$. The [width proof](AbcBucketWidth.lean#L24) accounts for the remaining places by
   $$F(z+1)+K+2+N(x-z)=h.$$
   The two reserved places cover the final tag and the passage to arbitrary height cutoffs.
4. **Decode in reverse.** For a code $P<B^K$ of the two columns, [form](AbcBucketCode.lean#L18) $B(R^{z+1}P+j)+z$. Since $z<B$, division by $B$ recovers $z$. The next division has determined modulus $R^{z+1}$ and recovers $P$ and $j$. The ordered pair follows from $P$. Thus no two distinct entries share a code. The [entry construction](AbcBucketEntry.lean#L22) and the listing bound give $W=B^{h-1}$.

## Sums covered by the sublinear bound

Return to the actual height $c$. Any surviving label above the cutoff satisfies

$$c^{ku}\le Y^v<j^m,\qquad j^m(r^m)^k<(c^k)^m.$$

Since $m=u+d$, [comparison on this same sum](AbcTightRadical.lean#L19) forces $r^m<c^d$. The [two sides](AbcRadicalSplit.lean#L31) exhaust every entry and are [disjoint](AbcRadicalSplit.lean#L44) even with different representatives for the sum and radical.

For **all** sums with $c^d\le r^m$, the [sublinear count](AbcBucketLaws.lean#L37) therefore includes every label. At $k=1$ this condition is $c^5\le r^{u+5}$. The parameter $u$ is arbitrary and fixed before the height threshold. On the strict side $r^m<c^d$, [an eventual bound below $Y$](AbcBucketLaws.lean#L29) for every exponent would suffice for abc. [The converse](AbcBucketLaws.lean#L84) also holds. The [height implication](AbcVaryingCut.lean) allows the label cutoff to change with the exponent.

## Removing the cutoff on all sums

Use the sublinear bound at the first exponent with indices $u+5,u$. For $T=Y^k$ choose [the least $C$](AbcEnlarge.lean#L17) satisfying $T^{u+5}\le C^u$. Then $Y\le T\le C$. Every ceiling entry at $k$ satisfies

$$jr\le jr^k<T\le C,\qquad j^{u+5}\le T^{u+5}\le C^u.$$

Thus [every entry](AbcCeilingTransfer.lean#L20) qualifies at the first exponent with the enlarged cutoff $C$. Its listing has length at most some $W<C$. By minimality of $C$, $W^u<T^{u+5}$. [The threshold for $Y$](AbcFullCount.lean#L18) here depends only on $u$ and works for every positive $k$. The bound $W$ may depend on $k$.

For fixed $k,u$ repeat with $ku$ in place of $u$. Comparing the two orders of exponentiation in $W^{ku}<(Y^k)^{ku+5}$ [gives](AbcFullCount.lean#L47) $W^u<Y^{ku+5}$. In this sharper form the threshold can depend on both $k$ and $u$.

The [full proof of the count](AbcFullCount.lean#L47) reaches 126 declarations in the abc package, including itself. The [dependency tests](test_abc.py) exclude the uniform bound, the exceptional-height bound and the open count estimates from this derivation. The proof uses the multiplicity bound [derived for a remainder](AbcGroups.lean#L47) when constructing the two columns. No such hypothesis occurs on the input. All parameters come from the recovered sums, products and powers. The choice of a base and how to divide its places is auxiliary. The test itself only concerns listings of the observed labels.

## The remaining degree problem

[One sufficient condition](AbcDegreeRatio.lean#L43) asks for each positive $L$ to have **one** pair of positive counts $m,D$ with $LD\le m$ and a threshold $Z$. For every $Y>Z$ the actual-height listing at $m$ must have a bound $W<Y^D$. The pair and threshold must work across all sums.

Take an exception $r^{k+1}<c^k$ and choose $L=k+1$. The [power comparison](AbcFixedDegree.lean#L27) gives all $c^D$ labels through $c^D$ at exponent $(k+1)D$ and cutoff $Y=c$. They [persist at $m$](AbcDegreeRatio.lean#L18) since $r<c$. The proposed count bound forces $c\le Z$. Conversely abc would already give $D=1$ by the [earlier height argument](MASS.md#the-open-estimate). The [public theorem](AbcMomentLaws.lean#L23) proves the equivalence. It also proves the equivalence for any single fixed positive degree required to work at every exponent.

The unrestricted estimate above gives an exponent slightly above $m$ for the count at $m$. The open problem requires ratios $D/m$ arbitrarily close to zero. The example at $1+1=2$ rules out reaching those ratios while retaining the common ceiling in the label test.
