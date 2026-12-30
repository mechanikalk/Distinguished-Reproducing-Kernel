# How many exceptional sums can occur?

The [common count bound](AbcSparse.lean#L21) applies to **all** coprime positive sums, with arbitrary prime multiplicities. Write $r=\operatorname{rad}(abc)$ and let $\mathcal R(H,R)$ consist of the ordered triples

$$a+b=c,\qquad \gcd(a,b)=1,\qquad c\le H,\qquad r\le R.$$

For every positive count $L$ there is a threshold $Z$ such that at **every** $Y>Z$ a positive count $W$ satisfies

$$L W<Y,\qquad \#\mathcal R(Y,Y)\le W.$$

If $r^{k+1}<c^k$ then [necessarily](AbcSparse.lean#L31) $r<c$. The single set $\mathcal R(Y,Y)$ therefore contains every such exception up to height $Y$, even if the exponent can vary from sum to sum. The same $Z$ and $W$ work simultaneously at all exponents. The comparison is with the **number of heights**, even though different ordered sums at a single height are counted separately.

This leaves the uniform abc bound open. For each fixed $k$ the [height criterion](AbcTail.lean#L102) needs a bound on the **last** exception. A small proportion can persist at arbitrarily large heights. There are already [arbitrarily large linear failures](AbcReturn.lean#L29) inside the larger set counted here. Those failures do not establish unbounded exceptions at any fixed positive $k$.

[Counting multiples](MASS.md) gives a way to detect one exceptional sum at its own height. The estimate below extends to a growing range of multiples. A bound for the remaining multiples would settle the height problem.

## Recovering a count comparison

[AbcAtMost](AbcCensus.lean#L22) tests a listing indexed by the counting rows below $n$. Each index must represent at least one triple in the set, and indices representing the same triple up to rows must agree. The conclusion is $n\le W$. This formulation needs no chosen enumeration, canonical factorization or external cardinality function.

The [finite comparison](AbcPigeon.lean#L20) is proved by count induction. Suppose each source row below $n$ has an image below $W$, and images shared by two rows force those rows to agree. Reserve an image of the last source. Drop that source and the last target. If a remaining source used the last target, redirect it to the reserved image. Comparison of the target rows decides when to redirect. The reserved image could not have belonged to a different source. The reduced relation satisfies the same separation condition. [Applying this argument](AbcCensus.lean#L39) to the relation between indices and codes needs only the existence and decoding properties below.

## Two columns suffice

Choose a positive number of slots $\ell$, counts $p,q$ and a base $B$ larger than both $2$ and $2(p+q)$. The [two independent ceilings](AbcSpan.lean#L20) and the available number of codes are

$$H=B^{q\ell},\qquad R=B^{3p},\qquad W=B^{2(p+q)+4\ell+1}.$$

[The construction](AbcSurvey.lean#L29) supplies the exponents, bases above any prescribed count, and powers. At every such base it proves $\#\mathcal R(H,R)\le W$. No member of $\mathcal R$ has to supply a description. The [extraction step](AbcExtract.lean#L19) removes full powers and proves a multiplicity cap on the remainder. It accepts arbitrary multiplicities in the input.

1. **Measure the three columns together.** For any member, [group each term](AbcGrouped.lean#L70) into $\ell$ factors $g_j$ with term $\prod_j g_j^j$. If $S$ is the product of all the $g_j$ in all three columns, $S^\ell\mid r^\ell abc$. Thus [the height comparison](AbcVolume.lean#L17) gives

   $$S^\ell\le R^\ell H^3=\big(R(B^q)^3\big)^\ell,\qquad S\le B^{3(p+q)}.$$

   Each [leading position](DIGITS.md) $h_j$ satisfies $B^{h_j}\le g_j<B^{h_j+1}$. If $x,y,z$ are their sums in the three columns, then $B^{x+y+z}\le S$. [Reading both inequalities](AbcSpan.lean#L48) gives $x+y+z\le3(p+q)$.
2. **Choose two columns.** [Some pair](AbcWidthPair.lean#L17) has total at most $2(p+q)$. If the last or middle column reaches $p+q$, omit it. If neither does, use those two. The sum will recover the missing term, including its location.
3. **Record the values.** Start with a [tag](AbcLabel.lean#L18) of $0,1,2$ for the pairs $(a,b),(a,c),(b,c)$ respectively. In each chosen column [append](AbcWord.lean#L19) the factors in increasing slot order. For a factor $g$ with leading position $h$, replace the current count $i$ by

   $$B\big(B^{h+1}i+g\big)+h.$$

   The pair bound makes $h<B$. A slot uses [exactly the allowance](AbcWordLength.lean#L19) of $h+2$ places. Including the tag, [two columns](AbcWordPair.lean#L18) fit within $2(p+q)+4\ell+1$ places. The final count is strictly less than $W$.
4. **Read backwards.** The remainder modulo $B$ gives $h$, hence the divisor $B^{h+1}$ for the next division. Its remainder gives $g$ and its quotient gives the preceding count. [Division uniqueness](AbcWord.lean#L67) recovers each term and the initial tag. [The tag and the sum](AbcLabel.lean#L38) now determine all three rows in order. Different layouts of the same triple can yield different codes. Distinct triples cannot share a code.

The previous [finite family of patterns](DIGITS.md#a-finite-family-at-every-index) recorded the positions, leaving the factor values and base free. Here the base is common across the whole range, and the factor values themselves are recovered. Using two columns is what leaves room to pay for recording the positions.

## Bounds at fixed exponents

For any positive $k,\ell,t$ take $p=t\ell k$ and $q=3t(k+1)$. Then $R^{k+1}=H^k$. [The common power](AbcWidthCutoff.lean#L18) and [the strict inequality](AbcWidthCutoff.lean#L56) put all the exceptions below the radical ceiling. In particular, [the count at this scale](AbcSurvey.lean#L44) satisfies

$$\#\{c\le B^{3t\ell(k+1)},\ r^{k+1}<c^k\}
\ \le\ B^{2t\ell k+6t(k+1)+4\ell+1},$$

where the set counts ordered coprime sums. The base must satisfy the preceding size requirement. The formula uses powers and comparisons of counts throughout.

## Passing from exact powers to every height

[Take](AbcSavingWidth.lean#L48) $\ell\ge12$, $q=3\ell$ and $p=\ell^2$. The two ceilings now agree. Write

$$h=3\ell^2,\qquad j=2\ell^2+10\ell+1.$$

The difference before the last place is $(\ell-10)\ell>1$, so $j<h$. The proof [constructs such lengths](AbcSavingWidth.lean#L22) above any prescribed count.

Fix $L$. Choose $A$ above the base requirements and above $L2^j$. Take $Z=A^h$. For every $Y>Z$, let $B=b+1$ be the [least base](AbcSparse.lean#L42) with $Y\le B^h$. Then $A<B$, $b^h<Y$ and $B\le2b$. [The comparison](AbcCeilingPower.lean#L19) gives

$$L B^j\le L2^j b^j\le b^{j+1}\le b^h<Y.$$

[Set $W=B^j$](AbcSparse.lean#L92) and apply the bound at $B^h$ to the smaller range $\mathcal R(Y,Y)$. No selection of the base or threshold depends on the individual triple. The [public result](AbcCensusLaws.lean#L57) supplies both the fixed-exponent counts and the common estimate.
