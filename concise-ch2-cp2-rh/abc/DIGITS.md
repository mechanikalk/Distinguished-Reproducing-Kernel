# How a height bound for fixed digit lengths would give abc

**This route chooses a digit representation.** Exact return has not singled out this representation. The missing theorem on this route is a bound on the heights at one arbitrary fixed pattern. [The Lean equivalence](AbcPatternBound.lean#L54) proves that this would suffice and that ordinary abc implies such bounds. It supplies no height bound for an arbitrary surviving pattern.

The starting point is the [grouped height question](AbcGroupBound.lean#L22). The digit comparison in [§4.2 of *The abc conjecture*](https://mathcommunity.github.io/oai-math-revised/papers/The-abc-conjecture-December-11-2026/paper.pdf#page=18) suggested testing the sizes of the factors simultaneously. All the comparisons here use division, powers and count induction recovered from the common input. No logarithm, real exponent, native list, result from the paper or external choice principle enters the proof.

## Set the scale before seeing a triple

Let $a+b=c$ be a positive sum. For each of the three terms $n$, use $L$ positive factors in the form

$$n=\prod_{i=1}^L g_i^i,\qquad s_n=\prod_{i=1}^L g_i,\qquad S=s_a s_b s_c.$$

The grouped question at $m>0$ uses $L=m+1$ and tests $S^L<c^m$. A prime can occur arbitrarily often in a factor. For this index the [construction](AbcBudget.lean#L19) takes

$$D=m+L(3L+1),\qquad K=D-1,\qquad H_0=(2^D)^D.$$

Here $m$ is the grouped index and $K$ the digit comparison index. The exponents and threshold are independent of the triple. The witnesses in the Lean proof construct these choices. The [public compression statement](AbcDigitLaws.lean#L19) only needs existence.

Above $H_0$ one can [choose a single base](AbcRadix.lean#L94) $B>1$ for the three terms with

$$B^D\le c\le B^{D+1}.$$

[Descent](AbcRadix.lean#L32) starts at $c$ and finds the first $R$ whose $D$th power reaches $c$. The [comparison](AbcRadix.lean#L67) $R\le x\iff c\le x^D$ forces $R$ uniquely up to row equality. Take $B=R-1$. As $c>(2^D)^D$, we have $B\ge2^D$ and hence $c\le(B+1)^D\le(2B)^D\le B^{D+1}$. The two weak inequalities defining [AbcScale](AbcRadix.lean#L87) need not select a unique base. All bases passing them are allowed in the remaining question.

## What the digits measure

[AbcDigits](AbcDigits.lean#L18) starts with a nonzero leading digit and appends a remainder to the right at each step. The leading position $h_i$ starts at zero, so $g_i$ has $h_i+1$ digits, including when $g_i=1$. [Division with remainder](AbcDigits.lean#L31) constructs the expansion. [The exact test](AbcDigitLaw.lean#L45) is

$$B^{h_i}\le g_i<B^{h_i+1}.$$

[The position is unique by rows](AbcDigitLaw.lean#L63). The comparisons include carries at a power of the base. For example in base 3, the leading positions of 8 and 9 are respectively 1 and 2. This numerical illustration is outside the Lean proof.

[AbcLayout](AbcLayout.lean#L22) accumulates both products and both sums of positions in the same steps. For each term write

$$U_n=\sum_{i=1}^L i h_i,\qquad V_n=\sum_{i=1}^L h_i,\qquad T=\sum_{i=1}^L i.$$

Every grouping has [such a layout](AbcLayout.lean#L38). Every layout gives back a grouping. The [product comparisons](AbcLayout.lean#L81) and [weighted upper bound](AbcTop.lean#L62) give

$$ B^{U_n}\le n\le B^{U_n+T},\qquad B^{V_n}\le s_n\le B^{V_n+L}. $$

The first upper bound is strict when $U_n+T$ is positive. Since each term is at most $c$, [each column](AbcColumns.lean#L30) satisfies $U_n\le D+1$.

## A strict deficit in the number of digits

Let $V=V_a+V_b+V_c$ and $Z=V+3L$. The latter counts all digits of the factors, including one leading digit per factor. The base takes one further coordinate. [The shared product comparison](AbcColumns.lean#L54) gives $B^V\le S\le B^Z$. For a grouped exception,

$$ B^{LV}\le S^L<c^m\le B^{m(D+1)}.$$

[Reflection of strict order](AbcIndices.lean#L45) gives $LV<m(D+1)$. Adding $L(3L+1)$ to both sides now gives

$$L(Z+1)<m(D+1)+L(3L+1)=LD.$$

Thus $Z+1<D$, equivalently $Z<K$. This [compression](AbcCompress.lean#L43) uses no coprimality. The threshold $H_0$ only covers the initial range needed to choose the scale. It does not bound the compressed triples.

Conversely, suppose a coprime positive sum has [such a description](AbcColumns.lean#L68) at any positive $K$, with $D=K+1$. Here $L$ can be any slot count satisfying the description, which forces $3L\le Z<K$. Every grouping retains all prime images, so $r=\operatorname{rad}(abc)$ divides $S$. Hence

$$r\le S\le B^Z<B^K,\qquad r^D<(B^K)^D=(B^D)^K\le c^K.$$

This is an [ordinary exceptional triple](AbcSaving.lean#L20). In this direction there is no large-height assumption. These two implications together with the earlier grouped reduction give [the equivalence with the digit bound](AbcCompress.lean#L95).

## A finite family at every index

In [AbcEncoded](AbcEncoded.lean#L23) the factor digits still use the common base $B$. A second division graph records the leading positions in base $K$. Start at zero. For each position $h_i$, form the next code by multiplying the previous code by $K$ and adding $h_i$. This is legal since each $h_i$ is at most $V_n$ and $V_n<K$. The slot count $L$ remains part of the pattern, so leading zero positions are retained.

[Appending one position](AbcSlot.lean#L18) raises the code bound from $K^{i-1}$ to $K^i$. [Decoding](AbcSlot.lean#L42) a step recovers the preceding code and remainder uniquely up to rows. [Reading the code](AbcPositions.lean#L53) forces both $U_n$ and $V_n$ independently of the base and factor values. Different groupings of one integer may have different codes.

A [pattern](AbcPattern.lean#L21) consists of $L$ and three codes. For a short description $L\le K$. At that index [one box](AbcPatternLaws.lean#L18) covers all patterns needed for the equivalence,

$$0\le L\le K,\qquad 0\le A,C,E\le K^K.$$

Each short description has a pattern in that box. Forgetting a pattern recovers a short description. The bound on the three codes is deliberately weak at the upper endpoint to use inclusive count intervals.

[AbcPatternBound](AbcPatternBound.lean#L28) fixes $K$ first, then asks for a height bound at each tuple $(L,A,C,E)$. The bound must work for every representative of the four tuple rows, every realizing base $B$, and every coprime sum and choice of factor digits realizing them. Bounds can differ across patterns. [Count induction](AbcFinite.lean#L18) combines a bound for an interval with a bound for the next row by addition. Applying it [four times](AbcFinite.lean#L46) gives one positive bound for the whole box. The resulting [uniform bound at $K$](AbcPatternBound.lean#L44) depends on proving the individual bounds. This argument needs neither a simultaneous choice of all the bounds nor an inference from the impossibility of an infinite sequence.

## Which patterns can survive?

Write $P_n=U_n+T$ for the weighted digit length of a term. The [test on the codes](AbcBalance.lean#L51) refers to no height or factor values. At any positive $K$, every realized pattern [must satisfy](AbcBalance.lean#L59)

$$P_c>D,\qquad P_a>K\ \text{or}\ P_b>K,\qquad U_a,U_b,U_c\le D+1.$$

Indeed, $B^D\le c$ requires $P_c>D$ by the [strict upper bound](AbcTop.lean#L102). If both summands were below $B^K$, their sum would be below $2B^K\le B^D$. [One must reach $B^K$](AbcBalance.lean#L22), so the corresponding weighted length exceeds $K$. The triangular contribution is [unique by rows](AbcTop.lean#L37). The test therefore excludes a failing pattern at **all** heights, across all bases and digits. Passing the test supplies no triple.

The remaining problem is to construct a positive height bound for every fixed tuple. An excluded tuple admits the unit bound. To split the construction into passing and failing cases one would need a decision procedure for the test. Alternatively, construct a bound for every tuple and apply the test only to actual realizations when proving the estimate. Finiteness of the code box alone cannot do this because the base $B$ can grow. Nor does the deficit $Z+1<D$ prove that a particular coprime sum cannot have an unusually short description. A proof needs a further constraint on the values satisfying the sum. A counterexample would need an actual unbounded family at one fixed index.

## From patterns to actual values

[Counting the sums](CENSUS.md) uses one base throughout a range of heights. The two shortest columns suffice to recover the three terms. Recording each factor and its leading position allows direct decoding and yields a common count bound across all exponents. This addresses how many exceptions can occur within the range. It leaves the fixed-pattern height question open.
