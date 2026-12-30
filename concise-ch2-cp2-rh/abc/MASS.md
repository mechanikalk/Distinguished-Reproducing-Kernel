# Counting how far a sum exceeds its radical

A single exceptional sum can be invisible in a [count of sums](CENSUS.md) even at its own height. Can we detect it by comparing more multiples of the same two rows? This is a choice of question. The datum supplies the comparisons and forces their agreement. No probability measure or preferred weighting is assumed.

Take a coprime positive sum $a+b=c$, write $r=\operatorname{rad}(abc)$ and fix a cutoff $Y\ge c$. At exponent $k$ use one [entry](AbcMass.lean#L21) $(a,b,j)$ for every positive count $j$ with

$$j r^k<c^k.$$

The first two rows already determine $c$. An entry requires [both $r<c$ and $j<c^k$](AbcMass.lean#L28). The strict test excludes equality even when one power divides the other. All counts here use [AbcAtMost](AbcCensus.lean#L22). A bound $W$ means that any listing of distinct entries up to row agreement has length at most $W$. This requires neither an enumeration of all solutions nor a choice of representatives.

## Two readings of the same entry

[The three motion images](AbcGapImage.lean#L41) select the generator $u$ of the accepted gaps at multiplier $r$. It satisfies $ru=(ab)c$. The [comparison for every $j$](AbcMassGap.lean#L19) is exact,

$$j r^k<c^k \quad\Longleftrightarrow\quad j(ab)^k<u^k.$$

After multiplication by $(ab)^k$ on the left and by $r^k$ on the right the tests agree. Both multipliers are positive. [The witnesses](AbcMassGap.lean#L54) include the same $u$ and four powers before any motion representatives or $j$ are specified. This relates the new question to a generator already determined by the image tests.

## An unconditional count for a growing range

For every $\ell\ge12$ the [width construction](AbcMassLaws.lean#L25) supplies $h,v$ with

$$h=3\ell^2,\qquad d=2\ell^2+10\ell+1,\qquad d+v+1=h,\qquad v\ge\ell.$$

Here $d$ denotes the number of places used by the [two columns](CENSUS.md#two-columns-suffice). The [small labels](AbcMass.lean#L45) satisfy $j^h\le Y^v$. For every count $L$ there is a positive $Z$ such that for **every** $Y>Z$ one positive $W$ with $LW<Y$ bounds the number of these entries at **each** $k$. The same $Z,W$ work across exponents. The estimate allows arbitrary multiplicities on all three terms.

1. The [width calculation](AbcSpareWidth.lean#L18) leaves $v=\ell^2-10\ell-2$ places for the label and one more place. For example, $\ell=12$ gives $h=432$, $d=409$ and $v=22$.
2. Choose [the least base](AbcSparse.lean#L57) $B=b_0+1$ with $Y\le B^h$. The threshold makes this base large enough for the two columns and ensures $L2^{h-1}\le b_0$.
3. [Comparing powers](AbcLight.lean#L23) gives $j^h\le Y^v\le (B^v)^h$, so $j\le B^v$. The ordered sum has a code $p<B^d$ since $r<c\le Y$. [Appending the predecessor](AbcLabelCopies.lean#L19) gives a code $B^v p+(j-1)<B^{h-1}$. Equal codes force equal labels and equal ordered sums by rows, even if a sum admits many codes.
4. [The count proof](AbcLight.lean#L56) uses $W=B^{h-1}$. The extra place ensures $LW\le L2^{h-1}b_0^{h-1}\le b_0^h<Y$ for every cutoff above $Z$.

The [width proof](AbcMassLaws.lean#L25) reaches 120 declarations in this package, including itself. Its dependencies include `AbcCap` through [grouping](AbcGroups.lean#L47). At step $m+1$, [extraction](AbcExtract.lean#L19) writes an arbitrary positive $n$ as $q^{m+1}d_0$ and **proves** the bound $m$ on each multiplicity in $d_0$. The induction uses this bound on the remainder. No bound on the multiplicities of the input $n$ is required. The width proof uses neither the height criterion nor a bound on the large labels.

## What a single exception forces

Suppose $r^{k+1}<c^k$. At $Y=c$ the [successor exponent](AbcMassLift.lean#L25) gives $c$ distinct entries from this one sum. For $1\le j\le c$,

$$j r^{k+1}\le c r^{k+1}<c^{k+1}.$$

Even the [large labels](AbcHighLift.lean#L17) with $Y^v<j^h$ suffice. Set $m=2(k+1)$ and $j=c+i$ for $0\le i<c$. Since $c\ge2$ and $v<h$, we have $c^v<c^h\le j^h$ and $j\le c^2$. Thus

$$j r^m\le (c r^{k+1})^2<c^m.$$

[Cancellation](AbcHighLift.lean#L29) distinguishes all $c$ indices. If the number of large entries at the fixed exponent $m$ is eventually strictly below $Y$, this excludes every such exceptional height beyond that threshold.

Conversely, a large entry at $k$ gives $r<c\le Y\le Y^v<j^h$. [Raising the comparison](AbcMassPower.lean#L18) forces

$$r^{kh+1}\le (j r^k)^h<c^{kh},\qquad Y<j^h<c^{kh}.$$

[Both conclusions](AbcHighException.lean#L21) hold for the original sum. If its exceptional height at $kh$ is bounded by $C$, then $Y<C^{kh}$. Consequently [above that threshold](AbcHighException.lean#L50) every remaining entry is small. The unconditional estimate then [bounds all entries](AbcMassLimits.lean#L27).

[Recomputing the radical ceiling for each label](MOMENTS.md) extends the growing range above. It also yields a bound on all labels with an exponent that still depends on $k$.

## The open estimate

[The public proof](AbcMassLaws.lean#L59) combines these implications with the [height criterion](AbcTail.lean#L102). Each of the following statements is equivalent to ordinary abc in the recovered counts. **All three remain open.**

* For each positive $k$, [all entries](AbcMassLift.lean#L17) eventually have a count bound $W<Y$.
* For each positive $k$ and each $L$, [all entries](AbcMassLimits.lean#L19) eventually have a count bound $W$ with $LW<Y$.
* For each positive $k$, [the large entries alone](AbcHighLift.lean#L21) eventually have a count bound $W<Y$, for the supplied widths.

In the last statement one threshold must work for **all** larger $Y$ and every ordered sum at that exponent. Bounding the number of sums alone leaves the number of labels per sum uncontrolled.

There is a concrete obstruction to making this threshold independent of $k$. The [moving exponent example](AbcMovingIndex.lean#L30) fixes a sum $1+b=c$ with $2r<c$. For every $Y\ge c$, take $k=2Y$. Each $j=Y+i$ with $0\le i<Y$ satisfies $j\le k\le 2^k$, hence $j r^k<c^k$, and $Y^v<j^h$. This one sum supplies at least $Y$ large entries. Its exponent varies with the cutoff, so the fixed-exponent question remains open.
