# Counting by the repeated part of the height

Fix a positive count $k$, write $\ell=k+1$, and let $a+b=c$ be a positive coprime sum. Put

$$A=\operatorname{rad}(a),\quad B=\operatorname{rad}(b),\quad E=\operatorname{rad}(c),\quad
T=AB,\quad r=\operatorname{rad}(abc)=TE,\quad c=Ez.$$

The [earlier comparison](SLOPES.md) fixes the three remaining factors $a/A,b/B,z$ and gives at most $k$ exceptions in each class. It leaves the number of occupied classes open. What happens if we allow **all three factors to vary**, putting a ceiling only on $z$?

## What the count covers

For a chosen $Y$ count each ordered triple $(a,b,j)$ with $z\le Y$ and positive $j$ satisfying

$$(jr)^\ell<c^k.$$

The [entry test](AbcOutputEntry.lean#L20) uses the actual sum $c$. It gives no ceiling to $c$ or either summand. Even for one sum, different multipliers count separately. At $j=1$ it includes every [ordinary exception](AbcOutputEntry.lean#L26) with $z\le Y$. The [counting rule](AbcCensus.lean#L22) bounds every listing without repetitions up to row agreement.

**For each fixed $k$, this count grows sublinearly in $Y$.** For every positive $L$ and all sufficiently large $Y$ the [public result](AbcOutputLaws.lean#L20) supplies a bound $W$ with $LW<Y$. It works across all multiplicities. The same bound applies to the ordered sums at $j=1$ and to the entries at any one specified $z\le Y$.

There is also a [power estimate](AbcOutputCount.lean#L46). For every fixed count $D\ge2$ and every $L$, all sufficiently large $Y$ have a bound $W$ with

$$L W^{(k+1)D}<Y^{kD+3}.$$

The exponent ratio is $k/(k+1)+3/((k+1)D)$. It approaches $k/(k+1)$ as the scale $D$ increases. The threshold may depend on $D$. For $D=3$ both powers have the same exponent, so [using $L^{3(k+1)}$](AbcOutputSparse.lean#L29) as the prescribed multiplier gives the sublinear result.

## Keeping the contribution of the height radical

The same three prime images determine the individual radicals and [their product](AbcSplitRadical.lean#L66). Put $R=jT$. The [exact comparison](AbcOutputHeight.lean#L20) is

$$(jr)^\ell<c^k\quad\Longleftrightarrow\quad R^\ell E<z^k.$$

The [proof](AbcOutputEntry.lean#L32) cancels $E^k$ on both sides. The last copy of $E$ on the left matters. It implies $E<z^k$ and hence $c<z^\ell$. It also pays for the two summands when they are described together.

For example $1+80=81$ has $A=1,B=10,E=3,z=27$. At $k=4$ and $j=1$, the comparison reduces to $10^5\cdot3<27^4$. The sum therefore contributes at $Y=27$, well below its height of 81. This example is ordinary arithmetic illustrating the test outside Lean.

## Describing both summands and the multiplier

Take $m=\ell D$ and $v=kD+2$. For each summand use the [existing grouping](AbcGrouped.lean#L41) with $m$ positions. In each column the product of the factors raised to their position numbers recovers the term. Let $S$ be the product of all factors in the two columns, each taken once. The grouping constructs $S^m\mid T^m ab$. Thus [scaling by $j^m$](AbcOutputCost.lean#L18) gives

$$(jS)^m\le R^m ab\le R^m c^2.$$

The two powers of the height are absorbed in the [next comparison](AbcOutputBudget.lean#L18), since $D\ge2$ and $E$ is positive.

$$R^m c^2=(R^\ell)^D E^2 z^2\le (R^\ell E)^D z^2\le z^{kD+2}\le Y^v.$$

[Both columns are supplied](AbcOutputColumns.lean#L23) for every entry. There is no multiplicity restriction on the input. The grouping uses the cap already proved on the remainder of the internal extraction.

Choose an auxiliary digit base $b_0>1$ and a scale $t$ with $Y\le b_0^{tm}$. Then [comparison after raising to $m$](AbcOutputEncode.lean#L22) gives $jS\le b_0^{tv}$. The leading positions of $j$ and all factors together sum to at most $tv$. Choose $b_0>tv$ as well.

[Start the code with $j$](AbcOutputWord.lean#L18). Each factor of leading position $h$ occupies $h+1$ places, followed by one place recording $h$. Two columns of $m$ factors each need at most $K=tv+4m+1$ places, including the initial multiplier. [Two successive decodings](AbcOutputCount.lean#L21) recover $b$, then $a$ and the initial $j$. Thus $W=b_0^K$ bounds any listing. The [unit label](AbcOutputCount.lean#L33) gives the bound for the original sums because the two summands determine the height.

To handle every sufficiently large cutoff, [take $t=4m+2$](AbcOutputWidths.lean#L22). Then $t(v+1)=K+1$ and

$$Km<(tm)(v+1).$$

Use the [internal ceiling construction](AbcOutputCeiling.lean#L18) on $Y^{v+1}$ with these two indices. The same base gives $Y\le b_0^{tm}$ and $L(b_0^K)^m<Y^{v+1}$, as required. This choice of encoding is auxiliary. The entry test and the numerical comparison use only recovered counts, products, powers and order.

The [power estimate](AbcOutputCount.lean#L54) reaches 102 declarations from the abc package, including itself. The [sublinear estimate](AbcOutputSparse.lean#L29) reaches 107. The [dependency checks](test_abc.py) exclude the uniform bound, the bound on exceptional heights and both open estimates below from the proof of the power estimate. The earlier bound on the multiplicity of a remainder enters through the construction of the groups. No multiplicity cap occurs in the entry test.

## The open estimate at one value of z

The [height comparison](AbcOutputHeight.lean#L62) reduces ordinary abc to bounding $z$ on all exceptions at each fixed exponent. One direction uses $z\mid c$. The reverse direction uses $c<z^\ell$ and the [earlier exceptional-height theorem](AbcTail.lean#L102).

There is a more specific counting target. For every fixed positive $k$ and all sufficiently large $z$, count only the [entries with that exact $z$](AbcOutputSlice.lean#L17). Can one supply a bound $W$ with

$$(W+1)^{k+1}\le z\,?$$

[This is equivalent to ordinary abc](AbcOutputRoot.lean#L47). Given the output bound on exceptions, every sufficiently large $z$ has [an empty listing](AbcOutputEmpty.lean#L28). Conversely suppose $r^{k+1}<c^k$. Squaring the strict inequality shows that at exponent $2k+1$ the same sum [admits every multiplier](AbcOutputLift.lean#L18) with $j^{2k+2}\le z$, since $z\le c$. At its own $z$, the proposed bound at that exponent would admit the $W+1$ distinct labels through $W+1$ and allow [at most $W$](AbcOutputSlice.lean#L31). Therefore such an exception must have bounded $z$.

The proved estimate controls the cumulative listing up to $Y$. For $k>1$ its limiting exponent $k/(k+1)$ is strictly larger than $1/(k+1)$, the exponent needed at a single $z$. At $k=1$ the positive loss at every fixed $D$ also leaves the required comparison open. The cumulative count alone does not bound the last occupied value of $z$. [Comparing three possible descriptions at one exact value](SLICES.md) improves the exponent for ordinary exceptions and gives the desired square bound at $k=1$ for all labels when $z\le\operatorname{rad}(z)^N$ for any fixed $N$. The threshold depends on $N$.
