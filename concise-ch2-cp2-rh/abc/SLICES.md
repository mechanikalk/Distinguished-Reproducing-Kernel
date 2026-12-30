# Counting at one repeated factor of the height

Let $a+b=c$ be an ordered coprime positive sum. Remove one copy of each prime from $c$ and call the result $z$. The [cumulative estimate](OUTPUT.md) counts all entries up to a specified $z$. At **one exact value** of $z$ the prime images tell us more.

Write
$$
A=\operatorname{rad}(a),\quad B=\operatorname{rad}(b),\quad
E=\operatorname{rad}(c),\quad G=\operatorname{rad}(z),\quad
T=AB,\quad r=TE.
$$

Fix $k>0$ and put $\ell=k+1$ and $h=2\ell+1$. Count entries $(a,b,j)$ with the specified $z$ and positive label $j$ satisfying $(jr)^\ell<c^k$. A count bound applies to every [listing without repetitions](AbcCensus.lean#L22) up to equality of rows.

## What is proved

For every sufficiently large $z$ there is a [common bound](AbcSliceSavings.lean#L22) $W$ with
$$(W+1)^\ell<z^k.$$

It covers all three [collections](AbcSliceBounds.lean#L39) below.

- Every ordinary exceptional sum at $z$, meaning $r^\ell<c^k$.
- Every qualifying entry at $z$ with $j\le G^2$. Several labels on the same sum count separately.
- **All** qualifying entries at $z$ whenever $z^k\le G^h$.

A [second estimate](AbcSliceWideCount.lean#L22) covers every qualifying label whenever $z\le G^N$, for **any fixed $N$**. It also gives $(W+1)^\ell<z^k$. Its threshold can depend on $N$.

At $k=1$ the [two estimates together](AbcSliceFirst.lean#L22) give $(W+1)^2<z$ for all ordinary exceptional sums at each sufficiently large $z$. For any fixed $N$ the same $W$ can cover every label when $z\le G^N$. In particular this holds if each prime in $z$ occurs at most $N$ times, since then $z\mid G^N$. The ordinary sums and the labels through $G^2$ have no multiplicity restriction.

There is a finer [power bound](AbcSliceCount.lean#L20). Fix any scale $s\ge0$, positive grouping length parameter $D$ and multiplier $L$. For all sufficiently large $z$, a bound $W$ on the entries satisfying $jz^{2k}\le G^2 z^s$ obeys
$$L W^{h D} < z^{sD+h}.$$

At $s=2k$ this covers all labels through $G^2$. Its exponent ratio $2k/(2k+3)+1/D$ approaches $2k/(2k+3)$. The earlier cumulative estimate had limiting ratio $k/(k+1)$. The gain comes from fixing $z$ and using the part of the height radical it determines.

## What z forces

Since $z\mid c$, each prime image containing $z$ also contains $c$. Thus $G\mid E$. The [factorization theorem](AbcSliceParts.lean#L18) supplies all of
$$
c=Ez,\qquad E=GF,\qquad
p\mid F\ \Longleftrightarrow\ p\mid c\ \text{and}\ p\nmid z
$$
for every prime $p$. The last equivalence uses that no prime occurs twice in $E$. The [previous multiplicity calculation](AbcRepeat.lean#L18) shows these are exactly the primes occurring once in $c$. Replacing $c$ by a name for the same row preserves $E,z,G,F$ by uniqueness of the radicals and cancellation.

Given $z$ we therefore have three ways to specify the ordered sum. In the following examples the arithmetic illustrates these choices outside Lean.

| Sum | $k$ | $z$ | $G$ | $F$ | $(AB,AF,BF)$ | Cheapest pair |
|---|---:|---:|---:|---:|---|---|
| $1+512=513$ | 4 | 9 | 3 | 19 | $(2,19,38)$ | $(a,b)$ |
| $3+125=128$ | 3 | 64 | 2 | 1 | $(15,3,5)$ | $(a,F)$ |
| $125+3=128$ | 3 | 64 | 2 | 1 | $(15,5,3)$ | $(b,F)$ |

For the first sum $114^5<513^4$. For the other two $30^4<128^3$. The last two pairs can even have identical numerical values. A tag distinguishes which summand was retained. Its use, the encoding base and the grouping scale are auxiliary choices. In a tie the [decoding proof](AbcSliceDecode.lean#L32) needs only that agreeing codes imply agreeing entries.

## Why at least one pair is cheap

Let $P$ be a [least product](AbcSliceMin.lean#L19) among $AB,AF,BF$. Compare the first $2\ell-1$ copies with $T=AB$ and the last two with $AF$ and $BF$. This gives
$$P^{2\ell+1}\le T^{2\ell-1}(AF)(BF)=(T^\ell F)^2.$$
The [exact height comparison](AbcOutputHeight.lean#L20) gives $(jT)^\ell E<z^k$. Inserting $E=GF$ and keeping the extra copy of $j$ yields
$$
G^2(jP)^h\le j\big((jT)^\ell E\big)^2<jz^{2k}.
$$
Under the [entry test](AbcSliceSelect.lean#L23) the right side is at most $G^2 z^s$. [Cancelling](AbcSlicePower.lean#L18) the positive factor $G^2$ gives $(jP)^h\le z^s$. At $s=2k$ each $j\le G^2$ passes. If $z^k\le G^h$, then [every label passes](AbcSliceLight.lean#L35) because $j>G^2$ would give $(jT)^\ell E\ge G^{2\ell+1}\ge z^k$.

## Counting and decoding

Use $m=hD$ positions in each of [two columns](AbcSliceColumns.lean#L19) describing the chosen inputs. The actual radicals of the inputs have product at most $P$, since $\operatorname{rad}(F)\le F$. The inputs are each at most $c$. With $S$ the product of the factors in both columns, [the cost comparison](AbcSlicePack.lean#L21) yields

$$(jS)^m\le(jP)^m c^2\le z^{sD+2\ell}.$$

Here $c<z^\ell$ follows from the original comparison. The grouping works for arbitrary multiplicities. The initial code is the multiplier $j$. With $v=sD+2\ell$, use the [existing widths](AbcOutputWidths.lean#L22) and [ceiling](AbcOutputCeiling.lean#L18) to put both words into an interval of length $W_0$. The [tag](AbcSliceTag.lean#L18) puts that interval into one of three successive intervals. Division by $W_0$ recovers the tag and the two words recover the retained pair and $j$. When one input is $F$, the sum is $(GF)z$ and cancellation recovers the missing summand. Using $L3^m$ in the ceiling proof therefore gives the stated power estimate with $W=3W_0$ and exponent $v+1=sD+h$.

Finally choose $s=2k$, $D=\ell h$, $J=h^2$ and $L=2^m$. The [index identities](AbcSliceScales.lean#L39) give $m=\ell J$ and $2kD+h\le kJ$. Thus $((W+1)^\ell)^J\le(2W)^m< (z^k)^J$. [Comparing the bases](AbcSliceTake.lean#L20) proves the common bound. [Using the unit label](AbcSliceBounds.lean#L23) covers every ordinary exceptional sum.

## Keeping every multiplier for a fixed power of G

The earlier calculation [used only two powers of E](AbcOutputBudget.lean#L18) to cover the two summands. At a fixed $z$, the unused powers have a lower bound. Suppose $z\le G^N$ and take $D=4N+2$. Since $G\mid E$, we have $z^4\le E^{4N}$. Now describe $a$ and $b$ directly with $m=\ell D$ positions and let $S$ be the product of their column factors. With $R=jT$, the [sharper comparison](AbcSliceReserve.lean#L18) is

$(jS)^m z^2\le R^m c^2 z^2=R^m E^2 z^4\le(R^\ell E)^D\le z^{kD}.$

[Cancel the positive square](AbcSliceWide.lean#L20) to get $(jS)^m\le z^{kD-2}$. The [indices exist](AbcSliceIndices.lean#L18) since $kD\ge2$. The two columns already recover the ordered summands, so there is no tag. [Apply the ceiling](AbcSliceWideCount.lean#L29) with $L=2^m$ to get $(2W)^m<z^{kD-1}$. Comparing the $D$th powers proves $(W+1)^\ell<z^k$. The multiplier has remained unrestricted throughout.

## Dependency check

The [public proof](AbcReturn.lean#L33) includes the [individual estimates](AbcSliceLaws.lean#L19) for every allowed unit. The [closed example](AbcModel.lean#L18) instantiates the same proof. In the [kernel ledger](../verification/abc/kernel.json.gz) the estimate for the three possible pairs reaches 109 package declarations, the successor estimate reaches 126 and the all-label estimate with a fixed power of $G$ reaches 104, each including itself. The [tests](test_abc.py) trace the two paths and exclude any use of the uniform bound or its equivalent individual target in the derivation. The grouping argument uses a proved cap on a remainder. In the all-label argument the only additional comparison on $z$ is the displayed power condition.

## The gap to ordinary abc

The [equivalent target](AbcOutputRoot.lean#L47) requires $(W+1)^\ell\le z$ for **all** labels at each sufficiently large $z$ and every positive $k$. The result above leaves $z^k$ on the right for $k>1$. At $k=1$, any unbounded sequence violating the required count must eventually have $z>G^N$ for each fixed $N$ as $z$ tends to infinity. This forces unbounded prime multiplicities in $z$. Choosing $N$ separately for each $z$ would lose the common threshold. No estimate here rules out isolated sums at arbitrarily large $z$. The uniform multiplier in [ordinary abc](AbcPoint.lean#L79) remains open.

[Restricting to two powers](RAISED.md) leaves an equivalent counting question. One may fix any odd degree for both summands and keep only labels $j$ with $j^{k+1}\le z$. The new divisibility comparison transfers failures back to that family at a higher index.
