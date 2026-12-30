# Long intervals where the columns stay fixed

Fix a positive index $k$. [Select a height](AbcCommonHeight.lean#L18) if any positive coprime decomposition $c=a+b$ has $r^{k+1}<c^k$, where $r=\operatorname{rad}(abc)$. Equivalently, there is an early simultaneous return in the four residue readings. The [identification](AbcCommonHeight.lean#L28) allows either description.

The [public theorem](AbcQuietLaws.lean#L20) supplies a threshold such that **every** $N$ above it has the following properties.

* Fewer than $\sqrt N$ distinct heights through $2N$ are selected, counting all indices through $k$ together. Several decompositions or several indices at the same height count only once.
* Some interval $[p,q)$ inside $[N,2N)$ has length $I$ with $I^2>2N$. Every positive coprime sum whose height lies in that interval satisfies
  $$
  c^j\le \operatorname{rad}(abc)^{j+1}\qquad(1\le j\le k).
  $$
  The coefficient is one throughout the interval. Multiplicities are unrestricted.
* At each of these indices **every** column meeting all selected images below $p$ still meets all selected images below $q$. The converse holds too. At least one column works for all those indices simultaneously.

Here the square roots abbreviate comparisons of squared counts. The proof uses only recovered rows. The interval can depend on $N$ and $k$. It works for every decomposition in the interval.

## Why counting heights changes the estimate

The earlier [census](CENSUS.md) distinguishes different sums at the same height. For [the column question](IDENTIFICATION.md), the image of $c$ depends only on its row. One can discard the decomposition as soon as it determines $c$.

For a coprime sum the three radical factors are pairwise coprime. Write
$$
T=\operatorname{rad}(a)\operatorname{rad}(b),\qquad C=\operatorname{rad}(c),\qquad TC=r.
$$
Take a ceiling $H$ and a support cutoff $s$ with $(s^2)^{k+1}=H^k$. If $c\le H$ is selected, $r^{k+1}<c^k\le H^k$. Hence [at least one side fits](AbcQuietSide.lean#L19).

| Small side | Rows to recover | How they determine the height |
| --- | --- | --- |
| $C\le s$ | $c$ supported on $C$ | Read the height itself |
| $T\le s$ | $a,b$ both supported on $T$ | Apply the recovered sum |

A count is supported on $d$ when all its prime images contain $d$. The two alternatives may overlap. Neither needs a preferred ordering of the primes.

## A common width and a single count

Choose any positive count $t$. [The indices](AbcQuietIndices.lean#L21) are
$$
m=t+4,\quad g=mk,\quad n=m(k+1),\quad h=2n,\qquad
A=g+3,\quad D=n+t,\quad K=A+D=h-1 .
$$
For $N$ large enough the [ceiling construction](AbcSparse.lean#L57) gives a base $B>2$ with
$$
2N\le H=B^h,\qquad B^K<N.
$$
Set $s=B^g$. The [power equality](AbcQuietPowers.lean#L20) now holds exactly, with the same $H$ in both tests.

For each positive support $d\le s$ the [smooth count construction](AbcSmoothWidth.lean#L41) applies through $H$. It gives a width $W$ with $W^h<H$. [Every one of these widths fits below $B$](AbcQuietPowers.lean#L45). Codes are relations. A row may have multiple codes. Agreement of codes forces agreement of rows.

The [pair reading](AbcQuietCodes.lean#L32) fits the two summand codes below $B^2$ and reserves another $B^2$ possibilities for the direct height reading. [Count induction](AbcQuietPool.lean#L44) joins these relations one support at a time. This supplies one relation for the whole range without a choice function for the separate code relations. The resulting [width](AbcQuietPowers.lean#L60) satisfies
$$
U=2B^2s<B^{g+3}=V.
$$

The [same base](AbcQuietScale.lean#L66) gives $I=B^D$. Since $A<n<D$ and $A+D=K$,
$$
U^2<IV=B^K<N,\qquad 2N\le H<I^2 .
$$
The [listing theorem](AbcQuietInterval.lean#L68) gives at most $U$ distinct selected heights through $2N$. In the listing relation the three slots all agree with the height row. [Failure propagates upward](AbcQuietLower.lean#L18) on the original decomposition, so one count covers all lower indices.

The parameter $t$ is free before choosing the threshold. In ordinary notation these power comparisons give $U<N^{A/K}$ and $I\ge(2N)^{D/h}$. As $t$ grows the respective exponents approach $k/(2(k+1))$ and $1-k/(2(k+1))$. The Lean statement retains the exact integer comparisons at each $t$.

## From a count to a whole interval

[The finite decision](AbcQuietDecide.lean#L66) scans the first summand below $c$. Its complement is forced by the sum. The gcd test determines coprimality, and uniqueness of the product, radical and powers makes the strict comparison independent of representatives.

The [interval proof](AbcQuietBlock.lean#L49) tests the $V$ disjoint blocks
$$
[N+iI,N+(i+1)I),\qquad 0\le i<V .
$$
If every block had a selected height, its code would give a possible output below $U$ for that block. Equal codes force equal heights. Subtracting the common starting row and reading the quotient and remainder at $I$ then forces equal block indices. The [finite comparison](AbcPigeon.lean#L20) would imply $V\le U$. Two finite scans supply an actual empty block. [The interval theorem](AbcQuietInterval.lean#L33) translates this back into equality of the column tests and a bound for every sum in the block.

## Where the argument stops

[The global criterion](AbcCommonColumn.lean#L71) requires a cutoff after which all surviving columns work forever. These intervals can have different surviving columns at different scales. A later height can still remove a previously surviving column. No step here rules out such changes at arbitrarily large heights, so ordinary abc remains open.

The [general proof](AbcReturn.lean#L33) supplies the interval theorem before recording it. [The closed proof](AbcModel.lean#L18) realizes the same conjunction. See the [dependency report](FOUNDATIONS.md) and [verification record](README.md#verification).

[Counting Gaussian lifts](THREE-READINGS.md) yields a strict cube-root bound for a narrower test equivalent to ordinary abc. The square-root bound here applies to all selected heights.
