# Odd perfect numbers and Landau’s fourth problem

[Research list](../RESEARCH-TOPICS.md) · [Count supplier](../number-theory/README.md) · [Public result](OPReturn.lean#L4191) · [Witness](OPReturn.lean#L4214)

There are two questions about the counts recovered by stepping from zero with the selected unit.

- Can a positive count $n$ which is not divisible by the doubled unit have $\sigma(n)=n+n$?
- For every count $m$, can one construct a larger count $x$ for which $x^2+1$ is prime?

Both questions remain open in this development. The statements below use equality of comparison rows. The letters and ordinary integer formulas explain the observations in familiar coordinates. No ordinary integer operations enter the general proof.

| Question | What the current proof gives | What would settle it |
|---|---|---|
| Odd perfection | For any $K$ there is [one threshold](DIVISOR-CHAINS.md#a-uniform-threshold-for-prime-powers) beyond which $KQ^2<n$ for **every** prime power $Q>1$ dividing any odd perfect $n$. A [fixed number of distinct prime rows](DIVISOR-CHAINS.md#a-bound-at-each-distinct-prime-count) bounds the entire count. Near the cubic bound [one prime power has sum exactly $p$](DIVISOR-CHAINS.md#an-exact-prime-sum-near-the-cubic-bound). The [predecessor of its base](DIVISOR-CHAINS.md#a-large-prime-divisor-of-the-predecessor) must have a large prime divisor. That divisor [is strictly smaller](DIVISOR-CHAINS.md#a-strict-decrease-of-prime-lengths) than the first length. [Every other prime power](DIVISOR-CHAINS.md#every-remaining-prime-power) outside these two bases is small. For each fixed $H\ge1$, [one threshold](DIVISOR-CHAINS.md#excluding-eleven-in-the-same-factorization) gives $(13H-1)p^3<2Hn$ for every prime $p$ dividing a larger odd perfect $n$. | Find an odd $n=Am$ with $A=p^k>1$ a full prime power and [one multiplier](DIVISOR-CHAINS.md#the-same-multiplier-in-both-equations) $v$ satisfying $\sigma(m)=vA$ and $2m=v\sigma(A)$, or prove the equations always conflict. |
| Landau | With [one fixed positive coefficient](#two-power-bounds-at-one-input), beyond every bound there is an even $x$ with squarefree $x^2+1=pq$, $p>x$ prime, $x^q\le 2^{Cx}$ and $x^x<2^{Cp}$. [Arbitrarily many marks](#many-marks-sharing-a-cofactor-without-small-divisors) can share one squarefree cofactor missing every nonunit divisor through a prescribed bound. If the cofactor exceeds one we can [keep one smaller input](#a-shared-smaller-input-above-the-bound) above the bound for all the marks. [Chains of first contacts](#how-far-the-first-shared-input-transfers) can have arbitrary length with the same prime starting norm. [Two later composite norms](#prescribing-the-exact-common-divisor) can reproduce any two prescribed divisors of an earlier even input’s norm, including their shared multiplicities. The [first later hit](#the-first-later-input) for positive even $y$ lies beyond $2y$ exactly when $y^2+1$ is prime. | Force $q=1$ at some such input beyond each bound. The [single auxiliary input](#one-auxiliary-norm-and-its-input) gives an equivalent test. |

## What the comparisons force

Odd perfection requires [four distinct prime divisors](DIVISOR-CHAINS.md#four-distinct-primes) and [a prime fourth power dividing the endpoint](DIVISOR-CHAINS.md#a-prime-fourth-power). After removing one full odd prime power, the [remaining divisor sum](DIVISOR-CHAINS.md#recovering-a-missing-full-power) determines the only possible completion. The common multiplier [must be composite](DIVISOR-CHAINS.md#why-every-common-multiplier-is-composite) and [exceeds twenty-five](DIVISOR-CHAINS.md#why-the-multiplier-exceeds-twenty-five). If $v$ is odd and divisible by five, [either some prime divisor is one modulo five or $5^6$ divides $v$ and $m$](DIVISOR-CHAINS.md#when-the-multiplier-contains-five). The general bound gives $26Q^2<26Q\,\sigma(Q)\le2n$ for [every dividing prime power](OPFifthLimit.lean) $Q>1$. The [cycle of two smaller scans](DIVISOR-CHAINS.md#when-a-prime-cube-reaches-the-divisor-sum) would require two distinct primes each giving the same exact sum. The [two return laws](DIVISOR-CHAINS.md#why-every-prime-cube-is-smaller-than-the-sum) force both primes to be three. Revisiting the [difference between the two scans](DIVISOR-CHAINS.md#why-every-prime-cube-lies-below-the-endpoint) gives [$p^3<n$](OPPrimeBelow.lean#L18). Excluding the [threefold return](DIVISOR-CHAINS.md#excluding-the-threefold-return) strengthens this to $5p^3<3n$. The [fivefold case](DIVISOR-CHAINS.md#twice-every-prime-cube) sharpens this to $2p^3<n$. The [next comparison](DIVISOR-CHAINS.md#three-times-every-prime-cube) gives $3p^3<n$. The [sevenfold exclusion](DIVISOR-CHAINS.md#seven-times-every-prime-cube) gives $7p^3<2n$ for every prime divisor of an odd perfect count. Together the [exclusions](DIVISOR-CHAINS.md#excluding-the-sevenfold-return) give $v\ge9A$ when the full power $A$ has prime sum and divides $v$. The [ninefold exclusion](DIVISOR-CHAINS.md#excluding-the-ninefold-return) and the [comparison at eleven](OPQuadEleven.lean) now give **$4p^3<n$ for every prime divisor**. The [two outer readings](#reading-a-divisor-sum-from-two-paths) recover the divisor sum at the diamond and repeated cube.

For Landau, the [first encounter](#first-encounter-and-exact-return) with an immediate image occurs beyond every bound and its mark is unique at a fixed positive even input. The open condition is whether the return has the row of that very mark at arbitrarily large inputs. The [comparison at three inputs](#one-image-at-three-inputs) states the question using only agreement of the successful centers. The [new selection](#distance-between-successful-centers) forces agreement or a separation by more than the chosen factor. The [interval can be fixed](#one-interval-survives-removal) before removing a prescribed number of rows, each of which can exclude several primes. The [same mark on two grids](#the-same-first-mark-on-two-grids) recovers the exact cofactor of the nonzero return. A [single divisibility comparison](#a-single-comparison-for-the-whole-scan) selects precisely the prime returns in a finite interval. [Two products with a common shift](#one-shift-for-all-first-marks) recover the cofactor for every prime mark above the scan endpoint and test both faces on the same mark. [Arbitrarily many marks](#many-first-marks-with-one-cofactor) can have the same cofactor. [Three such indices in one covered block](#three-indices-in-one-block) would force that cofactor to be one. The [two tests on a fixed family](#what-nonzero-rows-force-together) distinguish pairwise coprime cofactors from a unit return. We can [fix a width](#one-width-for-every-lower-bound) for arbitrarily late intervals carrying any prescribed number of marks with pairwise coprime cofactors. After fixing the width we may [prescribe arbitrarily many repetitions](#comparing-two-hits-on-the-same-scan) of each cofactor. Divisibility between two hit indices tests primality for every witness of the first index. The [two stages of exclusion](#excluding-prime-divisors-in-two-stages) allow a list of possible divisors to be chosen after the scan size is fixed and a second list after the marks are known. The [two distance comparisons](#recovering-the-cofactor-from-distances) read the whole cofactor from any two or three inputs in the group. The [least count sharing a prime with every cofactor](#the-least-count-sharing-a-prime-with-every-cofactor) gives a finite test for a unit in this selection. [Counting roots](#counting-simultaneous-roots-below-the-minimum) makes it enough to test norms whose prime factors have all appeared earlier. [Three fixed norms](#recovering-each-least-prime-with-three-norms) suffice to recover a single copy of each least cofactor prime, unless a unit occurs.

The [two selected tables](#one-motion-on-both-faces) give a formulation without bounds. Can one motion returning the unit column have an immediate image that misses a prescribed nonzero count row? The [diamond](#a-comparison-of-the-two-orders) tests the equality at a first encounter. A separate [factorial comparison](#factors-absent-from-every-return) identifies divisors absent from every column return. Given any prescribed multiple and scale, [one earlier column](#one-earlier-column-contains-all-the-shared-divisors) captures the entire cofactor of a first mark. For [every sufficiently long scan](#every-sufficiently-long-scan), one immediate image misses all positive rows through the chosen multiple of the last input.

A [single two-step path](#testing-primality-with-two-steps) to a divisor detects compositeness at any positive input. [Two tests together](#combining-small-divisors-and-nearly-equal-factors) decide primality when their ranges cover the input. [Any two fixed ranges](#fixed-lists-can-fail-together) admit arbitrarily late composite values. A [square divisibility test](#reading-the-cofactor-from-one-period) recovers the cofactor of a prime above the input. Landau asks whether the test hits at index one for arbitrarily large such inputs. A [residue test](#when-one-residue-forces-a-prime-norm) forces this at a strict cubic threshold. A [larger set of inputs](#an-interval-beyond-the-cubic-threshold) now admits the same test. We can [construct these inputs](#producing-the-interval-above-every-bound) above any bound while excluding all primes through that bound. The [repeated cube](#constructing-the-repeated-cube-above-every-bound) can occur with both primes beyond any given bound.

The [immediate image](#transferring-an-immediate-image) gives a prime test without a sequence of earlier primes. It transfers to unbounded inputs and generates arbitrarily large prime divisors. [Keeping all smaller residues](#the-cost-of-keeping-all-smaller-residues) forces the new generator below the whole norm. The [two Gaussian readings](#reading-the-same-norm-from-both-faces) classify the points by ordered factor pairs. [Transferring the old norm](#what-happens-to-a-whole-class-under-transfer) gives at least two copies of every class. A [single shift](#a-single-shift-and-its-direction) certifies the starting input. Even after removing its norm, a transfer passing all the specified bounded tests can have a composite norm. The [test for a whole range](#testing-a-whole-range-with-one-count) uses one power for every input through a chosen endpoint.

The [nonrecursive test](#a-nonrecursive-test-on-the-unit-column) for even positive $y$ looks for a second pair of coordinates for $y^2+1$. [Two additive moves](#generating-the-obstructions-by-addition) generate all the obstructions. [Transfer of a whole interval](#transferring-a-whole-interval) keeps all small divisibility readings at every offset and excludes every small gap throughout the new interval. Both gap tests and divisor tests [can fail together](#when-both-kinds-of-bounded-tests-fail) at any fixed cutoff.

The [interval test](#a-single-test-for-the-interval-from-n-to-twice-n) forms one gcd at $n$ without a list of primes. It differs from one exactly when some input in $(n,2n]$ has prime norm, for $n\ge2$. The [separation of the two scans](OPDoubleBandSeparate.lean#L19) shows why the old factors cannot supply a new hit after doubling.

## One motion on both faces

The [compact and partner cells](OPDualRead.lean#L18) apply at **every** recovered count $x$, including zero. Use the two tables $K,L$ selected at the same unit. Reflect the first input of the partner cell. With $n=x^2+1$ the equations on rows are

$$
K(x,x)=n^3,\qquad K(x,x)L(-x,x)=1.
$$

This uses the recovered table equations for the compact and noncompact faces. No topology or limit enters. The partner cell exists at the reflected input because the compact reading is nonzero. There is no assertion that all count inputs belong to a geometric ball.

Take a paired motion $A$ marking the unit with a count $p$. The [two tests](OPDualMark.lean#L20) each use this same motion three times.

| Test | Observation | Equation in count coordinates |
|---|---|---|
| Compact | Starting at the unit, reach the compact diagonal | $p^3=n^3$ |
| Partner | Starting at the reflected partner reading, reach the unit | $p^3/n^3=1$ |

The [comparison](OPDualTest.lean#L20) proves each test equivalent to the unit column returning the mark $p$, for every turn. [Cubes distinguish count rows](OPDualCube.lean#L36), so this step never chooses a cube root. The comparison precedes the use of primes. It explains why adding the second reading leaves the selected mark unchanged.

### A question with no size bound

For every nonzero count row $z$, can we choose an input and **one** paired motion passing both tests whose image of the counts is immediate and misses $z$? An immediate image is proper and has no proper intermediate image above it. This formulation uses no ordering of the input relative to $z$.

The [two directions](OPDualLandau.lean#L20) identify that question with Landau’s fourth problem.

- Given a bound $m$, take for $z$ one positive common multiple of every positive count through $m^2+1$. Immediacy gives primality of the mark. The two tests identify the mark with $x^2+1$. If $x\le m$, the image contains $z$, contradicting the required miss.
- Given a nonzero $z$, a prime return at $x>z$ supplies an immediate image. Its mark exceeds $z$ and hence cannot divide it.

The quantifier over $z$ carries the demand for new images internally. The bound occurs only in the identification. [Strict inclusion](OPDualTest.lean#L41) can also occur for every prescribed $z$. One motion passes both tests and misses $z$. Its image lies strictly inside another immediate image missing $z$. The first motion is then non-immediate. This construction leaves open whether another input gives a single motion with all the required properties.

For example, set $z=7$. At $x=8$ the compact reading is $274625=65^3$, and its partner is $1/274625$. The image of multiples of $65$ lies inside that of $13$, and both omit $7$. Only the first passes the two tests. Only the second is immediate. At $x=10$, the mark $101$ does everything at once for this $z$.

### A comparison of the two orders

At a positive even input with a first mark $p$, fix any aligned shift. The [diamond comparison](OPFirstDiamond.lean#L19) says the column returns $p$ exactly when every pair of two-step paths ending at a common divisor of $x+i$ has the same amplitude row. For a prime return there are no such paths. In the other direction write $x^2+1=pq$. If $q>1$, choose a prime $r$ dividing it. The first encounter gives $q\le x<p$, so $r$ and $p$ differ. The [two orders](OPRowDiamond.lean#L41) have a common trace and distinct last norms. Their amplitudes therefore differ at the chosen shift. At $8+i=(2-i)(3+2i)$ the zero-shift readings after scaling are $66+5=71$ and $66+13=79$. This compares different orders of prime steps, whereas the two cell readings above apply a single motion repeatedly.

## First encounter and exact return

Start from the two halves $A,B$ of a paired motion, the selected unit $e$ and any recovered turn $i$. The [return](OPColumnReturn.lean#L19) follows three entries of that **same pair**.

1. Send the unit by $A$ to the point $z$ one turn off the count $x$.
2. Take a point $t$ which $B$ sends to the unit.
3. Apply $A$ to $t$ and keep the output row, with every name of that row.

Thus the entries are $A(e,z)$, $B(t,e)$ and $A(t,v)$. We ask whether $v$ has the row of a proposed mark. [Existence and agreement](OPColumnReturn.lean#L50) hold for every input. The partner read backwards gives the recovered adjoint of $z$, which explains why the output is independent of the motion representatives.

Now compare this output with the [images of count rows](../number-theory/CountImages.lean#L75) under paired motions. An image is immediate when it is a proper part of the count rows and no paired image lies strictly between them. Its mark is where its motion takes the unit. At an even input $x$ there is a [first encounter](OPFirstRow.lean#L19) with mark $p$ when one such immediate image contains the return at $x$ and contains no return from an earlier even input. The motion defining the image must be the same for the hit and for every exclusion. It need not be the motion used to read $z$.

### What follows internally

- **Existence.** [Above every bound](OPFirstRowFar.lean#L18) there is a larger even input with a first encounter. A single input and a single mark work for every turn.
- **Necessity.** At a fixed positive even input, [any two such marks have the same row](OPFirstRowUnique.lean#L18). This also holds when the turns differ.
- **The remaining comparison.** Is the returned row the mark itself? [By inclusion of images](OPFirstRowWhole.lean#L18), this holds exactly when the return generates an immediate image. [On the two faces](OPFirstRowWhole.lean#L43), it holds exactly when the original point and its adjoint exhaust the points of that norm up to units.
- **Why the existence theorem alone cannot decide this.** [Above every bound](OPFirstRowFar.lean#L29) there are also first encounters at which the mark differs from the return for every turn. Agreement across turns alone leaves this distinction intact.

The internal question is whether first encounter **and** return of the mark occur together above every bound. A fixed input can have a unique first mark without returning it. The split family does not exclude another unbounded family where the two rows coincide.

### Identification and proof dependencies

The two definitions use only the recovered counts, their order and evenness, sums, row agreement, and the paired images. The [return calculation](OPColumnReturn.lean#L25) identifies the output row with the successor of the square. The [first encounter comparison](OPFirstRow.lean#L28) uses the already proved correspondence between immediate images and count primes, and the [earlier occurrence test](OPHistory.lean#L18). The existence and uniqueness proofs use those internal results. The comparison of the two rows by inclusion of images is independent of the prime predicate.

In ordinary labels, the return is $N(x)=x^2+1$. A first mark is exactly a prime $p>x$ dividing $N(x)$. Thus the return has the mark's row exactly when the cofactor equals one.

| Even input | Returned row | First mark | Agreement |
| --- | --- | --- | --- |
| $2$ | $5$ | $5$ | Yes |
| $8$ | $65$ | $13$ | No. The other factor $5$ occurred at $2$. |
| $10$ | $101$ | $101$ | Yes |
| $18$ | $325$ | None | Both $5$ and $13$ already occurred. |

The [unbounded equivalence](OPFirstRowReturn.lean#L19) identifies simultaneous first encounter and exact return with Landau's fourth problem. The implication to count primes uses one existing turn. The reverse direction gives the same mark at every turn. The equivalence does not assert either unbounded conclusion.

## One image at three inputs

The first encounter uses the whole earlier even scan. The next comparison starts from two operations on a single input. Reflect $x$ in a count $p>x$, then compare that result with translating $x$ by twice $p$. We ask whether **one motion** puts the three returns in the image of the count rows. The [definition](OPGapCommon.lean#L51) uses the same motion and the same turn at all three positions. The mark $g$ of the motion can differ from $p$.

- [Existence](OPReturnCenter.lean#L18) holds for every even $x$. Use the returned row itself as both the center $p$ and the mark $g$. This center is beyond $x$ and works for every turn.
- [Agreement](OPCenterAgreement.lean#L18) asks whether any two centers beyond $x$ that work with their **own** marks have the same row. The turns and motions may differ between the two tests. At positive even inputs, [agreement is equivalent](OPCenterAgreement.lean#L25) to the original return generating an immediate image.
- [Disagreement](OPCenterAgreement.lean#L43) occurs above every bound. A first mark and the original return can be distinct successful centers for the very same input, each working for every turn.

This gives an [internal statement of Landau](OPCenterLandau.lean#L19). Above every bound, is there an even input where the successful centers agree? The statement mentions neither primes nor earlier inputs. Universal existence of a center prevents agreement from holding vacuously. The proof identifies the question and leaves its unbounded existence clause open.

### What the comparison measures

Write $N(x)=x^2+1$ and $p=x+h$. The reflected input is $p+h=2p-x$ and the translated one is $x+p+p=2p+x$. For $x$ even, [the exact test](OPSharedImage.lean#L18) is
$$
g\mid N(x),\quad g\mid N(2p-x),\quad g\mid N(2p+x)
\quad\Longleftrightarrow\quad
g\mid N(x),\quad g\mid p.
$$

Indeed, once $g$ divides the first return it is odd. The [gap product](OPGapProduct.lean#L19) reduces the two further tests to $g\mid p(p-x)$ and $g\mid p(p+x)$. Their [difference](OPGapCommon.lean#L19) gives $g\mid 2px$, hence $g\mid px$. Subtract $px^2$ from $pN(x)$ to obtain $g\mid p$. Conversely a divisor of $p$ divides both products. No assumption on the factorization of the center is needed.

Setting $g=p$ shows that the successful centers are exactly the divisors of $N(x)$ above $x$. The [uniqueness proof](OPReturnCenter.lean#L32) uses image inclusion directly. If a proper nonunit divisor lies at or below $x$, its partner must lie above $x$, since their product exceeds $x^2$. The partner supplies a second center. If a proper nonunit divisor lies above $x$, it already supplies one.

| Input | Original return | First mark | All successful centers |
| --- | --- | --- | --- |
| $8$ | $65$ | $13$ | $13,65$ |
| $10$ | $101$ | $101$ | $101$ |
| $18$ | $325$ | None | $25,65,325$ |
| $32$ | $1025$ | $41$ | $41,205,1025$ |

At a first mark $p$ write $N(x)=pq$. The [complete list of centers](OPFirstCenter.lean#L19) is $pj$ for $j\mid q$. A divisor missing $p$ divides $q\le x$, so it cannot be a center beyond $x$. This explains the intermediate center at $32$ and why repeated factors matter. At $18$, the repeated cube still gives three centers even though there is no first mark.

The [two later returns](OPFirstCenter.lean#L46) at a first mark $p$ both belong to the original return's image exactly when the mark is the original return. Either later test on its own can mislead. At $x=8$, $65$ divides $N(18)$ but misses $N(34)$. At $x=28$, $785$ misses $N(286)$ but divides $N(342)$. Evenness also matters. At $x=3$ and $p=5$, all three returns $10,50,170$ are multiples of ten although ten does not divide five. The [example checks](test_examples.py) keep these failures separate from the existence question.

## Distance between successful centers

At every recovered bound $B$, [select one even input](OPCenterRatio.lean#L19) $y>B$ with a first mark $p$ and a returned row $n$. Both work as centers under every turn. The selection gives

$$
Bp<n\quad\text{or}\quad \text{all successful centers at }y\text{ agree}.
$$

The same input and the same two centers occur throughout. For $B>0$, a comparison $n\le Bp$ at this input would force agreement. For an arbitrary first mark the conclusion fails. At $B=5$, $y=8$, $p=13$ and $n=65$, the comparison holds with equality and the centers disagree.

The [stronger count statement](OPFirstRatio.lean#L19) writes $n=pq$. Either $q>B$, or $n$ has the row of $p$ and **every positive count through $B$ divides $y$**. The first alternative could hold at every scale. Consequently this result alone gives neither unbounded agreement nor unbounded disagreement by an arbitrarily large factor. If agreement were absent above a fixed threshold, it would force arbitrarily large ratios above that threshold.

### Why a new mark appears

Use the existing product of consecutive returns with zero offset. Write $F(d,m)$ for its reading, with inputs $d,2d,\ldots,md$. Write $N(x)$ for the return. The notation $m!$ abbreviates the [product of the positive rows through $m$](OPFact.lean#L17).

1. For a prime $p$ dividing $F(d,m)$, [select an actual row](OPBatchPeak.lean#L19) $k$ containing a highest power $A$ of $p$ among these rows. The prime misses $d$, since $p$ cannot divide both $dk$ and its squared successor.
2. At any other row $j$, every power of $p$ there divides both returns. Cancel $d^2$ from their difference. That power [divides $|j-k|(j+k)$](OPPeakDistance.lean#L19). Both factors matter. At stride one, the rows at two and three both contain five, although the difference of the inputs is one.
3. Multiplying these comparisons on the two sides of $k$ [puts every power](OPPeakProduct.lean#L18) of $p$ in $F(d,m)$ into $A(2m)!$. The two products of distances fit into $(m-k)!(m+k)!$, which [divides](OPFactDvd.lean#L19) $(2m)!$. The peak can depend on the prime. The argument never replaces a repeated occurrence by a single copy.
4. [Choose](OPScanParameters.lean#L18) a positive common multiple $g$ through $B+33$ and put $h=g^8$, $m=g^{12}$. Compare $S=F(2,h)$ and $U=F(2g,m)$. These lengths are witnesses for the comparisons. There is no uniqueness claim for them.

The [short product](OPScanShort.lean#L18) and the [long product](OPBatchLower.lean#L19) satisfy

$$
S^{g^2}(2m)! < g^m(2m)! \le U.
$$

Indeed $N(2h)$ and $N(2gm)$ are at most $g^g$. Thus $S^{g^2}\le g^{g^3h}$ and $g^3h<m$. The long product pairs the consecutive rows $2j-1,2j$ at every step. If a prime of $U$ also divides $S$, its peak power divides $S^{g^2}$ because $p^{g^2}\ge g^g$. The comparison in step 3 would therefore account for its entire contribution. The strict inequality [exhibits a prime](OPScanFresh.lean#L18) of $U$ absent from $S$. This uses exact products and divisibility. No frequency of prime returns is assumed.

### Why the ratio has two possibilities

[Recover an even root](OPScanRoot.lean#L39) $y<p$ for the missing prime. Its absence from the short product places $y$ above $h$. This gives a first mark by the existing test. There are two ways the prime can sit relative to the endpoint $x=2gm$.

- If $p\le x$, then $q\le B$ would give $pq\le xg<h^2<y^2+1=pq$.
- If $p>x$, an actual hit on the long scan is already below $p$. Take that input as $y$. Now $g$ divides $y$. If $q\le B$, then $q$ divides both $y^2$ and $y^2+1$, so [it equals one](OPScanRatio.lean#L19).

This isolates the unresolved step. One needs agreement at arbitrarily large inputs. The exact prime-power comparison only selects a mark with the stated alternatives. The [identification with prime norms](OPCenterLandau.lean#L19) is separate from that selection.

## One interval survives removal

For every bound $B$, [fix two counts](OPCoverRows.lean#L19) $B<h<x$ **before** choosing any rows to remove. Write $D=N(x)=x^2+1$. Choose up to $h$ positive rows through $D$. There is an even input $h<y\le x$ with a first mark $p$ dividing none of the chosen rows. At this same input the centers $p$ and $N(y)$ work under every turn and
$$
Bp<N(y)\quad\text{or all successful centers agree at }y.
$$
In particular, one can remove entire earlier returns and thereby exclude every prime dividing them. Choosing the previously obtained marks themselves gives at least $h+1$ distinct marks in this interval in the ordinary count interpretation. Each is at most $D$ since it divides a return through $D$. Uniqueness at a fixed input gives distinct inputs as well.

The [underlying statement](OPCoverFirst.lean#L18) accepts any positive count $E\le D^h$. For a selection of rows take their product as $E$. [Removing one row at a time](OPDelete.lean) shows every chosen row divides the product, which is positive and [within the bound](OPDeleteLimit.lean#L30). Zero would invalidate the assertion since every prime divides zero.

The [motion statement](OPCoverMotions.lean#L19) instead selects at most $h$ **input** rows through $x$. They may include zero and odd inputs. [Follow their returns](OPCoverInputs.lean#L20), multiplying one returned row for each removed input. Every first mark at the surviving input has the same row. Every paired motion with such a mark misses every selected return, even when the turn producing a selected return differs from the turn used for the first encounter. The proof identifies returning the mark with agreement at that very input.

Keep $g,h,m,S,U$ from the preceding argument and put $x=2gm$. Both $S$ and $E$ are at most $(g^g)^h$. The [product comparison](OPCoverShort.lean#L18) now reads
$$
(SE)^{g^2}\le g^{2g^3h}<g^{g^4h}=g^m
$$
because $2<g$. The same comparison for a prime's highest power [gives a prime](OPCoverFresh.lean#L18) of $U$ missing both factors. Its [first input cannot exceed $x$](OPCoverEndpoint.lean#L18), since the long product already supplies an even hit by then. The cofactor alternative and the divisibility of $y$ in the agreement case are unchanged.

A [small check](test_examples.py) isolates the remaining issue. Use even inputs through $46$ and multiples of $12$ through $84$. The primes appearing only in the second product have first encounters
$$
(y,p,N(y)/p)=(48,461,5),\ (50,61,41),\ (60,277,13),\ (84,7057,1).
$$
For example $61$ occurs at $72=2\cdot61-50$. Removing $N(84)$ leaves three marks from this comparison, all with ratios above three. These small lengths illustrate the alternatives only. They do not have the prescribed sizes in the existence proof. A fresh mark can coexist with a second successful center. We still need a reason that forces agreement beyond each bound.

## Factors absent from every return

A [positive count](OPSilent.lean#L17) $a$ qualifies if none of its prime divisors divides any return $x^2+1$. Two is excluded by the unit input. The following separate calculation measures exactly what a factorial comparison can lose. It supplies no premise for the two cell tests.

For every recovered count $h$, [there are](OPSilentFar.lean#L18) an odd $k$ and such a divisor $a$ of $(2k)!$ with

$$
2^{hk}\le a^3.
$$

Start with $k=a=1$. Put $z=2ka$ and pair each position of the first $z$ counts with the position $z$ steps later. Split each half into $a$ consecutive blocks of length $2k$. Every such [block product](OPTrail.lean) contains $(2k)!$ as a divisor. In a first block [distribute](OPStripFactor.lean) a copy of $a$ over its positions $x$, taking factors $s$ of $x$ whose product is $a$. Each $s$ divides $z$ and hence also $x+z$.

For odd $x$, the two quotients after removing $s$ are odd and differ by twice the odd count $ka/s$. They cannot both be one modulo four. The [residue comparison](OPSilentClass.lean) gives a prime absent from every return in one of the quotients. Thus the pair contributes a divisor of at least $2s^2$ with the required property. At an even position we keep $s^2$. Each [pair of blocks](OPSilentBlock.lean) contributes at least $a^2 2^k$. After all $a$ pairs, append one block of length $2k$ giving one more $a$. The [next count](OPSilentStep.lean#L17) is $n=k(2a+1)$, and the new divisor is at least $a^{2a+1}2^{ka}$. Cubing gives the step from $h$ to $h+1$ because $3ka\ge n$.

Let $F$ be the product of $(2j)^2+1$ for $1\le j\le k$. For any $0<y<a$, the [product comparison](OPStridePeak.lean#L19) gives $F\nmid (2k)!\,y$. Indeed $a$ is coprime to $F$, so divisibility would give $aF\mid(2k)!\,y$ despite $F\ge(2k)!$. The [peak comparison](OPStridePeak.lean#L58) now exhibits a prime power dividing a single return on this scan that fails to divide $y$. Consequently every positive common multiple of these returns is at least $a$. This controls the combined divisibility of the scan. It does not force a prime power to be a full return.

## Every sufficiently long scan

Fix positive even counts $F$ and $R$. There is a positive threshold $z$ such that **for every** $k\ge z$, the scan $F,2F,\ldots,kF$ contains an input $x=Fj$ with

$$
1\le j\le k,\qquad x^2+1=pq,\qquad p\ \text{prime},\qquad p>RFk,\qquad Rq\le x .
$$

The [prime divisor](OPGridPrime.lean) comes from that very scan. The [same motion](OPGridMotion.lean) marks $p$ at the unit and has an immediate image containing the nonzero return. The image misses **every positive row through $RFk$**. The compact and partner tests each hold exactly when $q=1$.

For example, take $F=R=2$ and $k=6$. The required miss is through $24$. At $x=12$ the return is $145=29\cdot5$. The mark $29$ clears the entire interval and both tests fail. At $x=10$ the return is $101$ and both tests pass. This is an example of the two outcomes at one endpoint. The theorem supplies no small numerical threshold. Nor can one drop the threshold in general. For $F=2,R=6,k=2$, the only returns are $5$ and $17$, both below $24$.

### A single product for both readings

Which primes can occur in a column return? Use the existing root test $p\mid r^2+1$. For a positive square $k$, write $L=16k=m^2$. The [division scan](OPGridDistPoint.lean) gives two digits for each of the $L$ positions, both below $m$. For two points $(a,b),(c,d)$ take the sum of the squared coordinate gaps. [Changing names](OPGridDistRows.lean) preserves this reading. [A zero reading](OPGridDist.lean) forces the two index rows to agree. The [running product](OPGridExists.lean) $W$ over all ordered pairs of distinct points therefore satisfies
$$
0<W\le(2L)^{L^2}.
$$
The proof constructs this product **before** using any prime or root. Each new position contributes the square of the product of its distances to earlier positions.

At an odd prime with a root, [label each point](OPGridLabels.lean) by the two remainders of $a+rb$ and $b+ra$ modulo $p$. Matching either label puts $p$ into the squared distance. Matching both puts $p$ into each coordinate gap, hence [$p^2$ into the same distance](OPGridFace.lean). At two this fails. The points $(0,0),(1,1)$ agree twice for $r=1$ and their squared distance is two. These labels come from interchanging the two count coordinates. The compact and partner cell tests enter later.

Let $s$ count ordered pairs of distinct positions agreeing in one label. Adding a position to a label already read $a$ times adds $2a$ to $s$. The [square of a gap](OPGridSquare.lean) at each label yields [$2cL\le L+s+pc^2$](OPGridEnergy.lean). Thus $p(h+1)\le L$ gives $hL\le s$. [Using both labels](OPGridTotal.lean) gives $p^{2Lh}\mid W$. Every factor is charged to its actual pair.

### Comparing the factorial on the same product

At $v=v_p(k!)$ the [quotient scan](OPGridFactDivision.lean) gives $v=j+v_p(j!)$ for the quotient $j$ of $k$ by $p$. This gives [$(p-1)v\le k$](OPGridFact.lean). For $5\le p\le k$, we get $4pv\le5k$, hence [$p(12v+1)\le16k$](OPGridLevel.lean). Take $h=12v$. Every such prime with a root therefore supplies $p^{24Lv}\mid W$.

For **any** positive divisor $V$ of $k!$ supported on these primes, [multiplicity order](OPGridLevelJoin.lean) now gives $V^{24L}\mid W$. [Cancelling the positive exponent $8L$](OPGridVisible.lean) gives
$$
V^3\le(32k)^{2k}.
$$
The [factorization](OPGridSplit.lean) supplies the needed divisor. Write $k!=A\,2^j V$ where no prime of $A$ occurs in any return, $j$ is the exact multiplicity of two and all primes of $V$ admit a root and are at least five. The doubled-unit part [costs at most $2^k$](OPGridEven.lean).

For $k=4b$ with $b$ a positive square, the [last $3b$ factors](OPGridTail.lean) give $b^{3b}\le k!$. Cube this inequality and cancel $b^{8b}$ to obtain the [uniform comparison](OPGridMass.lean)
$$
b^b\le A^3 C^b,\qquad C=2^{12}\,128^8.
$$

### From squares to every endpoint

Prescribe a count $h$ and put $c=C\,2^{8h}$. For every square $b\ge c$ the preceding inequality gives $2^{8hb}\le A^3$. For any $k\ge2c^2$ the [doubling construction](OPGridWindow.lean) supplies a square $b\ge c$ with $2b\le k\le8b$. Start at $b=c^2$ and double the side whenever the next endpoint exceeds $8b$. Thus $(4b)!$ divides $(2k)!$, and the [same unavailable divisor](OPGridUniform.lean) satisfies
$$
A\mid(2k)!,\qquad 2^{hk}\le A^3.
$$

Take $h=36RF+1$. The [common multiple through $RFk$](OPGridPeakSelect.lean) has cube strictly below $A$. As in the [earlier comparison](#how-the-step-and-scale-are-chosen), a prime power on the scan escapes this cube, so its [base exceeds $RFk$](OPGridPeakCover.lean). The threshold depends on the step and the multiplier. Increasing $R$ after seeing $k$ would require checking the threshold again. To settle Landau by this route we would need a mark equal to the entire return at unbounded inputs.

## The same first mark on two grids

Start with the [existing motion](OPGridMotion.lean) for step two and multiplier four. For every sufficiently large positive side $m$, take $L=m^2$ positions and the [positive distance product](#a-single-product-for-both-readings) $W_m$ of the ordered pairs. The motion supplies an even $x\le 2L$ and a nonzero column return
$$
N=x^2+1=pq,\qquad p>8L,\qquad 4q\le x.
$$
Here $p$ is prime and marks the first encounter. Keep the input, turn and motion fixed.

1. **On side $m$**, [the common divisor](OPInsideSmall.lean) satisfies $\gcd(W_m,N)=q$. Every distance is at most $2L$, so $p\nmid W_m$. Since $2q\le L$, the two coordinate readings give [$q^{2L}\mid W_m$](OPCellWindow.lean). Also $x\ge m$, since every earlier positive input contributes the distance from $(0,0)$ to $(x,1)$.
2. **On side $x$**, [the same prime](OPInsideOwn.lean) satisfies $p\nmid W_x$ exactly when $q=1$. The argument below proves this separately for whole and split returns. The [compact and partner tests](OPInsideMotion.lean) each agree with this second absence for the very motion that supplied the first.

The [column exists](OPColumnReturn.lean#L50) at every input. [Agreement at a nonzero row](OPColumnMeasures.lean#L19) supplies four readings of that very $N$. Apply the [existing agreement theorem](OPWideAgreement.lean#L20) with $W_m$ and $x$, since the first has common divisor $q$ with $N$ and the second is coprime to $N$. Writing $\Omega$ for the number of prime factors with repetitions gives $\Omega(N)=1+\Omega(q)$. In the [same public conclusion](OPReturn.lean#L3458),
$$
 p\nmid W_x\quad\Longleftrightarrow\quad
 \Omega(N)=1\quad\Longleftrightarrow\quad
 \tau(N)=2\quad\Longleftrightarrow\quad
 \sigma(N)=N+1\quad\Longleftrightarrow\quad \varphi(N)+1=N.
$$
Equivalently $W_m$ and $x$ agree on divisibility by every divisor of $N$. If $q>1$, the row $q$ itself witnesses disagreement.

Both examples below pass the first size test at $m=4$. They illustrate the alternatives independently of the threshold for existence.

| Input | Nonzero return | First mark | Common divisor with $W_4$ | Does the mark divide $W_x$? |
| --- | --- | --- | --- | --- |
| 14 | 197 | 197 | 1 | No |
| 28 | 785 | 157 | 5 | Yes, $6^2+11^2=157$ |

The existing selection gives a mark missing from $W_m$ at every sufficiently large side. Whether a mark can be selected that still misses $W_x$ at arbitrarily large inputs remains open.

## A single comparison for the whole scan

Use the same product $W_m$ for any positive side $m$. Let $U_k$ be the running product of $(2j)^2+1$ for $1\le j\le k$. For
$$
 k\le m,\qquad 3((2k)^2+1)\le 5m^2,
$$
the [scan comparison](OPInsideBatch.lean) gives
$$
 U_k\nmid W_m\quad\Longleftrightarrow\quad
 \text{some even }x\text{ with }m\le x\le 2k\text{ has }x^2+1\text{ prime}.
$$
More precisely the [prime divisors of $U_k/\gcd(U_k,W_m)$](OPInsideRemainder.lean) are exactly those prime returns. Each misses $W_m$ altogether. At $m=14,k=9$ the returns in range are $197,257,325$. The last is $5^2\cdot13$. The quotient detects the first two and loses every copy of five and thirteen. At $m=7,k=4$ the only candidate is $65$ and $U_4$ divides $W_7$.

### Why the two readings separate

- **Earlier rows.** The [whole prefix](OPCellPriorBatch.lean) with $0<x<m$ divides $W_m$. Its returns occur at distinct pairs of positions.
- **Whole returns.** For $p=x^2+1$ prime with $x\ge m$, [no distance](OPInsideMiss.lean) is divisible by $p$. Write the gaps as $a,b<m$ with $b>0$ after interchanging them if needed. If $p\mid a^2+b^2$, then $p\mid (xb-a)(xb+a)$. [Both factors](OPInsideDigit.lean) are positive and at most $x^2$.
- **Split returns.** Suppose $N=x^2+1$ is composite at an even input and $3N\le5L$. Every nonunit divisor is at least five. For a prime $r$ of multiplicity $i>0$ in $N$, [choose](OPInsideWeight.lean) $z=1$ at $i=1$ and $z=r^{i-2}$ otherwise. Then $i+1\le3z$ and $5z\le N/r$, so $r(i+1)\le L$. Applying the two labels at this multiplicity and assembling over primes gives [$N^{2L}\mid W_m$](OPInsideFull.lean).
- **Repeated factors across the scan.** [A shortfall in multiplicity](OPCellBulk.lean) for $r$ gives an actual row $x\ge m$ carrying $r$. Since $r\ge5$, the [size comparison](OPInsideBatchBound.lean) gives $U_k\le r^{2L}$. A split return there would put even the largest power of $r$ dividing $U_k$ into $W_m$. Hence [that very row](OPInsidePart.lean) returns $r$.

At a first encounter $N=pq$ there is also a [separate window](OPCellTest.lean). When $2L<N$ and $2N\le5L$, the conditions $p\mid W_m$, $N^{2L}\mid W_m$ and $q\ne1$ agree. This comparison takes the first encounter as given.

### What remains for Landau

[The unbounded comparison](OPInsideLandau.lean) asks whether above every bound there are $m,k$ satisfying the scan inequalities with $U_k\nmid W_m$. A prime return at an even $x$ permits $m=x$ and $2k=x$ by the [endpoint inequality](OPInsideEnd.lean). In the other direction the scan supplies an actual $x\ge m$. Both products exist and are positive for every admissible choice. The comparison still needs a witness beyond every bound.

## One shift for all first marks

At every even input the column returns a nonzero row. The [existing construction](OPGridMotion.lean) also supplies a first mark beyond the last input for every sufficiently long scan. The question is whether the **same** mark equals the returned row. We can test all the marks above the endpoint with the same two products.

Take the even inputs through $2k$. Write
$$
U=\prod_{1\le j\le k}((2j)^2+1).
$$
The [common shift](OPLock.lean) satisfies $z\equiv p\pmod{p^2}$ for every prime $p\mid U$. Remove a full prime power, choose the shift for the rest, and preserve it modulo the square of the remaining product when inserting the new prime. This uses the recovered coprime return. The [two products exist](OPLiftBatchExists.lean) before any particular mark is selected. Write
$$
V_t=\prod_{1\le j\le k}\bigl(((2+tz)j)^2+1\bigr),\qquad V=V_1.
$$

### Why two readings suffice

For every prime $p\mid U$ the [product identity](OPLockLine.lean) gives
$$
V_t+tU\equiv U+tV\pmod{p^2}.
$$
The terms of degree at least two in the shift contain $z^2$. The proof [combines the individual readings](OPLockLineProduct.lean) along the scan using addition and multiplication of rows.

Take a prime $p>2k$ dividing $U$. There is exactly one $x=2j$ in the scan with $x^2+1=pq$. The [even root comparison](OPLiftBatchPull.lean) forces any occurrence in the shifted scan to have the very same index $j$, even when the shifted inputs exceed $p$. Thus two different indices cannot [supply the square together](OPLiftBatchSquare.lean). The original product contains $p$ once and $1\le q\le x<p$.

At this index the shifted norm is
$$
(x+tzj)^2+1\equiv pq+tzx^2\equiv p(q-t)\pmod{p^2}.
$$
The [simultaneous reading](OPLiftBatchAll.lean) is therefore
$$
p\mid V_t,\qquad
p^2\mid V_t\quad\Longleftrightarrow\quad U+tV\equiv tU\pmod{p^2}
\quad\Longleftrightarrow\quad t\equiv q\pmod p .
$$
The first hit is $q$. In particular $p^2\mid V$ exactly when $q=1$. The test does not require forming any further shifted products.

### An actual mark and a prescribed gap

Fix any recovered count $b$. Choose a common multiple $c$ of the positive counts through $b+1$. Use the existing first encounters at step $2c$ and keep them in the full even scan through $2k=2cm$. For every sufficiently large $m$ the [same motion on both faces](OPLiftBatchMotion.lean) has a first mark $p>2k$ at an input $x>b$. Its column return is nonzero. Every divisor of $q$ through $b$ divides $c$ and hence $x$, as well as $x^2+1$. Thus every such divisor is one. We have
$$
q=1\quad\text{or}\quad q>b.
$$
The compact and partner tests on that motion each hold exactly when $p^2\mid V$.

For example, take $b=3$, $c=12$ and the full scan through $48$. These two rows use one shift and the same $U,V$.

| Input $x$ | Nonzero return | First mark $p$ | First square hit $q$ | Both faces pass |
|---|---|---|---|---|
| $24$ | $577$ | $577$ | $1$ | Yes |
| $48$ | $2305$ | $461$ | $5$ | No |

Both marks even exceed twice the endpoint. This [finite example](test_examples.py) illustrates the distinction at one row. It does not exclude a successful row elsewhere.

### The remaining selection

[Landau's fourth problem](OPLiftBatchLandau.lean) is equivalent to obtaining unbounded primes $p>2k$ with $p\mid U$ and $p^2\mid V$. A sufficiently large prime return gives such a mark by ending the scan at its input. In reverse, ask for a mark exceeding $i^2+1$. Its square hit at one makes it the whole return, so the corresponding input exceeds $i$.

The common shift and the existence of a first hit are unconditional. The hit can depend on the scan. Increasing $b$ also changes the input and the mark, so exclusion of hits from $2$ through $b$ has yet to force a hit at one.

## Many first marks with one cofactor

For any bound $b$ and positive count $H$, [the two faces](OPManyMotion.lean) now give **$H$ distinct first marks with the same cofactor**. This holds on every sufficiently long scan in the family below. Every selected input exceeds $b$. All the returns are nonzero. Each mark $p$ is prime and each return is $pq$ with the very same $q$. Every divisor of $q$ through $b$ is one.

Take the product $P$ of these marks. In the full even scan above, with the same shift $z$ for every prime of $U$, there is a band $1\le q\le L$ on which
$$
0\le t\le L\quad\Longrightarrow\quad
\bigl(P^2\mid V_t\ \Longleftrightarrow\ t=q\bigr).
$$
The [joint test](OPManyJoint.lean) includes construction of the actual product at $q$. Each individual prime square must divide it. Since the marks are distinct, [their squares combine](OPCrowdJoin.lean). Conversely, the positive family has a member, so a hit of the product fixes $t$ by that one member. For **every** selected input, its norm is prime exactly when $P^2\mid V_1$. Both tests on that input's motion give the same answer.

### Removing a fixed fraction of the scan

Fix positive even counts $F,R$. Take the $k$ inputs $x=Fa$ for $1\le a\le k$, and put $D=RFk$. Once $k$ reaches a threshold depending only on $F,R$, choose any $h$ with $144h\le k$ and any positive $E\le(D^2)^h$. The [supply theorem](OPManySupply.lean) produces
$$
x^2+1=pq,\quad p\ \text{prime},\quad D<p\le D^2,\quad p\nmid E,\quad Rq\le x .
$$
For instance $E$ can be the product of any $h$ returns from this scan. The fresh mark misses every one of them.

The proof uses the [existing factorial comparison](#every-sufficiently-long-scan). Write $B=n^2$ with $2B\le k\le8B$. It supplies a divisor $A$ of $(2k)!$ absent from the column, with $B^B\le A^3G^B$ for a fixed $G$. Put $Y=2^{32RF}$. Choose the threshold so that $n\ge8RF$ and $n>Y^9G$. A common multiple $c$ through $D$ can be chosen with $c\le2^{4D}\le Y^B$. Also $D\le n^3$ and $18h\le B$, so [the removed product](OPManyWindow.lean) satisfies $E^3\le n^{18h}\le n^B$. If $A\le c^3E$ then
$$
(n^2)^B\le A^3G^B\le(Y^9nG)^B,
$$
contrary to the choice of $n$. Hence [$c^3E<A$](OPManyPrice.lean). The [prime power comparison](OPManyFresh.lean) gives a power in a single return that fails to divide $c^3E$. A base through $D$ would put the whole power in $c^3$. A larger base can occur only once since the return is at most $D^2$, so it misses $E$.

### Why one cofactor repeats

Choose $F$ twice a common multiple through $b+1$. Put $R=144FH$ and take $k=144HL$, so $Fk=RL$. [Repeated removal](OPCrowd.lean) produces $HL+1$ distinct marks, each with $Rq\le x\le RL$. There are only $L$ positive cofactor rows through $L$. [Separating one row at a time](OPCrowdBand.lean) leaves [a family of size $H$](OPManyEqual.lean) with one $q$. The [stride](OPManyFamily.lean) rules out any nonunit divisor of $q$ through $b$, because it would also divide $x$. Embedding these inputs into the full even scan gives the simultaneous test above.

## Three indices in one block

There is a second restriction on that same kind of cofactor. Suppose every positive count through a block width $J$ divides $F$. In any block of $J$ consecutive indices, if a count $q$ divides both $(Fa)^2+1$ and $(Fc)^2+1$ at distinct indices, it divides
$$
F^2(a-c)(a+c).
$$
It is coprime to $F$ and the positive gap divides $F$. Thus [the entire divisor](OPNearCancel.lean) divides $a+c$. With a third distinct index $g$ it divides $a+g$ too. It then divides the gap between $c$ and $g$, hence $F$, forcing [$q=1$](OPNearThree.lean).

[The combined construction](OPManyCross.lean) chooses $J=288H$ and a fixed even stride covering the width and exceeding $b$. For all sufficiently large $L$ it uses $L$ blocks, $k=JL$, $R=FJ$. This time removal gives $2HL+1$ marks. [Discard blocks with fewer than $H$ marks](OPCrowdFanPrune.lean). More than $HL$ remain. The [two selections](OPManyFan.lean) give $H$ marks with the same cofactor, **each in a block that contains at least $H$ large marks**. The blocks can differ. A triple with the same cofactor in one block would suffice for primality. The proof has yet to force that overlap.

For a small [example](test_examples.py), use stride six and the full even scan through $108$.

| Stride indices | Prime marks | Shared square hit |
|---|---|---|
| $11,14,15$ | $4357,7057,8101$ | $1$ |
| $13,17,18$ | $1217,2081,2333$ | $5$ |

Both families pass the nonzero test. Each block $13$ through $15$ and $16$ through $18$ has three marks above $648$. Yet the three hits of five lie across the two blocks. Widening to six would introduce the gap five, which fails to divide the stride. This illustrates the local distinction. It makes no claim about the threshold of the construction.

## What nonzero rows force together

Fix a lower bound $b$. For an even $x>b$ write $N(x)=x^2+1=pq$ with $p$ prime and $p>x$. The [first encounter](OPFirstRow.lean) marks $p$. The [cofactor](OPNestPrime.lean) $q$ is determined by that marked row, even across scans. Indeed the even root below $p$ is [unique](OPNestThresholdUnique.lean), so the two norms agree and cancellation fixes $q$.

Choose $H$ distinct marks first. Then give an observer $k$ nonunit count rows. A row meets a mark when it divides its cofactor. [Avoidance through $k$](OPNestUnit.lean) means that every choice of at most $k$ such rows misses some mark. The missed mark may depend on the choice. The observer can use composite rows and can choose after seeing the marks.

| Which choices must miss a mark? | Exact condition on this family |
|---|---|
| All choices of fewer than $H$ rows | A unit cofactor occurs, or distinct marks have pairwise coprime cofactors. |
| All choices of at most $H$ rows | A unit cofactor occurs. |

The [second test](OPNestThreshold.lean) follows by taking the distinct cofactor rows themselves if every cofactor is a nonunit. Conversely no nonunit divides one. For the [first test](OPNestSharp.lean), a common nonunit divisor at two marks would let one row meet both. [Remove these two marks](OPNestCollision.lean) and cover the others by their own cofactors, using at most $H-1$ rows in total. In the other direction pairwise coprimality lets each nonunit divisor meet at most one mark. The argument counts rows throughout, including when one row has several representatives.

### What we can choose

For every $b$ and positive $H$ the [construction](OPNestAlmost.lean) supplies $H$ marks passing the first test. Each selected cofactor also occurs at $H$ distinct marks above the bound. These additional witnesses can lie outside the selected family.

To see how, multiply the marks chosen so far to get $v$. Each previous cofactor satisfies $q\le x<p\le v$. Run the [common cofactor construction](OPNestFresh.lean) with cutoff $b+v$. Every new mark exceeds $v$. Every nonunit divisor of its cofactor exceeds $v$ too. [Keep one new mark](OPNestGather.lean) and retain the others as witnesses. No average or limiting density enters the comparison.

[Both faces](OPNestMotion.lean) read the same family. Every mark has a nonzero column return. The second test holds exactly when some first mark in the family admits a single motion satisfying both the compact and partner tests. Thus [requiring the second test for every bound and positive size](OPNestLandau.lean) is equivalent to Landau's fourth problem. Prime norms above every bound would let us [choose each next mark](OPNestPrime.lean) above the preceding product. Conversely size one already suffices. The construction for the first test allows all the cofactors to be nonunits.

### What fits in one block

[Reverse the order of the two selections](OPNestFan.lean). In every sufficiently long scan, one block of $288H$ stride indices now contains $H$ distinct marks, each with $H$ witnesses for its cofactor somewhere in the scan. [Index uniqueness](OPNestIndex.lean) puts each cofactor at the corresponding position inside the block. A nonunit divisor cannot meet three of the selected marks, by the [three-index comparison](OPNestThin.lean). Thus this [single block](OPNestBlock.lean) passes the avoidance test for every $k$ with $2k<H$.

A small [example](test_examples.py) separates the two tests. On the stride $12$, take $x=12i$ and the three successive indices below. Each indicated quotient $N(x)/q$ is a prime exceeding $691200$.

| Index $i$ | Cofactor $q$ | Two other indices with this cofactor |
|---|---|---|
| 1085 | 97 | 952, 988 |
| 1086 | 25 | 386, 461 |
| 1087 | 13 | 265, 853 |

Any two nonunit rows miss at least one cofactor. The three rows $97,5,13$ meet all of them. This illustrates the distinction on a fixed family. It does not exclude other choices of marks. In fact the next index, $1088$, gives a unit cofactor.

## One width for every lower bound

Choose a family size $H$. The [width theorem](OPSpaceWindow.lean) gives a single positive $W$. For **every** lower bound $b$ we can then find $H$ distinct first marks $p$ with even inputs $x>b$ in the same interval $(A,A+W]$. Write
$$
x^2+1=pq,\qquad x<p.
$$
The cofactors $q$ of distinct marks are pairwise coprime. Each $q$ also occurs at $H$ distinct marks above $b$, possibly outside the interval. Thus [any fewer than $H$ nonunit rows](OPNestSharp.lean) miss some cofactor even if chosen after seeing the interval and all its marks. The location $A$ can depend on $b$.

### Where shared divisors go

Take a block of $m$ consecutive indices at step $F=2g$ with every positive count through $m$ dividing $F$. Suppose a divisor $c$ meets the cofactors at two distinct indices $i,j$. It divides both norms. The [two-index comparison](OPSpacePairShift.lean) gives $c\mid i+j$ because the nonzero gap divides $F$ and $F$ is coprime to each norm. Thus for $a=|j-i|$,
$$
c\mid (ga)^2+1,\qquad c\mid U=\prod_{a=1}^{m}((ga)^2+1).
$$
This [product](OPSpacePair.lean) is independent of the block location. Each shared nonunit exceeds $m$. A factor shared by two marks is [coprime to every third cofactor](OPNestThin.lean).

### Selecting the marks

Choose $k$ with $n=(H+1)k$, $m=288n$ and a step as above for which $U<(m^k)^k$. The [width construction](OPSpaceWidth.lean) obtains the strict inequality from the [common multiple](OPSpaceWidthCover.lean) and the [bound on the product](OPSpaceWidthBatch.lean). We take $W=Fm$. The [block construction](OPNestFan.lean) supplies $n$ marks in one block. To put the inputs beyond $b$ it suffices to start with a scan whose prime threshold reaches $b^2+1$. Each prime exceeds that threshold and divides its own norm, so [its input exceeds $b$](OPSpaceFar.lean).

Take one mark and call another a neighbor if their cofactors share a nonunit divisor. There are two cases in the [selection proof](OPSpacePick.lean).

- With fewer than $k$ neighbors, keep the mark and set aside its neighbors. This uses at most $k$ marks.
- With at least $k$ neighbors, discard this mark alone. Choose one shared nonunit for each of $k$ neighbors. These divisors are pairwise coprime. Their product is at least $m^k$ and [divides $U$](OPSpaceStrip.lean). After division every shared divisor between remaining marks still divides the quotient.

The second case cannot occur $k$ times since the quotient stays positive. The first case therefore supplies $H$ marks. [Reading back the indices](OPSpaceFinish.lean) keeps their inputs in the original interval.

For example, the [four consecutive indices](test_examples.py) from $78473$ to $78476$ at step $12$ have cofactors $377,2885,29,65$. The first shares $29$ with the third and $13$ with the fourth. Removing both factors from the gap product leaves the $5$ shared by the second and fourth. The second and third have coprime cofactors, both larger than one. This is why the conclusion still leaves the test with all $H$ rows open.

## Comparing two hits on the same scan

The [width can now be fixed](OPChorusWindow.lean) before choosing how many times to see each cofactor. Choose the number $H$ of nearby marks. This gives a positive width $W$. Now choose any positive repetition count $T$ and lower bound $b$. Set
$$
R=WT,\qquad u=RL,\qquad v=Ru.
$$
For **every sufficiently large $L$**, scan the even inputs through $u$. In one interval $(A,A+W]$ ending at or below $u$, there are $H$ distinct first marks $p$. Their inputs $x$ exceed $b$, their marks exceed $v$, and the cofactors $q$ in $x^2+1=pq$ are pairwise coprime. Each $q$ lies between one and $L$ and occurs at $T$ distinct marks above $v$ on this same scan. The extra witnesses can lie outside the interval. Their number can be prescribed independently of $W$.

### Why the width stays fixed

Use the preceding [gap product](#one-width-for-every-lower-bound) to fix a stride $F$, a target of $n$ marks before selection, and blocks of $m=288n$ indices, with $W=Fm$. The [existing supply](OPNestPrep.lean) at the larger size $nT$ gives more than $2nTL$ marks across $L$ blocks of $mT$ indices. [Subdivide each block](OPChorusBlock.lean) into $T$ blocks of $m$ indices. There are now $TL$ block labels and still only $L$ cofactor labels.

Discard the marks at each cofactor occurring fewer than $nT$ times. More than $nTL$ marks remain, so [one short block](OPChorusFan.lean) contains at least $n$ of them. This uses the exact equality $n(TL)=(nT)L$. The [selection](OPChorusPack.lean) retains $H$ marks with pairwise coprime cofactors, and keeps $T$ witnesses of each cofactor. Each selected mark still refers to its original input.

### Divisibility tests the whole return

Use the [common shift](#one-shift-for-all-first-marks) $z$ for the full even scan. For $0\le t\le L$ put
$$
V_t=\prod_{a=1}^{u/2}\bigl(((2+zt)a)^2+1\bigr).
$$
A hit for $p$ means $p^2\mid V_t$. At the selected mark, [a hit exists and its row is unique](OPChorusHit.lean). If $P$ is the product of the $T$ witnesses of its cofactor $q$, then on this band the [joint reading](OPChorusJoint.lean) is
$$
p^2\mid V_t \quad\Longleftrightarrow\quad t=q
\quad\Longleftrightarrow\quad P^2\mid V_t.
$$
Take distinct selected marks $p,r$ and any of their respective hits $t,s$. The two hit indices are coprime. Consequently
$$
t\mid s \quad\Longleftrightarrow\quad t=1
\quad\Longleftrightarrow\quad x^2+1=p.
$$
The [two faces](OPChorusMotion.lean) of the first motion both test this same divisibility. The original column is nonzero in all cases. The [same comparison](OPChorusReturn.lean) decides primality of the norms at **all $T$ witnesses** for that first cofactor. Reversing the comparison tests the other motion. A [common hit](OPChorusCommon.lean) forces two distinct prime norms.

For a finite [test](test_examples.py), take $W=4$, $T=2$, $L=39$. All six marks below exceed $2496$. The same $z$ serves every entry of the even scan through $312$.

| Inputs | First marks | Hit indices | Prime norms |
|---|---|---|---|
| $54,56$ | $2917,3137$ | $1,1$ | Both |
| $150,152$ | $22501,4621$ | $1,5$ | First |
| $310,312$ | $5653,19469$ | $17,5$ | Neither |

The pairs illustrate the tests on actual marks. They do not compute the general width or threshold. The last pair shows the issue with using nonzero returns alone. Both hits exist, and neither divides the other. The outstanding step is to force a divisible pair above every lower bound or otherwise supply a unit return.

## Excluding prime divisors in two stages

The [column exists](OPColumnReturn.lean) and [its row is nonzero](OPColumnMeasures.lean). At $x=8$ those statements apply to $65$. The first prime mark is $13$ and the remaining factor is $5$. The [split theorem](OPFirstRowFar.lean) supplies examples of this distinction above every bound. How many choices for the remaining factor can we exclude while keeping a first mark?

Fix $H>0$. The [window theorem](OPSiftWindow.lean) fixes a stride $F$, a block length $m$ and width $W=Fm$. Choose any repetition count $T>0$ and lower bound $b$. For every sufficiently large $L$ the scan has $k=mTL$ stride positions, with endpoint $u=Fk$ and threshold $v=WTu$. In particular $k=288a$ for a positive count $a$. We can specify two lists of prime rows at different times.

1. **After fixing the scan size**, give a list $E$. For each prime $c$ in it choose a positive width $m_c<c$ and enough blocks $B_c$ that $m_cB_c\ge k$. The [allowance](OPSiftBudget.lean) is $\sum_{c\in E}2B_c\le a$. It counts whole prime rows once each. No average over inputs is needed.
2. **After seeing the selected marks**, give any further list of fewer than $H$ prime rows. There is no restriction on their sizes.

The first choice leaves $H$ distinct marks in a single interval of width $W$. Their inputs exceed $b$, the marks exceed $v$, and the cofactors $q$ are pairwise coprime. Each $q$ is at most $L$ and occurs at $T$ distinct first marks on the scan. All prime divisors of every selected $q$ exceed $m$ and miss $E$. For the second choice, [one of those cofactors](OPSiftAfter.lean) still misses the whole list. Either that cofactor is one, giving $T$ prime norms, or some prime $c$ in $(m,L]$ outside **both** lists divides all $T$ returns of that group.

### Why two places suffice

At two distinct indices $i,j$ of one short block, a prime $c$ dividing both norms divides $F^2(i-j)(i+j)$. It misses $F$ because the norm differs from a multiple of the input by one. The gap has magnitude less than $c$. Thus [$c\mid i+j$](OPSiftThinGap.lean). Three such indices would put $c$ in a [nonzero gap](OPSiftThin.lean) within the block. A first mark above the endpoint has a unique index. Consequently at most [two marks per block](OPSiftCost.lean) can be lost to $c$.

With stride two, the indices $21,24,26$ have first marks $353,461,541$ and common cofactor $5$. The first two fit in a block of four positions. A block of six can contain all three. Primality of the row also matters. At indices $69,74,126$ the common cofactor is $65$ and the first marks are $293,337,977$. All three indices fit in fewer than $65$ positions. These are [local checks](test_examples.py) of the two-place argument.

### What survives

Double the number of initial candidates per short block compared with the [earlier selection](#why-the-width-stays-fixed). The existing supply gives more than $2a$ first marks. [Removing hits](OPSiftBudget.lean) of the first list leaves more than $a$. Write $a=2nTL$, with $n$ the required number of marks before selecting pairwise coprime cofactors. The [two labels](OPSiftFan.lean) still give one block containing $n$ marks whose cofactors each occur at least $nT$ times. [Select the $H$ marks](OPSiftPack.lean) inside this block. Each retains its earlier divisor exclusions, the joint shift test and $T$ witnesses. Fewer than $H$ further primes can meet at most that many of the selected cofactors.

There is an [explicit supply](OPSiftList.lean) for the first list. Whenever $L=576AB$ with $A,B$ positive, any $A$ prime rows above $576A$ fit. Use width $576A$ for all of them. The number of blocks is $k/(576A)$, so the total charge is exactly $k/288$. The public theorem constructs this allowance at the same $k$. For a finite check take $k=576$, $F=2$ and $c=857$. The input $1064$ at position $532$ actually loses a first mark when $857$ is excluded. This example tests the removal rule independently of the much larger existence threshold.

The order of the choices matters. The interval can depend on $E$. The second list can depend on the interval. The construction has yet to cover all possible residual prime rows on the same scan. In particular, allowing an arbitrary second list of size $H$ would already force the unit by the [threshold test](#what-nonzero-rows-force-together).

### A scan with two surviving nonunit cofactors

Take $F=12$, $m=3$, $W=36$, $T=2$, $H=2$, $b=10000$ and $L=1152$. The scan has $k=6912$ positions, $u=82944$ and $v=5971968$. For the first list choose $577$. Twelve blocks of width $576$ use exactly $24=k/288$ places. This removes an actual first mark at index $5768$, since $69216^2+1=577\cdot8303041$.

The block at indices $973,974,975$ contains no prime norm. The last two positions give the following marks above $v$, each with another witness on this scan.

| Input $x$ | Mark $p$ | Cofactor $q$ | Second input | Second mark |
|---|---|---|---|---|
| $11688$ | $27321869$ | $5$ | $11712$ | $27434189$ |
| $11700$ | $8052353$ | $17$ | $13596$ | $10873601$ |

Even the largest permissible block widths for $5$ and $17$ would each exceed the first allowance in total charges. The second list can name one prime. Choosing either prime leaves both witnesses of the other group composite. This [finite check](test_examples.py) concerns the selected block and the exclusion rules. It makes no claim about the existence threshold or the other blocks.

## Recovering the cofactor from distances

Write $N(x)=x^2+1$. Take a group of first marks with even inputs above $b$, each of the form $N(x)=p_xq$ with $p_x>x$ prime and the same $q$. The [test for an input](OPSpacingPair.lean) asks only for $p_x\mid N(x)$ with the mark in the group. The [uniqueness of the even root](OPNestThresholdUnique.lean) recovers the same cofactor at any representative of that mark.

The group supplies [two distinct inputs](OPSpacingExists.lean) when it has at least two marks, and [three ordered inputs](OPSpacingThree.lean) when it has at least three. Indeed, at fixed $q$, equal inputs would force equal marks by cancellation. These existence proofs are separate from the measurements below.

### Two inputs

For $x<z=x+2h$ the [exact reading](OPSpacingGCD.lean) is
$$
\gcd\bigl(N(z),hN(h)\bigr)=q.
$$
Put $y=x+h$. Subtraction gives $q\mid hy$ because $q$ is odd. The [identity](OPSpacingIdentity.lean)
$$
hN(z)=hN(h)+hy(z+h)
$$
gives $q\mid hN(h)$. Conversely, $q\le x$ gives $(z+h)q\le(z+h)y=z^2-h^2<N(z)$, so $p_z>z+h$. If $p_z$ divided $hN(h)$ it would divide the product $hy(z+h)$, whose three positive factors are smaller. Thus the gcd retains exactly $q$, with multiplicity.

### Three inputs

For $x<y<z$ write $y-x=2h$ and $z-y=2k$. The [second reading](OPSpacingTriangle.lean) uses just the product of the three half-gaps and the last norm,
$$
\gcd\bigl(N(z),hk(h+k)\bigr)=q.
$$
The two consecutive comparisons give $q\mid h(y-h)$ and $q\mid k(y+k)$. Multiply by $k$ and $h$ respectively and [subtract](OPSpacingTriple.lean). This gives $q\mid hk(h+k)$, including when different factors of $q$ divide different distances. All three half-gaps lie below $p_z$, so the product misses $p_z$.

In either measurement, coprimality is equivalent to $q=1$. One such test determines primality at [every input of the group](OPSpacingFamily.lean), including inputs outside the chosen pair or triple.

### What is fixed by the gaps alone

The following [four triples](test_examples.py) have identical consecutive half-gaps $57,60$ and total half-gap $117$. Every displayed mark is prime and exceeds its input.

| Inputs | Marks | Common cofactor |
|---|---|---|
| $2,116,236$ | $5,13457,55697$ | $1$ |
| $458,572,692$ | $41953,65437,95773$ | $5$ |
| $190,304,424$ | $2777,7109,13829$ | $13$ |
| $138,252,372$ | $293,977,2129$ | $65$ |

For the last triple, no single distance is divisible by $65$. The distance $60$ supplies five and $117$ supplies thirteen. The product is common to all four examples. The last norm distinguishes all four readings.

Take $T\ge3$ in the [two-stage construction](#excluding-prime-divisors-in-two-stages). After both lists are fixed, [one group](OPSpacingAfter.lean) has the following alternative. Either all its $T$ returns are prime or **one prime** $c$ in $(m,L]$ outside both lists divides every pair reading $hN(h)$ and every triple product $hk(h+k)$ in that group. The same $c$ must work throughout.

For instance, the three inputs $36,66,264$ have half-gaps $15,99,114$. The gcd of their three pair readings is six. Neither two nor three can divide their norms, so no such common prime exists. This is a finite example. The construction still needs to force the absence of such a prime above each bound, or otherwise produce a unit return.

## The least count sharing a prime with every cofactor

Take the $H$ marked rows from the [first selection](OPSiftWindow.lean). Let $q_p$ be the cofactor at mark $p$. Say a positive count $y$ **meets** a mark if a prime divides both $y$ and $q_p$. The prime may vary with the mark. The [comparison](OPContactTest.lean) either finds such a prime for every mark or supplies a mark with $\gcd(y,q_p)=1$.

For each mark we can instead use [the distances](OPContactDistances.lean) in a group of $T\ge3$ repetitions. A prime of $y$ must divide both readings of every pair and both readings of every triple. The [existence of pairs and triples](OPSpacingFamily.lean) matters here. Either set of comparisons alone recovers divisibility by that prime, even when the cofactor has a repeated factor.

The selected cofactors are pairwise coprime. If any $q_p=1$, no $y$ meets all the marks. Otherwise [there is a least positive such count](OPContactMinimum.lean). Its row is unique and its value is
$$
M=\prod_p c_p,\qquad c_p=\text{least prime divisor of }q_p.
$$
To see necessity, take any $y$ meeting all the marks. Remove one mark $p$ and divide $y$ by one of its witnesses $r\mid q_p$. No other mark uses $r$, by coprimality. Thus [the quotient still meets the remaining marks](OPContactCut.lean). It is at least their minimum, and $r\ge c_p$. Conversely, multiplying their minimum by $c_p$ [restores the removed mark](OPContactPush.lean). The empty product starts at one.

All $H$ factors are distinct and outside the first exclusion list. Since $m<c_p\le L$, the [bounds](OPContactBound.lean) are
$$
(m+1)^H\le M\le L^H.
$$
The lower inequality is strict for $H>1$. Below $M$ every positive count misses a whole group. In particular, the [finite test](OPContactWindow.lean) detects a unit exactly when **every** positive $y\le L^H$ fails the distance comparisons for at least one mark. The lower bound alone only rules out an initial part of this range.

For [an example](test_examples.py) take inputs $112,122,138$ with cofactor $65$ and $30,64,106$ with cofactor $17$. The first count meeting both groups is $85=5\cdot17$. Another is $221=13\cdot17$, which is not divisible by $85$. With cofactors $5,25$ a single factor of five suffices for both. The product formula needs coprimality even when the marks are distinct.

## Counting simultaneous roots below the minimum

Write $N(x)=x^2+1$. When no cofactor is a unit, the least count $M$ above is a product of $H$ distinct odd primes. Each divides a norm. How many rows $x<M$ satisfy $M\mid N(x)$, and which of them could introduce a new prime?

1. Each [prime factor](OPForkPrime.lean) admits exactly two roots, exchanged by reflection. For coprime factors, [each pair of roots](OPForkLift.lean) lifts to one row below the product. Conversely each root projects to such a pair. Adding a prime therefore [doubles the count](OPForkStep.lean). Starting with the single row $0$ below $1$ gives [exactly $2^H$ rows](OPForkCount.lean).
2. For $H\ge1$ reflection $x\mapsto M-x$ pairs the even rows with the odd ones. Thus [exactly $2^{H-1}$ are even](OPForkEven.lean).
3. A prime $p>x$ of $N(x)$ must [divide $M$](OPForkRare.lean). Otherwise $M$ divides the complementary factor, which is at most $x<M$. If an earlier even root exists, its norm also contains $p$. That contradicts uniqueness of the even root below $p$. So only the least even root can introduce a new prime. At every later even root [each prime has already appeared](OPForkHistory.lean) on an earlier even norm and no turn gives a first encounter.

For $M=65$ the even roots are $8,18$. The first introduces $13$. The second gives $325=5^2\cdot13$. For $M=85$ the even roots are $38,72$ and neither introduces a new prime. Indeed $N(72)=5\cdot17\cdot61$ meets both example groups. Although $72<85$, its norm exceeds $65^2$.

For the selected family with $H\ge2$ and $T\ge3$, we can now [test for a unit](OPForkWindow.lean) using just the even inputs $x<L^H$ at which every prime factor of $N(x)$ has appeared earlier and no turn gives a first encounter. A unit occurs exactly when every such norm fails the distance comparisons for at least one mark. The bound is on **the input** $x$. Indeed a unit cofactor prevents every norm from meeting all the marks. Conversely, if there is no unit, removing the least even root leaves [at least $2^{H-1}-1$ witnesses](OPForkContact.lean) below $M\le L^H$, each passing every comparison. This counts witnesses under the nonunit assumption. It does not force that assumption to fail above an arbitrary lower bound.

## Recovering each least prime with three norms

Write $N(u)=u^2+1$. The previous test asks if a single norm shares some prime with each group. Can we recover **exactly one copy of each least prime** by comparing the same few inputs with every group?

Take $H\ge2$ first marks with pairwise coprime cofactors. For a mark $p$ let $w$ be its even input below $p$, with $N(w)=pq_p$. For each positive divisor $s$ of $N(w)$ the [input bound](OPTrioBelow.lean) gives
$$
s\le w\quad\Longleftrightarrow\quad s\mid q_p.
$$
Indeed $q_p\le w<p$. A divisor below $p$ misses $p$ and divides the cofactor. The converse follows from the bound on $q_p$.

For three distinct auxiliary inputs $x,y,z$, keep all $s\le w$ dividing the four norms
$$
N(w),\qquad N(x),\qquad N(y),\qquad N(z).
$$
The [test](OPTrioBelow.lean) requires these divisors to be exactly $1,r$ for some prime $r$ at each mark. The same triple serves all the marks. This measurement uses only their original inputs, marks and the three auxiliary norms. If a cofactor is one, its input permits [only the divisor one](OPTrioTest.lean), so no triple passes.

### Constructing the three inputs

Suppose all the cofactors exceed one. As above, let $M$ be the product of their least primes. Remove the [least factor](OPTrioLeast.lean) $c$, writing $M=hc$. At one root below $h$ take the two [lifts](OPTrioLift.lean) below $M$, ordered as $y<x$. Write $z=M-x$. These are three distinct roots, and $h\mid x-y$.

- Every prime of the three norms that misses $M$ [is smaller than $c$](OPTrioSmall.lean). Indeed a common prime $r\nmid M$ gives $z\equiv x\pmod r$ from the two reflected roots. From $y$ we get $r\mid x-y$ or $r\mid y+z=M-(x-y)$. Both numbers are positive multiples of $h$ strictly below $M$. Cancel $h$ to obtain $r<c$.
- A prime dividing $M$ occurs [only once in the product](OPTrioSimple.lean). Its square cannot divide both [reflected norms](OPTrioPower.lean). Otherwise their difference would force that prime to divide $x-z$ as well as $x+z$. The prime is odd and misses $x$.
- Every prime of $q_p$ is at least $c$. Of the primes of $M$, only [the least prime of $q_p$](OPTrioShared.lean) can divide it, by coprimality between groups. Therefore [intersecting the four readings](OPTrioExact.lean) leaves exactly the divisors of that prime.

The [three inputs](OPTrioRoots.lean) are below $M$. If every $q_p\le L$, they are [below $L^H$](OPTrioWindow.lean). A different bound uses only the original marks. Replacing each mark with a prime of its cofactor gives [a count meeting every group](OPTrioBound.lean) at most the product of the marks. The minimum is at most this count.

### Examples and the remaining existence question

For marks $41$ and $89$ the inputs $32$ and $34$ have cofactors $25$ and $13$. Thus $M=65$. Take $(x,y,z)=(57,18,8)$. The first two norms both contain $25$, and the last removes the extra five. At $(302,157,191)$ the two reflected norms both contain $17\cdot37$, and the middle one removes $37$. Also the three norms alone can share extra primes. At $(242,83,447)$ their gcd is $5\cdot13\cdot53$, while $M=13\cdot53$. The [examples](test_examples.py) check the intersection at each original input.

For every lower bound and $H\ge2$, the [supply theorem](OPTrioMarks.lean) constructs $H$ marks with repeated readings and all the earlier avoidance tests below $H$. For **any** such family, a unit occurs exactly when no triple below the product of the marks passes. The [two directions](OPTrioLandau.lean) identify Landau with the existence above each bound, for each $H\ge2$, of a family passing those shorter avoidance tests and admitting no such triple. The reverse direction uses just $H=2$. The supply gives the family and the decision. What remains is to force the outcome with no triple.

## One earlier column contains all the shared divisors

[Column existence](OPColumnReturn.lean#L50) and [agreement at every nonzero count](../number-theory/CountAgreement.lean#L159) apply to the same row. Take any input $x$ and any divisor $z$ of $x$. The returned row $N=x^2+1$ is nonzero. Every immediate image containing $N$ [misses $z$](OPColumnOmit.lean), since any common divisor divides the unit increment. The [four readings](OPColumnMeasures.lean) exist on $N$. An immediate mark in that row's divisor scan is itself the returned row exactly when the path has length one.

For example, the input $8$ returns $65=5\cdot13$. Its divisor count is $4$, divisor sum $84$, totient $48$ and path length $2$. All four readings exist. Each rejects immediacy. The two prime marks both miss $8$.

There is more structure when we choose the input. Fix **any** positive counts $z,B$. The [construction](OPWideInput.lean) gives

$$
x=2zj,\qquad j>0,\qquad N=x^2+1=pq,\qquad p>2zBx,\qquad Bq\le j,
$$

with $p$ prime. The [same motion](OPWideMotion.lean) gives a first mark $p$ and misses $z$. For any turn, take $y$ to be $2z$ times the remainder of $j$ upon division by $q$. Then $By<x$. On the [two sides](OPWideDisplace.lean) and at the [earlier column](OPWidePrior.lean) we have

$$
\gcd(N,x-y)=\gcd(N,y^2+1)=q,\qquad \gcd(N,x+y)=1.
$$

The reason is that $q$ divides $x-y$ and hence $y^2+1$. The prime $p$ exceeds $2x$ and its image misses every earlier even return. A divisor of $N$ common to both sides would divide $2x$ and hence $x^2$ because $x$ is even. It must divide the unit. The same cancellation shows that every divisor shared with **any** earlier even return already divides $y^2+1$.

The [path length](OPWideAgreement.lean) of $N$ is one more than the length of $q$. The following tests on the same input are equivalent.

- The immediate motion marked by $p$ passes the compact test.
- That motion passes the partner test.
- The two sides $x-y$ and $x+y$ have the same divisors in common with $N$.
- The earlier input is zero, $q$ is the unit, and the path of $N$ has length one.

For $z=3,B=2$, take $j=13$. Then $x=78$, $N=6085=1217\cdot5$, $y=18$ and $y^2+1=325$. The common part is $5$. At $z=1,B=3,j=3$ we have $x=6$, $N=37$ and $y=0$. Thus the construction permits both readings. The outstanding question in [the formulation without a bound](#a-question-with-no-size-bound) asks for a joint success missing each prescribed row. Requiring the input also to be a multiple of that row would strengthen the request.

### How the step and scale are chosen

A [factorial comparison](OPSplitCover.lean) puts a gap at every position $i$ from $1$ to $m$. If $m!$ divides $c(i-1)!(m-i)!$ at every gap, every such $i$ divides $c$. [Doubling the range](OPSplitDouble.lean) multiplies $c$ by the middle coefficient $(2m)!/(m!)^2$. The [two ways to shorten a split](OPPascalSize.lean) bound this factor by $2^{2m}$. Starting with the unit gives a [positive common multiple](OPShortCover.lean) through $n$ of size at most $2^{4n}$. The [cube of this multiple](OPCoverCube.lean) contains every power at most $n^2$ with positive base at most $n$. Pair the factors in the power into two equal blocks and at most one extra copy of the base. Each block is at most $n$.

Put $D=2z$, $R=DB$ and $M=RD$. Use $h=36M+1$ in the preceding factorial construction. At its $k$ choose the common multiple $c$ through $n=Mk$. The [comparison of cubes](OPCoverSelect.lean) gives $c^9\le 2^{36Mk}<2^{hk}\le a^3$, hence $c^3<a$. Apply the [product comparison at step $D$](OPStridePeak.lean#L58). Some power dividing a return on this scan misses $c^3$. Every return is at most $n^2$, so the base prime [exceeds $n$](OPWidePrime.lean). This gives $p>RDk\ge Rx$. Since $p q=x^2+1$, [cancelling the input](OPWideRatio.lean) gives $Rq\le x$, hence $Bq\le j$. Both $z$ and $B$ were fixed before the scan.

## A single remainder test

Use the [existing division comparison](../number-theory/CountResidue.lean#L20) with divisor $1+1$. Its remainder is smaller than two. If two fails to divide the input, the remainder must be one. [The proof](OPParity.lean#L18) removes one step from the gap to two and uses the earlier classification of partitions of the unit.

For the first question, [DivisorRead](../number-theory/CountDivisorRead.lean#L106) starts with zero hits and zero total, tests successive counts through the endpoint, and includes the endpoint. The [old existence and uniqueness result](../number-theory/CountDivisorRead.lean#L127) already gives the same two totals by rows for every scan at that endpoint. For odd $n$ every hit $d$ is odd. Otherwise the two successive divisibilities $2\mid d$ and $d\mid n$ would give $2\mid n$. At every hit the first reading gains one, the second gains $d$, and misses preserve both. Therefore [both readings have the same remainder throughout](OPParity.lean#L34).

In particular $\sigma(n)=n+n$ forces $\tau(n)$ even, and [the prime sum](../number-theory/CountDivisorRead.lean#L176) would force $n=1$ if $n$ were prime. A separate [scan at a prime divisor](OPFactors.lean#L19) starts with the unit hit. Each further hit either preserves the sum modulo that prime or supplies a different prime divisor. If no different prime ever appeared, the sum would still be one modulo the first prime, contradicting perfection. The earlier unit reading excludes $n=1$ and the earlier factor theorem supplies a first prime. This second argument works for every perfect count. For instance $15$ passes both necessary tests with four divisors and two distinct primes, yet its divisor sum is $24$.

The earlier [three-prime result](OPReturn.lean#L43) leaves candidates such as $105$. The [new proof](OPFourPrimes.lean#L20) constructs four distinct prime divisors. For example, $3^2\cdot5\cdot11^4$ passes the shape test and supplies five through the power of eleven. The divisor sum forces a fourth prime, $3221$, missing from this candidate. The argument applies to all positive odd counts, including those outside the unit column.

For every perfect endpoint, [the full power of each prime](OPReturn.lean#L32) must divide the divisor sum of the complementary factor. Write $n=p^k m$ with $p\nmid m$. The [two directions of the comparison](DIVISOR-CHAINS.md#exact-sums-along-a-repeated-prime) give $\sigma(n)=\sigma(p^k)\sigma(m)$ and $p\nmid\sigma(p^k)$. The whole power $p^k$ must therefore divide $\sigma(m)$. At $105$ the test already fails for $p=5$ because $\sigma(21)=32$.

For the second question, squaring an odd $x$ preserves the unit remainder, so $x^2+1$ is even. The only even prime is the doubled unit. [Cancellation and the factors of one](OPParity.lean#L66) then force $x=1$. Conversely this input gives two.

## A Gaussian prime with one fixed coordinate

Choose any recovered turn $i$. The [fixed-coordinate comparison](OPLandau.lean#L18) keeps the point $z=x+i$ throughout. Its norm is $b=x^2+1$. Primality of the norm already implies primality of the Gaussian point by [the earlier norm proof](../number-theory/CountQuadratic.lean#L48).

Conversely, suppose the point is prime. Its norm is a positive nonunit, so take a count prime $p$ dividing it. The [column test](../number-theory/CountRoot.lean#L25) rules out $p$ dividing $z$ or its adjoint as Gaussian elements. The common generator of $p$ and $z$ has two constraints. If it were a unit, cancellation would put $p$ in the adjoint column. If its cofactor in $p$ were a unit, $p$ would divide $z$. Consequently the generator has norm $p$ by [the factor norm theorem](../number-theory/CountQuadratic.lean#L86). Since it divides the prime $z$ and is a nonunit, its cofactor in $z$ is a unit. Thus $b$ has the row of $p$.

This proves an [equivalence of the unbounded statements](OPLandau.lean#L60) preserving each input and bound. The unit and doubled unit give the examples $2$ and $5$. Arbitrarily large Gaussian primes with unrestricted coordinates would not settle this question.

## What the prime diamond and cube tell us

The [diamond](../RHDiamond.lean#L62) and [cube](../RHTripleReading.lean#L100) compare different orders of prime steps to a common endpoint. At zero shift the [trace](../RHTraceZero.lean#L37) sees the endpoint norm plus one. A single scaled amplitude sees one chain of suffix products including the unit. The divisor sum instead needs every distinct divisor exactly once. This suggests asking whether the divisors of one Gaussian point already give all the hits of the count scan.

Fix $z=x+i$ and $b=x^2+1$. The [divisor comparison](OPDivisors.lean#L165) gives two answers.

1. Every count divisor $d$ of $b$ is the norm of a Gaussian divisor of **this same** $z$. Any common generator of $d$ and $z$ realizes that norm. Conversely the norm of every Gaussian divisor of $z$ divides $b$.
2. For any two Gaussian divisors $p,q$ of $z$, we have $p\mid q$ exactly when $N(p)\mid N(q)$. Thus equal norm rows imply mutual divisibility. Identifying mutually divisible divisors gives one class per hit. A distinct path to a hit contributes no second copy of its norm.

Here is why the second coordinate matters. The [old Euclidean proof](../number-theory/CountGaussian.lean#L45) gives a [common generator](../RHGCD.lean#L19) $g$ of $d,z$. If $d\mid z^*z$, [pulling the multiples of $d$ back](OPDivisors.lean#L56) along multiplication by $z^*$ gives $d\mid z^*g$. Conjugate and apply the same argument with $g^*$ to get $d\mid g^*g$. In the other direction $g\mid z$ and $g^*\mid d$ give $N(g)\mid dz$. The [second coordinate](OPDivisors.lean#L28) of $dz$ is $d$. This forces $N(g)\mid d$ and hence [equality by rows](OPDivisors.lean#L94).

To [recover the order](OPDivisors.lean#L129), take $d=N(q)$ and suppose $N(p)\mid d$. Both $p$ and $q$ divide $d$ and $z$, so both divide $g$. Since $N(g)=N(q)$ and $q$ is nonzero, the cofactor of $q$ in $g$ has unit norm. Thus $g\mid q$ and $p\mid q$. Norm multiplication gives the converse.

The [product construction](#constructing-the-repeated-cube-above-every-bound) supplies both prime steps. The [two outer readings](#reading-a-divisor-sum-from-two-paths) recover the full divisor sum at their product. The [coordinate checks](test_paths.py) evaluate the [old transfer](../DIAMOND.md) independently.

| Endpoint and prime factors | Zero-shift trace | Scaled amplitudes | Distinct norms from all prefixes | Sum |
|---|---:|---|---|---:|
| $8+i=(2-i)(3+2i)$ | 66 | 71, 79 | 1, 5, 13, 65 | 84 |
| $18+i=(2-i)^2(2+3i)$ | 326 | 356, 396, 404, each twice | 1, 5, 13, 25, 65, 325 | 434 |

In the second example, the six labelled orders give three distinct chains. Taking their union includes 25 and 65 once each. The comparison can fail outside the unit column. At the real point 5, the two incomparable divisors $2+i$ and $1+2i$ have the same norm 5. Also, a general odd count need not have the form $x^2+1$. The divisor comparison applies to that family.

## Where the cutoff matters

The [common multiple construction](../number-theory/CountInfinitude.lean#L18) applied at $m+1$ supplies a nonzero count $x>m$ divisible by every positive count through $m+1$. A prime through $m$ dividing $x^2+1$ would divide the unit by subtraction. [This construction](OPFactors.lean#L61) supplies a prime divisor and excludes every prime through the prescribed bound $m$.

The [first criterion](OPSieve.lean#L52) for positive $x$ tests all primes through $x$. If two nonunit factors both exceed $x$, write them as $x+u$ and $x+v$ with $u,v$ positive. Expanding the product and cancelling $x^2$ gives

$$
xv+u(x+v)=1.
$$

The two summands are positive. That contradicts the recovered partitions of one. So a composite value has a prime divisor at most $x$. Conversely a prime value exceeds $x$ and has no prime divisor at most $x$. The distinction is visible at $m=3$, $x=12$. The first exclusion holds and $145=5\cdot29$ fails the second.

## When does a divisor return?

Let $g$ divide $x+i$. Compare this same divisor with an earlier $y+i$, where $d+y=x$. The [exact gap](OPWindow.lean#L18) is

$$
g\mid y+i \quad\Longleftrightarrow\quad N(g)\mid d.
$$

Indeed $g$ divides the earlier point exactly when it divides the difference $d$. To check this last condition, multiply $g\mid x+i$ and $g^*\mid d$. The second coordinate again gives $N(g)\mid d$. In reverse, $g$ divides its own norm. This [calculation](OPDivisors.lean#L69) is also the reverse divisibility step in the common generator proof.

For $m\le x$, [separation through $m$](OPWindow.lean#L35) means no nonunit Gaussian divisor appears both at $x+i$ and at an earlier point with positive gap at most $m$. If a prime $p\le m$ divides $x^2+1$, its Gaussian divisor of norm $p$ reappears at gap $p$. Conversely a shared nonunit gives a norm dividing the gap and $x^2+1$, hence a shared prime no larger than the gap. This proves the [equivalence for each interval](OPWindow.lean#L43). It compares actual divisors in the same orientation. Although 5 divides both $3^2+1$ and $2^2+1$, the points $3+i$ and $2+i$ use opposite factors $2-i$ and $2+i$.

[Two conclusions](OPWindow.lean#L71) follow. For any prescribed $m$ a point beyond $m$ avoids every nonunit return over the preceding $m$ gaps. At a positive input $x$ the norm is prime exactly when this holds over **all** earlier points. For $12+i$ the first return is at gap 5, where $2+i$ divides $7+i$ too. The same divisor returns at gap 10.

## Where the product hypothesis comes from

The first input to the return argument was $gh\mid z$, with $z=x+i$. How much of this can we get by starting with $x$ alone?

At every positive $x$, [the split](OPDichotomy.lean#L18) gives either a prime value $b=x^2+1$ or a factorization $z=gh$ with $p=N(g)$ prime, $p\le x$ and $q=N(h)>1$. In the second case the proof also excludes primality of $b$. It [splits the count](../number-theory/CountPrimes.lean#L70), takes a prime of a [factor at most $x$](OPSieve.lean#L27), and recovers $g$ as a divisor of this same $z$. Its quotient supplies $h$. If $h$ were a unit then $b=p\le x$, which contradicts $x<x^2+1$. In the composite case $gh=z$ supplies the premise of the return argument by reflexivity. No factor or list of primes enters the public input.

This full product cannot recur at a positive gap through $x$. Its norm is $pq=x^2+1>x$, so $pk\le x$ and $k>0$ force $q\nmid k$. A proper product can recur. For example, take $g=h=2-i$ at $43+i$. Going back one step of length $5$ reaches $38+i$ where $g$ occurs only once. Going back five such steps reaches $18+i$ where $g^2$ occurs. This tests both outcomes for the same starting point.

For prescribed counts $p,q$, [existence of a pair](OPProduct.lean#L45) with those norms and $gh\mid z$ is equivalent to the single hit $pq\mid b$. There is also a [necessity and sufficiency test for every choice](OPProduct.lean#L18) of $g,h$ already dividing $z$. Write $z=gu$. Then $u$ divides $z$ too, so the order comparison on this column gives

$$
gh\mid z \quad\Longleftrightarrow\quad h\mid u
\quad\Longleftrightarrow\quad q\mid N(u)
\quad\Longleftrightarrow\quad pq\mid b.
$$

The last step cancels the positive count $p$ from $b=pN(u)$. In the existence direction, $pq\mid b$ first gives separate hits at $p$ and $q$. The divisor comparison supplies both factors on the same column, so the test applies to the pair. A [square hit](OPProduct.lean#L65) allows taking the same factor twice.

For a diamond with distinct prime norms, the two separate hits already suffice. A common divisor other than one would have to equal both primes. So the [coprime product theorem](../number-theory/CountCRT.lean#L18) gives $pq\mid b$ from the individual hits, and the product test applies. This is a consequence of the two theorems. At a repeated edge the coprime argument is unavailable and the scan must distinguish $p$ from $p^2$.

At $8+i$, the factor $2-i$ occurs once because $5\mid65$ but $25\nmid65$. At $18+i$, it occurs at least twice because $25\mid325$. Orientation still matters. Replacing $2-i$ by $2+i$ preserves its norm but loses divisibility at $8+i$. The [examples](test_paths.py) check both failures. The split does not decide how often its prime branch occurs.

### Constructing the repeated cube above every bound

We can [supply the product hypothesis](OPPrimeCubeHit.lean#L19) with both primes larger than an arbitrary bound $m$. Choose a positive common multiple of all the counts through $m+1$, and let $h$ be twice that multiple. Put $N(x)=x^2+1$ and $z=(N(2h)+2)h$. The [factor calculation](OPLiftFactor.lean#L90) gives
$$
N(z)=N(2h)^2N(h),\qquad \gcd(N(2h),N(h))=1.
$$
Choose any prime $p$ of $N(2h)$ and any prime $q$ of $N(h)$. They are distinct and $p^2q\mid N(z)$. Every positive count through $m$ divides $z$, so every prime dividing $N(z)$ exceeds $m$.

At any turn $i$, [lifting this hit](OPPrimeCubeOrders.lean#L19) gives actual Gaussian primes $g,h'$ of norms $p,q$ on $z+i$. The diamond gives the same product $gh'=h'g$. The repeated cube gives
$$
(gg)h'=(gh')g=(h'g)g=u,\qquad u\mid z+i.
$$
Conversely a divisor with these products and norm $p^2q$ gives the original hit. The [unbounded theorem](OPPrimeCubeOrders.lean#L53) constructs all the witnesses. With $h=2$ it gives $38+i=(4+i)^2(2-i)$, with prime norms $17,17,5$. With $h=4$ it gives $268+i=(8+i)^2(4-i)$, where the repeated factor $8+i$ itself splits as in the diamond.

All three orders can persist beyond every fixed cutoff. To compare the amplitudes we must check what the datum says about different names of one row.

### Two names for one row

The [older diamond theorem](../RHDiamond.lean#L95) uses `DistinctAxis`. By [the names criterion](../incidence/RHIncidenceOpposite.lean#L56) this says that if a point lies on the axis and a second name has the same row, the names are equal. **The three clauses of the datum allow this to fail at every axis in one model.** The repeated cube above still exists in that model.

Start in any realization with a selected unit $e$ and a blank row $o$. Use functions $u:X\to X$ as new names and [compare them](OPNameAxis.lean#L18) by
$$
Q'(u,v)\quad\Longleftrightarrow\quad Q(u(o),v(o)).
$$
Each old point has a constant name. The identity and the constant function with value $o$ now have the same blank row. They differ at $e$ because $Q(e,e)$ holds and $Q(o,e)$ fails. A blank row belongs to every direction. The choice of functions supplies a counterexample to a proposed implication. It places no restriction on the original table.

To make this a counterexample we must check all three input clauses again.

1. The constant name of $e$ gives a positive entry.
2. Directions, agreement and silence [pass through evaluation](OPNameAxis.lean#L20). A link on names gives one on the old points by pulling back each test. The converse for the [link to a blank row](OPNameLink.lean#L19) needs care. Fix any invariant test on pairs of names. Each allowed projection can use any names of either endpoint. Holding one endpoint fixed shows that the test is constant across all names at the other. Thus the assertion of constancy at a pair is itself invariant, as is the implication from blankness of its second row to constancy. That implication holds at the starting pair because the second row has an entry. Across the link it forces constancy at the blank end, which transfers back to the start. We can now use constant names to check the link. The old symmetry supplies the reverse return.
3. The [views argument](OPNameViews.lean#L38) treats an arbitrary table having the same views as $Q'$. Each whole row occurs in its own direction, so matching it to a row of $Q'$ makes it depend only on the value of the column name at $o$. Matching whole columns does the same for the first input. Restriction to constant names therefore recovers a table with the old views. Conversely the old witnessing table lifts to all names. The [two successive readings](OPNameRepeat.lean#L18) can each use constant names in one direction and evaluation in the other.

The [construction](OPNameRepeat.lean#L49) applies selection again to the new table. The [closed example](OPReturn.lean#L4214) recovers the original input on that table and proves all the count laws there. The same table witnesses the failure of name uniqueness and the validity of all the path comparisons.

The [dependency check](test_op.py) separates the two arguments. The construction uses only the frozen selection dependencies, one new definition, eleven theorems and five generated pattern matches.

### Reading a divisor sum from two paths

The three datum clauses allow repeated names. They still suffice to compare the actual amplitudes. At the two reciprocal marks, [construct a step](OPRowPacket.lean#L21) using the [immediate inclusion](../residual/RHResidualCover.lean#L95), two diagonal entries and the two mixed entries. Then consider **any** realization. The [mixed reading](../residual/RHResidualEdge.lean#L21) has an inverse, so it cancels from both ratios. The first ratio gives the adjoint of the prime and the second gives its reciprocal, [both by rows](OPRowPacket.lean#L49). This is enough for the earlier [scaling identity](../RHPrimeOrder.lean#L35).

For any aligned shift $z$, the [diamond](OPRowDiamond.lean#L41) has both paths at the given product. Their amplitudes agree exactly when the norm rows agree. The [cube](OPRowCube.lean#L48) has all six orders at the given product with one trace. Each order satisfies the original [CubeReading](../RHTripleReading.lean#L77), which includes existence and a constraint on every realization. These results use no equality of names.

At zero shift we can recover an independent measurement. Write $A_w$ for the amplitude scaled by the common endpoint in order $w$, labelling each step by its prime norm. For distinct primes $p,q$, the [diamond](OPDiamondScan.lean#L18) and [repeated cube](OPReadPaths.lean#L19) give
$$
A_{pq}+A_{qp}=\sigma(pq)+(pq+1),\qquad
A_{ppq}+A_{qpp}=\sigma(p^2q)+(p^2q+1).
$$

Why do these orders work? In the cube the two lists of suffix norms are $1,q,pq,p^2q$ and $1,p,p^2,p^2q$. The overlap is the common trace $1+p^2q$. At $18+i$, the readings give $404+356=434+326$. Using $396$ from the middle order counts a different set of divisors. At $8+i$, the diamond gives $79+71=84+66$.

The Lean proof checks the sum against the divisor scan. The [scaled flux stays at the unit](OPRowScan.lean#L18), so the repeated prefix yields $\sigma(p^2)$. The [last step](OPCubeScan.lean#L18) yields $q\sigma(p^2)+1$. Independently the [scan recurrence](OPRowScan.lean#L45) gives $q\sigma(p^2)+\sigma(p^2)$. The missing $p(p+1)$ is exactly the excess of the opposite reading over the trace.

[Starting at any bound](OPScansFar.lean#L18), the proof produces both scans and all four paths using the same two primes above that bound. The scans measure $pq$ and $p^2q$. The latter can be a proper divisor of $x^2+1$. This construction produces composite norms and leaves the unbounded prime case open.

### Testing primality with two steps

Fix any turn $i$ and any aligned shift, for instance zero. At a positive input $x$, consider the divisors of $z=x+i$. The [two-step test](OPViaTest.lean#L37) says
$$
x^2+1\text{ is prime}\quad\Longleftrightarrow\quad
\text{no divisor of }z\text{ can be reached from the unit in two prime steps}.
$$

The right side uses the original [Via](../RHPrimePaths.lean#L20) on the two selected tables. A [step](../RHPrimeCells.lean#L22) tests [immediate inclusion](../RHDepth.lean#L25) and two ratios of entries. A path records both steps and the intermediate mark. It names no prime factors. [Reading the immediate inclusions](OPViaFactors.lean#L18) recovers two primes, even when the first mark only agrees by rows with the first prime. Their product cannot divide a prime point. Conversely, [split a composite norm](OPViaTest.lean#L18), take one prime from each factor, and lift their product to a divisor of this very point. Both paths exist at the chosen shift. The factors may coincide.

The endpoint of the path can be a **proper divisor**. At $18+i$ the two-step divisors have norms $25$ and $65$. Requiring the path to end at $18+i$ itself would miss both. Also, at $x=0$ there is no such path and the norm is one. This explains the positivity requirement.

The [unbounded equivalence](OPViaTest.lean#L53) keeps the original bound and fixes the shift throughout. To prove Landau by this test one must construct unbounded inputs where every divisor misses the second step. The repeated cubes above show that a second step can occur arbitrarily far out, even when every prime through a prescribed bound misses the norm.

## From the diamond to the cube

Fix $g=2-i$. The diamond at $8+i$ and the cube at $18+i$ lie on the same sequence of returns of $g$. Here is what the cofactor does between them.

| Point | Cofactor after removing $2-i$ | Is there another $2-i$? |
|---|---|---|
| $8+i$ | $3+2i$ | No |
| $13+i$ | $5+3i$ | No |
| $18+i$ | $7+4i=(2-i)(2+3i)$ | Yes |

Each step along the column adds $5=N(g)$ to the coordinate and $2+i=g^*$ to the cofactor. This gives a direct test of how a repeated factor enters the cube. For instance, after $18+i$ the next occurrence of $(2-i)^2$ is at $43+i$.

The [general theorem](OPNested.lean#L51) starts at an endpoint where $gh\mid x+i$. Set $p=N(g)$ and $q=N(h)$. Go back $k$ steps of length $p$ to $y=x-kp\ge0$. Both points have the factor $g$. For **every** pair of cofactors $ga=y+i$ and $gb=x+i$ the following hold by rows.

$$
b=a+kg^*,\qquad h\mid a\ \Longleftrightarrow\ q\mid k.
$$

For the [first identity](OPNested.lean#L18), multiply $a+kg^*$ by $g$. This gives $y+i+kp=x+i$, so cancellation fixes its row. For the second, [cancel the same $g$](OPNested.lean#L35) to see that $h\mid a$ means $gh\mid y+i$. The gap test for $gh$ says $pq\mid pk$. The [cancellation used in the divisor scan](OPSweep.lean#L17) gives $q\mid k$ and multiplication gives the converse. Existence of both cofactors follows from the return law for $g$ and divisibility at the endpoint. The formula holds even when $h=g$ or $h$ is itself a product.

The [tests](test_paths.py) follow the product back from $73+i$ to $8+i$ in the diamond, from $43+i$ to $18+i$ for the repeated factor, and from $193+i$ to $68+i$ for $(2-i)^3$. The corresponding steps in units of $N(g)$ are $13$, $5$ and $25$. The starting product matters. From $23+i$ a single step reaches $18+i$, where a second copy appears even though there was only one at $23+i$.

## A shorter interval

The [shorter test](OPShort.lean#L89) works when the endpoints satisfy

$$
m\ge 2,\qquad x=m+u+1,\qquad u^2\le 2m.
$$

Then $x^2+1$ is prime exactly when there is no nonunit return through gap $m$. The count $u$ measures how far the omitted **coordinates** run, from $0$ through $u$. The first direction follows from the full interval test. For the converse, suppose the shorter test passes and the norm is composite. Take a prime factor $p\le x$. As $m$ includes the doubled unit, the norm is odd, so $x$ is even. The missed prime has to be odd and larger than $m$.

Put $y=x-p$. The [same Gaussian divisor](OPShort.lean#L36) of norm $p$ returns at $y+i$. Thus $p\mid y^2+1$. Now $y$ is odd, so $y^2+1$ is even and cannot equal $p$. This positive multiple is [at least twice $p$](OPShort.lean#L17). But $p>m$ gives $y\le u$, and the [gap comparison](OPShort.lean#L60) forces

$$
2p\le y^2+1\le u^2+1\le 2m+1<2p.
$$

Both [path examples](test_paths.py) attain the lower bound. In the diamond the factor $2-i$ of $8+i$ returns at $3+i=(2-i)(1+i)$, of norm $10$. In the cube the factor $2+3i$ of $18+i$ returns at $5+i=(2+3i)(1-i)$, of norm $26$. The cube also has a shorter return at gap $5$.

The [boundary tests](test_examples.py) show why each hypothesis matters. At $x=8$, $m=4$ the first return is at gap $5$. Here $u^2=9=2m+1$, so loosening the bound by one would declare $65$ prime. At $x=3$, $m=1$ the square bound holds, but the test misses the factor $2$ of $10$.

The [common multiple construction](OPFactors.lean#L61) cannot by itself close the gap at its original bound. The [obstruction](OPShort.lean#L123) uses just two of the required multiples. For $m\ge2$ it makes both $m$ and $m+1$ divide $x$. Thus $m+1$ divides $u=x-(m+1)$. If $u=0$ then $m\mid m+1$, which is impossible. Otherwise $u^2\ge(m+1)^2>2m$. For example, $12$ is a common multiple through $4$ and the construction excludes primes through $3$, while the shorter test at $12$ needs $m\ge8$.

This rules out one way of combining the two arguments. A particular common multiple may still give a prime, as $x=6$ gives $37$. Landau needs unbounded inputs with separation through a sufficiently large $m$ for that same $x$.

## A prime above the input

There are [arbitrarily large even inputs](OPLarge.lean#L47) $x$ for which

$$
x^2+1=pq,\qquad p\text{ prime},\qquad q\le x<p.
$$

The prime $p$ is unique above $x$ and occurs once. Indeed the [small factor bound](OPSieve.lean#L27) puts $q$ at most at $x$. Every other prime would have to divide $q$. The [full test](OPLarge.lean#L18) is $q=1$.

To obtain such an $x$ above a given bound $B$, apply the fixed exclusion at $B^2+2$. This gives an odd prime $p>B^2+2$ dividing some $y^2+1$. [Reduce $y$](OPMirror.lean#L35) modulo $p$. Remainder zero is impossible. The two complementary positive coordinates $r$ and $p-r$ [give the same test](OPMirror.lean#L18), so [choose the even one](OPMirror.lean#L57). Now $0<x<p$. If $x\le B$, then $p\le x^2+1\le B^2+1$, a contradiction.

The [even choice is unique](OPRootOrder.lean#L58) for every odd prime admitting a root of $-1$. The [comparison](OPRootOrder.lean#L19) of two even choices forces $p$ to divide their difference or sum. A positive difference is smaller than $p$, and a positive even sum below $2p$ cannot be a multiple of the odd prime. This also gives a unique even input below the distinguished prime of any odd perfect number by [its prime class](OPClasses.lean#L56).

The construction retains one prime as the input changes. Smaller factors can appear. At $p=13$, the two roots below $13$ are $5,8$. The even one gives $65=13\cdot5$. At $p=101$, the even root $10$ gives $101$ itself. The cube at $18+i$ has no prime above $18$. The [examples](test_examples.py) check all three outcomes.

## First occurrences on even inputs

Read $b_x=x^2+1$ at even inputs. Fix a prime $p$ dividing $b_x$. There is an [exact test](OPHistory.lean#L19) for a previous occurrence of $p$.

$$
p\le x \quad\Longleftrightarrow\quad
\exists\ \text{even }y<x,\quad p\mid b_y.
$$

The norm $b_x$ is odd, so $p$ is odd. Its [unique even root below $p$](OPRootOrder.lean#L58) supplies an earlier input whenever $p\le x$. Conversely, if $x<p$, a second even root $y<x$ would violate uniqueness. Thus the first even input at which $p$ occurs is determined by $p$ itself.

For positive even $x$, [the whole test](OPHistory.lean#L50) compares pairs of readings without asking for a prime or a factorization as input.

$$
b_x\text{ is prime}\quad\Longleftrightarrow\quad
\gcd(b_x,b_y)=1\ \text{for every even }y<x.
$$

A shared divisor larger than one supplies a shared prime. Conversely a composite value has a prime divisor through $x$, and the first comparison supplies the earlier point. The origin must be excluded as a current input because $b_0=1$. Using only the immediately preceding even point would miss $b_{18}=325$, which is coprime to $b_{16}=257$.

| Even input $x$ | $b_x$ | Earlier occurrences of its prime divisors | First occurrences |
|---|---:|---|---|
| $2$ | $5$ | None | $5$ |
| $8$ | $65$ | $5$ at $2$ | $13$ |
| $10$ | $101$ | None | $101$ |
| $18$ | $325$ | $5$ at $2$ and $13$ at $8$ | None |

The diamond at $8+i$ and cube at $18+i$ illustrate why the two faces matter. At $8+i$ the factor of norm $5$ is $2-i$. At $2+i$ it is $2+i$. The prime count agrees across the two norms even though the factor has changed to its adjoint. The [orientation tests](test_paths.py) check both changes of face in the table. The [same-divisor comparison](OPWindow.lean#L18) instead requires the original orientation at both points.

In the unbounded family $b_x=pq$ with $p>x$, [the primes dividing $q$](OPHistory.lean#L76) are exactly the prime divisors of $b_x$ already present at earlier even inputs. Indeed each prime of $q$ is at most $x$. Conversely a shared prime divides $pq$ and is too small to divide $p$. This identifies the prime divisors of $q$ without asserting that their full multiplicities appeared previously. For instance $25$ divides $325$ while $5$ occurs only once in $b_2$.

A [perfect value](OPHistory.lean#L102) at an even input would require **every** prime divisor to have appeared earlier. Different primes can have different witnesses. The table shows the limitation at $x=18$, where every prime has appeared and $\sigma(325)=434\ne650$.

## What three earlier readings can recover

At a positive even input $x$, each [divisor $q\le x$](OPSmallReturn.lean#L18) of $N(x)$ occurs in **one** earlier even norm $N(y)$ with $y<q$. Reduce $x$ modulo $q$ and take the even choice between the remainder and its reflection. This argument needs only an odd divisor greater than one. For the unit divisor take $y=0$.

This answers two different questions about the earlier readings.

1. If $N(x)=pq$ with $p>x$ prime, [one earlier reading](OPSmallReturn.lean#L45) gives $\gcd(N(y),N(x))=q$. Every earlier norm misses $p$. All copies of all the primes in $q$ can be recovered together. At $x=32$, the first shared prime is five at $y=2$, while $N(18)$ recovers both copies of five from $N(32)=41\cdot25$.
2. If every prime divisor of $N(x)$ is at most $x$, [three earlier readings suffice](OPThreeReturns.lean#L35). More precisely, this condition is equivalent to $N(x)\mid N(y)N(z)N(j)$ for some even $y,z,j<x$, with repetition permitted.

For the forward direction, multiply the prime factors until the product first exceeds $x$. The [last step](OPThreePieces.lean#L18) gives $hp>x$, where $h\le x$ and $p\le x$. The cofactor $k$ in $N(x)=hpk$ is at most $x$ by the bound on two factors. Obtain one earlier reading for each of $h,p,k$ and multiply. In reverse, every prime dividing the product hits at least one of its three inputs, so no prime of $N(x)$ can exceed $x$.

The number three is sharp. At $x=38$, the possible gcds with earlier even readings are exactly $1,5,17$. No two supply $N(38)=5\cdot17^2$, while $N(2)N(4)^2$ equals it. This finite check is in [the examples](test_examples.py).

Thus a prime above the input is detected by failure of every triple to supply the norm. Primality of the whole norm requires that every single earlier gcd be one. The first test allows a nonunit cofactor, even for unbounded inputs.

## How far apart the first two hits must be

Write $N(x)=x^2+1$. All inputs in the following comparisons are even.

Suppose the first even hit of $p$ is $y$. The earlier result gives $y<p$. At [the next even hit](OPNext.lean#L48) the input is exactly $2p-y$. Reflection gives this hit. For any later even hit $x>y$, the prime divides the sum or the difference of the inputs. Both are even, so the positive multiple is at least $2p$ and $x+y\ge2p$. That proves minimality.

Write $r=p-y$. This complementary root is odd, so $r^2+1$ is divisible by both $p$ and two. The [resulting gap bound](OPReflectionGap.lean#L17) follows by cancelling $2r$.

$$
2p\le r^2+1=(r-1)^2+2r,\qquad 2y\le(r-1)^2.
$$

The diamond and cube both attain equality. The first two hits of five are $2,8$ and those of thirteen are $8,18$. The corresponding complementary roots are three and five.

### One list of comparisons for a whole interval

Fix counts $m,u$ with $u^2\le2m$. [For every even input in the indicated range](OPHistoryWindow.lean#L70) the same list of earlier norms suffices.

$$
m<x\le m+2(u+2)
\quad\Longrightarrow\quad
\left(N(x)\text{ is prime}\ \Longleftrightarrow\
\gcd(N(x),N(y))=1\ \text{for every even }y\le m\right).
$$

In fact, if a prime of $N(x)$ is at most $x$, it has a first even input $y<x$. If $y>m$, then $(r-1)^2\ge2y>u^2$. Thus $r\ge u+2$ and $x\ge y+2r>m+2(u+2)$, a contradiction. Conversely, a prime norm has no earlier shared divisor greater than one.

At $m=30$, $u=7$ the same list works from $32$ through $48$. The inputs $36$ and $40$ pass. At the next even input $50$ the same list would give the wrong answer. The norm $2501=41\cdot61$ first shares a prime at $32$, where $1025=25\cdot41$. In particular the upper endpoint cannot be increased by two uniformly. This statement shortens the comparisons. It leaves open whether unbounded intervals contain a passing input.

### A longer interval with one square test

The failure at $50$ can be detected without adding an earlier norm to the list. Here $2\cdot50=10^2$. More generally, let $x>2$ be even and take recovered counts $m,u$ with

$$
u^2\le10m,\qquad m<x\le\min(2m,m+2(u+6)).
$$

In this interval the [exact test](OPTenWindow.lean#L17) is

$$
N(x)\text{ is prime}\quad\Longleftrightarrow\quad
2x\text{ is not a square and }\gcd(N(x),N(y))=1\text{ for every even }y\le m.
$$

For necessity, the earlier norm test still applies. If $2x=z^2$, then $z$ is even and $z<x$. The [recovered factorization](OPDoubleSquare.lean#L18) is $N(x)=(x+1-z)(x+1+z)$, with both factors greater than one. At $x=2$ the smaller factor is one, explaining the strict lower bound.

For sufficiency, a composite norm has a prime divisor $p\le x$. Its first even hit is below $p$, so clearing the earlier list forces $p>m$. Write $r=x-p$. Then $r$ is odd, $r<p$ since $x\le2m$, and $p\mid N(r)$. The [opposite root](OPGapBefore.lean#L19) gives an even input $y=p-r$ with $p\mid N(y)$. Thus $y>m$ as well. Since $x=y+2r$, we have $r<u+6$ and $p>m+r$. The even quotient $N(r)/p$ is [two or at least ten](OPMirrorPairGap.lean#L19). To exclude ten, use $r\le u+5$. When $r>u$, the [gap comparison](OPGapSquare.lean#L19) gives $r^2\le r(u+5)\le u(u+5)+5r\le u^2+10r$. The same bound holds directly when $r\le u$. Consequently

$$
r^2+1\le u^2+10r+1\le10(m+r)+1<10p.
$$

This [forces $r^2+1=2p$](OPGapTen.lean#L19), giving $2x=(r+1)^2$ in contradiction to the square test.

The condition $x\le2m$ also matters. At $m=7$, $u=8$ the other bound allows $x=34$, which passes both tests even though $N(34)=13\cdot89$.

At $m=100$, the two intervals end at $132$ and $174$ respectively. The additive constant cannot be increased uniformly. For $m=227$ and $u=47$ the upper endpoint is $333$. At $334$, both tests pass even though $N(334)=281\cdot397$. The earlier list misses the hit at $228$, and $53^2+1=10\cdot281$ realizes the next possible quotient. So the test already fails one count past the endpoint. The [finite checks](test_examples.py) also compare it to direct primality for every cutoff through $259$.

## The first shared prime

Fix a target count $b$. Scan even inputs starting at zero. If any norm shares a prime with $b$, [the scan](OPFirst.lean#L19) constructs a first such input $y$ and certifies coprimality at every earlier even input.

At this first input [the entire greatest common divisor is prime](OPFirstGCD.lean#L35). Let $p$ be any shared prime. If $p\le y$, the earlier occurrence test would put it at a smaller even input. Thus $p>y$. Write $N(y)=pq$. Every prime of $q$ has appeared earlier, so none divides $b$. It follows that

$$
\gcd(b,N(y))=p,\qquad \gcd(b,q)=1,\qquad
N(y)\mid b \quad\Longleftrightarrow\quad q=1
\quad\Longleftrightarrow\quad N(y)\text{ is prime}.
$$

The [first equivalence](OPFirstFar.lean#L18) uses the greatest common divisor. The second uses the primality of $p$. First occurrence is essential. At $b=325$ the first shared prime is $5$ at $y=2$ and the later gcd at $y=8$ is $65$.

For [every bound $B$](OPFirstFar.lean#L35), we can take a composite target $b=N(x)$ where **every** prime has appeared before $x$, and the first shared input satisfies $B<y<x$. Use the construction below with cutoff $B^2+1$. A shared prime at $y\le B$ would lie below or at this cutoff. Since all the target’s primes are at most $x$, the first shared prime $p>y$ gives $y<x$.

## What a fixed list of prime tests misses

The cube at $18+i$ extends to [a family](OPAvoidAll.lean#L19). For any positive $u$ take $t=2u^2+u$ and $x=2t^2$. The [two factors](OPFold.lean#L18) $x+1-2t$ and $x+1+2t$ multiply to $N(x)$. [Splitting the second](OPFoldSplit.lean#L18) gives

$$
N(x)=(x+1-2t)(t+u+1)(4u^2+1).
$$

All three factors are [at most $x$](OPFoldBounds.lean#L19). Every prime of $N(x)$ has therefore appeared at an earlier even input. Since $u\mid x$, choosing $u$ divisible by all positive counts through $M+1$ [excludes every prime through $M$](OPAvoidAll.lean#L81) while retaining this property.

| $u$ | $x$ | Three factors of $N(x)$ | First even $y$ sharing a prime | Gcd $p$ | Remaining $q$ in $N(y)$ |
|---:|---:|---|---:|---:|---:|
| 1 | 18 | $13\cdot5\cdot5$ | 2 | 5 | 1 |
| 2 | 200 | $181\cdot13\cdot17$ | 4 | 17 | 1 |
| 5 | 6050 | $5941\cdot61\cdot101$ | 8 | 13 | 5 |

There is a [stronger result](OPRepeatPattern.lean#L68). Choose **any** even input $y$ and any cutoff $M$. We can construct an even $x>\max(y,M)$ with composite norm such that $N(y)\mid N(x)$, every prime through $M$ gives the same divisibility answer on both norms, and every prime of $N(x)$ has occurred earlier.

To do so, [multiply the counts](OPFiltered.lean) through $M+y$ that are coprime to $N(y)$. Use [the recovered congruence construction](OPMatch.lean) to make $u$ divisible by this product and congruent to $y/2$ modulo $N(y)$. Then $N(y)$ divides $4u^2+1$. Every prime through $M$ missing $N(y)$ divides $u$, so it misses $N(x)$ as well. This preserves which primes hit through a fixed cutoff. It need not preserve their multiplicities or their Gaussian orientations.

## Prescribing the first shared prime

Suppose $y$ is even and $p>y$ divides $N(y)$. For every cutoff $M$, [the construction](OPPrescribe.lean#L20) gives an even $x>\max(y,M)$ whose norm is composite, with all its prime divisors at most $x$. It shares $p$ at $y$, shares no prime at any earlier even input, and its only possible prime divisor through $M$ is $p$. In particular $\gcd(N(x),N(y))=p$.

To do this, [prescribe just the divisor $p$](OPRepeatPattern.lean#L18) in the congruence construction and match prime divisibility through $M+N(y)$. Every prime of an earlier norm lies under this cutoff. The only possible shared prime there would be $p$, and $y<p$ precludes an earlier hit.

Together with [necessity](OPFirstGCD.lean#L35), this characterizes the even inputs that can occur first for these composite targets. They are exactly those for which $N(y)$ has a prime $p>y$. In particular $8$ can be prescribed with $13$ even though $N(8)=65$ also contains five. The same construction at $10$ prescribes the entire norm $101$. The remaining issue is the size of the cofactor at the prescribed input.

## When the first shared norm divides the target

[Landau’s unbounded statement is equivalent](OPFullHits.lean#L20) to obtaining the composite targets above with $N(y)\mid N(x)$ at their **first** shared even input $y$, for unbounded $y$. In reverse, a prime common to an earlier norm and $N(y)$ would divide $N(x)$ too. The [earlier input test](OPHistory.lean#L50) now forces primality. For the forward implication, take an even prime-producing $y$ beyond the bound and reproduce its divisibility answers through $M=N(y)$. Every earlier prime hit would be at most $M$ and would already hit $N(y)$, contradicting primality.

The distinction is visible at $x=6050$. The whole prime norm $N(10)=101$ divides $N(x)$, but $N(8)=65$ already shares $13$. The construction of unbounded first inputs leaves open whether the first shared norm can divide the target for arbitrarily large first inputs.

## Partial returns at unbounded inputs

A first common prime can leave a nonunit cofactor **for arbitrarily large first inputs**. This still happens when all prime divisors of the later norm have appeared earlier. The [construction](OPPartial.lean#L19) fixes $y$ first. For every second bound $M$ it then supplies an even $x>\max(M,y)$ with the following properties.

- $N(y)=pq$ with $q>1$ and $p>y$ prime. Both $N(y)$ and $N(x)$ are composite.
- Every earlier even $j<y$ has $\gcd(N(j),N(x))=1$. At $y$ the gcd jumps to $p$, while $\gcd(q,N(x))=1$.
- Every prime of $N(x)$ is at most $x$. The only possible prime divisor at most $M$ is $p$.

For example $N(12)=5\cdot29$ and $N(360)=29\cdot41\cdot109$. The earlier even inputs $0,2,4,6,8,10$ all miss. At $x=800$ the later norm contains $29^2$ and still misses five.

### Comparing two gaps

The [product test](OPGapProduct.lean#L19) also works for composite divisors. If $x$ is even and $g\mid N(x)$, then

$$
g\mid N(x+2h)\quad\Longleftrightarrow\quad g\mid h(x+h).
$$

Indeed the difference is $4h(x+h)$ and $g$ is odd. The [diamond and cube](#from-the-diamond-to-the-cube) give a case where both factors matter. Going from $8+i$ to $18+i$ gives $h=5$ and $x+h=13$. The whole divisor $65$ returns even though neither factor alone is a multiple of $65$. At the point level the factor $2-i$ returns, while the norm $13$ appears in the opposite orientation up to a unit. Hence knowing that a norm returns does not tell us which oriented divisor returns.

Now let $N(y)=pq$ with $q\le y<p$, and set $h=y-q$ and $r=p-y$. The [two gap readings](OPMirrorPair.lean#L18) share one multiplier $k$.

$$
r=h+k,\qquad N(h)=qk,\qquad N(r)=pk.
$$

For even $y$, both gaps are odd and $k$ is even. Since four cannot divide a square plus one, $k/2$ is odd. Any prime dividing $k/2$ is $1$ modulo four. Thus [either $k=2$ or $k\ge10$](OPMirrorPairGap.lean#L19). Also $2q\le h^2+1$, so [$(h+1)^2\ge 2y$](OPMirrorPairGap.lean#L58).

When $p\equiv4\pmod5$, the [two shortest possibilities fail](OPFiveGap.lean#L43). A unit cofactor would make $y^2\equiv3\pmod5$. A multiplier of two would make $r^2\equiv2\pmod5$. Neither residue is a square. At $y=12$, the gaps are $7$ and $17$ and $k=10$.

### Forcing the prime class

The question is whether we can produce such primes from the counts already available. Take $b=n^2+1$. The [norm identity](OPFiveIdentity.lean#L18) gives

$$
N(n(b+1))=bS,\qquad S=b(b+1)-1.
$$

Choose $n\equiv2\pmod5$ divisible by every prime up to a prescribed bound except five. The [existing comparison of residue classes](OPMatch.lean) supplies this choice. Then $S\equiv4\pmod5$. Every prime up to the bound other than five divides the input $n(b+1)$, so none divides $S$. Five is excluded by the class of $S$.

A second [descent](OPFiveClass.lean#L18) concerns $x(x+1)-1$ for $x\ge1$. Every positive divisor $g$ prime to five has class $1$ or $4$ modulo five. Reduce the input below $g$ and compare it with its reflection $g-1-y$. Both values cannot contain five because that would give two inputs of class two, forcing $5\mid g$. For $g>1$ the chosen value has a positive quotient smaller than $g$. The value and the quotient each have class $1$ or $4$, hence so does $g$.

If all the prime factors of $S$ had class one, their product would have class one. So [some prime factor](OPFiveFactor.lean#L18) has class four. This gives [arbitrarily large primes with a root of minus one](OPFiveOutside.lean#L19) in the required class. Taking the even root below the prime preserves an arbitrarily large lower bound on $y$ by first excluding primes through the norm of that bound. The [prescription theorem](OPPrescribe.lean) now produces the later inputs $x$. This proves existence of partial returns and leaves the existence of unbounded full returns open.

## Combining small divisors and nearly equal factors

Write $N(x)=x^2+1$ and take $x$ even and positive. If $pq=N(x)$ and $1<p\le x$, then the [two factors](OPFactorGap.lean#L86) satisfy

$$
p+q=2x+2t,\qquad 2pt=(x-p)^2+1.
$$

Indeed $p$ divides the norm at distance $r=x-p$. Its quotient there is $p+q-2x$, and [parity](OPGapEven.lean#L19) makes that quotient even. Set $y=r+t$. The [same factorization](OPGapWitness.lean#L17) now gives

$$
y^2+1=t(2x+t),\qquad y+1<x+t.
$$

The equation is reversible. The [two factors](OPGapSplit.lean#L18) are $x+t-y$ and $x+t+y$. The strict inequality excludes a unit. For instance $x=4,t=5,y=8$ gives $65=5\cdot13$ in the displayed equation, while the resulting factors of $N(4)$ are only $1,17$.

### How much of each test suffices

Fix cutoffs $m\le x$ and $k$ with $(x-m)^2+1\le 2m(k+1)$. The [exact criterion](OPGapSieve.lean#L18) for primality of $N(x)$ has two parts.

- No prime through $m$ divides $N(x)$.
- There are no counts $t\le k$ and $y$ satisfying both the equation and the strict inequality above.

A composite norm has a prime $p\le x$. If the first test misses it, then $p>m$. A value $t\ge k+1$ would force $2pt>2m(k+1)$, while $(x-p)^2+1\le(x-m)^2+1$. Thus [the second test reaches it](OPGapLimit.lean#L18). Conversely either failure supplies a proper factor.

[On the Gaussian column](OPHalfCut.lean#L46), take $x=2m$. The recovered quotient $k=\lfloor m/2\rfloor$ [covers the required bound](OPHalfCut.lean#L18). The first test is precisely the absence of a common nonunit Gaussian divisor in the same orientation through gap $m$. The second compares squares at offsets with $2t\le m$. At the diamond $8+i$ no such divisor returns through four steps, but $t=1$, $y=4$ recovers $5\cdot13$. At the cube $18+i$ the same divisor of norm five already returns within nine steps.

### Fixed lists can fail together

For any prescribed $m,k$, [there is a composite](OPGapCounter.lean#L19) with even $x>m$ that passes both lists. The construction even excludes every root of minus one modulo $2x+t$ for $0\le t\le k$. This is stronger than the square test. For $x=6$, $t=1$ there is a root modulo $13$, but $12$ is not a square and $N(6)=37$ is prime.

To preserve any residue modulo a positive count $M$, take $b=4M-1$. An [odd divisor of a square plus one](OPNoTurn.lean#L18) must be one modulo four, so $b$ cannot have a turn. The [two congruences](OPGapBlock.lean#L19) keep the old residue and prescribe $x\equiv(2M-1)t\pmod b$. This forces $b\mid 2x+t$. Since $M,b$ are coprime, the new residue modulo $Mb$ preserves all earlier tests. [Iterating](OPGapRun.lean#L18) gives a single progression, with [inputs beyond every bound](OPGapRun.lean#L56).

First choose an input avoiding primes through $m+2$ and a prime $p$ dividing its norm. Preserve this input modulo a common multiple of all counts through $p$. The resulting $x>p$ still misses all primes through $m+2$, so it is even. The factor $p$ remains and is now small enough to certify compositeness. For a separate lower bound $B$, apply the theorem with $m'=\max(m,B)$. The resulting $x>m'$ still passes the tests through $m$ and $k$.

At $m=k=8$, the [finite example](test_examples.py) $x=80$ misses all small primes and none of $160,\ldots,168$ has a turn. Yet $6401=37\cdot173$. This pair has $t=25$, giving $68^2+1=25\cdot185$. The fixed cutoffs fail the coverage bound, as they must. It remains to construct unbounded inputs satisfying both tests **with the bound at those same inputs**.

### Keeping the whole diamond or cube

The [progression theorem](OPGapRun.lean#L56) also lets us prescribe an entire path product. Here is a consequence in ordinary coordinates. Put $c=8$ or $18$ and prescribe $x\equiv c\pmod{2(c^2+1)}$ with $x>c$. Then $x=c+j(c^2+1)$ for some positive even $j$, and

$$
x+i=(c+i)\bigl(1+j(c-i)\bigr).
$$

Thus the whole oriented diamond or cube divides $x+i$, even when every modulus $2x+t$ in a prescribed finite list lacks a turn. In particular this construction preserves the two copies of $2-i$ in the cube. The two products cannot return together. A common return of both products would require $x$ to equal both $8$ and $18$ modulo $13$.

For [concrete examples](test_paths.py), take $1438=8+22\cdot65$ and $668=18+2\cdot325$. Both pass the prime tests through four and block offsets zero through eight. At every offset the test exhibits a divisor of $2x+t$ congruent to three modulo four. Neither norm is prime. The general progression proof supplies arbitrarily late examples with either prescribed product. Every such $x$ is even, and [three has no turn](OPNoTurn.lean#L42). Hence every example passes the prime tests through four. The norm of $2-i$ forces the first failure at five.

## Earlier even inputs through one third

Write $x=m+2u$ with $x$ even and $0<u\le m$. The [shorter test](OPThirdSieve.lean#L19) compares $N(x)$ to every even norm through $m$ and checks the same offset equation through $k$, where

$$
u^2+1\le 2(m+u)(k+1).
$$

These tests together are necessary and sufficient. To see the improvement, suppose an odd prime $p\le x$ divides $N(x)$. If $p\le m$, its even root below $p$ provides a shared factor. Otherwise the [two orientations](OPThirdGap.lean#L20) force $p>m+u$ whenever the earlier tests pass. Indeed, if $2p\le x$, then $x-2p\le m$ since $x\le3m$ and $p>m$. If $x<2p\le x+m$, then $2p-x\le m$. Either input would share $p$ with $x$. The remaining distance from $m+u$ to $x$ is only $u$, so the [offset comparison](OPGapSieve.lean#L18) applies with that distance.

For $x=3m$, take $k=\lfloor m/4\rfloor=\lfloor x/12\rfloor$. Both tests do work. At $x=8$, $m=4$, the earlier input $2$ shares five. At $x=50$, $m=30$, only the last offset $t=1$ detects $2501=41\cdot61$. Extending to $m=6$, $u=14$ loses the bound on $x-2p$. Both tests pass at $34$, where $N(34)=13\cdot89$.

## A single lower root

Start with an odd prime $p$ for which a turn exists, meaning some norm $N(y)$ is divisible by $p$. The [lift](OPSquareRootLift.lean#L46) and [root comparison](OPLowerRoot.lean#L89) construct a unique row $z$ satisfying

$$
0<2z<p^2,\qquad p^2\mid z^2+1.
$$

For existence, reflect the even root below $p$ to an odd root $y$. Write $N(y)=2a$. Then $p\mid a$ and $N(y+ya)=N(y)^2+(ya)^2$ is divisible by $p^2$. Reduce and reflect to take the lower root. For uniqueness, two roots would give $p^2$ dividing the product of their difference and their sum. The prime cannot divide both, since it is odd and misses both roots. Thus the full power would have to divide one of those factors. The strict bound leaves only equality.

The [exact comparison](OPLowerTest.lean#L18) gives

$$
p+2\mid z\quad\Longleftrightarrow\quad p=x^2+1\ \text{for some positive even }x.
$$

Write $z=(p+2)h$ and $x=2h$. Then $2z=(p+2)x<p^2$ forces $x<p$. The [norm expansion](OPLiftGap.lean#L17) gives

$$
N(z)=N(x)+px^2+(ph)^2.
$$

Consequently $p\mid N(x)$. Write $N(x)=pb$. The [second division](OPLiftEqual.lean#L16) gives $p\mid b+x^2$ and hence $p\mid b-1$. Since $0<x<p$, we have $1\le b\le x<p$, forcing $b=1$. Conversely $p=N(x)$ gives $p^2\mid N((p+2)h)$ by the same expansion, and [the bound](OPLowerBound.lean#L41) places this root in the lower half.

| Prime $p$ | Lower root $z$ | Division by $p+2$ |
|---:|---:|---|
| 5 | 7 | $h=1$, giving $x=2$ |
| 13 | 70 | $15\nmid70$ |
| 17 | 38 | $h=2$, giving $x=4$ |

The [unboundedness equivalence](OPLowerFar.lean#L17) keeps the quantifiers in both directions. A prime value at $x>m+1$ supplies a passing prime $p>m$. Conversely a passing prime $p>m^2+1$ supplies $x>m$. Thus the remaining question is whether the lower root passes for arbitrarily large primes.

There are [arbitrarily large failures](OPLowerMiss.lean#L18) among primes congruent to four modulo five that have a turn. Allowing a later root would lose the conclusion. At $p=13$ the root $70+5\cdot169=915$ is divisible by $15$, yet $N(122)=5\cdot13\cdot229$. In fact for every eligible prime one can [choose arbitrarily large](OPLooseCount.lean#L18) $h$ such that $p^2\mid N((p+2)h)$ while $N(2h)$ is composite with least prime divisor $p$. The [construction](OPLooseRoot.lean#L18) makes every smaller prime divide $h$ itself.

## Reading the cofactor from one period

Let $N(x)=x^2+1$, $x=2h>0$. The [construction above](#a-prime-above-the-input) supplies unbounded $x$ with a prime $p>x$ dividing $N(x)$. Can the same input tell us which cofactor $v=N(x)/p$ occurs?

Keep $h$ and $p$ fixed. At each count $y$ form $z_y=(py+2)h$ and [test](OPLiftIndex.lean#L17) whether $p^2\mid N(z_y)$. The [exact law](OPLiftStep.lean#L18) is

$$
p^2\mid N(z_y)\quad\Longleftrightarrow\quad y\equiv v\pmod p.
$$

Indeed $z_y=x+pyh$. The [expansion](OPLiftGap.lean#L17) gives $N(z_y)=p(v+yx^2)+(pyh)^2$. Cancelling one $p$ reduces the question to $p\mid v+yx^2$. Since $p\mid y(1+x^2)$ this is precisely the displayed congruence. The law holds for **every positive divisor** $p$ of $N(x)$, including composite divisors.

For a prime $p>x$, the [small factor comparison](OPLarge.lean#L18) gives $1\le v\le x<p$. The [first period](OPLiftIndex.lean#L23) therefore has a hit at $v$, and every hit with $0\le y<p$ has the same row. A hit at $y=1$ is equivalent to primality of $N(x)$.

| $x$ | $p$ | $N(x)$ | Only index $y<p$ | $z_y$ |
|---:|---:|---:|---:|---:|
| 2 | 5 | 5 | 1 | 7 |
| 8 | 13 | 65 | 5 | 268 |
| 10 | 101 | 101 | 1 | 515 |

The restriction $p>x$ matters. At $x=122$ and $p=13$ the cofactor is $1145\equiv1\pmod{13}$. The unit index passes, yet $N(122)$ is composite.

### The same Gaussian factor returns

Take a turn $i$ and a divisor $p$ of $N(x)$. The [product theorem](OPLiftProduct.lean#L18) first constructs a Gaussian divisor $r$ of $x+i$ with norm $p$. It then works for **every** such $r$ at every index $y$. Since $z_y-x=pyh$, the same $r$ divides $z_y+i$. Applying the [product comparison](OPProduct.lean#L18) to two copies of that divisor now gives

$$
r^2\mid z_y+i\quad\Longleftrightarrow\quad y\equiv v\pmod p.
$$

For example, $8+i=(2-i)(3+2i)$. Take $r=3+2i$, with norm $13$. At index one the point is $60+i$ and contains one copy of $r$. At index five it is $268+i$ and contains two. The adjoint $3-2i$ has the same norm but misses the starting point and both later ones. The [orientation checks](test_paths.py) also test composite divisors and two full periods.

There is a second way to see the product at $y=v$. Write $u=2h+i$ and $b=N(2h)$. The [two faces](OPLiftFace.lean#L18) give $u(h-i)=u^*h+1$. Multiplication by $u$ yields

$$
(2h+i)^2(h-i)=bh+2h+i=(b+2)h+i.
$$

The [construction](OPLiftFace.lean#L70) provides the opposite turn, both Gaussian factors, the square and the product on the same rows. Every choice satisfying the displayed operations agrees by rows. This derives an actual repeated product before taking its norm. The proof uses the two faces without assuming any particular ordering of prime steps.

### What is forced at the hit

Put $b=N(2h)$. At the index $v$ the input $z_v=(b+2)h$ depends only on $h$. The [exact factorization](OPLiftFactor.lean#L90) is

$$
N((b+2)h)=b^2N(h),\qquad \gcd(b^2,N(h))=1.
$$

To see the product, substitute $py=b$ in the expansion and use $1+x^2=b$. For [coprimality](OPLiftFactor.lean#L43), a prime dividing both $b$ and $N(h)$ divides $4N(h)-b=3$. Three cannot divide a norm on this column. Each prime of $b$ occurs in the new norm with precisely twice its original multiplicity.

The [exact converse](OPLiftExact.lean#L18) recovers the multiplier without any interval restriction or primality test. For every count $t$,

$$
N((t+2)h)=t^2N(h)\quad\Longleftrightarrow\quad t=N(2h).
$$

After cancelling $t^2h^2$ the equality reads $b+t(2h)^2=t^2$. Add $t$ to both sides and cancel the positive count $t+1$. Thus the precise cofactor $N(h)$ removes the ambiguity left by divisibility alone. The remaining question is whether the forced multiplier is prime for arbitrarily large inputs.

The same calculation gives a [size criterion](OPLiftLarge.lean#L34). For positive $h$ we have $2N(h)\le b-1$. Any prime $r$ of the new norm with $2r>b$ must therefore divide $b$. Every proper divisor of $b$ is at most $b/2$, so the only such prime is $b$ itself. Conversely, when $b$ is prime it supplies that prime with multiplicity two.

The [unbounded examples](OPIndexFar.lean#L18) combine these readings at one input. For every bound there is a larger even $x$ with a prime $p>x$, an exact double occurrence of $p$ at the unique hit in the first period, and **no hit at index one**. The construction takes $p\equiv4\pmod5$. Such a $p$ cannot itself equal a norm on the column. Thus a prime above the input and a repeated prime at the hit can both be derived while the unit index still fails.

### A test over the whole interval

We can also start from an odd count $p>1$ without choosing a root. If $z=(p+2)h<p^2$, then [the interval test](OPLiftRange.lean#L108) gives

$$
p^2\mid N(z)\quad\Longleftrightarrow\quad N(2h)=p.
$$

The expansion first forces $p\mid N(2h)$. Write $N(2h)=pv$. The index law gives $v=1+pu$. The [odd divisor comparison](OPLiftRange.lean#L18) puts $v$ in class one modulo four, so $4\mid u$. If $u>0$ then $(2h)^2=p-1+p^2u>4p^2$, forcing $h>p$ and $z>p^2$. This leaves $v=1$. The converse follows from the product formula.

For an odd prime the [existence test](OPLiftWindow.lean#L41) asks only for a multiple $z$ of $p+2$ below $p^2$ with $p^2\mid N(z)$. It needs no turn witness or prior choice of the lower root. Every successful $z$ is already in the lower half. The [unbounded equivalence](OPWindowFar.lean#L18) preserves the quantifiers over both bounds. It still leaves open whether these successful primes occur arbitrarily far out.

## When one residue forces a prime norm

Fix a positive $D\mid x$. Suppose $x^2+1=pq$ with both factors greater than one and $p\equiv1\pmod D$. Then $q\equiv1\pmod D$ too. Write $p=1+Di$ and $q=1+Dj$ with $i,j>0$. Expanding the product gives
$$
x^2=D^2ij+D(i+j).
$$
Since $D^2\mid x^2$, the sum $i+j$ is a positive multiple of $D$. The gap from $i+j$ to $ij+1$ is $(i-1)(j-1)$. Hence [the necessary inequality](OPCubeLimit.lean#L44)
$$
D\le i+j\le ij+1\le (x/D)^2,\qquad D^3\le x^2.
$$

If **$D^3>x^2$**, a [single prime divisor](OPCubeTest.lean#L18) in class one modulo $D$ forces the cofactor to be one. Conversely a prime norm itself supplies the witness. This is an [equivalence for arbitrarily large inputs](OPCubeFar.lean#L19), since at a prime value with $x>1$ we may take $D=x$. That direction already starts with the prime. Obtaining a qualifying prime divisor independently above every bound remains open.

At [equality](OPCubeTest.lean#L40) with $D>1$, put $t=x/D$. Cancellation gives $D=t^2$ and $x=t^3$. The norm always splits as
$$
x^2+1=(D+1)(D^2-D+1).
$$
In every factorization subject to the residue condition at equality, $i=1$ or $j=1$. The diamond $65=5\cdot13$ at $x=8,D=4$ and $4097=17\cdot241$ at $x=64,D=16$ attain the bound. Without the strict inequality, even an actual prime factor in the required class can leave a nonunit cofactor.

### What the datum supplies about the modulus

If $x=a^r$ with $r=2^k$, an odd prime divisor $p$ of $N(x)$ sees $a^{2r}\equiv-1\pmod p$. Every exponent returning $a$ to one must be even. Otherwise raising $-1$ to that exponent would still give $-1$, while reversing the powers gives one. [Halving the return exponent and squaring the base](OPPowerClass.lean#L19) repeatedly gives $4r$ dividing every return exponent. The [product of the nonzero residue rows](OPPeriodFiveReturn.lean#L74) supplies the return at $p-1$. Thus [every such prime](OPPowerClass.lean#L53) satisfies $p\equiv1\pmod{4r}$.

The modulus can itself exceed any prescribed bound and divide the input. [Take](OPCubeObstruction.lean#L19) a power of two $r\ge2$ above the bound, $a=r^3$, $x=a^r$ and $D=4r$. Then $D\mid x$ and every prime of the norm is larger than $D$ and one modulo $D$. Yet $x=(r^r)^3$ makes the norm composite. Here $D^3\le x^2$ is forced. At $r=2$ the derived modulus is $8$ for $x=64$. Even raising it to $16$ gives only equality. The remaining issue is how large the modulus is relative to the input.

### An interval beyond the cubic threshold

Write $x=Dt$ with $D>0$. For any positive integer $k$, suppose
$$
(k-1)(D+1)\le t^2\le kD-k^2.
$$
Then the [whole norm](OPClassTest.lean#L18) is the only divisor greater than one of $x^2+1$ congruent to one modulo $D$. In particular [one prime divisor in that class](OPClassTest.lean#L40) suffices to prove primality. At $k=1$ the interval gives the old test $t^2<D$. At $x=40$, $D=10$, $t=4$, $k=2$, the interval is $[11,16]$. It applies even though $D^3=1000<1600=x^2$.

Suppose a proper factorization has a factor greater than one in the required class. The [factor comparison](OPClassPair.lean#L19) gives positive $i,j,s$ with
$$
p=1+Di,\qquad q=1+Dj,\qquad i+j=sD,\qquad ij+s=t^2.
$$
If both indices reach $k$, then $(i-k)(j-k)\ge0$ gives $ij+k^2\ge k(i+j)\ge kD$. The upper bound leaves no room for $s$. Thus [one index](OPClassSides.lean#L18), say $i$, is below $k$. Now [read the two equations together](OPClassSkip.lean#L19),
$$
isD=ij+i^2<t^2+k^2\le kD,\qquad
t^2+i^2=isD+s\le is(D+1).
$$
The first gives $is\le k-1$. In the second this gives $t^2+i^2\le(k-1)(D+1)\le t^2$, an impossibility.

The [boundary checks](test_examples.py) exercise both ends. At $D=4,k=1$, taking $t^2=4$ is one above the upper end and gives $65=5\cdot13$. At $D=12,k=3$, taking $t^2=25$ is one below the lower end and gives $3601=13\cdot277$. Both factors in each example are one modulo the specified modulus.

### Producing the interval above every bound

For any $s\ge2$ take
$$
k=s^2,\qquad D=k^2+k,\qquad t=ks,\qquad x=Dt.
$$
The [two ends](OPClassEdge.lean#L18) are $t^2-1$ and $t^2$, and $D<t^2$. Thus the old strict cubic test fails at this modulus for every member. To [construct a common witness](OPClassFar.lean#L19) above a bound $m$, choose $s$ divisible by all positive counts through $m+2$. The input is even, every prime through $m$ misses the norm, and the norm has at least one prime divisor.

The [divisor chains](OPClassChain.lean#L19) have an extra restriction. If $p\mid q\mid x^2+1$ and $p\equiv q\pmod D$, write $qj=x^2+1$. Then $pj$ divides the norm and has class one. Hence $pj=1$ or $pj=x^2+1$. The first case gives the two ends of the chain, the second gives $p=q$. On the [unit column](#what-the-prime-diamond-and-cube-tell-us) this applies to the successive divisor norms in every prime order.

| $s$ | $D$ | $x$ | $x^2+1$ |
|---:|---:|---:|---:|
| 2 | 20 | 160 | $25601$ prime |
| 4 | 272 | 17408 | $5\cdot60607693$ |
| 5 | 650 | 81250 | $181\cdot617\cdot59113$ |

The [family theorem](OPClassFamily.lean#L19) applies to all three rows. In the composite examples the product returns to class one while each prime misses. The construction supplies the interval and a prime factor together. It leaves open whether a prime factor lies in class one for unbounded inputs. An affirmative answer for this family alone would suffice for Landau.

### Why the power construction misses the interval

The class condition and the interval condition have separate constructions. They must hold at the same input and modulus. The [joint test](OPClassConflict.lean#L19) shows why the power construction above stops working for this purpose.

Take any positive even $a$ and write $R=2^j$, $r=8R$, $D=4r$, $x=a^r$. The norm has at least one prime divisor, and **every** such prime has class one modulo $D$. But $x=Dt$ always gives $D\mid t^2$.

Indeed [doubling the exponent](OPClassDoubling.lean#L19) proves $2R\mid a^R$ by induction. Squaring gives $4R\mid a^{2R}$ and $4\mid a^{2R}$. Hence $2r=16R$ divides $a^{4R}$. [Squaring once more](OPClassForced.lean#L19) gives $4r^2\mid x$. Thus $r\mid t$, and since $4\mid r$, we have $4r\mid t^2$.

Write $t^2=cD>0$. The upper bound would force $c<k$. Then the lower bound gives $cD\ge(k-1)(D+1)\ge c(D+1)>cD$. This [excludes every interval](OPClassMultiple.lean#L18) at that modulus.

At $x=2^8=256$ the norm is the prime $65537$. The construction gives $D=32$ and $t^2=64$. The interval fails there. For the same input $D=64$ passes the strict cubic test and $65537\equiv1\pmod{64}$. This illustrates the remaining choice of modulus.

## Transferring an immediate image

A [multiples image](../number-theory/CountImages.lean#L18) consists of the rows divisible by its generator. Inclusion reverses divisibility. An image is **immediate** if it is proper and no multiples image lies strictly between it and all the counts. This is a [nonrecursive description](../number-theory/CountImages.lean#L46) of a positive prime. It refers to all count images without asking which smaller generators are prime. The supplier proves the identification both [by divisibility](../number-theory/CountImages.lean#L52) and [by paired motion](../number-theory/CountImages.lean#L127).

Write $a\prec b$ if $a$ divides $b$ strictly and there is no intermediate divisor row. For positive $a,p$ the [relative comparison](OPRelative.lean#L25) gives

$$
1\prec p\quad\Longleftrightarrow\quad a\prec ap.
$$

Indeed every intermediate row has the form $ac$. Cancelling $a$ gives $c\mid p$, and multiplying by $a$ takes any intermediate row back. This moves both ends of the comparison.

### What transfers beyond every bound

Take any $x>0$ and write $P=N(x)=x^2+1$. Given $m$, choose a positive $L$ divisible by every positive count through $m+P$. The [shift](OPShiftFactor.lean#L18) and its [residues](OPShiftResidues.lean#L18) give

$$
y=x+PL,\qquad T=1+L(x+y),\qquad N(y)=PT.
$$

For every positive $d\le m$ we have $y\equiv x$, $N(y)\equiv P$ and $T\equiv1$ modulo $d$. In particular the old and new norms have the same divisibility readings through $m$. The [unbounded transfer](OPImageFar.lean#L20) proves all of the following together.

- Both $y$ and $T$ exceed $m$, with $y>x$.
- $1\prec P$ exactly when $T\prec N(y)$. Since $1<P<N(y)$, the step from the unit to $N(y)$ has an intermediate divisor.
- The least nonunit divisor $q$ of $T$ exceeds both $P$ and $m$. A paired motion takes the unit to $q$ and has immediate counting image.

For the last assertion, a [single scan](OPLeastImage.lean#L18) tracks whether every divisor so far is the unit. The first exception exists because $T$ divides itself. A nonunit divisor of that exception would already divide $T$, so minimality gives [immediacy](OPLeastImage.lean#L58). The unit residues through $m+P$ [exclude a hit there](OPImageTransfer.lean#L18). The scan uses induction over counts. Its invariant and the image test require no prior prime sequence.

### Prescribing the first new divisor

Fix $q>P$ and a count $z$. The [prescription theorem](OPImagePrescribe.lean#L19) allows $x=0$ too. It proves an equivalence.

- The image of $q$ is immediate and $q\mid z^2+1$.
- Above every bound there is $y>x$ with $N(y)=PT$, $q\mid T$ and $y\equiv z\pmod q$. At every positive $d<q$, the inputs and norms keep their old residues and $T\equiv1\pmod d$.

For existence, [build a common multiple](OPImageModulus.lean#L37) $V$ of all positive $d<q$ by successive products. Immediacy lets us cancel each factor, so $q$ misses $V$ and $PV$. The [two congruences](OPImageCongruence.lean#L19) give an arbitrarily late $y$ equal to $x$ modulo $PV$ and to $z$ modulo $q$. Thus $y=x+PL$ with [every smaller modulus dividing $L$](OPImageChoice.lean#L19). Cancelling $P$ from $q\mid PT$ gives the desired hit.

For necessity a single such $y$ suffices. Any positive proper divisor of $q$ divides $T$ and sees $T$ as the unit. Hence that divisor is the unit. The residue at $q$ gives $q\mid z^2+1$.

For example, take $x=1$, $P=2$, $q=5$, $z=2$. The choice $L=48$ gives $y=97$ and $9410=2\cdot4705$. All input residues through $4$ persist. The first nonunit divisor of $4705$ is $5$. We can also prescribe $q=13$ at $z=8$ since $65=5\cdot13$. Here $q-1=12$ is not a square.

### The cost of keeping all smaller residues

There is a [bound independent of the construction](OPImageCost.lean#L19). If $y>x$, $y>1$ and the inputs agree modulo every positive $d<q$, then

$$
q\le y-x+1<y^2+1.
$$

Otherwise $d=y-x+1$ is among the preserved moduli, forcing $d$ to divide the smaller positive gap $y-x$. Hence any nonunit $q$ seen this way that divides $N(y)$ is a proper divisor. This applies even at $x=0$, where the original norm is the unit. The exception $x=0$, $y=1$, $q=2$ explains the strict hypothesis on $y$.

The same numerical bound follows even if we only compare residues at smaller **immediate** generators. This is a deduction from the [first image theorem](OPLeastImage.lean#L58) in ordinary integer labels. Take the least nonunit divisor $r$ of $y-x+1$. Its image is immediate. If $r<q$, matching the input residues at $r$ would force $r$ to divide both $y-x$ and $y-x+1$, hence the unit. Thus $q\le r\le y-x+1$. The Lean statement above quantifies over all smaller positive moduli.

For Landau the whole norm must itself generate an immediate image. The unbounded construction supplies arbitrarily large generators $q$ with a root of $-1$. To use those generators as whole norms one would need $q-1$ to be a square for unbounded $q$. A transfer that keeps every smaller input residue cannot reach this equality at the new input $y$. A weaker comparison keeps only membership of the norms in the images. For instance $0$ and $2$ differ modulo $3$, while neither $1$ nor $5$ belongs to the multiples image of $3$.

## A nonrecursive test on the unit column

For a positive **even** input $y$ the [exact test](OPGapColumn.lean#L62) reads
$$
y^2+1\ \text{is prime}
\quad\Longleftrightarrow\quad
\text{there are no positive }u,v,k\text{ with }
y=u+v+k,\qquad k^2=2uv+1.
$$
It only inspects partitions of $y$. No smaller prime values have to be known. The left side of the internal comparison is the immediate image of $y^2+1$. We identify that image with primality separately.

**From a second representation to an obstruction.** Suppose $y^2+1=a^2+b^2$ with $a,b>1$. Both coordinates lie below $y$. The [product argument](OPShiftDiagonal.lean#L65) uses
$$
(yb-a)(yb+a)=(y^2+1)(b^2-1).
$$
Both factors on the left lie strictly between zero and $y^2+1$. An immediate image would have to contain one of them. The same argument applies to the cofactor of the earlier shift $y=x+(x^2+1)L$. We have $T=1+L(x+y)=(1+xL)^2+L^2$. For $x>0$ and $L>1$, if $T=z^2+1$ then [its image cannot be immediate](OPShiftDiagonal.lean#L137). For instance $x=1,L=8$ gives $T=145=12^2+1=9^2+8^2$. At $L=1$ the second coordinate is still one.

**Recovering the second representation.** Take the [first image](OPColumnSplit.lean#L33) of a nonunit divisor $p$ of $y^2+1$. A unit cofactor gives immediacy of the whole image. Otherwise the common generators on the same Gaussian column give
$$
p=a^2+b^2,\quad q=c^2+d^2,\quad pq=y^2+1.
$$
Choose nonnegative coordinates in decreasing order. Both factors are odd nonunits, hence $a>b$, $c>d$ and $c>1$. The immediacy of $p$ excludes $b=0$. The [composed pair](OPColumnSecond.lean#L19) has coordinates $ac-bd$ and $ad+bc$. Both are at least $c$. This proves the [converse](OPColumnSecond.lean#L58), including repeated divisors.

For any such second pair $a,b$, take $u=y-b$, $v=y-a$ and $k=a+b-y$. Since $(a+b)^2>y^2$, all three are positive. Then $a=k+u$ and $b=k+v$. Substituting gives $k^2=2uv+1$. Conversely each such triple gives a second pair. The [choice theorem](OPGapColumn.lean#L47) supplies an immediate image or a witness. Odd inputs require separate treatment. At $y=3$ the norm is $10$ and there is no positive triple.

## Generating the obstructions by addition

The [same triples](OPGapGeneration.lean#L44), now allowing zero gaps, have another description. Start with every $(u,0,1)$. Exchange the first two entries at will. From $(u,v,b)$ go to $(u,v+s,k)$ with $k>b$ using either row of the table.

| Fixed sum or difference | Increment to $v$ |
|---|---|
| $k-b=2u$ | $s=k+b$ |
| $k+b=2u$ | $s=k-b$ |

The [step](OPGapState.lean#L24) is expressed by addition. The [generated set](OPGapGeneration.lean#L18) is the intersection of all predicates containing the seeds and closed under these moves. The [hit test](OPGapColumn.lean#L18) retains positive gaps and projects to the total $u+v+k$. These definitions require no factor, prime or product predicate.

Each move [preserves the equation in both directions](OPGapTransport.lean#L18), since $(k-b)(k+b)=2us$. For completeness exchange the gaps until $0<u\le v$. Then $u<k$, and $k$ is odd. Put $b=|2u-k|$, so $0<b<k$. Choose the corresponding $s$ above. Since $b^2\ge1$, we have $s\le v$. The [predecessor](OPGapReduce.lean#L40) is $(u,v-s,b)$. Strict descent on the last entry reaches a zero gap, which forces the last entry to be one.

| Input | Seed | Positive triple | Second representation |
|---:|---|---|---|
| $8$ | $(1,0,1)$ | $(1,4,3)$ | $65=4^2+7^2$ |
| $12$ | $(3,0,1)$ | $(3,4,5)$ | $145=8^2+9^2$ |

The two rows use opposite moves. The [unbounded equivalence](OPGapUnbounded.lean#L19) now asks whether the even totals **missed** by the generated triples are unbounded. A bound can be increased by one in the forward direction to avoid the exceptional input $1$. In the reverse direction the same missed total works at the original bound.

## Transferring a whole interval

Fix a cutoff $m$, an input $x$, a width $g$ and a lower bound $B$. The [transfer theorem](OPGapTransfer.lean#L19) supplies $y>B$ with two properties.

1. For each $1\le d\le m$, the inputs $x$ and $y$ agree modulo $d$. At **every** offset $i\ge0$, the two tests $d\mid (x+i)^2+1$ and $d\mid (y+i)^2+1$ give the same answer.
2. Throughout $[y,y+g]$, every positive gap in a triple exceeds $m$. The [formal statement](OPGapInterval.lean#L18) concerns the first gap. Exchanging the two gives the same conclusion for the second.

For $m\ge2$ this also preserves parity. Thus a full finite block of even inputs can be transferred as part of the interval.

For a small [example](test_examples.py), take $x=6$, $y=246$, $g=5$ and $m=6$. Every count from one through six divides $240$, and the inputs $246$ through $251$ avoid all positive gaps through six. The original norm is $37$. The new norm is $60517=73\cdot829$. Its triple $(60,85,101)$ gives $246=60+85+101$ and $101^2=2\cdot60\cdot85+1$, hence $60517=161^2+186^2$.

Here is the reason long intervals are possible. A fixed positive gap $u$ at input $n$ forces
$$
a^2+H=dn,\qquad a=k+u,\qquad H=u^2-1,\qquad d=2u.
$$
To remove this gap from an interval of width $g$, begin with width $2g+1$. After scaling by $d$ the width is $L=d(2g+1)$. Take the starting point above $L^2+H$. A shifted square in the scaled interval has root $a\ge L$. The next square is more than $L$ away. So [one of the two halves](OPGapSpread.lean#L37) contains no shifted square, and each half gives a block of $g+1$ consecutive inputs. The [bounded scan](OPGapBand.lean#L23) decides which half to retain.

[Induction on the cutoff](OPGapInterval.lean#L26) supplies arbitrarily long intervals above any bound. At the next gap, request width $2g+1$ from the preceding stage, raise the bound as above, and [retain one half](OPGapPick.lean#L19). All earlier exclusions persist. No prime predicate enters this construction.

Finally take a common multiple $R$ through $m$. Request width $R+x+g$. The [next multiple of $R$ followed by $x$](OPGapTile.lean#L19) gives a start $y$ with room for the remaining width $g$. Congruence now preserves the small divisor tests at all offsets. The construction permits $m$, $g$ and $B$ to be chosen independently. It gives no lower bound for $m$ as a fraction of the resulting input $y$.

**An entire block can turn composite.** The following consequence uses ordinary labels for the transfer theorem. Fix any positive start $x$, width $g$ and cutoff $m$. Apply transfer with cutoff $M=\max(m,(x+g)^2+1)$ and lower bound at least $x$. At each offset $0\le i\le g$, use the old norm $d=(x+i)^2+1$ as one of the prescribed divisibility tests. It divides itself, so
$$
1<(x+i)^2+1\ \mid\ (y+i)^2+1,\qquad (x+i)^2+1<(y+i)^2+1.
$$
Every new norm is composite. Every positive gap throughout the new block exceeds $M$. This works even when the original block contains prime values. Matching all the divisor readings through the old norm forces it to survive as a proper divisor. A transfer of primality must allow that reading to change.

## When both kinds of bounded tests fail

Given any $m$, the [construction](OPGapEscape.lean#L18) gives an even $y>m$ such that $y^2+1$ is composite, every divisor through $m$ is a unit, and **both** gaps in **every** positive triple for $y$ exceed $m$.

Choose a positive common multiple $K$ through $m^2+1$ and set
$$
x=6K^2,\qquad P=x^2+1,\qquad L=K(P+1),\qquad y=6L^2.
$$
Then $y>x$ and $y\equiv x\pmod P$, so [the old norm divides the new one](OPGapMultiple.lean#L18) properly. Every positive count through $m$ divides $y$, so none above one divides its norm.

For a positive gap $u$ set $H=u^2-1$ and $a=k+u$. The equation gives $a^2+H=2uy$. If $u=1$ then $a^2=12L^2$, [impossible](OPGapSix.lean#L50). Otherwise $H\mid L$ would imply $H^2\mid a^2+H$. Writing $a^2=Hq$ gives $H\mid q+1$. Thus $H$ and $q$ are coprime. The [scaled gcd comparison](OPGapSquarePart.lean#L20) forces $H$ to be a square, impossible immediately before $u^2$ for $u>1$. Hence [$H$ cannot divide $L$](OPGapExcluded.lean#L18). If $u\le m$ it would divide $K$. Exchange the gaps for the second exclusion.

This pinpoints the remaining difficulty with transfer. Avoiding every obstruction up to a chosen bound can coexist with a new obstruction above that bound. To obtain prime values the transfer has to control every positive triple at the **new** total.

## Reading the same norm from both faces

Fix a positive even $x$ and put $z=x+i$, $t=x-i$, $N=x^2+1$. For a Gaussian point $U$ of norm $N$, [read](OPFaceRead.lean#L18) the norms $P,Q$ of its common generators with $z,t$ respectively. The resulting correspondence is
$$
\{\text{points of norm }N\}/\{\text{multiplication by units}\}
\quad\longleftrightarrow\quad
\{(P,Q): P,Q>0,\ PQ=N\}.
$$
It uses the two faces of the same point. No sequence of earlier primes occurs in the construction.

1. **Necessity.** A common divisor of $z$ and $t$ is a unit. Thus the two generators jointly divide $U$. Conversely $U$ divides $zt$ and pulling the two common generators out shows $U$ divides their product. The [product theorem](OPFaceProduct.lean#L34) gives $PQ=N$.
2. **Existence.** Given $PQ=N$, lift $P$ to a divisor $G$ of $z$ with norm $P$. Write $z=GK$. Then $U=GK^*$ [has exactly the requested readings](OPFaceRealize.lean#L33). This uses the product theorem and divisibility on each face.
3. **Uniqueness.** The first reading fixes the second by cancellation. Reflection on each face identifies the two common generators up to units. Thus [equal first readings are equivalent to association](OPFaceClass.lean#L60).

For $x=8$ the positive coordinate pairs $(8,1),(7,4),(4,7),(1,8)$ read $(65,1),(5,13),(13,5),(1,65)$. For $x=18$ the pair $(5,65)$ occurs. The Gaussian generators are coprime even though their integer norms share a factor.

The [two original classes](OPFaceOnly.lean#L40) are distinct and read $(N,1)$ and $(1,N)$. They exhaust the points exactly when the multiples image of $N$ is immediate below the unit image. This gives a nonrecursive test for primality. [Landau's question](OPFaceFar.lean#L50) asks whether this exhaustion occurs above every bound. At [arbitrarily large inputs](OPFaceFar.lean#L18) a third class exists even though both readings of every additional class exceed a prescribed cutoff.

### What happens to a whole class under transfer

For every bound $m$ and starting input $x$, the [transfer](OPFaceTransfer.lean#L19) gives an even $y>m$ agreeing with $x$ modulo every positive count through $m$. Every positive gap at $y$ exceeds $m$. We also preserve the residue modulo $N$ and choose $y>N$. Thus
$$
y^2+1=NK,\qquad K>N.
$$
Each split $PQ=N$ has [two lifts](OPFaceCopies.lean#L30) at the new input,
$$
(P,QK),\qquad(PK,Q).
$$
In the first family the first reading is at most $N$. In the second it exceeds $N$. Within each family the retained reading distinguishes all the original classes. The new norm therefore has at least twice as many classes, even when $N$ and $K$ have a common factor.

For example the norm $5$ at $x=2$ has two classes. Taking $y=12$ gives $145=5\cdot29$ and the four readings $(1,145),(5,29),(29,5),(145,1)$. Retaining the old whole norm as a divisor forces two extra classes here. A transfer that keeps exactly two classes must allow that divisibility to fail.

## A single shift and its direction

For $x>0$ let $P=x^2+1$. A [single shift](OPOffSingle.lean#L19) tests whether the image of $P$ is immediate. In integer labels,
$$
P\text{ prime}\quad\Longleftrightarrow\quad
\exists h>0,\qquad P\mid x+h,\qquad
\forall d\ (1\le d\le x\ \Longrightarrow\ d\mid h).
$$
This uses no earlier prime sequence. In one direction take a positive common multiple of the counts through $x$. Since $P>x$ is prime, the [product construction](OPOffImage.lean#L18) can keep that multiple outside the image of $P$. The [two residue conditions](OPOffImage.lean#L52) then admit a solution. For the converse, if $P=ab$ with both factors greater than one, [at least one factor](OPSieve.lean#L27) is at most $x$. It divides $h$ and $x+h$, hence $x$. It must divide $P-x^2=1$, a contradiction.

There is a stronger [unbounded form](OPOffTransfer.lean#L25). For every cutoff $m$ one can take $y>x,m$ with $P\mid y$ and
$$
y\equiv x\pmod d\qquad(1\le d\le m,\quad P\nmid d)
$$
if and only if $P$ is prime. In the forward construction, omit all multiples of $P$ when forming the product. For the [reverse implication](OPOffRead.lean#L49) take $m=P$. Any intermediate divisor of $P$ would divide $y$ and hence $x$. When $x=0$, $P=1$ makes every comparison empty, which explains the positivity hypothesis.

**Which input does this certify?** The shift certifies $x$. At $y$ we have $y^2+1\equiv1\pmod P$. A divisor through $m$ either contains $P$, which is impossible, or divides both norms by the preserved residue. The [new norm](OPOffRead.lean#L19) is therefore coprime to the old one and has no nonunit divisor through $m$.

For even $x>0$, [a composite transfer exists](OPOffTransfer.lean#L42) for every $m$ whenever $P$ is prime. First construct an intermediate input $v$ using $m+P$. Then [transfer its whole norm](OPFaceTransfer.lean#L19) to the final input $y$. The two transfers together preserve all the specified residues outside the multiples of $P$ and give $P\mid y$. They exclude gaps through $m$, yet the final norm has a third Gaussian class besides the two distinguished faces.

For $x=2$ and $m=6$, the constraints reduce to $5\mid y$ and $y\equiv2\pmod {12}$, with the gap check imposed separately. For each input in the table, $2yu-u^2+1$ is nonsquare for $1\le u\le6$.

| $y$ | $y^2+1$ | Outcome |
|---:|---:|---|
| $110$ | $12101$ | prime |
| $290$ | $84101$ | $37\cdot2273$ |

The cutoff cannot simply be set to $y$. For even $x>0$ [it must be smaller](OPOffBound.lean#L18). For $m\ge4$ a [quadratic lower bound](OPOffQuadratic.lean#L37) holds even without assuming that $P$ is prime or that $P\mid y$,
$$
y-x\ge(m-3)(m-2).
$$
Among the last four moduli through $m$, at most one is a multiple of $P\ge5$. An entire consecutive pair survives, so its product divides $y-x$. To prove Landau by the single shift test, we still need unbounded starting inputs $x$ with shifts covering those same inputs.

## Testing a whole range with one count

Choose a positive endpoint $m$. Multiply the positive count rows through $m$ in any order and call the result $A$. In integer labels $A=m!$. The [product proof](OPBandAll.lean#L18) strips out any specified row and shows that no larger prime divides $A$. There are two ways to read the same product.

**All primes in a range.** For $1<p\le m^2+1$ we have the [exact test](OPBandPrime.lean#L19)
$$
\gcd(A,p)=1\quad\Longleftrightarrow\quad m<p\text{ and }p\text{ is prime}.
$$
A nontrivial split of $p$ has [a factor through $m$](OPBandSmall.lean#L18). That factor divides $A$, so coprimality rules it out. Conversely a prime exceeding $m$ misses every factor of $A$. The upper bound matters. At $m=4$ the composite $25$ is coprime to $24$.

**The unit column.** Before inspecting any input, [construct one count](OPBandReading.lean#L23) $V_m=A^{A^2}$. For all $1\le x\le m$ put $P=x^2+1$. The [simultaneous test](OPBandReading.lean#L46) is
$$
V_m\equiv1\pmod P\quad\Longleftrightarrow\quad m<P\text{ and }P\text{ is prime}.
$$
This description is nonrecursive in the primes. Forming the product and power uses the recovered count operations. It requires no prime list.

- [Existence of the return](OPBandForward.lean#L19) follows from the action on residues. When $P$ is prime and $P>m$, the product misses $P$. The [prime return](OPPeriodFiveReturn.lean#L74) gives $A^{P-1}\equiv1$. Since $x\mid A$, the exponent $P-1=x^2$ divides $A^2$.
- [Necessity](OPBandBack.lean#L18) holds for *any* positive power of a common multiple through $m$. If it returns to one modulo $P$, every divisor of $P$ through $m$ divides both the power and its predecessor. The only such divisor is one. As $x\le m$, any proper split would supply another divisor.

The [transfer theorem](OPBandTransfer.lean#L18) determines the full range for a fixed input. Once it passes at one endpoint, it passes at every other endpoint $n\ge x$ exactly when $n<P$. For instance, at $m=6$ the common base is $720$. Among the six inputs only $4$ and $6$ pass. The input $4$ passes through $16$ and drops out at $17$. The input $6$ passes through $36$ and drops out at $37$.

This gives an [equivalent unbounded question](OPBandUnbounded.lean#L19) with no prime predicate in the test. Are there arbitrarily large endpoints $m$ where **some** positive input through $m$ returns to one? A prime norm at $x$ supplies the endpoint $m=x$. In the reverse direction choose $m>B^2+1$. A return implies $x^2+1>m$, hence $x>B$. Construction of $V_m$ at every scale leaves the existence of those returns open.

## How far the same remainder transfers

The question about a nonrecursive description has two parts. Can a single count distinguish the primes in an interval? What can we carry from one interval to the next? The preceding test answers the first question. To answer the second, keep the same product $A$ and use the [common multiple construction](OPBandProjector.lean#L27) through $m^2$. Let $T$ be **any** positive common multiple of those positive rows and put
$$
W_m=(A^3)^T.
$$
The [definition](OPBandProjector.lean#L19) contains no prime test. Neither the choice of $T$ nor the enumeration of the product has to anticipate which norm will survive. This is a nonrecursive description in the primes. The construction still uses induction on recovered counts.

Fix $1\le x\le m$ and $N=x^2+1$. The [two consecutive gcds](OPProjectorSplit.lean#L19) recover the entire split
$$
W_m^2\equiv W_m\pmod N,\qquad
p=\gcd(W_m-1,N),\quad q=\gcd(W_m,N),\quad pq=N.
$$

| Least remainder of $W_m$ modulo $N$ | Split | What survives |
| --- | --- | --- |
| $0$ | $p=1,\ q=N$ | All prime factors of $N$ are at most $m$. |
| $1$ | $p=N,\ q=1$ | The whole norm is prime and exceeds $m$. |
| Other | $p>m,\ 1<q\le x$ | One prime survives with a nonunit cofactor. |

To see why the split works, first [separate the factors](OPBandAbsorb.lean#L19). When all primes are at most $x$, the earlier three-factor argument writes $N$ as the product of three counts through $x$, allowing repeated factors. Then $N\mid A^3$. If a prime $p>x$ divides $N$, its cofactor $q$ is at most $x$, so $q\mid A$. When $p\le m$ this again gives $N\mid A^3$. Otherwise $p$ misses $A^3$ and $p-1\le x^2\le m^2$. The [prime return](OPBandHigh.lean#L19) gives $W_m\equiv1\pmod p$. Since $q\mid W_m$ and $p\mid W_m-1$, the [consecutive-count argument](OPProjectorGCD.lean#L18) identifies the two gcds and proves idempotence. No minimality of the cube or the exponent is claimed.

[Nonzero](OPProjectorPieces.lean#L39) detects a large prime factor. [One](OPProjectorUnit.lean#L18) detects an immediate image for the whole norm. A [positive remainder through the endpoint](OPProjectorSmall.lean#L18) must equal one, since it agrees with one modulo a prime above the endpoint.

At $x=8$ the norm is $65=13\cdot5$. For every endpoint from $8$ through $12$ the remainder is $40$, zero modulo $5$ and one modulo $13$. At $13$ it becomes zero. In contrast, $x=10$ gives one through $100$. The earlier power $V_m$ suffices to detect one, but at $m=x=118$ its remainder $10875$ modulo $13925$ squares to $600$. The new remainder $3900$ squares to itself.

### Arbitrarily long intervals on composite norms

For fixed $x$ and a prime divisor $p>x$ of $N$, the reading is [nonzero exactly for $x\le m<p$](OPProjectorTransfer.lean#L18). It is [the same remainder](OPProjectorStable.lean#L37) throughout that interval. The reason is that the zero reading on $q$ and the unit reading on $p$ determine its row modulo $N$.

The [interval theorem](OPProjectorWindow.lean#L19) constructs, for every $B$, an even input $x>B^2+1$ with **composite** norm and the same nonzero, nonunit remainder for every $x\le m\le x+B$. Take the [class four construction](#forcing-the-prime-class) above $B^2+1$. It supplies $p>x$ dividing $N$ with cofactor greater than one. The [reflected input](OPProjectorGap.lean#L18) $y=p-x$ has $p\mid y^2+1$. If $y\le B$, then $p\le B^2+1<x$, a contradiction. Thus $x+B<p$.

This distinguishes two quantifiers. We can prescribe the width before constructing the input. For Landau we need survival up to a bound fixed by the resulting input. At the [endpoint $m=x^2$](OPProjectorEnd.lean#L18) a surviving prime must equal $x^2+1$. In particular the [unbounded statement](OPProjectorUnbounded.lean#L19) is equivalent to finding arbitrarily large $x$ with a nonzero reading at every endpoint $x\le m\le x^2$. The interval construction leaves that step open.

### A shorter sufficient interval for even inputs

For **even** $x$, the [cofactor bound](OPProjectorFifth.lean#L17) and the [shorter test](OPProjectorFifth.lean#L39) give
$$
x\le m,\quad x^2+1\le 5m
\quad\Longrightarrow\quad
\big(W_m\not\equiv0\pmod{x^2+1}\;\Longleftrightarrow\;W_m\equiv1\pmod{x^2+1}\big).
$$
Every nonunit cofactor has an odd prime divisor admitting a root of minus one. The recovered class is one modulo four, hence this prime is at least five. If a prime $p>m$ survived with such a cofactor, then $N\ge5p>5m$. This contradicts the size hypothesis. Thus it suffices to reach an endpoint with $N\le5m$ while $m<N$. The coefficient five is sharp among integers. At $x=8$, $m=12$ we have $N=65\le6m$ and the mixed reading $40$. At the odd input $x=3$, the endpoint $m=3$ already satisfies $N\le5m$ but the remainder is $6$ modulo $10$.

In ordinary integer labels take $m(x)=\max\{x,\lceil(x^2+1)/5\rceil\}$. This always lies below $N$ at a positive input. For even inputs the question becomes whether
$$
W_{m(x)}\bmod (x^2+1)>0
$$
occurs above every bound. The formula uses no sequence of primes. Its proof uses the recovered divisibility and return laws. The rounding in this display explains how to choose a sufficient endpoint in ordinary labels. Lean takes the two inequalities directly.

## One comparison for a progression

The same projector works on many inputs at once. Starting with the unit, [multiply the norms](OPBatch.lean#L18) at $x_j=Aj+B$ for $1\le j\le n$. Write $F$ for the product and take $m\ge An+B$. Form
$$
G=\gcd(F,W_m-1).
$$
[Existence of the product](OPBatch.lean#L43) uses the product and successor rules. [Existence of the gcd](OPBatchExtract.lean#L17) uses positivity and the earlier common-divisor comparison. Neither construction calls a prime test.

- [Every norm enters whole](OPBatchInclude.lean#L17). Conversely, [a prime of the product](OPBatchHit.lean#L17) occurs in some norm of that very scan.
- [A prime divides $G$](OPBatchExtract.lean#L40) exactly when it divides $F$ and exceeds $m$. If $A$ and $B$ are even with $A>0$, [each such prime occurs only once](OPBatchOnce.lean#L18). It cannot occur twice in one norm by size. Two different positive even roots below that prime are impossible by the [earlier sign comparison](OPBatchDisjoint.lean#L18).
- For a positive input, [the entire norm divides $G$](OPBatchUnit.lean#L18) exactly when the norm exceeds $m$ and its multiples form an immediate image. This is the difference between obtaining many prime factors and obtaining prime values.

The step, starting input and length specify which rows we choose to compare. The datum supplies the count operations and the earlier divisibility and image relationships. It does not select a distribution of inputs. The identification with a progression describes which rows the scan visits. It gives no frequency or existence result.

## A single test for the interval from n to twice n

The earlier [factor of five test](#a-shorter-sufficient-interval-for-even-inputs) asks when every nonzero reading has to be the unit. Read the same input once and then doubled, with the first norm used as a common bound. This is a choice of comparison. We have no uniqueness claim for this choice. The reason it works is the exact identity $(2n)^2+1+3=4(n^2+1)$.

Let $n\ge2$. Compare the norms of even inputs through $2n$ against the norm of $n$ itself. In ordinary labels take
$$
m=n^2+1,\qquad F_n=\prod_{j=1}^n((2j)^2+1),\qquad G_n=\gcd(F_n,W_m-1).
$$
[Construction](OPDoubleBand.lean#L22) works for every count. There is no earlier prime list and no distinguished candidate in the test. The largest input is at most $m$, and the [largest norm](OPDoubleBandBound.lean#L25) is $4n^2+1\le5m$. The same cutoff therefore works for the entire interval.

1. If $G_n$ differs from one, [recover an input](OPDoubleBandHit.lean#L18). Take a prime divisor of $G_n$, find its norm in the scan and apply the [factor of five test](OPProjectorFifth.lean#L39). The norm must itself be prime and greater than $m$. The [strict comparison](OPDoubleBand.lean#L39) places its input in $n<x\le2n$.
2. Conversely every prime norm from such an even input [divides every allowed result](OPDoubleBandKeep.lean#L18). Changing product representatives or the common exponent cannot change whether the result is one.

In ordinary labels $G_n$ is exactly the squarefree product of the prime norms in $(n,2n]$. In fact the recovery argument applies to any prime of $G_n$, the large prime must equal its prime norm, and the multiplicity bound applies to $F_n$. At $n=12$, $m=145$ and the four factors are $197,257,401,577$ at inputs $14,16,20,24$. The other inputs in the interval have norms $325$ and $485$, both divisible by five.

For a specified prime norm $p=x^2+1$ of an even input, the [exact range of scales](OPDoubleBandWindow.lean#L17) is
$$
p\mid G_n\quad\Longleftrightarrow\quad n<x\le2n.
$$
For example, $101$ at $x=10$ is retained from scale five through scale nine and disappears at ten. In fact [the full previous product is coprime to the new result](OPDoubleBandSeparate.lean#L19) whenever $k\ge2n$, so $\gcd(F_n,G_k)=1$. Every prime of $F_n$ is at most $(2n)^2+1$, and each prime of $G_k$ exceeds $k^2+1$. This separation precedes the classification of surviving norms.

The [unbounded equivalence](OPDoubleBandUnbounded.lean#L18) leaves one existence question. Does $G_n$ differ from one for arbitrarily large $n$? In one direction a prime norm at a sufficiently large input has even input $x$, so take $n=x/2$. In the other direction the recovered input exceeds $n$. The tests at different scales can be formed independently. The proof gives no rule forcing a successful scale beyond a successful one.

## Squarefree norms in one interval

For any prescribed number $H$ of marks the [selection](OPCleanWindow.lean) fixes a width $W$ before the lower bound $b$ or the positive repetition count $T$ is chosen. It finds $H$ distinct marks at inputs above $b$ in one interval of width $W$. Their cofactors are pairwise coprime and squarefree. Each occurs at $T$ distinct marks above the bound on the same scan. Only the first selection is required to fit in the interval.

### Removing all repeated prime factors

A hit on the stride $F$ has $(Fi)^2+1=pq$ with $1\le i\le k$ and $p>Fk$. We work with the hits whose cofactor satisfies $1\le q\le k$. Suppose a prime $c$ has $c^2\mid q$. It cannot divide $F$, since it would divide two consecutive rows. The [difference and sum comparisons](OPCleanThinSum.lean) show that two distinct hit indices in a block of width less than $c^2$ have sum divisible by $c^2$. Indeed, the difference of the two norms contains the product of the index difference and sum, after removing the two factors of $F$. The prime cannot divide both terms, since it misses two and the hit input. The difference is too small to carry the square. Three such indices would force two of them to have difference divisible by $c^2$, which is impossible. The [same index](OPCleanThin.lean) cannot contribute two different marks.

Write $c=j+1$ with $j>0$. A block of length $jc$ is shorter than the square. If this prime occurs, then $jc<c^2\le k$. The [next whole block](OPCleanCharge.lean) gives $k\le jcB\le2k$. At most two marks per block give $jc\,a\le4k$ for the number $a$ charged to this prime.

The [tail induction](OPCleanTail.lean) treats an arbitrary finite selection where each mark has some prime square in its cofactor with prime greater than $j$. Split the selection according to one witness per mark. For the $a$ assigned to $j+1$ use the block comparison. For the remaining $b'$ use the induction bound $c b'\le4k$. Then

$$
c\,j(a+b')\le 4k+j\,4k=c\,4k.
$$

Cancelling the positive $c$ gives $j(a+b')\le4k$. The induction ends once the cutoff reaches $k$ because $c^2\le k$. This comparison counts distinct marks even if a cofactor has several squared primes.

For the existing scan $k=Jh$ the [stride](OPCleanWindow.lean) covers every positive count through $4J$. No prime in that initial range can divide a cofactor. The tail therefore removes at most $h$ marks from more than $2h$. The [remaining marks](OPCleanFilter.lean) keep their cofactor and interval labels. The [repetition](OPCleanFan.lean) and [short interval](OPCleanPack.lean) selections now apply to those same marks.

### The remaining unit test

Since $p>x$ and $q\le x$, the mark misses its own cofactor. [Adjoining that prime](OPCleanTest.lean) preserves squarefreeness in both directions. Thus [the actual norms](OPCleanGather.lean) are squarefree beyond every bound. When $H\ge2$, the three-norm test still distinguishes the two cases. The proof supplies the family and the decision, leaving open whether we can force the unit case beyond every bound.

For example, $42^2+1=353\cdot5$ and $44^2+1=149\cdot13$. The cofactors recur at $22^2+1=97\cdot5$ and $34^2+1=89\cdot13$. All four marks exceed $44$. This [finite control](test_examples.py) checks proximity, repetition, squarefreeness and pairwise coprimality of the selected cofactors. It makes no claim about every interval or every stride.

## Two power bounds at one input

For [one positive count $C$](OPLogPower.lean) and every bound $b$ there is an even $x>b$ such that

$$x^2+1=pq\text{ is squarefree},\quad p>x\text{ is prime},\quad x^q\le2^{Cx},\quad x^x<2^{Cp}.$$

The exact test on that same input is $x^2+1$ prime if and only if $q=1$.

Here is where the powers enter. Fix the requested number of marks $H$. The [width and coefficient](OPLogWindow.lean) $W>0,C$ can be chosen before $b$ and the requested number of repetitions $T>b$. Put $R=WT$. The [family](OPLogPack.lean) has $H$ marks in one input interval of width $W$. Distinct marks have coprime cofactors. For each such cofactor there are $T$ distinct prime marks with that cofactor, possibly including the original mark. The repeats can be outside the interval. Each of these readings satisfies

$$b<x\le2^{CR},\qquad Rx<p,\qquad Rq\le x.$$

The [scan](OPLogScan.lean) keeps the endpoint of the preceding construction. At the chosen step $F$ and grid constant $g$, take $A=296F+g+1$, $s=R\,2^{AR}$ and $k=2s^2$. The [side comparison](OPLogSide.lean) gives $8RF\le s$ and $g(2^{32RF})^9<s$. This supplies the [factorial comparison](OPLogSupply.lean) on that scan. With $C=2F+2(A+1)$ the endpoint $Fk$ lies below or at $2^{CR}$. The [squarefree selection](OPLogBlock.lean) and [reading of each hit](OPLogMark.lean) retain this endpoint.

[Choose $T=b+1$](OPLogFar.lean) and specialize to one mark. At $b=1$, the inequality $1<x\le2^{CR}$ excludes $C=0$. At any $b$ we can now raise the same upper bound for $x$ to $q$ and $x$ respectively. The exponents satisfy $CRq\le Cx$ and $CRx<Cp$, as required.

For a finite check take $H=2$, $b=1$, $W=4$, $T=2$, $R=8$ and $C=1$. Both $164^2+1=2069\cdot13$ and $166^2+1=1621\cdot17$ meet the tests in $(162,166]$. The cofactors recur at $190$ and $140$. All four values are composite. This [example](test_examples.py) tests the conditions at one bound. It says nothing about whether another selection could contain a prime value.

## Many marks sharing a cofactor without small divisors

The [window theorem](OPRoughWindow.lean) chooses one positive $C$ first. Given any bound $b$, put $B=b+1$ and $Y=2^{4B}$. For **every** positive $T$ there are $T$ distinct prime marks $p$, a single positive squarefree cofactor $q$, and a single $R\ge T$. For each mark there is an even input $x$ with
$$
b<x\le 2^{CY^2 T},\qquad x^2+1=pq\text{ squarefree},\qquad p>Rx,\qquad Rq\le x.
$$
Every positive divisor of $q$ through $B$ is one. In particular [taking $T=Y$](OPRoughFar.lean) gives $q=1$ or $q>B$ for the entire family. Both $q$ and $R$ are chosen after $T$.

The [short common multiple](OPShortCover.lean) gives a positive $c\le Y$ divisible by every positive count through $B$. Include $c$ in the spacing before [selecting the marks](OPRoughScan.lean). A divisor of $q$ through $B$ would then divide both $x$ and $x^2+1$, so [the same cofactor](OPRoughBlock.lean) passes every exclusion. The spacing enters twice in the [upper bound](OPRoughPrice.lean), giving $Y^2$.

For $b=4$ and $T=3$ the following inputs satisfy the displayed conditions with $R=4$ and $q=13$.

| $x$ | $p$ | $x^2+1$ |
|---:|---:|---:|
| 60 | 277 | 3,601 |
| 720 | 39,877 | 518,401 |
| 840 | 54,277 | 705,601 |

The [finite controls](test_examples.py) also give sixteen marks sharing $q=5$ at $b=0$, where $T=Y=16$. These are examples of the local conclusions with $q>1$. They say nothing against a different choice with $q=1$. To obtain Landau's conclusion we still need a prime norm above each bound. A change of $b$ may change $q$, so the exclusion at every fixed size does not by itself force a single cofactor to be one.

## A shared smaller input above the bound

Write $N(x)=x^2+1$. Fix a recovered bound $b$ and independently a positive number of marks $T$. The [family theorem](OPFirstFamily.lean) applies the preceding construction at $b^2$, so every nonunit divisor of the common $q$ exceeds $b^2+1$. Each mark has $N(x)=pq$ with $x>b$ even, $R\ge T$, $Rx<p$ and $Rq\le x$.

If $q=1$, every marked norm is prime. Otherwise take the least prime $c\mid q$. The [smaller input](OPFirstBranch.lean) is the unique even $y<c$ with $c\mid N(y)$. It satisfies

$$
b<y<c,\qquad N(y)=ct,\qquad 1\le t\le y,\qquad \gcd(t,q)=1.
$$

Indeed $y\le b$ would give $c\le N(y)\le b^2+1$. Any prime common to $t$ and $q$ would have to be both at most $y$ and at least $c$. The old prime $p>x$ also misses $t$. Thus for **every** mark in the family [the same $y$ satisfies](OPFirstCommon.lean)

$$
Ry<x,\qquad \gcd(N(y),q)=\gcd(N(y),N(x))=c.
$$

The [comparison of the two norms](OPFirstLink.lean) uses the factor readings independently of the construction of the family. The new norm is prime exactly when $t=1$.

For $b=3$ the three marks in the table above meet the stronger exclusion. Here $c=q=13$ gives $y=8$ and $N(8)=65=13\cdot5$. The new factor $5$ misses all three old norms. At $x=30$ with $N(30)=53\cdot17$, the corresponding input $4$ gives $N(4)=17$. These [controls](test_examples.py) distinguish exact agreement on the common prime from primality of the whole norm. They also explain the role of the least prime. For $N(112)=193\cdot65$, choosing $13$ instead of $5$ gives a common divisor of $65$.

The original exclusion through $b^2+1$ belongs to $q$. It need not hold for $t$. With $b=3$ and $q=13$, the next factor $5$ takes us to $y=2$, below the bound. Repeating the descent therefore needs a further argument to produce a prime norm at an input above $b$.

## How far the first shared input transfers

Write $N(x)=x^2+1$. Mark an even input $x$ when some prime divisor of $N(x)$ exceeds $x$. Draw an [edge](OPShiftEdge.lean) $y\to x$ if $x$ is marked and $y<x$ is the first even input whose norm shares a prime with $N(x)$. We use **first** in the order of the inputs. The definition leaves the size of the shared prime and the primality of both norms open.

| Input $x$ | $N(x)$ | First earlier input |
|---:|---:|---:|
| $2$ | $5$ | none |
| $8$ | $5\cdot13$ | $2$ |
| $60$ | $13\cdot277$ | $8$ |
| $2710$ | $277\cdot26513$ | $60$ |
| $209394$ | $26513\cdot1653749$ | $2710$ |

The input $60$ has already lost the factor $5$. It still traces back to $2$. We can [extend any marked input](OPShiftPath.lean) by any recovered number of steps with every new input above any fixed bound.

### Existence with a prescribed first input

Start with a prime $p>y$ dividing $N(y)$, a bound $m$ and a positive even scale $R$. We can [choose a later input](OPShiftParent.lean) $x>m$ with $y\to x$ and

$$
N(x)=lq,\qquad l\text{ prime},\qquad Rx<l,\qquad Rq\le x,\qquad
p\mid q,\qquad \gcd(N(x),N(y))=p.
$$

Here $p$ is the least prime of $q$, and every prime of $q$ through $m$ equals $p$. The old [prescription](OPPrescribe.lean) gives an intermediate input $a>m+N(y)$ with the required first contact but **all** prime factors at most $a$. The new [shift](OPShiftLift.lean) keeps $N(a)\mid q$ and the same divisibility tests through $m+N(y)$ while introducing $l$. This covers every divisor of every earlier norm through $N(y)$, so no earlier contact has been introduced. Since $p\mid q$, these later norms are necessarily composite.

### A shifted scan at every sufficiently large length

Fix positive $a$, $F=2g>0$ and positive even $R$. Suppose either $N(a)^2\mid g$ or $\gcd(N(a),F)=1$. For **every** sufficiently large $k$ the [shifted scan](OPShiftPrime.lean) gives

$$
1\le j\le k,\quad x=a+Fj,\quad p\mid N(x),\quad
p\text{ prime},\quad p>R(a+F)k.
$$

The threshold may depend on $a,F,R$. Compare the product of the $k$ norms with the same [factorial](OPShiftLower.lean) and [missing divisors](OPShiftMiss.lean) as at offset zero. The product is at least $g^k(2k)!$. To test whether every prime factor is at most $n=R(a+F)k$, choose the [cover](OPShiftCover.lean) $Y$ for these prime powers. There is a divisor $A$ of $(2k)!$ coprime to every norm with $Y^2<A$.

* If $p\mid F$, the coprime case excludes it. In the other case [each term](OPShiftFixedTerm.lean) has its entire $p$ part dividing $g$. Preserving a single power may fail. For $a=2$ a stride of $10$ reaches $N(32)=1025$, divisible by $25$. A stride of $50$ fixes the exponent of five at one.
* If $p\nmid F$, write $x_i=a+Fi$. Choose $c$ maximizing the exponent of $p$ in $N(x_c)$, then $h$ maximizing it in $x_c+x_h$ for $0\le c,h\le k$. Subtracting the first pair of norms and then the two sums [bounds the prime part](OPShiftCharge.lean) at $j$ by divisibility into $|j-c|\,|j-h|$. Replace a zero distance by $Y$. For either center the product of the distances [divides](OPShiftBill.lean) $k!Y$.

Thus if every prime passed the cutoff, the whole product would divide $g^k(2k)!Y^2$. Since $A$ is coprime to the product and divides $(2k)!$, the product times $A$ would also divide that count, contradicting the lower bound. The [selected input](OPShiftSelect.lean) has $N(x)=pq$ and $Rq\le x$. It has prime norm precisely when $q=1$.

### Necessity and the remaining question

The [first contact](OPShiftUnique.lean) is unique by rows. Its earlier input $y$ is marked, and $N(y)\mid N(x)$ holds [exactly when](OPShiftEdge.lean) $N(y)$ is prime. The word *first* matters. At $252$ the norm is $5\cdot13\cdot977$. It contains all of $N(8)=65$, but the first contact is $2$.

Every marked input has a [finite chain](OPShiftOrigin.lean) from a prime norm. At a composite norm the Gaussian split supplies a prime at most the input. Its earlier hit gives a first contact. Descent on recovered counts terminates at a [prime norm](OPShiftRoot.lean). Both the starting row and the number of steps are [forced](OPShiftDepth.lean) even when the representatives and cutoffs vary.

[Landau's question](OPShiftLandau.lean) is therefore equivalent to the following. For every bound $b$, is there a marked input unreachable from **every** input through $b$ by chains of **any** recovered length, including zero? Extending one chain gives arbitrarily large endpoints. The starting row stays fixed.

## Prescribing the exact common divisor

Write $N(y)=y^2+1$. Choose an even $y$, any divisor $g$ of $r=N(y)$, a cutoff $m$ and a positive even scale $R$. The [construction](OPExactTransfer.lean#L22) produces an even $x>m,y$ with

$$
x\equiv y\pmod g,\qquad N(x)=pq\ \text{composite},\qquad
p\ \text{prime},\qquad Rx<p,\qquad Rq\le x,\qquad q=g\ell.
$$

Here $\ell>m$ has no prime divisor through $m$, and $\gcd(r,q)=\gcd(r,N(x))=g$. For every $i\le m$ the divisibility tests $i\mid q$ and $i\mid N(x)$ both agree with $i\mid g$. For $0<i\le m$ the two gcd readings agree with $\gcd(i,g)$. This includes the multiplicities.

Taking $g=1$ explains why extending the range of fixed tests has a limit. For **every** $m$ we can produce a composite norm that passes all the nonunit tests through $m$, even with the large prime factor above $Rx$. For example $64^2+1=17\cdot241$ passes through $10$ with $R=2$. The test range needed to force primality of a norm at $x$ can depend on $x$.

### Keeping repeated factors

Write $y=2h$ and $r=g(j+1)$. The [adjusted input](OPExactAdjust.lean) $z=(gj+2)h$ satisfies
$$
z\equiv y\pmod g,\qquad z^2+1\equiv g\pmod{g^2}.
$$
Indeed $z^2+1\equiv r+gjy^2\equiv r-gj\pmod{g^2}$. Matching $y$ modulo $g$ alone could keep too much. For $y=18$ and $g=5$, $68\equiv18\pmod5$ yet $\gcd(68^2+1,325)=25$.

Set $K=m+y+r$. [Match](OPExactFree.lean) $z$ modulo $g^2$ at an even $a>K$, making $a$ divisible by every prime through $K$ missing $g$. Then $N(a)=gt$ where $t$ is coprime to $g$ and has no prime divisor through $K$. In the [shifted construction](OPExactExtend.lean) use cutoff $gK$. Preserving the test at $gi$ lets us cancel $g$ and test $i$ on $\ell$. The factor $N(a)$ survives in $q$, so $t\mid\ell$ with $t>1$. The [divisibility and gcd comparisons](OPExactTests.lean) apply to both $g\ell$ and $g\ell p$ because $p>K$.

### Splitting one earlier norm between two later ones

Choose any two divisors $g,h$ of $r$. The [pair construction](OPExactPair.lean#L27) supplies $y<x<z$ with both [later inputs](OPExactLater.lean) beyond $m$ at the same scale $R$. Write $q,s$ for the respective cofactors. Both $q,N(x)$ have gcd $g$ with $r$ and both $s,N(z)$ have gcd $h$ with $r$. Furthermore

$$
\gcd(q,s)=\gcd(q,N(z))=\gcd(N(x),s)=\gcd(N(x),N(z))=\gcd(g,h).
$$

First use cutoff $m+r$ so the test at $h$ is included. Then use cutoff $N(x)$ for the second construction so both $q$ and $N(x)$ are included. In particular, no extra shared factor is needed. For $y=18$, $r=325=5\cdot65$, the choices $x=208$ and $z=928$ give $N(x)=509\cdot85$ and $N(z)=13249\cdot65$. All four cross comparisons return $5$.

**Existence for a composite.** For positive even $y$ with composite $r$, [take proper factors](OPExactSplit.lean#L33) $gh=r$. Then $r$ divides both $qs$ and $N(x)N(z)$, yet divides none of $q,s,N(x),N(z)$. The four common divisors above coincide and divide $r$. They need not be one.

**Necessity for a prime.** For prime $r$ dividing both products, one cofactor and one full norm must each contain $r$ by prime divisibility. The [joint test](OPExactLandau.lean#L20) requires those two conclusions for every ordered pair with the specified common divisor readings and both product divisibilities. By the preceding construction [this is equivalent](OPExactLandau.lean#L30) to primality at $y$ for each fixed $m,R$.

The [unbounded statement](OPExactLandau.lean#L51) still requires $y$ beyond each bound passing the test for all qualifying pairs. Even choosing $m,R$ after $y$ does not weaken this requirement. We have no construction of such unbounded $y$.

## How far four first contacts must go

Write $N(y)=y^2+1$. On an [edge](OPShiftEdge.lean) from $y$ to $x$, $y$ is the **first earlier** even input whose norm shares a prime with $N(x)$. The later even input $x$ has a prime mark $P>x$ dividing its norm. The [earlier comparison](#how-far-the-first-shared-input-transfers) gives a shared prime $p>y$.

Suppose $x\le3y$. Both inputs are positive. The odd prime $p$ divides $x-y$ or $x+y$. Both readings are even, the difference is below $2p$ and the sum is below $4p$. Hence [the sum is $2p$](OPCloseSum.lean). The [cofactor of $P$](OPCloseFactor.lean) is an odd multiple of $p$ at most $x<3p$, so $N(x)=pP$.

Put $r=p-y$. Then $x=p+r$ and $r^2+1=pk$ for a count $k$. [Reading the same product again](OPCloseStep.lean) with $P=x+s$ gives

$$s=r+k,\qquad s^2+1=Pk.$$

At a shared endpoint of two such edges the mark above the input is unique. Thus [the same $k$ persists](OPCloseNext.lean). Neither mark can equal five. The only positive even root below five is two, and [its reflection](OPCloseFive.lean) through five is eight, already beyond three times two.

Four short edges would give five successive gaps and marks. [Compare modulo five](OPCloseBlock.lean). If $5\nmid k$, the gaps traverse all five residues and one has square congruent to $-1$. Its mark must be divisible by five. If $5\mid k$, the gaps have the same nonzero residue and the marks advance by twice that residue. Again a mark must be divisible by five.

Consequently [four edges](OPCloseFour.lean) from $y$ to $x$ force $x>3y$. A [path of length $4m$](OPClosePath.lean) gives $3^my\le x$, strictly for $m>0$. Three short edges really occur, at $382,516,670,844$ with marks $449,593,757,941$ and $k=10$. Growth along a path leaves open how many starting rows are needed.

## The first later input

Keep a positive even input $y$ fixed. Let $x$ be the first even input **after** $y$ whose norm shares a prime with $N(y)$. These are different orders of comparison. For example, $30$ is the first earlier input for $76$ via $53$, but the first later input for $30$ is $38$ via $17$.

1. **Existence and uniqueness.** Translating $y$ by $2N(y)$ gives a hit. The [ordered scan](OPAheadFirst.lean) supplies the first one. [Any two first hits](OPAheadNext.lean) agree by rows. Neither step requires the norm to be prime.
2. **Composite norm.** [Split](OPAheadSplit.lean) $N(y)=qp$ with $q\le y$ prime and $p>y$. If $2q\le y$, take $y+2q$. Otherwise put $y=2h$. [At least one](OPAheadCompare.lean) of $2q,p$ is at most $3h$. Both exceed $y$, so [reflecting](OPAheadReflect.lean) $y$ through the smaller gives an even hit in $(y,2y]$. A prime dividing that midpoint and $N(y)$ still divides the new norm. The [constructed hit](OPAheadWitness.lean) bounds the first one.
3. **Prime norm.** Any shared prime must be $N(y)$ itself. The first even reflection gives [the exact answer](OPAheadPrime.lean) $x=2N(y)-y>2y$.

Thus $N(y)$ is prime exactly when $x>2y$. The [unbounded equivalence](OPAheadLandau.lean) also handles the exceptional odd input one. It remains to produce such a gap beyond every input bound.

### A long delay can still come from a composite norm

For any prescribed counts $b,m,R$ there is an even $y>b$ with **composite** norm whose first later hit $x=y+k$ satisfies

$$m<k,\qquad Rk\le2y.$$

The [transfer at zero](OPAheadFar.lean) gives $N(y)=pq$ with $p>Ry$, $q>1$ and all prime divisors above $m^2+4$. A [shared prime](OPAheadGap.lean) divides $k$ or $x+y$. In the second case $k\equiv-2y$ modulo that prime, so it divides $k^2+4$. In either case it is at most $k^2+4$. Hence $k>m$. Translating by $2q$ gives another hit, so $k\le2q$. The [product comparison](OPAheadUpper.lean) gives $Rq\le y$ and therefore $Rk\le2y$.

Both bounds hold for [one first hit](OPAheadDelay.lean). For instance, $y=7400$ gives $N(y)=73\cdot750137$ and $k=92$, so $8<k$ while $100k\le2y$. This separates an arbitrarily large additive delay from the required delay $k>y$.

## One auxiliary norm and its input

For each selected prime $p$ read an even $x<p$ with $p\mid x^2+1$. The divisors of $x^2+1$ through $x$ are [exactly the divisors of $q$](OPTrioBelow.lean). This lets us ask a question using just the marks and the original norms.

Let $V$ be the product of the marks. Is there [one input](OPSoloRow.lean) $y<V$ working at every mark as follows?

- Among the divisors through $x$, those dividing $y^2+1$ are exactly the divisors of the least prime in the original list.
- Those dividing $y$ are exactly the divisors of some count $t$.

For squarefree, pairwise coprime cofactors the [answer](OPSoloMarks.lean) is yes exactly when **every cofactor exceeds one**. A unit cofactor leaves no prime in its list. Conversely, for each nonunit $q$, let $c$ be its least prime and write $q=ct$. The [two local requirements](OPSoloLocal.lean) $y\equiv x\pmod c$ and $y\equiv0\pmod t$ agree because $c$ and $t$ are coprime. Any common divisor of $y$ and $y^2+1$ divides one. Thus

$$\gcd(y^2+1,q)=c,\qquad \gcd(y,q)=t.$$

The [induction over marks](OPSoloSelect.lean) combines these requirements modulo the product of the cofactors, at most $V$. A representative below that product works for every mark. The cofactor at a given mark is independent of the input representative by the earlier uniqueness result. The [same family](OPSoloMarks.lean) retains the power comparisons and its repeated marks.

For example, take $138^2+1=293\cdot65$ and $104^2+1=373\cdot29$. At $y=273$, the first norm gives $(c,t)=(5,13)$ and the second gives $(29,1)$. The input and its norm read both parts of each cofactor simultaneously. In the preceding four-value example $y=21$ works for both marked cofactors.

[Two independent implications](OPSoloLandau.lean) identify unbounded prime values with being able to choose a family of any positive size past each bound using even inputs and primes larger than their inputs, with squarefree pairwise coprime cofactors and **no** successful $y$. The forward implication selects prime values directly. The converse uses size one. The family existence proof supplies no guarantee that the simultaneous input is absent.

## What remains open

**Odd perfection.** The [single factor of two](DIVISOR-CHAINS.md#exactly-one-factor-of-two) forces a unique exceptional prime $p$ and $n=p^k y^2$ with $p\equiv k\equiv1\pmod4$. The [two complementary equations](DIVISOR-CHAINS.md#the-same-multiplier-in-both-equations) must hold for one [composite multiplier of at least twenty-six](DIVISOR-CHAINS.md#why-the-multiplier-exceeds-twenty-five). [Removing a group of powers](DIVISOR-CHAINS.md#removing-a-group-of-prime-powers) constrains the complementary sum. The [multiplicities at three](DIVISOR-CHAINS.md#a-prime-fourth-power) force a prime fourth power to divide the endpoint. The [strict cubic comparison](DIVISOR-CHAINS.md#four-times-every-prime-cube) gives $4p^3<n$ even for the exceptional prime when it occurs only once. For larger candidates the [uniform bound](DIVISOR-CHAINS.md#a-stronger-bound-for-every-prime-divisor) gives $6p^3<n$ above a single threshold. It leaves larger ratios and the range below the threshold unresolved. The [test on a smaller count](DIVISOR-CHAINS.md#a-test-using-only-the-smaller-scan) gives necessary and sufficient conditions using its own divisor sum. Does any positive odd $m$ pass?

**Landau.** We can choose $H$ marks in [one interval of fixed width](#one-width-for-every-lower-bound) for which [fewer than $H$ nonunit divisors](#what-nonzero-rows-force-together) always miss a cofactor. Extending this to $H$ divisors would force a unit return. For a family with pairwise coprime cofactors and $H$ at least two, a unit occurs exactly when there are two different marks whose [hit indices](#divisibility-tests-the-whole-return) are comparable by divisibility. Before choosing the marks, we can [exclude a further list](#excluding-prime-divisors-in-two-stages) using the two possible hits per block. Such a prime must also divide [all pair and triple distance readings](#what-is-fixed-by-the-gaps-alone) of one group. The [minimum comparison](OPContactWindow.lean) shows exactly what is left to exclude. For $T\ge3$ and $H\ge2$, can we force every [even input below $L^H$ with no new prime](#counting-simultaneous-roots-below-the-minimum) to miss one group, for some selection above each bound? The [three-norm test](#recovering-each-least-prime-with-three-norms) asks instead whether one can force the absence of a triple. The [uniform scan](#every-sufficiently-long-scan) gives $Rq\le x$ with $R$ fixed before the threshold. The [repeated cofactor](#many-first-marks-with-one-cofactor) can still exceed one. In the [block construction](#three-indices-in-one-block) a selected mark has many neighbors, but their cofactors may differ. Every prime value from an even positive input belongs to the [unrestricted family](#a-prime-above-the-input) with $q=1$. The [two-step test](#testing-primality-with-two-steps) asks for arbitrarily late points where no divisor admits two steps. Equivalently, we need unbounded even inputs whose norms are coprime to every earlier even norm. The [longer interval test](#a-longer-interval-with-one-square-test) decides each candidate there. The [two cutoffs](#how-much-of-each-test-suffices) allow a shorter return interval. The [fixed cutoffs](#fixed-lists-can-fail-together) can miss composites arbitrarily far out. We still need passing inputs above every bound with both tests covering those inputs. Equivalently we need arbitrarily large primes passing the [lower root test](#a-single-lower-root) or its [whole interval version](#a-test-over-the-whole-interval). In the [residue comparison](#when-one-residue-forces-a-prime-norm), can we construct a divisor $D$ of $x$ with $D^3>x^2$ and a prime of the norm in class one modulo $D$ at unbounded inputs? The [interval construction](#producing-the-interval-above-every-bound) gives another sufficient route if a prime divisor in class one occurs at unbounded inputs there. The [power construction](#why-the-power-construction-misses-the-interval) misses the interval at its guaranteed modulus once the exponent reaches eight. The [prime divisor bound](DIVISOR-CHAINS.md#a-bound-on-every-prime-divisor) shows that the whole family [excludes perfection](OPPrimeLimit.lean#L75). Its norm is odd and has a prime $p$ exceeding its cofactor. This exclusion holds for both prime and composite values.

The [prescription theorem](#prescribing-the-first-new-divisor) obtains a new least divisor whenever the proposed immediate image admits a root. Can a weaker requirement on the smaller images produce an immediate step from the unit to the whole norm above every bound? In the additive version, can we construct arbitrarily large even totals outside all of the generated positive triples? Can we produce a [new shift](#a-single-shift-and-its-direction) covering the larger input itself?

For the [first later input](#the-first-later-input), the missing implication concerns the gap on the same input. For every bound $b$, can we find even $y>b$ for which every even $t$ in $(y,2y]$ has $N(t)$ coprime to $N(y)$? The [additive delay](#a-long-delay-can-still-come-from-a-composite-norm) allows an arbitrarily long initial interval of coprime norms while the first hit still lies inside $(y,2y]$.

## Reading the two questions in ordinary integers

This is a separate mathematical interpretation of the predicates. The Lean proof above never takes a map to ordinary integers as input.

In a realization with the usual full interpretation of predicates, label the zero row by $0$ and the result of $k$ successive unit steps by $k$. Successor exists and respects equality of rows by `rc_successor`. It reflects equality by `rc_injective`, and a successor misses zero by `roc_live`. Cancelling a common number of steps therefore shows that different labels give different rows. The predicate “reachable by finitely many steps from a zero representative” satisfies the initial and step clauses of `rc_count`. Applying that definition proves coverage. Conversely, each such step preserves membership. This labels rows, even when several names have the same row.

The zero and step equations for addition give the ordinary sum of the labels by induction on the second input. Applying distributivity and the unit and zero product laws to the same induction gives the ordinary product. Thus a [strict gap](../RHDescent.lean#L17) is exactly a positive difference. The [factor tests](../number-theory/CountDivisibility.lean#L18) range over every nonnegative integer quotient or factor pair. They express ordinary divisibility and primality.

- The [scan](../number-theory/CountDivisorRead.lean#L18) visits each label from $1$ to $n$ once. Induction on the visits identifies the two totals with $\tau(n)$ and $\sigma(n)$. As the last hit contributes $n$, the test $\sigma(n)=2n$ means precisely that the proper positive divisors sum to $n$. Failure of division by two imposes oddness. The unit and successor steps of the recovered power relation give the labels $1$ and $p^{k+1}=p^k p$. Thus the new witness is an ordinary prime with $p^4\mid n$. The common divisor universal property identifies $v$ with the ordinary gcd. The product $av=u$ then fixes the exact quotient. The gap exists precisely when $\sigma(m)\le 2m$ and has label $2m-\sigma(m)$. For any prime power $Q$ dividing $n$, the strict gap from $Q^2$ to $n$ means $Q<\sqrt n$. For positive exponent the gap from $5Q^2$ to the scan total $2n$ means $Q<\sqrt{2n/5}$. The [full reading](OPFifthLimit.lean) gives $26Q^2<26Q\,\sigma(Q)\le2n$, so $Q<\sqrt{2n/26}$. For a full power $Q=p^k>1$ set $m=n/Q$. The [factorization](OPSpanComposite.lean) labels $v=\gcd(2m,\sigma(m))=qr>9$ with $q$ prime and $r$ a positive integer different from one. Thus $v$ is composite. The [multiplier bound](OPFifthExclude.lean) gives $v\ge26$. If $v$ is odd and $5\mid k+1$, the [fivefold comparison](OPFifthObstruction.lean) gives an ordinary prime divisor of $v$ in class one modulo five. If $v=3F$ is odd and $3\nmid F$, the [additional prime](OPQuinObstruction.lean) has ordinary label $r\mid F$ with $r\equiv1\pmod3$. For each prime divisor the sixth power scan reads $1+3+9+27+81+243+729=1093$. Its predecessor is twice $546$. The comparison therefore means $546p^3<1093n$, including for the prime of odd multiplicity. The cycle reads the ordinary sums on $A$ and $C$ and compares their product with $n/p$. Its exclusion gives $p^3<2n$. The [later exclusions](OPQuadCube.lean) give $4p^3<n$ in the same labels. In the [threshold theorem](OPCapBeyond.lean) the order of the quantifiers gives a single ordinary integer $N(K)$ for all integers $n>N(K)$ and all prime powers dividing them, conditional on odd perfection. Along any unbounded increasing sequence of odd perfect integers the largest such power divided by $\sqrt n$ would tend to zero.
- The [complete row product](OPTailRows.lean) visits each prime label dividing the input once. Thus the [bound on every subfamily](OPTailFew.lean) is equivalent to having at most $k$ distinct prime factors. For the converse take the complete family. The threshold at each $k$ transfers to the same statement for ordinary positive integers.
- In the [large prime divisor condition](OPOrbitFar.lean), the label of the predecessor is exactly the prime label minus one. A prime length dividing the predecessor therefore gives an ordinary prime divisor of that integer. The threshold is chosen before the candidate and its prime divisor.
- The [shared smaller input](OPFirstFamily.lean) is unique among even labels below the least prime of the cofactor. The two greatest common divisors use all positive common divisors in the recovered order. A prime label for the smaller norm still requires a unit cofactor.
- The [two lengths](OPOrbitTail.lean) are the numbers of terms in the two ordinary geometric sums. For every $h>0$ the threshold is fixed before choosing $n,p$ or any second power. Thus $hx\le k$ holds with the same $k$ for all specified powers.
- Under the count labels, [a chain](OPShiftPath.lean) is a finite sequence of inputs with the stated first contacts. Induction on the number of steps gives a recovered chain for each such sequence. In reverse, the [last step](OPShiftPath.lean) exposes the preceding sequence until the length label is zero. [Uniqueness](OPShiftDepth.lean) compares the starting labels and the lengths. Arbitrarily many steps from one fixed start only give one starting prime.
- For the [prime power separation](OPMixedSeparation.lean) a power label comes from the count iteration. Cancelling the two distinct prime bases puts every remaining power in the complement. The [gap](OPCubicFar.lean) is a positive count with label $up^3-2n$. The bound on its multiple uses $H$ chosen before the threshold.
- For a [pair of later inputs](OPExactPair.lean), the scaled common divisor property gives the greatest common divisor on the labels by taking scale one. Conversely, for a positive ordinary gcd, multiplying both inputs by a nonnegative integer scales the gcd by that integer, giving the required property for every scale, including zero. Products, order and divisibility are recovered independently of the [joint test](OPExactLandau.lean). The test quantifies over every eligible pair of labels, with no requirement that the inputs be consecutive.
- In the [stronger uniform bound](OPRaiseUniform.lean) the label of $3\cdot3+2+2$ is thirteen. The proof compares sums, including the extra $p^3$ on the right. Subtraction is only a way to display that comparison on ordinary integer labels.
- In a [first later hit](OPAheadNext.lean), a prime label divides both norm labels and every intervening even label has coprime norm. Conversely each ordinary hit and the intervening labels lift to count rows, giving both the witness and its minimality. This uses the independent prime, divisor and order comparisons. It does not assume that arbitrarily late first hits occur beyond the double.
- The labels of $x$, its square and the next row are $k$, $k^2$ and $k^2+1$. The same labeling applies to every bound. Having a successful input above each bound is equivalent to infinitely many distinct prime values, since $k^2+1$ increases strictly for nonnegative $k$. The extra test asks if any nonnegative integer has square $2k$. The earlier tests ask whether each pair of norm labels has only the unit as a common positive divisor. In the two tests the offset equation compares $y^2+1$ with $t(2x+t)$. A [turn modulo a positive count](../number-theory/CountRoot.lean#L19) asks for some nonnegative $y$ with $b\mid y^2+1$. This is exactly a root of $-1$ modulo $b$, since each residue class has a nonnegative representative. For $b=p^2$ the condition $2z<b$ selects the lower representative. Division by $p+2$ uses its actual label, so changing the representative can change the answer. In the index test, the product and sum clauses give the label $(py+2)h$. Equal remainders are ordinary congruence modulo $p$. The multiplicity tally counts occurrences of a prime in the factorization, so doubling the tally doubles the ordinary exponent. The cubic comparison reads $D^3>x^2$ in the same labels. A double step followed by a different step contributes the divisor $p^2q$ in every order. The interval uses the same quotient $t=x/D$ at both ends. Class equality on a chain compares ordinary divisors modulo that same $D$. The [power comparisons](OPLogPower.lean) read $q\log_2 x\le Cx$ and $x\log_2 x<Cp$ by monotonicity of the ordinary logarithm. The internal statement uses only powers. The [single auxiliary input](OPSoloLandau.lean) asks about ordinary divisors of $x^2+1$ at most $x$. Its bound is the product of the distinct prime labels.
- The label of each generator identifies its multiples image with the ordinary multiples. Thus $a\prec b$ for positive $a,b$ means $a\mid b$ and $b/a$ is prime. The [transferred step](#what-transfers-beyond-every-bound) has quotient $P$ and the step from the unit has quotient $PT$.
- The product scan starts at one and multiplies by the norm of $Aj+B$ at step $j$. Its label is therefore the ordinary product. The gcd comparison takes the predecessor of $W_m$ and this same product. In the doubled interval $A=2$, $B=0$ and $m=n^2+1$. Its nonunit test asks only whether that gcd differs from one.
- For the [common shift](#one-shift-for-all-first-marks) take $A=2+tz$ and $B=0$. The remainder rows identify $z$ modulo $p^2$ by ordinary quotient and remainder. When $p>2k$, the cofactor is the unique hit in the labels $0,\ldots,p-1$. Thus the value of the test at one is independent of the chosen representative of $z$.
- In the [fixed-width result](#one-width-for-every-lower-bound), each step of the row product removes one entire comparison row. The count $H$ therefore measures distinct prime labels. The sum $A+W=C$ fixes the interval length. The selected labels $x$ are distinct because at most one prime larger than a given positive even input divides its norm. The cofactor equations use those same inputs. The other occurrences of a given cofactor need only lie above $b$. Nothing requires their labels to fit in that interval. In the [repetition theorem](OPChorusWindow.lean), the same induction reads $T$ distinct primes at the common cofactor. The label of a hit is the integer $t$ for which the shifted product $V_t$ contains the prime square. The relation between hits means ordinary divisibility of the two indices. In the [first list](OPSiftBudget.lean), removing a row removes all its representatives. Reading the recursion in ordinary labels adds $2B_c$ per removed prime and leaves a nonnegative unused allowance at the empty list. Conversely these charges and any unused allowance reconstruct the recursion by adjoining one row at a time. The second list counts distinct prime labels by the same row product as the marks.
- The [distance tests](#recovering-the-cofactor-from-distances) use two successive equal summands, giving the ordinary positive half-difference of two even inputs. The greatest common divisor compares the labeled products with the last norm. In particular, it recovers the whole integer quotient, including repeated prime factors.
- In the [minimum comparison](OPContactMinimum.lean) positive rows have ordinary labels $1,2,\ldots$. Sharing a prime is equivalent to an ordinary gcd greater than one. The least such label is an order minimum, and each row of its product contributes a different prime. A unit cofactor means $x^2+1=p$ at the selected input. For the converse at that input, primality forces $q=1$ because $p$ is a nonunit factor.
- Each [root row](OPForkPrime.lean) has a unique label $0\le x<M$ with $x^2\equiv-1\pmod M$. Conversely each such integer supplies a root row by recovery of the quotient. The product counts distinct rows, so the two totals count all residues and the subset with even representatives in this range. The [history test](OPForkHistory.lean) means every prime of $x^2+1$ divides some $y^2+1$ with $y$ even and $0\le y<x$. The earlier-prime equivalence and the first-row test give the converse.
- The [three-norm measurement](OPTrioBelow.lean) compares ordinary divisors of four integers with the label of the original input. A prime $r$ has divisors $1,r$, so the test says that the common divisors through that input are precisely those two. Conversely, if the labels have exactly those two divisors with $r$ prime, each representative passes by recovery. The search uses three distinct nonnegative integers below the product of the original marks. No primality assertion concerns the auxiliary inputs themselves.
- The [five-exponent test](OPFiveSixth.lean) uses the count of copies of five in the product, so its label is the ordinary exponent. The two tally equalities identify the same exponent in $v$ and $m$. The sixth power has label $15625$ and a class-one prime has ordinary remainder one on division by five.
- A [source](OPShareSource.lean) labels a full prime power of the complement because the tally is its exact multiplicity. The equation for its reading becomes $\sigma(q^j)=gp^x$. The successor of $k$ labels $k+1$, giving the ordinary square $(v(k+1))^2$.
- The [squarefree predicate](OPCleanTest.lean) excludes every prime square by the recovered multiplication and division tests. Conversely, a repeated prime in the integer factorization gives a square divisor, whose labels supply a witness against the predicate. This argument is independent of the three-norm test.
- Each additive step reads as one row of the [table](#generating-the-obstructions-by-addition). Closure under these steps and exchange is equivalent to finite generation. Indeed, the set reachable by finite paths contains the seeds and is closed, and induction along any finite path gives membership in every closed predicate containing the seeds. Thus a hit means that a positive triple along such a path sums to the specified input.
- At any turn the Gaussian coordinates label $a+bi$ with $a,b$ integral. Conjugation changes the sign of $b$, and the norm reads $a^2+b^2$. Norm one gives the four units. The common generator of $U=a+bi$ and $z=x+i$ also generates the common divisors of $a-bx$ and $z$, by subtraction of $bz$. By the [scalar comparison](OPDivisors.lean#L69), its norm divides $|a-bx|$ as well as $N$. Conversely any common count divisor lifts to a [Gaussian divisor](OPDivisors.lean#L94) of $z$ that also divides $a-bx$, hence divides the common generator. This identifies the norm with $\gcd(N,a-bx)$. The other face gives $\gcd(N,a+bx)$. Each class of norm $x^2+1$ has a unique representative with both coordinates positive, since $x^2<x^2+1<(x+1)^2$ excludes the axes.

These interpretations identify the questions independently. Neither supplies the missing existence or impossibility proof.

## Input and checks

The [public theorem](OPReturn.lean#L4191) uses the three original clauses of [polar_select](../polarization/RHPolarSelection.lean#L46) at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. It constructs the unit, origin and solution, then proves the [count laws](OPReturn.lean#L17) and the [motion tests on the selected tables](OPReturn.lean#L3442) before recording them. A turn exists and the comparison works at every turn. The [closed witness](OPReturn.lean#L4214) starts with the old field example. It recovers the input first on that table and again on the [table with repeated names](#two-names-for-one-row). The field example uses native naturals. It supplies no hypothesis to the general argument.

The count proofs start at [CountReturn](../number-theory/CountReturn.lean). The path comparison uses the existing [residual proofs](../residual/RHResidualCover.lean), [diamond](../RHDiamond.lean) and [triple readings](../RHTripleReading.lean). The checker pins these local sources and rebuilds both residual modules. It rejects any dependency on the distinct-axis hypothesis in the general proof. The general proof inherits 82 host declarations, 14 project primitives and 13 extra recursors. These include binding, quantification over predicates, logic, equality, case analysis and reduction as recorded in the [count dependency audit](../number-theory/FOUNDATIONS.md). No elimination of these host rules is claimed.

The [checker](check_op.py) pins the number-theory summary, checks supplier source fingerprints, compares shared declarations and theorem recordings, tests the original input, runs a separate general replay without the field example and rejects a corrupted public proof. [Negative controls](test_op.py) exercise the import boundary, changed premises, dependencies, independence of the divisor and interval arguments and closed recovery. The image controls reject dependence on the prime predicate or the earlier sieve and check that the paired motion occurs in the proof. The gap controls check that the generating rules use no count product, divisibility or prime predicate. They also separate the interval construction from the composite family and the unbounded equivalence. The cycle controls check the two proof directions independently. The class controls keep the two-face test independent of primality and check the separate existence and uniqueness proofs. The full-power controls trace the second exact contribution through the square comparison and the strict weight bound. The scan controls separate construction, simultaneous correction and length divisibility. The transfer controls separate the two directions of the image criterion, the quadratic bound and the composite construction. The product and power construction and the reverse implication are checked independently of the prime predicate. The new controls separate the length argument from the cycle, construction of the common count from its readings, and the composite intervals from the final endpoint. The orbit controls separate the two independent size bounds and the application to the cycle. The interval controls reject dependence on primality during construction and separate recovery from retention. The first encounter controls check the two predicates before identification and separate the unbounded supply, the counterexamples and the equivalence. The prime-power checks separate the comparison of scans from the selection of the first mark and agreement. The carry checks exclude the older quarter argument and the requirement of two exact contributions from the [stronger cycle exclusion](DIVISOR-CHAINS.md#three-exact-carries-exclude-the-cycle-for-either-parity). The removal checks separate the product of the selected returns from the selection of a fresh mark. The threefold cycle must close independently of the earlier cycle proof. [Finite examples](test_examples.py) are independent of Lean.

The motion checks reject a change of table, a change of motion between tests, and a change of omitted row image. They keep the test at a fixed input independent of primality and check that the strict example is independent of the Landau equivalence. The order comparison must use the actual diamond. The factorial controls separate the construction of a divisor absent from the column from the scan on which it has an effect. The bound on twice the cube must reach the fivefold case independently of the earlier cube bound. The new controls trace the original existence and nonzero readings into the same motion and check that the prescribed step precedes the face tests. They also separate the two cases in the exclusion of the fivefold return. The sevenfold checks require both possible lengths. The distance checks separate the exclusion of primes from the inclusion of composite powers and test the two grids independently of the unbounded equivalence. The [common shift controls](test_op.py) separate the product identity, the fixed-index proof and the construction of the shift. They check that the supply of actual marks is independent of the Landau equivalence. The prime cube checks trace the two mixed squares separately from the elevenfold case. The new controls separate the source of repeated marks from the three-index obstruction and from the Landau equivalence. They separate the exact gap at seven from both growth and length, and require the square argument at six and seven. The checks for odd prime multipliers separate the return length from the growth comparison. The checks for nine track both square donors and the return length separately. The avoidance checks separate the choice of marks, the three-index restriction, the two face tests and the equivalence with Landau.

The [prime length controls](test_op.py) trace the grid bound through both returns, separate the label count from the cubic hypothesis, and check that the residue gap uses the same scan. At $r=3$ the second base is one, so different positions can coincide. The [numerical controls](test_examples.py) also change the half reading from $1$ to $-1$ modulo $r$, which can destroy the gap divisibility. On the unit column the common input and greatest common divisor proofs are checked separately from the existence of a family. The tests change the cofactor, weaken $Ry<x$ and substitute the wrong common divisor in the public statement.

The [shifted scan controls](test_op.py) separate primes in the stride from the two distance products. They also separate extension of a chain from recovery and uniqueness of its start. The comparison of the two lengths uses the full power on the half reading. The tests change the exponent bound and reverse the strict inequality in the public statement. The [examples](test_examples.py) exhibit loss of divisibility when the modulus is weakened and a later contact that contains an entire composite norm.

The [multiplier controls](test_op.py) require the two half-length bounds in the same proof and separate the exclusion of primes from the lower bound of ten. The width checks require both steps of the selection proof, the gap product and the original block indices. They reject replacing the cofactor in the interval with the unit or changing the number of allowed rows from fewer than $H$ to at most $H$.

The controls for ten require both locations of the factor five. The comparison at fourteen separately needs the exclusion of prime multipliers and the parity of the half. The shift controls keep the choice of the width independent of the repetition count. They check the square of the product and each single square on the same scan. They reject reversing the divisibility on just one face.

The controls for fourteen trace the same residual square through the exponent calculation and the growth comparison. They distinguish keeping the whole sum from keeping two terms or only the square. The controls for one factor of three trace both ways of finding a prime in the required class. They check that no special property of five is used in the general theorem. The two-stage tests alter the width, the cofactor row, the number of places allowed and the residual prime. The examples exercise the role of primality and both width endpoints.

The controls for eighteen trace the two exceptional powers and the return length separately from the growth contradiction. The distance controls reject including the cofactor, primality or gcd in the input selection. They separate pair and triple existence from measurement and the two measurement proofs from one another.

The controls for twenty-one and twenty-two check that neither exclusion uses the other. They trace both through the stronger bound. Further controls separate the distance comparisons from the proof of the minimum. They reject a changed upper endpoint, a missing coprimality conclusion or a strict lower bound without the extra row.

The controls for twenty-five check that the square multiplier and the two nonsquare factors give independent arguments before the exclusion combines them. The root controls separate counting, reflection and first encounters. They reject changing the number of roots, omitting one projection, or testing the input in place of its norm. The [examples](test_examples.py) include the square at $x=3$, a shared five on either sign, and a product with no new prime even at its least even root.

The controls for multiples of five separate the prime supplied by the first reading, equality of multiplicities and the two shorter readings at five. The three-norm controls keep the cofactor and its least prime out of the measurement. They require independent proofs of the bound on extra primes and the exclusion of repeated copies. The selection and both directions of the [unbounded equivalence](OPTrioLandau.lean) have separate dependency checks.

The [multiplier and first contact examples](test_examples.py) check that both lengths can supply eleven locally, that thirteen can occur as an entire sum and that three short edges can coexist. They distinguish the first earlier input from the first later one and exercise all three constructions for a composite norm. The delay controls check the two inequalities on the same input.

The prime power controls separate the common divisor estimate from the signed expansion at a full power. They check that the geometric gap, product identity and odd upper bound can be obtained separately before applying the cubic restriction. The norm controls separate adjusting a residue, removing small factors and obtaining a large prime. They reject a dependence of the splitting construction on the joint test. The examples include a common divisor smaller than the full power, a unit reading at a composite norm and a split whose two factors share a prime.

One worker rebuilt all 1,454 sources under the shared memory guard. The guard stopped 7 replay attempts after object writes. The preceding build had 1 such stop. The checker discarded those outputs and rebuilt each source under the same guard. The replay log records each retry.

The [fresh guarded replay](../verification/odd-perfect-landau/replay.txt) checked the three public input domains and rejected a corrupted proof. The separate general run checked 5,778 declarations with 5,029 theorems. Including the model, the empty-kernel run checked 9,036 declarations with 7,474 theorems. Peak child memory was 1,336.3 MiB under the 9,536 MiB guard. The [inventory](../verification/odd-perfect-landau/summary.json) covers all 2,041 package theorems and 126 definitions. The [kernel record](../verification/odd-perfect-landau/kernel.json.gz) lists direct dependencies. All 109 controls, 290 independent examples and 20 path tests passed.

The datum lock and its seven controls also passed. The number theory branch has no thermodynamics imports.

Run from the RH copy with the prepared compiler and proof archive.

```sh
python3 -B number-theory/check_counts.py --inventory
python3 -B number-theory/test_counts.py
python3 -B odd-perfect-landau/check_op.py --build
python3 -B odd-perfect-landau/check_op.py --replay
python3 -B odd-perfect-landau/check_op.py --inventory
python3 -B odd-perfect-landau/test_op.py
python3 -B odd-perfect-landau/test_examples.py
python3 -B odd-perfect-landau/test_paths.py
```
