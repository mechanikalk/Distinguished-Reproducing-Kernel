# Odd perfect numbers and Landau’s fourth problem

[Research list](../RESEARCH-TOPICS.md) · [Count supplier](../number-theory/README.md) · [Public result](OPReturn.lean#L1722) · [Witness](OPReturn.lean#L1742)

There are two questions about the counts recovered by stepping from zero with the selected unit.

- Can a positive count $n$ which is not divisible by the doubled unit have $\sigma(n)=n+n$?
- For every count $m$, can one construct a larger count $x$ for which $x^2+1$ is prime?

Both questions remain open in this development. The statements below use equality of comparison rows. The letters and ordinary integer formulas explain the observations in familiar coordinates. No ordinary integer operations enter the general proof.

Odd perfection requires [four distinct prime divisors](DIVISOR-CHAINS.md#four-distinct-primes) and [a prime fourth power dividing the endpoint](DIVISOR-CHAINS.md#a-prime-fourth-power). After removing one full odd prime power, the [remaining divisor sum](DIVISOR-CHAINS.md#recovering-a-missing-full-power) determines the only possible completion. The common multiplier [exceeds five](DIVISOR-CHAINS.md#why-five-is-impossible), which forces $3Q^2<n$ for [every dividing prime power](OPTripleLimit.lean#L17) $Q>1$. The [cycle of two smaller scans](DIVISOR-CHAINS.md#when-a-prime-cube-reaches-the-divisor-sum) would require two distinct primes each giving the same exact sum. The [two return laws](DIVISOR-CHAINS.md#why-every-prime-cube-is-smaller-than-the-sum) force both primes to be three. This gives [$p^3<2n$](OPPrimeStrict.lean#L44) for every prime divisor of an odd perfect count. The [two outer readings](#reading-a-divisor-sum-from-two-paths) recover the divisor sum at the diamond and repeated cube.

For Landau, the [first encounter](#first-encounter-and-exact-return) with an immediate image occurs beyond every bound and its mark is unique at a fixed positive even input. The open condition is whether the return has the row of that very mark at arbitrarily large inputs.

A [single two-step path](#testing-primality-with-two-steps) to a divisor detects compositeness at any positive input. [Two tests together](#combining-small-divisors-and-nearly-equal-factors) decide primality when their ranges cover the input. [Any two fixed ranges](#fixed-lists-can-fail-together) admit arbitrarily late composite values. A [square divisibility test](#reading-the-cofactor-from-one-period) recovers the cofactor of a prime above the input. Landau asks whether the test hits at index one for arbitrarily large such inputs. A [residue test](#when-one-residue-forces-a-prime-norm) forces this at a strict cubic threshold. A [larger set of inputs](#an-interval-beyond-the-cubic-threshold) now admits the same test. We can [construct these inputs](#producing-the-interval-above-every-bound) above any bound while excluding all primes through that bound. The [repeated cube](#constructing-the-repeated-cube-above-every-bound) can occur with both primes beyond any given bound.

The [immediate image](#transferring-an-immediate-image) gives a prime test without a sequence of earlier primes. It transfers to unbounded inputs and generates arbitrarily large prime divisors. [Keeping all smaller residues](#the-cost-of-keeping-all-smaller-residues) forces the new generator below the whole norm. The [two Gaussian readings](#reading-the-same-norm-from-both-faces) classify the points by ordered factor pairs. [Transferring the old norm](#what-happens-to-a-whole-class-under-transfer) gives at least two copies of every class. A [single shift](#a-single-shift-and-its-direction) certifies the starting input. Even after removing its norm, a transfer passing all the specified bounded tests can have a composite norm. The [test for a whole range](#testing-a-whole-range-with-one-count) uses one power for every input through a chosen endpoint.

The [nonrecursive test](#a-nonrecursive-test-on-the-unit-column) for even positive $y$ looks for a second pair of coordinates for $y^2+1$. [Two additive moves](#generating-the-obstructions-by-addition) generate all the obstructions. [Transfer of a whole interval](#transferring-a-whole-interval) keeps all small divisibility readings at every offset and excludes every small gap throughout the new interval. Both gap tests and divisor tests [can fail together](#when-both-kinds-of-bounded-tests-fail) at any fixed cutoff.

The [interval test](#a-single-test-for-the-interval-from-n-to-twice-n) forms one gcd at $n$ without a list of primes. It differs from one exactly when some input in $(n,2n]$ has prime norm, for $n\ge2$. The [separation of the two scans](OPDoubleBandSeparate.lean#L19) shows why the old factors cannot supply a new hit after doubling.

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

The [construction](OPNameRepeat.lean#L49) applies selection again to the new table. The [closed example](OPReturn.lean#L1742) recovers the original input on that table and proves all the count laws there. The same table witnesses the failure of name uniqueness and the validity of all the path comparisons.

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

## What remains open

**Odd perfection.** The [single factor of two](DIVISOR-CHAINS.md#exactly-one-factor-of-two) forces a unique exceptional prime $p$ and $n=p^k y^2$ with $p\equiv k\equiv1\pmod4$. The [two complementary equations](DIVISOR-CHAINS.md#the-same-multiplier-in-both-equations) must hold for one [multiplier of at least six](DIVISOR-CHAINS.md#why-five-is-impossible). [Removing a group of powers](DIVISOR-CHAINS.md#removing-a-group-of-prime-powers) constrains the complementary sum. The [multiplicities at three](DIVISOR-CHAINS.md#a-prime-fourth-power) force a prime fourth power to divide the endpoint. The [strict cubic comparison](DIVISOR-CHAINS.md#why-every-prime-cube-is-smaller-than-the-sum) gives $p^3<2n$ even for the exceptional prime when it occurs only once. The [test on a smaller count](DIVISOR-CHAINS.md#a-test-using-only-the-smaller-scan) gives necessary and sufficient conditions using its own divisor sum. Does any positive odd $m$ pass?

**Landau.** Every prime value from an even positive input belongs to the [unrestricted family](#a-prime-above-the-input) with $q=1$. The [two-step test](#testing-primality-with-two-steps) asks for arbitrarily late points where no divisor admits two steps. Equivalently, we need unbounded even inputs whose norms are coprime to every earlier even norm. The [longer interval test](#a-longer-interval-with-one-square-test) decides each candidate there. The [two cutoffs](#how-much-of-each-test-suffices) allow a shorter return interval. The [fixed cutoffs](#fixed-lists-can-fail-together) can miss composites arbitrarily far out. We still need passing inputs above every bound with both tests covering those inputs. Equivalently we need arbitrarily large primes passing the [lower root test](#a-single-lower-root) or its [whole interval version](#a-test-over-the-whole-interval). In the [residue comparison](#when-one-residue-forces-a-prime-norm), can we construct a divisor $D$ of $x$ with $D^3>x^2$ and a prime of the norm in class one modulo $D$ at unbounded inputs? The [interval construction](#producing-the-interval-above-every-bound) gives another sufficient route if a prime divisor in class one occurs at unbounded inputs there. The [power construction](#why-the-power-construction-misses-the-interval) misses the interval at its guaranteed modulus once the exponent reaches eight. The [prime divisor bound](DIVISOR-CHAINS.md#a-bound-on-every-prime-divisor) shows that the whole family [excludes perfection](OPPrimeLimit.lean#L75). Its norm is odd and has a prime $p$ exceeding its cofactor. This exclusion holds for both prime and composite values.

The [prescription theorem](#prescribing-the-first-new-divisor) obtains a new least divisor whenever the proposed immediate image admits a root. Can a weaker requirement on the smaller images produce an immediate step from the unit to the whole norm above every bound? In the additive version, can we construct arbitrarily large even totals outside all of the generated positive triples? Can we produce a [new shift](#a-single-shift-and-its-direction) covering the larger input itself?

## Reading the two questions in ordinary integers

This is a separate mathematical interpretation of the predicates. The Lean proof above never takes a map to ordinary integers as input.

In a realization with the usual full interpretation of predicates, label the zero row by $0$ and the result of $k$ successive unit steps by $k$. Successor exists and respects equality of rows by `rc_successor`. It reflects equality by `rc_injective`, and a successor misses zero by `roc_live`. Cancelling a common number of steps therefore shows that different labels give different rows. The predicate “reachable by finitely many steps from a zero representative” satisfies the initial and step clauses of `rc_count`. Applying that definition proves coverage. Conversely, each such step preserves membership. This labels rows, even when several names have the same row.

The zero and step equations for addition give the ordinary sum of the labels by induction on the second input. Applying distributivity and the unit and zero product laws to the same induction gives the ordinary product. Thus a [strict gap](../RHDescent.lean#L17) is exactly a positive difference. The [factor tests](../number-theory/CountDivisibility.lean#L18) range over every nonnegative integer quotient or factor pair. They express ordinary divisibility and primality.

- The [scan](../number-theory/CountDivisorRead.lean#L18) visits each label from $1$ to $n$ once. Induction on the visits identifies the two totals with $\tau(n)$ and $\sigma(n)$. As the last hit contributes $n$, the test $\sigma(n)=2n$ means precisely that the proper positive divisors sum to $n$. Failure of division by two imposes oddness. The unit and successor steps of the recovered power relation give the labels $1$ and $p^{k+1}=p^k p$. Thus the new witness is an ordinary prime with $p^4\mid n$. The common divisor universal property identifies $v$ with the ordinary gcd. The product $av=u$ then fixes the exact quotient. The gap exists precisely when $\sigma(m)\le 2m$ and has label $2m-\sigma(m)$. For any prime power $Q$ dividing $n$, the strict gap from $Q^2$ to $n$ means $Q<\sqrt n$. For positive exponent the gap from $5Q^2$ to the scan total $2n$ means $Q<\sqrt{2n/5}$. The latest gap $3Q^2<n$ sharpens this to $Q<\sqrt{n/3}$. For each prime divisor the sixth power scan reads $1+3+9+27+81+243+729=1093$. Its predecessor is twice $546$. The comparison therefore means $546p^3<1093n$, including for the prime of odd multiplicity. The cycle reads the ordinary sums on $A$ and $C$ and compares their product with $n/p$. Its exclusion gives the strict bound $p^3<2n$ in the same labels.
- The labels of $x$, its square and the next row are $k$, $k^2$ and $k^2+1$. The same labeling applies to every bound. Having a successful input above each bound is equivalent to infinitely many distinct prime values, since $k^2+1$ increases strictly for nonnegative $k$. The extra test asks if any nonnegative integer has square $2k$. The earlier tests ask whether each pair of norm labels has only the unit as a common positive divisor. In the two tests the offset equation compares $y^2+1$ with $t(2x+t)$. A [turn modulo a positive count](../number-theory/CountRoot.lean#L19) asks for some nonnegative $y$ with $b\mid y^2+1$. This is exactly a root of $-1$ modulo $b$, since each residue class has a nonnegative representative. For $b=p^2$ the condition $2z<b$ selects the lower representative. Division by $p+2$ uses its actual label, so changing the representative can change the answer. In the index test, the product and sum clauses give the label $(py+2)h$. Equal remainders are ordinary congruence modulo $p$. The multiplicity tally counts occurrences of a prime in the factorization, so doubling the tally doubles the ordinary exponent. The cubic comparison reads $D^3>x^2$ in the same labels. A double step followed by a different step contributes the divisor $p^2q$ in every order. The interval uses the same quotient $t=x/D$ at both ends. Class equality on a chain compares ordinary divisors modulo that same $D$.
- The label of each generator identifies its multiples image with the ordinary multiples. Thus $a\prec b$ for positive $a,b$ means $a\mid b$ and $b/a$ is prime. The [transferred step](#what-transfers-beyond-every-bound) has quotient $P$ and the step from the unit has quotient $PT$.
- The product scan starts at one and multiplies by the norm of $Aj+B$ at step $j$. Its label is therefore the ordinary product. The gcd comparison takes the predecessor of $W_m$ and this same product. In the doubled interval $A=2$, $B=0$ and $m=n^2+1$. Its nonunit test asks only whether that gcd differs from one.
- Each additive step reads as one row of the [table](#generating-the-obstructions-by-addition). Closure under these steps and exchange is equivalent to finite generation. Indeed, the set reachable by finite paths contains the seeds and is closed, and induction along any finite path gives membership in every closed predicate containing the seeds. Thus a hit means that a positive triple along such a path sums to the specified input.
- At any turn the Gaussian coordinates label $a+bi$ with $a,b$ integral. Conjugation changes the sign of $b$, and the norm reads $a^2+b^2$. Norm one gives the four units. The common generator of $U=a+bi$ and $z=x+i$ also generates the common divisors of $a-bx$ and $z$, by subtraction of $bz$. By the [scalar comparison](OPDivisors.lean#L69), its norm divides $|a-bx|$ as well as $N$. Conversely any common count divisor lifts to a [Gaussian divisor](OPDivisors.lean#L94) of $z$ that also divides $a-bx$, hence divides the common generator. This identifies the norm with $\gcd(N,a-bx)$. The other face gives $\gcd(N,a+bx)$. Each class of norm $x^2+1$ has a unique representative with both coordinates positive, since $x^2<x^2+1<(x+1)^2$ excludes the axes.

These interpretations identify the questions independently. Neither supplies the missing existence or impossibility proof.

## Input and checks

The [public theorem](OPReturn.lean#L1722) uses the three original clauses of [polar_select](../polarization/RHPolarSelection.lean#L46) at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. It constructs the unit, origin, solution and [laws](OPReturn.lean#L17) before recording them. A turn exists and the comparison works at every turn. The [closed witness](OPReturn.lean#L1742) starts with the old field example. It recovers the input first on that table and again on the [table with repeated names](#two-names-for-one-row). The field example uses native naturals. It supplies no hypothesis to the general argument.

The count proofs start at [CountReturn](../number-theory/CountReturn.lean). The path comparison uses the existing [residual proofs](../residual/RHResidualCover.lean), [diamond](../RHDiamond.lean) and [triple readings](../RHTripleReading.lean). The checker pins these local sources and rebuilds both residual modules. It rejects any dependency on the distinct-axis hypothesis in the general proof. The general proof inherits 82 host declarations, 14 project primitives and 13 extra recursors. These include binding, quantification over predicates, logic, equality, case analysis and reduction as recorded in the [count dependency audit](../number-theory/FOUNDATIONS.md). No elimination of these host rules is claimed.

The [checker](check_op.py) pins the number-theory summary, checks supplier source fingerprints, compares shared declarations and theorem recordings, tests the original input, runs a separate general replay without the field example and rejects a corrupted public proof. [Negative controls](test_op.py) exercise the import boundary, changed premises, dependencies, independence of the divisor and interval arguments and closed recovery. The image controls reject dependence on the prime predicate or the earlier sieve and check that the paired motion occurs in the proof. The gap controls check that the generating rules use no count product, divisibility or prime predicate. They also separate the interval construction from the composite family and the unbounded equivalence. The cycle controls check the two proof directions independently. The class controls keep the two-face test independent of primality and check the separate existence and uniqueness proofs. The full-power controls trace the second exact contribution through the square comparison and the strict weight bound. The scan controls separate construction, simultaneous correction and length divisibility. The transfer controls separate the two directions of the image criterion, the quadratic bound and the composite construction. The product and power construction and the reverse implication are checked independently of the prime predicate. The new controls separate the length argument from the cycle, construction of the common count from its readings, and the composite intervals from the final endpoint. The orbit controls separate the two independent size bounds and the application to the cycle. The interval controls reject dependence on primality during construction and separate recovery from retention. The first encounter controls check the two predicates before identification and separate the unbounded supply, the counterexamples and the equivalence. [Finite examples](test_examples.py) are independent of Lean.

One worker ran the replay under the shared memory guard. The guard stopped one attempt after the object write for `OPExactHalf`. The recorded peak child RSS at that stop was 816.9 MiB. The checker discarded the output and rebuilt the source under the same guard.

The [fresh guarded replay](../verification/odd-perfect-landau/replay.txt) checked the three public input domains and rejected a corrupted proof. The separate general run checked 4,447 declarations with 3,786 theorems. Including the model, the empty-kernel run checked 7,705 declarations with 6,231 theorems. Peak child memory was 984.1 MiB under the 9,536 MiB guard. The [inventory](../verification/odd-perfect-landau/summary.json) covers all 807 package theorems and 42 definitions. The [kernel record](../verification/odd-perfect-landau/kernel.json.gz) lists direct dependencies. All 40 controls, 133 independent examples and 20 path tests passed.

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
