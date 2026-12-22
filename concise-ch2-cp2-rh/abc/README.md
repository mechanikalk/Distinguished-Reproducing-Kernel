# The radical and ordinary abc

**Ordinary abc remains open.** [The public proof](AbcReturn.lean#L33) constructs the radical from the unchanged datum. At each positive exponent it gives a common coefficient for [sums using at most two primes](SMOOTH.md) and for [sums whose two larger terms have cube-free product](AbcPairUniform.lean#L20).

[The identification with abc](IDENTIFICATION.md) asks whether, for each positive index, one column of the original relation meets every height image selected by the four residue readings and the power comparison. [Lean proves the equivalence](AbcCommonHeight.lean#L56) and supplies a column through each fixed cutoff. Existence of a column independent of the cutoff remains open.

[The quarter-turn return](IDENTIFICATION.md#what-the-quarter-turn-return-identifies) gives another exact reading. At each index, abc requires one positive input $x$ for which $x^2+1$ agrees with the unit modulo every selected height. A single input exists through any fixed cutoff. From index five onward, height nine excludes using the full return as the count at the common column. Its gap from the unit is the relevant count.

[The full return itself](FULL-RETURN.md) suffices when the test ranges over selected heights that divide **some** return. At every cutoff one output covers all attainable moduli through that cutoff, even before the index is given. For each positive index, finding one output that covers all attainable selected heights without a cutoff is [equivalent to ordinary abc](AbcReturnSquare.lean#L82).

[Three readings of one Gaussian square](THREE-READINGS.md) narrow the question to the actual lifts of the original sums. At each index and every sufficiently large $Y$, at most $V$ distinct selected lift heights occur through $Y$, where $V^3<Y$. One input below $Y^V$ covers them all. At $Y=H^2$, finding an input at most $H$ for every sufficiently large $H$ is [equivalent to ordinary abc](AbcTriShort.lean#L56). This remains open.

[One square per selected height](SYMMETRIC.md) suffices. Placing the two summands symmetrically gives $cs<rK$ for the lifted height $K$ and radical $s$. A failed comparison at index $k$ and coefficient $d$ forces failure at $4k+3$ and $d^4$ on this square. One input $x<(Y^4)^V$ with $V^2<Y$ works through every cutoff up to $Y$ for each fixed positive index and all sufficiently large $Y$. Obtaining $4x\le Y^2$ in this test is equivalent to abc.

[The least passing input](FIRST.md) exists through each cutoff and divides every passing input there. A fixed input works for all selected heights at an index exactly when the least row stops changing. [A second identification](FIRST.md#a-test-on-short-intervals) allows a different input for each short interval. It requires a fixed power bound on these inputs. The proved exponent still depends on the scale.

[Changes involving one class of primes](PRIME-CHANGES.md) suffice to test stabilization. For arbitrarily large $K$, choose $V=4\cdot2^t$ and $j+1\ge KV$. It would suffice if the successive quotients of the least input at $j$ eventually had no prime factors $1$ modulo $V$. Even a fixed power bound on the part of the input supported on those primes would suffice. The [equivalences](AbcRayLaws.lean#L19) and the [forced large divisors](AbcRayForce.lean#L27) hold internally. Eventual control of that part remains open.

[Repeated prime factors](PRIME-POWERS.md) are also determined. The $(n+1)$st copy of a prime enters exactly when some selected height carries its $(2n+1)$st copy. Fix one positive product $B$ with primes one modulo $V$. If $B^r$ divides the least input through $Y^{2r}$ at all indices $j+1\ge 2r(h+1)$ for every $r=2^t$, then every prime power dividing $B$ is at most $Y$. This gives [the bound](AbcLayerSize.lean#L22) $B\le Y^{\omega(B)}$ with $\omega(B)V<Y$. The [open comparison](PRIME-POWERS.md#the-open-step) needs a fixed exponent for such products at suitable $h,V$.

[A finite test for the whole product](FINITE-POWERS.md) now determines one row $z(h,V,Y)$. For each candidate $a\le Y$ with all primes one modulo $V\ge2$, only degrees $r=2^t<a^2$ at $j+1=2r(h+1)$ need a test. The divisors of $z$ are precisely the products passing all degrees and all eligible indices, including products above $Y$. [The open bound](AbcLateTest.lean#L19) asks for one fixed exponent $E$ with $z\le Y^E$ eventually at suitable scales.

[Squares of divisors of that input](RESIDUES.md) detect both squarings at once. For $p=2^t$, a selected height at $k$ forces at least $p$ distinct selected squares at $j=2p(k+1)-1$. They fill every lift of a single residue in a specified interval. At each height the square root divides the same least input. [The two tests](AbcFanReturn.lean#L97) identify what remains to be proved about coverage as the interval moves.

[Long intervals of agreement](QUIET.md) exist at every sufficiently large scale. Fix a positive index $k$. Fewer than $\sqrt N$ distinct heights through $2N$ can fail the unit comparison for any index through $k$. In $[N,2N)$ a whole interval longer than $\sqrt{2N}$ satisfies the comparison for **every** decomposition at all those indices. The set of surviving columns stays unchanged across that interval. Later heights can still change it.

[Two primes on opposite sides of a cutoff](BAND.md) give coefficient one at an unbounded family of heights $c=d^j p$ for each positive index $k$ and prime $d$. Here $j$ can exceed any prescribed count and $p^{k+1}<c^k\le(dp)^{k+1}$. [The remaining question](BAND.md#the-remaining-question-on-cubes) can be confined to sums with $c=m^3$ and every prime factor of $abc$ at most $m$.

[Four residue readings](WINDOW.md) identify the radical without a prime list. A single exponent works for every sum through a chosen cutoff. For a coprime sum the successful positive bases are precisely the multiples of the radical. [The open exclusion](AbcWindowEarly.lean) asks how small the first base can be when the sum is large.

[The gap between powers](DIRECT.md) lets us start at any coprime sum. When several prime degrees detect repetitions, the proof combines them in one uniquely determined count. It gives a common coefficient $N^{k+1}$ for the powered sums at every degree $d\ge k+1$ where the repeated part of the gap grows by at most $N\operatorname{rad}(abc)$. [One equivalent open question](DIRECT.md#the-question-still-open) uses only differences of squares. [Examples](AbcDirectWitness.lean) meet every restriction for arbitrarily large cutoffs.

[The power transformation](FOLD.md) sends every coprime sum to one with both endpoints perfect powers of any chosen positive degree. It preserves the original product as a divisor of the new gap. For prime degree, [two comparisons of residues](AbcFoldReading.lean) determine all the new repetitions. The uniform bound on that count remains open.

[The odd-power comparison](ODD-LIFT.md) determines every old prime's contribution to the powered sum and measures repetitions at new primes. For each fixed $k$ and positive $N$ it supplies one coefficient $(4N(k+1))^{k+1}$ for the family described below. [The comparison at the next exponent](AbcLiftStop.lean) applies to all pairs at the selected label.

[The count by prime support](SUPPORT-COUNT.md) allows arbitrary prime multiplicities. Fix any positive count $s$ with $t$ distinct prime divisors. In each interval $Y\le c\le Y^2$ at most $2^{21t}$ ordered coprime sums $a+b=c$ use only those primes. This count alone cannot exclude a single exceptional sum. [The remaining test](AbcParcelReturn.lean#L78) asks whether such sums eventually disappear at one specified label for each fixed exponent.

For each positive counting row $k$, [AbcUniform](AbcPoint.lean#L79) asks for one positive counting row $d$ such that **every** coprime pair of positive counts $a,b$, with $c=a+b$, $n=abc$ and $r=\operatorname{rad}(n)$, satisfies

$$c^k\le d\,r^{k+1}.$$

This is the ordinary count formulation with arbitrarily small exponent loss $1/k$. The multiplier is chosen before the pair. The question puts no cap on multiplicities. Number fields and explicit numerical estimates lie outside this statement.

## Guide to the results

| Question | Proofs and remaining limits |
| --- | --- |
| How do the three terms constrain repeated prime factors? | [Three simultaneous image tests](#what-the-three-images-determine-together) and [iteration](ITERATION.md) |
| Which comparisons recover the height question? | [Gaussian squares](SQUARES.md), [odd powers](RAISED.md), [spacing of powers](SPACING.md) and [one factor per distinct prime](DISTINCT.md) |
| How many exceptions are possible? | [Grouped factors](DIGITS.md), [counts up to a height](CENSUS.md), [one class of repeated factors](SLOPES.md), [repeated part of the height](OUTPUT.md) and [one fixed value of that part](SLICES.md) |
| What changes when the same primes occur? | [Multiplicities](OCCURRENCES.md), [common prime support](SMOOTH.md) and [the bound in each height interval](SUPPORT-COUNT.md) |
| What would a single quarter-turn return have to do? | [Its gap from the unit](IDENTIFICATION.md#what-the-quarter-turn-return-identifies), [the first input](FIRST.md), and [the full output](FULL-RETURN.md) |
| How far do the residue readings take us? | [Four tests for the first base](WINDOW.md), [mixed readings](BAND.md#the-lower-bound) and [the cube reduction](BAND.md#how-every-input-reaches-a-cube) |
| How small must the input be through a square cutoff? | [The test on lifted squares](THREE-READINGS.md) |
| Which decompositions need to be covered? | [One square for each selected original height](SYMMETRIC.md#two-equivalent-tests-on-the-return) |
| Which primes must occur when the least input changes? | [First appearances and two tests on one residue class](PRIME-CHANGES.md) |
| What did Lean check? | [Public conclusion](AbcReturn.lean#L21), [closed instance](AbcModel.lean#L18), [verification](#verification) and [inherited rules](FOUNDATIONS.md) |

The [two goals](GOALS.md) share the locked input. The [quaternion proof](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/b50aad92b7e5c77e3f0fbc31eba583b9ef2706a3/concise-ch2-cp2-rh/quaternions/README.md) is independent of this argument.

## How the questions arise

An [immediate image](../number-theory/CountImages.lean) of the counts under a paired motion detects a prime divisor. [Recording steps](../number-theory/CountFactors.lean#L49) counts repeated visits to a prime. Which image remembers only whether each visit occurred? How do the visits constrain three rows tied together by one sum? The introduction and §1.1 of [The abc conjecture](https://mathcommunity.github.io/oai-math-revised/papers/The-abc-conjecture-December-11-2026/paper.pdf) suggested comparing three residues and testing the exponent by repeated squaring. The paper serves as a guide to questions. No result or proof data from it enters Lean.

1. [AbcRadical](AbcRadical.lean#L18) asks for a count whose multiples are the intersection of all immediate images containing $n$. The intersection for the unit is all counts. Independently, [AbcIndicator](AbcRadical.lean#L25) asks for multiplicity one at the primes dividing $n$ and zero elsewhere. For each positive $n$, [prime induction](AbcRadical.lean#L36) constructs the latter, keeping the previous output on a repeat and multiplying by the prime on a first occurrence. [The two tests agree](AbcRadical.lean#L114). The image test [forces a unique row](AbcRadical.lean#L99), including when two names for $n$ agree only as rows.
2. [The support theorem](AbcSupport.lean#L151) tests the **same** image on $a,b,c$. Coprimality of $a,b$ is equivalent to every immediate image containing at most one of the three. For a coprime sum this also gives coprimality of the other two pairs. For each prime $p$, membership of $a,b,c$ is respectively $a\equiv0$, $a\equiv c$, $c\equiv0$ modulo $p$. Exactly one of those coincidences occurs when $p\mid n$, and none otherwise. The theorem constructs $2+3=5$ with all three terms prime.
3. [The point](AbcPoint.lean#L18) packages the sum, product and radical for a given pair. [The reading](AbcPoint.lean#L59) compares the rows $c^k,r^{k+1},d\,r^{k+1}$. [Point laws](AbcLaws.lean#L39) supply a point for **every** admissible pair, positive powers including the zeroth, and all three readings for every count exponent and positive multiplier. Their uniqueness is by `SameRow`, agreement on contacts. No separation of names is necessary.
4. Returning to multiplicities, [the cap test](AbcCap.lean#L31) proves that for positive $n$ all prime multiplicities are at most $m$ exactly when $n\mid r^m$. This includes $m=0$. [The quotient](AbcRepeat.lean#L18) $u$ with $ru=n$ is a unique positive row. At a prime dividing $n$ its multiplicity is one less than in $n$. At every other prime both multiplicities vanish.

## What the three images determine together

Keep $a+b=c$ and the row $r$ selected by the intersection test. The [count proof of coprimality](../number-theory/CountBezout.lean#L73) already compares two multiples $aq$ and $bp$. It supplies a pair whose gap is the unit. What happens if we test **all** pairs and read the sum as well?

Let $g$ be the gap between $aq$ and $bp$ in either order. [Every count occurs as a gap](AbcGap.lean#L19) by multiplying both coefficients in the unit witness by that count. Adding $ap$ to both multiples gives $a(p+q)$ and $cp$. The [three tests on the same gap](AbcGap.lean#L56) therefore give

$$a\mid g\iff a\mid p,\qquad b\mid g\iff b\mid q,\qquad c\mid g\iff c\mid p+q.$$

For example $a\mid g$ says that $bp$ belongs to the image of $a$, since $aq$ is already there. Coprimality cancels $b$. The last comparison uses coprimality of $a,c$, which the sum supplies. Both orders of the gap and zero coefficients are allowed.

We choose to apply the recovered $r$ to both coefficients and their sum to compare this reading with the first visit to each prime image. [The probe](AbcGapProbe.lean#L19) records $rp,rq,r(p+q)$. It has no acceptance condition. [The image test](AbcGapImage.lean#L35) asks which single image of the counting rows accepts $g$ exactly when the three images of $a,b,c$ accept these respective outputs. It mentions neither a quotient nor a multiplicity. [Paired motions exist](AbcGapImage.lean#L23) at all positive counts, and [their images](../number-theory/CountImages.lean#L85) agree with the corresponding sets of multiples for every choice of motion.

For $ru=abc$, [the exact answer](AbcGapProbe.lean#L77) is

$$a\mid rp,\quad b\mid rq,\quad c\mid r(p+q)
\quad\Longleftrightarrow\quad abc\mid rg
\quad\Longleftrightarrow\quad u\mid g.$$

Apply the three gap tests to $rp$ and $rq$. The gap between the two multiples is $rg$. Pairwise coprimality combines the three divisibility tests on $rg$. The last step cancels the positive row $r$. [Selection](AbcGapImage.lean#L41) tests both candidate generators using actual probes. Every candidate count image passing the test has generator equal by rows to $u$. [The public result](AbcGapImage.lean#L98) supplies simultaneous witnesses. The coefficients, representatives and motions can vary. The generator cannot. The starting row $r$ comes from the immediate images of $abc$. The gap comparison alone does not select $r$ or establish that exact return requires this particular comparison.

For example, outside the formal proof, take $1+8=9$. Then $r=6$ and $u=12$. At $(p,q)=(2,4)$ the gap is $12$, and $12,24,36$ lie in the respective images. At $(p,q)=(1,0)$ the gap is $8$. The first two tests pass and the third fails since $9$ does not divide $6$. This shows why testing the sum matters.

[The height comparison](AbcGapImage.lean#L70) also has an exact reading. For the given triple, $c^k\le r^{k+1}$ holds exactly when some **positive** gap passes all three tests and satisfies $g^k\le r(ab)^k$. One direction uses a probe at $u$. In the other, $u$ divides every accepted gap, so a positive accepted gap is at least $u$. Allowing the zero gap here would make the existence test useless. The result characterizes which triples pass. It supplies no estimate on how large the failing triples can be.

## Revisiting the multiplier

[Repeat the comparison](ITERATION.md) with every count $s$ in place of $r$. A gap $g$ is admitted exactly when $abc$ divides $sg$. Moving the gap before the test and composing the two multipliers give the same reading. The [unit test on iterates](AbcReaches.lean#L21) asks whether any power of $s$ admits the unit gap. Its definition has no prime, radical or divisibility condition. [The least positive such multiplier](AbcReaches.lean#L48) is precisely $r$. This resolves the earlier multiplier choice for this test. The proof also identifies [exactly which exponents](AbcReaches.lean#L71) suffice simultaneously for all such multipliers, for the given triple.

[After two applications](AbcSecond.lean#L21), a positive accepted gap $g$ no larger than either summand forces $c^2\le 2s^2$. This comparison with the original summands uses $ca\le s^2$ and $cb\le s^2$ at the same gap. The [proof of the uniform estimate](AbcPairUniform.lean#L27) takes $s=r$ and uses the smaller summand as the gap. If the product of the two larger terms is cube-free, the gap is admitted and one multiplier $2^k$ works for every such sum. There is no multiplicity restriction on the smaller summand. The earlier bound on cube-free triples below remains sharper when the whole product is cube-free.

## Returning to the quarter-turn

[The two norm readings](SQUARES.md) use an original summand and the height as coordinates of one Gaussian row. At any recovered turn $I$, observe $G^2=x+Iy$ with $x,y$ positive coprime counts. The [coordinate observation](AbcTurnMeasure.lean#L21) mentions no right triangle. Multiplication of norms and their coordinate formula give the same height $K=N(G^2)=x^2+y^2=N(G)^2$. The [reading](AbcTurnMeasure.lean#L68) supplies both norms and the radical $s=\operatorname{rad}(xyN(G))$.

[Every original sum is covered](AbcRightLaws.lean#L34). Name an odd summand $b$ and square $G=c+Ia$. This gives $x=b(a+c)$, $y=2ac$, $z=N(G)=c^2+a^2$ and [exactly](AbcLegProduct.lean#L19) $s=\operatorname{rad}(2r(a+c)z)$. [The factor 2 already divides $abc$](AbcTwoHits.lean#L18). The three counts $abc,a+c,z$ have pairwise disjoint prime support. Hence [the exact factorization](AbcNewFactors.lean#L46) is $s=r\operatorname{rad}(a+c)\operatorname{rad}(z)$. [One root of $-1$ modulo $z^2$](AbcNormRoot.lean#L18) applies simultaneously at all prime factors of $z$, each [congruent to 1 modulo 4](AbcNormRoot.lean#L69). If both summands are odd, both orders work. The [outputs are unique by rows for a fixed order](AbcRightLaws.lean#L18).

At a fixed turn, the [uniform question](AbcTurnBound.lean#L28) asks for $K^k\le H_k s^{k+1}$ on every such Gaussian square. A proof would [give](AbcTurnUniform.lean#L21) $C_k=2^{k+1}H_{4k+3}$ for ordinary abc. The [converse](AbcTurnBound.lean#L46) uses only the restriction of abc to coprime sums of squares equaling a square. Both questions are equivalent to the original one. No bound for all such squares has been established.

## Bounds and their limits

The sum supplies the [exact identity](AbcHeight.lean#L18) $ab=(c-1)+(a-1)(b-1)$. If $r<c$, then $r\le c-1\le ab$ and $r^2\le abr<abc$. Consequently [even the weaker condition](AbcHeight.lean#L37) $abc\le r^2$ suffices for $c\le r$. This argument uses positivity and the sum alone.

- If no prime occurs more than twice, then $n\mid r^2$, so [the bound holds](AbcExcess.lean#L21). The example $1+1=2$ realizes $c=r$.
- If $c^k>r^{k+1}$ then [necessarily](AbcExcess.lean#L61) $c>r$. [The proof](AbcExcess.lean#L32) constructs a prime, its multiplicity at least three and a power $p^3$ dividing $n$. The witness comes from [prime induction](AbcWitness.lean#L19).
- For every count $K$ there is a coprime sum $1+b=c$ with [strictly larger height](AbcLinear.lean#L40) $c>Kr$. [Start](AbcGrowth.lean#L19) with $c=3$, $b=uv=2\cdot1$. Squaring $c$ multiplies $b$ by $c+1$, which is even. Double $u$ and put the rest in $v$. Every prime of $u$ divides 2 and every prime of $c$ divides 3. Once $u\ge 6K$, [the intersection test](AbcLinear.lean#L20) gives $r\mid6v$ and $Kr\le6Kv\le b<c$. This rules out the stronger linear estimate. It leaves the displayed target open.

## How much can each distinct prime contribute?

Write $\omega(n)$ for the length of the radical. For every count $D$ the [prime tally](AbcCharge.lean#L71) supplies a common $B_D$ with $D^{\omega(n)}\le B_D\operatorname{rad}(n)$ for all positive $n$. If the larger summand is at most $D^{\omega(abc)}r$, [one multiplier](AbcLargeTerm.lean#L44) $2^kB_{D^k}$ works at index $k$. The [constructed sums](AbcLargeExamples.lean#L19) include arbitrarily high powers of any fixed prime in the larger summand.

[The unrestricted problem](AbcDistinct.lean#L60) is equivalent to finding $D_k$ with $c^k\le D_k^{\omega(abc)}r^{k+1}$ for all sums. The [same calculation](DISTINCT.md#the-family-that-misses-the-gap-tests) removes the repeated twos in $9^{2^i}-1$ from the height problem for that family. [Comparing consecutive heights](FRESH.md) further reduces that family to the individual factors $t_i=(9^{2^i}+1)/2$. Every divisor of $t_i$ is $1$ modulo $4\cdot 2^i$. The radical of the odd part of $9^{2^i}-1$ has square at least $2^{i^2}$. The uniform estimate on the $t_i$ remains open.

## Which choices remain

The external conjecture fixes the target. The [development guide](../DATUM-DRIVEN-LEAN-DEVELOPMENT.md#follow-the-natural-path-of-the-datum) asks which comparisons come from the selected solution and which answers they force. We chose to test the unit under iteration. Its [definition](AbcReaches.lean#L21) uses the gap, the three images and powers, without mentioning divisibility, primes or the radical. Its [least positive solution](AbcReaches.lean#L48) is then forced. The combined answer [loses information about the summands](ITERATION.md#what-the-combined-answer-loses).

| Comparison | What is forced | What can still vary |
| --- | --- | --- |
| Immediate images containing one count, checked against the prime visits | One generating row $r$ for their intersection | The names of rows and the motions realizing the images |
| The two multiples in the coprimality test, checked also on the sum | With $r$ used as the common multiplier, one generating row $u$ for all accepted gaps | The coefficients realizing each gap |
| Repeated application to the unit gap | The least positive multiplier that ever succeeds is the radical | The exponent of a successful application |
| Square one Gaussian row and read the same norm by coordinates and by multiplication | $N(G^2)=x^2+y^2=N(G)^2$ and a unique radical for $xyN(G)$ | The turn and, when both summands are odd, which order to use |
| Inverse image under a power | Once $L$ is specified, one least base for the divisibility test | The exponent to try and the factor representation |
| Compare each multiple with the height power and with the selected gap power | Both tests admit exactly the same indices $j$ | The choice to count these indices and the cutoff for small labels |
| Division into digits | Given the base and the count, one leading position by rows | The choice to encode, the scale and the behavior under a change of base |

The proofs about grouping and digit lengths are verified implications about auxiliary representations. Exact return has not selected a digit encoding or a preferred change of base. The exploratory notes explain the additional choice in holding the digits fixed and varying the base. Those drafts are outside the Lean package. The [three-image proof](AbcGapImage.lean#L114) reaches 38 declarations from this package, including itself. The [iteration proof](AbcMotion.lean#L51) reaches 48 declarations from this package. The [tests](test_abc.py) follow their proof dependencies separately and exclude grouping, digit lengths and the desired bound. The [two norm readings](AbcRightLaws.lean#L56) reach 77 declarations from this package. They use no grouping, digit encoding or multiplicity cap. The [bound per distinct prime](AbcCharge.lean#L71) reaches 20 declarations from this package. Its only use of a multiplicity cap is for the radical itself, proved from its characterization. The [squaring sequence](AbcChainLaws.lean#L64) reaches 95 declarations with no dependence on the conjecture. The public theorem also reports the auxiliary comparisons in separate clauses.

## A height question using only products and a sum

For positive $L$, look at the inverse image of the multiples of $n$ under $y\mapsto y^L$. Is this another image of multiples? [AbcBase](AbcGrouped.lean#L21) asks for a row $s$ satisfying

$$n\mid y^L\quad\Longleftrightarrow\quad s\mid y\qquad\text{for every count }y.$$

For every positive $n$ the answer is yes. The test [determines one row](AbcGrouped.lean#L25) even when the name of $n$ changes. [Extraction](AbcExtract.lean#L19) gives $n=q^L d$ with all multiplicities in $d$ at most $L-1$. [Divisibility in the other direction](AbcBlockOrder.lean#L54) gives $x^L\mid n$ exactly when $x\mid q$. [Cancellation](AbcPack.lean#L81) now gives $s=q\operatorname{rad}(d)$ and

$$n\mid s^L\mid r^L n.$$

[The two products](AbcGroups.lean#L19) start at the unit. At step $j$ multiply one by $g_j^j$ and the other by $g_j$, for any positive count $g_j$. This describes

$$n=\prod_{j=1}^L g_j^j,\qquad s=\prod_{j=1}^L g_j.$$

[Induction on the index](AbcGroups.lean#L47) realizes the selected $s$ by these products, taking $q$ at the last step and using $d$ at the preceding index. This includes $L=1$. As an illustration outside the Lean proof, $72=2^3\cdot 3^2$ at $L=3$ gives $(g_1,g_2,g_3)=(1,3,2)$ and $s=6$. The choice $(72,1,1)$ also represents $72$ but gives a different second product. Only the row selected by the divisibility test is claimed unique.

The products in [§4.2, equation (4.3) of *The abc conjecture*](https://mathcommunity.github.io/oai-math-revised/papers/The-abc-conjecture-December-11-2026/paper.pdf#page=18) suggested testing three such representations together. [AbcGroupBound](AbcGroupBound.lean#L22) asks the following question. For each $m>0$ put $L=m+1$. Represent $a,b,c$ separately as first products and let $S$ be the product of the three second products. Among all coprime positive sums $a+b=c$ and **all** such choices of factors, does

$$S^L<c^m$$

force $c$ to be bounded by a single $h_m$? The question uses no radical, primality test, restriction on repeated factors or minimizing condition.

[The equivalence with ordinary abc](AbcReduction.lean#L58) goes both ways.

- Every grouping [retains all prime images](AbcGroupBound.lean#L31), so $r\mid S$. The grouped inequality implies $r^{m+1}<c^m$. A height bound for those exceptions suffices.
- Given $k>0$, [choose](AbcReduction.lean#L17) $L=4(k+1)$ and $m=L-1$ before seeing the triple. [Splitting the radical](AbcSplitRadical.lean#L66) over the coprime factors lets us [choose three representations](AbcGrouped.lean#L70) with $n\mid S^L\mid r^L n$. If $r^{k+1}<c^k$, then $a,b\le c$ give [the comparison](AbcFourth.lean#L67)

  $$cS^L\le cnr^L\le c^4r^L=(cr^{k+1})^4<(c^{k+1})^4=c^L.$$

  Cancelling $c$ gives the grouped inequality. The one bound $h_m$ covers every original exception at $k$.

## Two indices with no grouped exceptions

[Every grouping](AbcGroupHeight.lean#L18) satisfies $n\mid s^L$. The selected row from the inverse image therefore divides the second product of every grouping of $n$. This proves minimality in divisibility order without imposing it on the factors in the height question.

For **every** positive sum $a+b=c$, every $L=m+1$ with $m>0$ and every grouping, [the square bound](AbcGroupHeight.lean#L74) gives

$$c^2\le S^L.$$

Write $t$ for the product of the bases used for $a,b$ together and $v$ for the product used for $c$. Then $S=tv$, $ab\le t^L$ and $c\le v^L$. If $v\le t$, both powers are at least $c$. Otherwise $t<v$ and

$$c-1\le ab\le t^L < v t^{L-1}\le t v^{L-1}.$$

The strict step [puts the first mixed product at or above $c$](AbcGroupHeight.lean#L40). The [last comparison](AbcGroupHeight.lean#L58) follows by multiplying $t^{L-2}\le v^{L-2}$ by $tv$. The two mixed products multiply to $S^L$. This proof uses neither coprimality nor any restriction on prime multiplicities.

[Consequently](AbcGroupHeight.lean#L126) the strict test $S^{m+1}<c^m$ has no examples for $m=1$ or $m=2$. These are indices of the grouped question. The reduction from a radical exception at $k$ uses $m=4(k+1)-1$, which is already $7$ at $k=1$.

## From arbitrary multiplicities to fixed digit lengths

The [digit derivation](DIGITS.md) treats every positive grouped index. For each $m$, the [compression theorem](AbcCompress.lean#L43) constructs a single index $K$ and threshold before seeing the triple. Above that threshold, every grouped exception has a description by factor digits with one common base $B$ satisfying $B^{K+1}\le c\le B^{K+2}$. The total number of digits, including the base as one coordinate, is below $K+1$. [Conversely](AbcSaving.lean#L20), every coprime positive sum with such a description satisfies $r^{K+1}<c^K$.

The [finite reduction](AbcPatternLaws.lean#L18) fixes the number of factors per term and three codes for their digit lengths. The codes fit in a box depending only on $K$. [The sum forces a test on the lengths](AbcBalance.lean#L59), excluding whole patterns at every height. [Combining bounds by induction](AbcFinite.lean#L46) proves that a separate bound for each fixed pattern suffices. The base and digits may still vary within a pattern.

## A common bound on the number of exceptions

For every positive $L$ there is one threshold $Z$ such that, for every height cutoff $Y>Z$, fewer than $Y/L$ ordered coprime positive sums have **both** $c\le Y$ and $\operatorname{rad}(abc)\le Y$. [This larger set](AbcSparse.lean#L21) contains every exception $r^{k+1}<c^k$ up to $Y$, with any choice of $k$. Distinct ordered triples at the same height still count separately.

The [two-column argument](CENSUS.md) uses one base for all the descriptions in a range. Two terms and their positions in the sum determine the third. [Decoding the factor values](AbcWord.lean#L67) recovers both terms even when different representations were available. An [internal count comparison](AbcPigeon.lean#L20) converts this into a bound on any listing without repetitions. The proof also gives [an exponent-dependent bound](AbcSurvey.lean#L44) for the stricter test at fixed $k$. It does not bound the greatest height in that set.

## Detecting a single exceptional sum

[Count each positive multiple](MASS.md) $j r^k<c^k$ separately. The three motion images give the same test on their gap generator $u$, namely $j(ab)^k<u^k$. For every $\ell\ge12$, take $h=3\ell^2$ and $v=\ell^2-10\ell-2$. The [common count bound](AbcLight.lean#L45) extends to all entries with $j^h\le Y^v$, still with one threshold for all exponents.

[The remaining estimate](AbcHighLift.lean#L21) asks for fewer than $Y$ entries with $j^h>Y^v$ for every sufficiently large $Y$ at each fixed positive exponent. A single exception at $k$ would give at least $c$ such entries at $Y=c$ and exponent $2(k+1)$. [The proof](AbcMassLaws.lean#L59) makes the remaining estimate equivalent to ordinary abc. A [fixed example](AbcMovingIndex.lean#L30) rules out choosing the threshold before the exponent.

## Counting without a label cutoff

For every positive $k,u$ the [full count](MOMENTS.md) supplies a bound $W$ at all sufficiently large $Y$ with

$$W^u<Y^{ku+5}.$$

It includes every label $jr^k<c^k$ and even every label $jr^k<Y^k$. The [same comparison at one pair](AbcCapacityLaws.lean#L18) shows the cost of this enlargement. On $1+1=2$ a count bound for the enlarged test forces $Y^k\le (W+1)2^k$.

At fixed $k,u$, put $m=(3k-2)u+5$ and $d=m-u$. The [sublinear estimate](MOMENTS.md#sums-covered-by-the-sublinear-bound) applies to every original label when $c^d\le r^m$. The [earlier count](MASS.md) used one radical ceiling for all labels. [Recomputing the ceiling](AbcBucketRadical.lean#L31) from the leading position of the same label frees two places in the encoding at each step.

The [remaining degree problem](AbcDegreeRatio.lean#L43) needs, for each $L>0$, some fixed $m,D>0$ with $LD\le m$ for which the actual-height count at $m$ eventually stays below $Y^D$. [This would suffice](AbcDegreeRatio.lean#L59) even if the degree varies with $L$. The new unconditional bound still has degree above $m$.

## Counting exceptions across all heights

For each term remove one copy of every distinct prime. Write $x=a/\operatorname{rad}(a)$, $y=b/\operatorname{rad}(b)$ and $z=c/\operatorname{rad}(c)$. [At most $k$ ordered sums](SLOPES.md) in each fixed class $(x,y,z)$ satisfy $r^{k+1}<c^k$, over all heights. The proof [supplies the class](AbcSlopeActual.lean#L51) for every exception and proves its uniqueness by rows.

For a second sum $i+j=d$ in the same class, $xyz$ divides the gap between $aj$ and $bi$. If the leading positions of $\operatorname{rad}(a)^{k+1}$ and $\operatorname{rad}(i)^{k+1}$ in base $z$ agree, the gap must vanish. [Each position is below $k$](AbcSlopeKey.lean#L37). A bound on the heights of occupied classes remains open.

## Letting the three remaining factors vary

Put $z=c/\operatorname{rad}(c)$. [Count every positive label](OUTPUT.md) $(a,b,j)$ with $(jr)^{k+1}<c^k$ and $z\le Y$. There is no height cutoff. At fixed $k$ the [number of entries](AbcOutputSparse.lean#L21) is sublinear in $Y$, including all ordinary exceptions at $j=1$. For any fixed $D\ge 2$ and $L$ the [power estimate](AbcOutputCount.lean#L46) supplies $W$ with $L W^{(k+1)D}<Y^{kD+3}$ for all sufficiently large $Y$.

Writing $E=\operatorname{rad}(c)$ and $T=\operatorname{rad}(ab)$, the [exact test](AbcOutputHeight.lean#L20) becomes $(jT)^{k+1}E<z^k$. The remaining factor $E$ controls the product of the two summands in the count and forces $c<z^{k+1}$. [Counting at one exact $z$](AbcOutputRoot.lean#L47) with $(W+1)^{k+1}\le z$ for all sufficiently large $z$ at every fixed positive $k$ would suffice for ordinary abc. That estimate is open.

## Counting at one exact value of the repeated part

Put $G=\operatorname{rad}(z)$. [Two successive radical readings](AbcSliceParts.lean#L18) give $c=GFz$ with $F$ the product of the primes occurring just once in $c$. Thus $a,b$ can be recovered from any of $(a,b),(a,F),(b,F)$ given the identity of the pair. [Comparing all three costs](SLICES.md) gives a smaller exponent at one exact $z$.

For each fixed positive $k$ and every sufficiently large $z$, [one bound](AbcSliceSavings.lean#L22) $W$ with $(W+1)^{k+1}<z^k$ covers every ordinary exceptional sum at $z$ and every qualifying label $j\le G^2$. For [any fixed $N$](AbcSliceWideCount.lean#L22), a bound of the same strength covers all labels whenever $z\le G^N$. Here the threshold may depend on $N$. At $k=1$ this gives the [required square bound](AbcSliceFirst.lean#L22) on that family. The unrestricted target needs the right side $z$ at every positive $k$, with all multipliers and without any restriction on $z$.

## Two ways to compare powers

[Fix an odd degree](RAISED.md) $d=2i+1$. A common coefficient for sums of two $d$-th powers at index $(k+1)d-1$ works at index $k$ for all coprime sums. The proof compares the radical quotient and the repeated parts of the sums, and shows that the same factor accounts for the change in both comparisons. For any fixed $L$, the number of ordered coprime pairs of $d$-th powers with sum at most $Y$ has a bound $W$ satisfying $L W^i<Y$ for all sufficiently large $Y$. That counts the whole family. The [remaining estimate](AbcRaisedRoot.lean#L21) counts pairs together with labels at one repeated part.

[Spacing between powers](SPACING.md) gives a direct sufficient condition. If $p<q$, $b\le p^{k+1}$, $q^{k+1}\le c$ and $a\le(q-p)r$, then $c^k\le r^{k+1}$. The proof allows the terms to be scaled together. At degree $k+2$, one common coefficient works with a fixed extra factor per distinct prime in the spacing test. The [construction of two powers](AbcSpanSource.lean#L20) works on every sum. Controlling its cost uniformly remains open.

## What changes with prime multiplicity?

For every positive count $n$, the [least common multiple](AbcOccurrenceMinimum.lean#L24) $L$ of its positive prime multiplicities exists and is unique up to rows. For each fixed positive $k$, one constant bounds $L^k$ by a multiple of $u=n/\operatorname{rad}(n)$, even when the multiplicities grow without bound. For $n>1$, a second measurement sums one copy of $n/p$ for every occurrence of $p$. Its [generator](AbcOccurrenceData.lean#L27) is $g=uh$ with $h\mid L$. The [exact test](AbcOccurrenceExact.lean#L20) identifies when $g=u$.

For fixed positive $D,q$ the [height estimate](AbcOccurrenceRange.lean#L26) holds with a common coefficient at each exponent for all coprime sums satisfying $c\le r(D^{\omega(n)}L)^q$, where $n=abc$ and $r=\operatorname{rad}(n)$. The [proof and remaining question](OCCURRENCES.md) explain why the control on $L$ leaves unrestricted sums open.

## What the two-prime classification and the label counts give

For $r=\operatorname{rad}(abc)$ with at most two prime factors, [the only sum with $c>r$](AbcSmoothException.lean#L22) is $1+8=9$ up to summand order and row agreement. Its radical is six. On this entire family a positive $H$ works [if and only if](AbcSmoothException.lean#L48) $9^k\le H6^{k+1}$. In particular $2^k$ works with arbitrary multiplicities.

For a positive $s$, [count ordered triples](SMOOTH.md) $(a,b,j)$ from coprime positive sums with $r\mid s$ and $j s^k<c^k\le s^{k+1}$ for positive $j$. For every fixed positive $d$ and sufficiently large $s$, at most $s$ entries have $j^d\le s^{d-1}$. For all labels together there is a bound $V$ with $V^d<s^{d+1}$. Both thresholds are uniform in $k$.

[At most $s$ entries with all labels](AbcSmoothLinear.lean) for every sufficiently large $s$ at each fixed $k$ is [equivalent to abc](AbcSmoothBackward.lean). A threshold $T$ for that statement would give $C_k=(T+2(k+1))^{k+1}$. The missing estimate concerns the full count, including the large labels at sums using at least three prime divisors.

## How many pairs can use the same primes in one height interval?

Let $t$ count the distinct primes of $s$, set $H=2^{21t}$ and divide $s=HJ+v$ with $0\le v<H$. For **every** positive $Y$, [at most $H$ ordered coprime sums](SUPPORT-COUNT.md) have $Y\le c\le Y^2$ and $\operatorname{rad}(abc)\mid s$. The proof retains one divisor of each term. The earlier cross-product comparison recovers the entire pair from these divisors. The bound $H$ depends only on $t$. The codes may vary with $Y$. The proof uses 21 binary digits per prime. This number reflects the chosen coding method.

At $Y=s$ the full labelled count is at most $Hs$, and the count through label $J$ is at most $s$. For each fixed $m$, [eventually $J^{m+1}>s^m$](AbcParcelLimit.lean#L20), so this common cutoff reaches past each of the previous fixed power cutoffs. Even counting all exponents together, at most $H$ triples $(a,b,k)$ have a label with $j^{k+1}>s^k$. Each pair contributes at most one such exponent, though it can contribute many labels there.

[The remaining question](AbcParcelFront.lean#L27) is whether, for each fixed positive $k$, all sufficiently large $s$ exclude every coprime positive sum with $r\mid s$ and

$$(J+1)s^k<c^k\le s^{k+1}.$$

[This is equivalent to abc](AbcParcelReturn.lean#L78). The [example](AbcParcelExample.lean) $1+8=9$ at $s=6$ and $k=4$ satisfies the inequalities. In particular a proof must allow small exceptions.

## What does the next exponent force?

Write $Y$ for the support parameter above, $W=2^{21\omega(Y)}$, and $x+y=z$ with $s=\operatorname{rad}(xyz)\mid Y$. At the label $\lfloor Y/W\rfloor+1$, **any** positive $H$ with $z^{k+1}\le Hs^{k+2}$ [forces $Y<(WH)^{k+1}$](AbcLiftCross.lean). [Every fixed $H$](AbcLiftStop.lean#L64) therefore fails at the next exponent for all sufficiently large occurrences of that label. This holds with no power assumption on the pair. It leaves open whether the label occurs at arbitrarily large $Y$.

Suppose now $x=a^d$ and $y=b^d$ with $d$ odd. Write $c=a+b$, $r=\operatorname{rad}(abc)$, $z=cq$, $s=ru$ and $q=ug$. [For each prime of $c$](AbcLiftCount.lean), $v_p(q)=v_p(d)$, even at composite degrees with repeated factors. When $c>3$, [successive prime steps](AbcLiftChain.lean) give $s\ge 2^{\Omega(d)}dr$, with $\Omega$ counting repetitions. [The excess](AbcLiftTally.lean) $E=g/\gcd(g,d)$ has $v_p(E)=\max(0,v_p(q)-v_p(d)-1)$.

[One coefficient](AbcLiftUniform.lean) works at index $k$ for all $d\ge k+1$ with $g\le Nrd$, in particular whenever $E\le Nr$. The [example](AbcLiftExample.lean) $3^3+8^3=11\cdot7^2$ has $E=7$. Apply this at the next index. For every fixed positive $N$, sufficiently large occurrences of the selected label [require $E>Nr$ and $g>Nrd$](AbcLiftFront.lean) in **every** odd representation of degree at least $k+2$.

[The remaining test](AbcLiftReturn.lean) includes pairs without any such representation and pairs passing the strict comparisons in all their representations. The [proof and dependencies](ODD-LIFT.md) explain why the earlier descent still needs a bound beyond the degree range proved here.

## Can the degree be fixed before seeing the sum?

[Yes](AbcFoldSend.lean). Fix a positive degree $d$ and any cutoff $H$. Every input sum leads to $x+y=z$ with $x=u^d$, $z=v^d$ and both roots one modulo every positive count through $H$. [The reduced question](AbcFoldReturn.lean) uses only the distinct primes of $xyz$ above $H$. A positive answer for all indices at even one fixed choice gives ordinary abc.

Take $H=d^2$. Write $g=v-u$, $a$ for the product of the distinct primes of $ugv$ above $H$, and $t$ for that of $xyz$ above $H$. The [factorization](AbcFoldRecord.lean) gives $y=gdE$, with $E$ coprime to $ugv$, and $t=a\operatorname{rad}(E)$. Put $U=E/\operatorname{rad}(E)$. The [same two products](AbcFoldMeasure.lean) satisfy

$$t\,vU\le az\le d\,t\,vU.$$

Thus $vU\le Na$ implies $z\le Nd\,t$ for each fixed $N$. For prime $d$, the [independent reading](AbcFoldReading.lean) of $U$ uses only the powers at $d$ and at each prime predecessor. The [remaining estimate](FOLD.md#the-estimate-still-needed) tests just one exponent for each chosen degree. The degrees must be unbounded and the bound must apply to every qualifying pair of roots.

## What remains to prove

[AbcTail](AbcPoint.lean#L86) asks for a height bound on the exceptions $c^k>r^{k+1}$ for each positive $k$. [Equivalence](AbcTail.lean#L102) uses the full range of exponents. A multiplier for $2k+1$ bounds every exceptional $c$ at $k$, by squaring the strict comparison and multiplying by $c$. Conversely an exceptional height bound $h$ supplies $d=h^k$ at $k$.

[Cancellation](AbcRepeat.lean#L55) gives another exact test using the quotient $u$ above.

$$c^k>r^{k+1}\quad\Longleftrightarrow\quad u^k>r(ab)^k.$$

Multiply the first comparison by $(ab)^k$, use $abc=ru$, and cancel $r^k$. All factors needed for cancellation are proved positive. [AbcRepeatTail](AbcRepeat.lean#L82) asks for bounded heights only where the second comparison holds. [Both implications](AbcRepeat.lean#L90) include the required witnesses.

The [remaining estimate using gaps](AbcOutside.lean#L21) concerns every positive multiplier $s$ whose iterates admit the unit. At exponent $k$, allow any further positive factor $q$ with $q^k\le s^2$. If a gap $0<g\le a,b$ is accepted at $s^2q$, then [the explicit bound](AbcFurther.lean#L39) $c^k\le 2^k s^{k+1}$ holds. When all these tests fail to produce a small gap, a uniform multiplier for those cases alone would [suffice at the same exponent](AbcOutside.lean#L99). The proof adds $2^k$ to that multiplier. The remaining multiplier has not been constructed.

For the larger pair product $m$, [the residual factor](AbcPairResidual.lean#L19) $q_0=m/\gcd(m,r^2)$ is the least positive count making $m\mid r^2 q_0$. The same $2^k$ works when $q_0^k\le r^2$, including some cases with a prime cube in $m$. The [iteration argument](ITERATION.md) gives the proof and explains the tests that select each row.

The choice $q=1$ gives a necessary condition for large exceptions. [Every exception](AbcSecond.lean#L49) with $c^k>r^{k+1}$ and $c^2\ge 2^{k+1}$ admits no positive gap within both summands at $r^2$. [A prime cube must occur](AbcLarger.lean#L64) in the product of the larger two terms. For every $L$ a [single sum](AbcFaceOutside.lean#L87) with $c>Lr$ misses a small gap at $r^2q$ for **every** allowed $q$ and every $k\ge 2$. This [limits the gap test](ITERATION.md#one-family-misses-all-the-allowed-tests). The proof leaves open whether $c^k/r^{k+1}$ is bounded at each fixed $k$.

Equivalently, the open question on the same images is whether, for each fixed positive $k$, every sufficiently large $c$ admits a positive gap passing the three readings with $g^k\le r(ab)^k$. The image test provides a positive gap for every sum. Its size is the missing part. Through the tail equivalence a uniform height threshold at every index would suffice.

One optional route is [AbcPatternBound](AbcPatternBound.lean#L28), a bound common to all heights realizing one arbitrary fixed digit pattern. The bound must hold even when the base varies. By [the equivalence](AbcPatternBound.lean#L54) this would give a bound depending only on $k$ for the heights surviving the repeat test, allowing arbitrary multiplicity at every prime. Equivalently one can bound the heights in the grouped problem for each $m$. The construction of a grouping and the change of exponent give no such bound by themselves. A disproof can give **one fixed positive** $k$ and, above every height, a coprime sum passing the strict test at that $k$. A different exponent for each example would leave the question unresolved.

## Input, nonvacuity and trust

[The public proof](AbcReturn.lean#L33) starts with exactly the input of [polar_select](../polarization/RHPolarSelection.lean#L46) at the reference commit `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. One positive entry and both return equalities supply a unit and a solution at every unit. `rax_solution_iff` and `au_criterion` recover the origin and the marked structure used by the local lemmas. The proof constructs all clauses at this same origin, then applies `hs_member_rule` to the finished result. The occurrence of bounds as hypotheses inside the equivalence proofs does not add a hypothesis to `abc_return`.

[abc_model](AbcModel.lean#L18) obtains the input via `polar_closed` and `polar_recover`, then applies `abc_return`. The closed example uses the existing field model, with 134 `Nat` declarations in its dependency graph. The general result is replayed separately without that model or native arithmetic. The checker excludes `DistinctAxis` and checks that every new general declaration is reached from the public proof. The examples, universal constructions and counterexamples above additionally check that the internal tests have actual instances.

[CountReturn](../number-theory/CountReturn.lean) is the sole import from outside this package in its Lean modules. It supplies the recovered counts and upstream proofs. The checker compares their source fingerprints with the saved number-theory inventory, excludes `CountModel` and applies the existing cycle patch only to temporary build copies. [Directions](../Directions.lean#L1) already imports `Init`. The [dependency report](FOUNDATIONS.md) lists all direct module imports, 82 inherited host declarations, 14 project primitives and 13 generated recursors for the general result. The general proof adds no host declarations or project primitives to the locked baseline. Predicate quantification, including induction over generated families, remains in use. The prepared compiler, base proof archive and Lean kernel are still trusted. Independent reconstruction of the logic and checker remains open under the [development guide](../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

## Verification

[The inventory](../verification/abc/summary.json) covers 627 new Lean modules and 1,562 declarations. The [kernel ledger](../verification/abc/kernel.json.gz) includes direct proof dependencies and statements from the entire proof closure. The full replay checked 8,341 declarations including 6,575 theorem statements. The independent general replay checked 5,083 declarations including 4,130 theorem statements. The remaining statements enter via the closed instance. All new definitions and theorems also carry axiom reports.

Run from the root of this copy with the prepared proof archive. Each Lean command uses the shared single-worker guard and the 9,536 MiB allocation and resident-memory limits. The guard can stop workers with a combined unavailable or over-limit memory sample error. [The checker](check_abc.py#L131) retries a file at most twice on that specific stop, always under the same lock and budget after the child has terminated. It requires a successful compilation and propagates other guard stops and compiler errors immediately.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B thermodynamics/check_thermal.py --replay
python3 -B number-theory/check_counts.py --inventory
python3 -B number-theory/test_counts.py
python3 -B number-theory/dependencies.py
python3 -B abc/check_abc.py --inventory
python3 -B abc/test_abc.py
python3 -B abc/report.py
python3 -B abc/check_abc.py --replay
```

The locked datum, seven common controls, count inventory, 22 count tests and count dependency report passed. The thermodynamics inventory and its 134 tests passed at 6,352 theorem statements. The separate thermal replay remains pending for the finite power tests because work paused after the abc replay. The thermal replay for the preceding revision reproduced the saved ledger with SHA-256 `c8366be637dba8349fd1fd75881c74aaa5129cb0c904e3db62a2eda68f99c1f3` after a guard stop at `ThermalLeastUpper` and a fresh single-worker retry with both limits at 9,536 MiB. The abc proof has no thermodynamics import.

The abc inventory, 366 tests and dependency report passed. The [checker](check_abc.py) replayed the proofs from an empty kernel and compared the actual binder domains. The kernel rejected a corrupted proof of `abc_return`. A fresh guarded build and empty-kernel replay under the same limits reproduced the ledger byte for byte with SHA-256 `2c6f647bdfd3065a2bc9e54500c27e98e9f9cb295434d4c7970be4786ece4cf1`. An inventory check alone does not recheck proof terms.

The [tests](test_abc.py) cover twenty-seven parts of the argument.

- **Inputs and dependencies.** They reject changed return equations, extra premises, altered suppliers, dependencies introduced through helpers and native arithmetic in the counting proofs. They check that the closed model stays separate from the general proof.
- **Radical and iteration.** They check that the unit iteration test omits the radical, that the same images are tested at all allowed factors and that the common multiplier precedes the sums. They trace the residue product, constraints on new divisors, the norm root and the odd components of the sequence that misses the allowed gap tests.
- **Grouping and digits.** They check the grouping witnesses, both directions of the height and digit reductions, and independence of the square bound from coprimality. They reject hidden multiplicity restrictions and check that the pattern test is independent of the base.
- **Counting and comparison.** They trace both readings of each label, leading positions, decoding, the single-pair criterion and the order of the quantifiers. They check both cross products, all three shared divisors, existence and uniqueness of the class and the common bound across classes.
- **Repeated part of the height.** They check the two variable columns, the initial multiplier, the remaining power of the height radical and the quantifiers for the cumulative and individual counts. They reject an assumed ceiling and verify that the power estimate reaches neither the uniform bound nor the proposed bound at one value of $z$.
- **One exact value of the repeated part.** They trace the prime images of $F$, the minimum of three products, the two decoded words, the tag and the extra powers available when $z\le G^N$. They check that $N$ precedes the threshold and that the bound for all multipliers keeps its restriction. They reject a missing comparison proof, an assumed minimum and native tag arithmetic.
- **Sums of powers.** The tests trace both readings of the quotient, the raised coefficient, the two restrictions on labelled entries and the separate count of all powered pairs. They reject an assumed comparison and native computation of the quotient.
- **Spacing of powers.** The tests check that both powers use the same difference of bases and all three terms use one scale. They separate the supply of two powers from the allowance comparison. They reject an assumed scale and native spacing arithmetic.
- **Prime multiplicities.** The tests check the two divisibility directions for the generator and least common multiple, both prime cases for the correction and the restriction on the height. They reject an assumed common multiple, a missing least multiple and native multiplicity arithmetic.
- **Common prime support.** The tests trace the exponent remainder, two-prime classification, both summand orders and power comparison. They check the quantifiers and distinguish the restricted bound from the open linear estimate. They reject an assumed threshold, missing support and neighbor proofs, and native digit arithmetic.
- **Prime support and height intervals.** The tests trace the binary branches, both cross products, width, quotient and first label. They distinguish the count of pairs and exponents from the full labelled count. They reject native digit suppliers, an assumed remainder bound and assumed absence of the first omitted label.
- **Odd powers and the next exponent.** The tests trace the two residues, repeated prime factors of the degree, new prime growth, the example with quotient $7^2$ and the order of the coefficient and degree choices. They check the comparison for arbitrary pairs and reject native tallies, an assumed excess bound, an assumed shared degree and assumed absence of the remaining pairs.
- **Power differences.** Tests trace the first simultaneous period, both squarings, transfer to every input, the cutoff product and the quotient recurrence. They check both prime-power readings and reject an imported period, an assumed representation, an assumed coprimality claim, assumed prime-power detection and an assumed bound on repetitions.
- **Simultaneous repetitions.** The tests check the two gap readings, disjoint prime degrees, all positive prime powers, the common coefficient and both directions of the restricted comparison. They trace the witnesses for arbitrary cutoffs and reject a native supplier, assumed separation, an assumed square witness and an assumed estimate.
- **Four residue readings.** Tests trace the choice of one exponent before the base and modulus, the consecutive gcds, the prime-power split and transfer from an isolated return. They reject an assumed exclusion, an assumed gcd split and a native supplier for the simultaneous power.
- **Two prime factors and cube heights.** Tests trace the two sides of a cutoff, the short cofactor, the exact multiplicity in the family, the four factors of the power gap and both transfers of the estimate. They reject assumed bounds, a missing family proof, an assumed prime cutoff and native arithmetic in the factorization.
- **Intervals of agreement.** The tests trace both ways of recovering a height, the finite union over supports, the common base, the two strict comparisons and the searches for a sum and an empty block. They reject assumed stability, a missing support split, an assumed width and native search arithmetic.
- **Quarter-turn return.** Tests trace the paired motion, both directions of the unit reading, the placement of the positive input, the height nine calculation and exclusion at three. They reject an assumed input and a native calculation.
- **Residues of divisor squares.** The tests trace odd quotients through squaring, the two lifts, the choice of the index, the common modulus, the observation on one input and the family starting at nine. They reject a native power, assumed coverage, a missing divisibility proof and an assumed divisor bound.
- **Prime factors of the least input.** The tests trace first appearances, the two powers, the prime return, the origin of each factor in the common divisor, the gcd of squares and the order of the modulus and threshold choices. They reject native prime arithmetic and assumed prime sources or size bounds.
- **Repeated prime factors of the least input.** Tests trace both cancellations in the odd exponent rule, the actual coprime factors, the common product before all degrees, the comparison removing the lost prime, the count of distinct primes and the example from nine. Negative controls reject an assumed repetition, a native limit, an assumed prime power bound and a supplied exponent.
- **Finite tests for simultaneous powers.** Tests trace the odd predecessor, the threshold for one degree, the first eligible index, the join of passing candidates, exact divisibility for arbitrary products, the unit and height nine. They reject a native scan, an assumed selection, a missing join and an assumed power bound.

- **Symmetric Gaussian squares.** Tests follow both parities, row agreement under exchange, the exact radical, the strict comparison and both directions of the identification. They check when the coefficient and the square are chosen and reject native arithmetic, an assumed strict comparison and an assumed common return.
- **Gaussian lifts.** Tests trace the three readings, exact residual product, bounded decision, coding, product of distinct heights, reduction of the input, order of witnesses and descent to the starting sum. They reject a native scan, an assumed reading and an assumed small input.
- **Full returns.** Tests trace the paired motion, residue scan, removal and recovery of common factors, construction of the greatest gcd, order of witnesses, norm descent and examples across indices. They reject a native search, an assumed common output and an assumed norm root.
- **The least input.** Tests trace the gcd calculation, changes at a single height, stabilization at the input’s square, both squaring identities, the short interval and the order of the parameters. They reject assumed stabilization, assumed coprimality, an assumed fixed exponent and a native minimum.
- **One common column.** Tests trace the contact at the unit image, the choice of column before every height, the exact height identification, the proof through each cutoff and the failure for the linear comparison. They reject an assumed global column, a missing contact proof and native cutoff arithmetic.

After an intentional change use `python3 -B abc/check_abc.py --record` to replace the ledger after a successful audit, regenerate with `python3 -B abc/report.py --write` and rerun the checks. Keep the datum lock at the original reference.
