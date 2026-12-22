# Identifying abc in the recovered arithmetic

This is a reading of the existing [public result](AbcReturn.lean#L21). All variables below are recovered count rows. Equality means agreement of rows. The formulas use ordinary notation as a label for each internal relationship. They require no separate arithmetic library or map into a host number type.

## Which part is proved?

The [least multiplier](AbcReaches.lean#L48) is determined for every sum. The [common column theorem](AbcCommonHeight.lean#L56) identifies exactly what a proof of the uniform height estimate would require. Both statements use only the recovered rows.

Let $S_k$ consist of the heights at which some positive coprime sum has $c^k>r^{k+1}$. Write $M(c,v)$ when the column $v$ meets the count image and every image of the multiples of $c$. In both statements require $v$ to meet the count image even if the selection is empty.

| Statement at every positive $k$ | Lean status |
| --- | --- |
| $\forall H\,\exists v\,\forall c\in S_k,\ c\le H\Rightarrow M(c,v)$ | [Proved for any selection](AbcCommonColumn.lean#L45) |
| $\exists v\,\forall c\in S_k,\ M(c,v)$ | [Equivalent to ordinary abc](AbcCommonHeight.lean#L52), open |

The [range test from the special RH work](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/fe8b724b12f5a8f1963a34989a81b03f012052b8/concise-ch2-cp2-rh/odd-perfect-landau/OPBandReading.lean#L46) also chooses a value for a given range. In the [abc range test](AbcWindowLaws.lean#L19), two larger cutoffs give the same verdict at a height they both cover. This agreement leaves room for new selected heights later. For the [linear comparison](AbcCommonLinear.lean#L25), every cutoff has a common column and every candidate global column misses a later height. This example explains why passing to one column for the power comparison requires information specific to those powers.

## What the datum already identifies

Start with three images for a positive coprime sum. Which positive multiplier first allows a joint return of the unit gap after some number of iterations? [The return theorem](AbcReaches.lean#L33) and [the least multiplier theorem](AbcReaches.lean#L48) identify it exactly.

$$
\text{Some iterate of }s\text{ admits the unit gap}
\quad\Longleftrightarrow\quad
\exists j,\ abc\mid s^j
\quad\Longleftrightarrow\quad
r\mid s .
$$

The positive least such $s$ agrees with $r$. [The multiplicity theorem](AbcLaws.lean#L18) says that $r$ contains exactly one copy of each prime occurring in $abc$. This is the identification $r=\operatorname{rad}(abc)$, including arbitrary repetitions.

| Existing relationship | Ordinary reading |
| --- | --- |
| [Immediate proper image](../number-theory/CountImages.lean#L46) of a positive count | A prime and its multiples |
| [Joint intersection](AbcRadical.lean#L18) of the immediate images containing $n$ | The multiples of $\operatorname{rad}(n)$ |
| [Point](AbcPoint.lean#L18) | Positive coprime $a,b$, their sum $c$, product $n=abc$ and radical $r$ |
| [Reading](AbcPoint.lean#L59) | $x=c^k$, $y=r^{k+1}$, $z=dy$ |
| [A count fills the gap](../RHBounds.lean#L17) from $x$ to $z$ | $x\le z$ |
| [Uniform comparison](AbcPoint.lean#L79) | For every positive $k$ there is one positive $d=C_k$ working for all those sums |

The [point laws](AbcLaws.lean#L39) supply the point for every eligible pair and the readings for every proposed $k,d$. The [iteration bound](AbcMotion.lean#L47) concerns how many iterations suffice to recognize the multiplier at a given product. The height bound asks how small the first multiplier can be across different products.

## One column of the original relation

The [identification theorem](AbcCommonHeight.lean#L56) gives

$$
\mathrm{AbcUniform}\ \Longleftrightarrow\ \mathrm{AbcCommonTest}.
$$

The right side asks a question about $Q$. It uses recovered counts, sums, iterates, order, residue readings and the images of paired motions. Its definition uses no prime, coprimality, radical, height ceiling or uniform coefficient.

1. Fix a positive index $k$. [Select a height](AbcCommonHeight.lean#L18) $c=a+b$ when some positive base $s$ has $s^{k+1}<c^k$ and the [four readings](AbcWindowHit.lean#L20) succeed at some positive iterate $j$. The readings say that $s^j$ gives zero at $a,b,c$ and $a^j$ gives the unit at $b$.
2. For each selected $c$, take [any image](AbcGapImage.lean#L20) of the counts under a paired motion sending the unit to $c$. A column $v$ meets the image if some row $x$ of that image has $Q(x,v)$.
3. [Ask for one column](AbcCommonHeight.lean#L52) meeting the counts themselves and **every** such image. Each image may supply its own incident name. The column is fixed before the heights, bases, iterates or images are given. Including the counts themselves covers the empty family too.

### Why the identification is exact

[The two directions for a height](AbcCommonHeight.lean#L28) say that the selected heights are precisely those admitting a positive coprime sum with $r^{k+1}<c^k$. An isolated hit [transfers to the endpoint](AbcWindowEarly.lean#L20) at $c$, where the unit reading forces coprimality and $r$ divides $s$. In the other direction $s=r$ itself [passes all four readings](AbcWindowHit.lean#L70).

Now suppose $Q(u,v)$ for a count $u$. The blank has no contact, so $u$ is positive. If a height image meets $v$ at $x$, then $x$ and $u$ lie on the unit axis and touch the same column. The recovered incidence law **forces their rows to agree**. The [column reading](AbcCommonColumn.lean#L27) therefore gives exactly $c\mid u$ for every selected height. In particular $c\le u$. The [existing transfer](AbcTail.lean#L85) supplies $C_k=u^k$.

Conversely, [uniformity at index $2k+1$](AbcTail.lean#L56) bounds all the selected heights at $k$. The recovered [common multiple](../number-theory/CountInfinitude.lean#L18) through that bound supplies a positive row $u$. Any column it touches works for the whole family. This direction uses the assertion at all indices.

For example, at $k=5$ both $1+8=9$ and $3+125=128$ are selected. Their least bases are $6$ and $30$. Since the two height images consist of multiples of $9$ and $128$, a column meeting both has its incident count divisible by $1152$. A column touched by $1152$ works for these two heights. This example illustrates the identification and supplies no proof input.

## What the quarter-turn return identifies

The [quarter-turn construction](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/fe8b724b12f5a8f1963a34989a81b03f012052b8/concise-ch2-cp2-rh/odd-perfect-landau/OPColumnReturn.lean#L19) starts with an input $x$. A paired motion sends the unit to $x+i$, its inverse partner supplies the other factor, and the motion returns $n$. The [agreement theorem](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/fe8b724b12f5a8f1963a34989a81b03f012052b8/concise-ch2-cp2-rh/odd-perfect-landau/OPColumnMeasures.lean#L19) compares several readings on this same nonzero row. We use the [same motion formula](AbcColumnMotion.lean#L18) locally with no import from that branch. [The norm calculation](AbcColumnMotion.lean#L24) gives an output for every $x$ and every turn, and identifies all of its representatives by $n=x^2+1$.

What should we read at a selected height $c$? [The identification](AbcColumnUnit.lean#L50) is exact. Write $S_k$ for the heights selected at index $k$. Then

$$
\mathrm{AbcUniform}
\quad\Longleftrightarrow\quad
\forall k>0\;\exists x>0\;\forall c\in S_k,\qquad x^2+1\equiv 1\pmod c .
$$

The [Lean statement](AbcColumnUnit.lean#L18) puts $x$ before every turn, output and selected height. It uses the unit's own residue, so the reading also makes sense for modulus one. The turn and output exist. The input must be positive because $x=0$ would pass every test with a zero gap.

Both directions work for [any selection of heights](AbcColumnUnit.lean#L25).

* Given a common column touched by $u$, take $x=u$. Each selected $c$ divides $u$ and therefore $u^2$. Adding $u^2$ preserves the unit's residue.
* Given one such $x$, compare the return with the unit. Their positive gap $x^2$ belongs to every selected image. Any column touched by that gap works. For $S_k$ this gives $C_k=(x^2)^k$.

The distinction between the return and its gap is forced. [The sum $1+8=9$](AbcColumnNine.lean#L19) has radical six and $6^6<9^5$, so nine is selected from index five onward. [Three cannot divide $x^2+1$](AbcColumnTurn.lean#L18). Hence [no column touched by the return itself](AbcColumnContrast.lean#L21) can work for all those heights. For example, $x=3$ gives return ten and gap nine. This illustrates the unit reading for height nine alone.

For the two heights above, $x=3$ passes at nine and fails at 128. Taking $x=48$ gives the gap $48^2=2304=9\cdot256=128\cdot18$, so the return $2305$ reads as one at both heights. This illustrates the two tests alone. It makes no claim about the other heights through 128.

The [special RH return theorem](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/fe8b724b12f5a8f1963a34989a81b03f012052b8/concise-ch2-cp2-rh/odd-perfect-landau/OPColumnReturn.lean#L50) starts with $x$ and fixes the output row. The [agreement theorem](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/fe8b724b12f5a8f1963a34989a81b03f012052b8/concise-ch2-cp2-rh/odd-perfect-landau/OPColumnMeasures.lean#L19) compares readings of that output. The [abc column laws](AbcColumnContrast.lean#L43) additionally supply a positive input $x_H$ for the entire selection through each fixed cutoff $H$. **Does one positive input work through every cutoff at the same index?** The [least input theorem](AbcFirstFixed.lean#L18) gives an exact way to recognize success. Some positive $x$ must remain the least input at every cutoff from $x^2$ onward.

### Using the full return

[The restriction to attainable heights](FULL-RETURN.md) gives another exact identification with the same motion. Ask for one $x$ at each index such that for every $c\in S_k$ and every $y$,

$$c\mid y^2+1\quad\Longrightarrow\quad c\mid x^2+1.$$

Nine imposes no condition here. Every primitive sum of squares has a height that does occur, by the norm reading. [The descent](AbcReturnSquare.lean#L61) recovers the estimate for arbitrary sums from just the square roots of attainable selected squares. [One full return through each cutoff](AbcReturnPrefix.lean#L59) is unconditional. The witness over all heights remains open.

### Restricting the test to the actual lifts

[Three readings of each lifted square](THREE-READINGS.md) suffice to obtain a bound on the number of heights through each cutoff. The [identification](AbcTriShort.lean#L56) allows the input to vary with $H$ if it stays within $H$ and covers the selected lifts through $H^2$. The construction so far only bounds that input by a larger power of the cutoff.

### One square for each original height

[Placing the two summands symmetrically](SYMMETRIC.md) gives a square for every failing sum. It suffices that one full return cover a square from **one failing decomposition at each selected height**. The [equivalence](AbcMirrorLaws.lean#L20) allows the decomposition to depend on the output. The output must work at all heights at that index.

### Testing changes in one residue class

The [two identifications using primes](PRIME-CHANGES.md) ask how the least positive input changes. Only the prime factors congruent to one modulo a chosen power of two need to be controlled. [Each prime of that input](AbcRayBirth.lean#L59) occurs in a selected height. The criterion on changes includes repeated occurrences of primes that first appeared at an earlier height.

The [prime-power identification](AbcLayerPower.lean#L35) reads the $(n+1)$st copy of a prime in the least input from the $(2n+1)$st copy in a selected height. [One product through all doublings](PRIME-POWERS.md) gives a further exact comparison. Its prime powers are bounded individually. The uniform bound on the whole product remains open.

### A canonical input

[The first input theorem](FIRST.md) identifies a unique least positive input $X_k(h)$ through every cutoff $h$. Every passing input is a multiple of it. [The exact stabilization test](AbcFirstFixed.lean#L18) says that a common input at index $k$ exists exactly when some $x>0$ satisfies $X_k(h)=x$ for every $h\ge x^2$. The forward implication takes a common input, bounds the selected heights by its square and then chooses the least input covering those heights. The converse reads each height at a sufficiently large cutoff.

[The short interval identification](FIRST.md#the-open-step) allows a different input at each start and gives an exact criterion for how small those inputs must be. The unconditional bound still has an exponent that depends on the start.

### What a change of index forces

[The two squarings](RESIDUES.md) also give a different exact identification. At $j=2p(k+1)-1$ for $p=2^t$, one selected height at $k$ forces $p$ distinct divisor squares of a single passing input at $j$. Every lift of one specified residue occurs. [The residue criterion](AbcFanTest.lean#L41) asks whether, for arbitrarily high ratios $(j+1)/p$, one can choose the parameters before all windows so that full coverage fails in every sufficiently late window. [Lean proves the equivalence](AbcFanReturn.lean#L97).

## Which part is already proved?

For **every** selection of heights and **every** cutoff, [one column meets the selected images through that cutoff](AbcCommonColumn.lean#L45). The column can depend on the cutoff. The [stabilization theorem](AbcCommonColumn.lean#L71) says that a global column exists exactly when there is a cutoff after which every column that survived that prefix still works for all heights.

The distinction persists even for the same four readings. Replace $s^{k+1}<c^k$ by $ks<c$ and require the readings to persist at every simultaneous return above the height. For this family, [every proposed column meeting the counts misses a later image](AbcCommonLinear.lean#L25). Given an incident count $u$ and cutoff $h$, apply [the linear example](AbcWindowTest.lean#L20) at $u+h+k$. Its height exceeds both $u$ and $h$, which rules out contact at the proposed column. This disproves a general inference from success through every cutoff to a global column. It leaves the power comparison open.

[The interval theorem](QUIET.md) rules out changes over long stretches. For each positive $k$ and every sufficiently large $N$, some interval in $[N,2N)$ has length $I$ with $I^2>2N$. Every column surviving up to its start survives to its end, simultaneously at all indices through $k$. The interval theorem leaves open whether there can be further changes beyond every such interval.

### Finite identification of the simultaneous powers

The [simultaneous power tests](FINITE-POWERS.md) use the least input at several indices. For any fixed $h,V,Y$ with $V\ge2$ and $Y>0$, [one row](AbcLateRow.lean#L20) determines every passing product by divisibility. Each candidate $a\le Y$ uses only powers of two below $a^2$ at one index per degree. There are two distinct questions. [Lean determines this row](AbcLateRow.lean#L49) at each cutoff. [The growth comparison](AbcLateTest.lean#L19) quantifies over all sufficiently large cutoffs and remains open.

### Comparison with the other return proofs

* [The shared column construction](../shared/RHSharedPartner.lean#L38) fixes a contact path and a test. [The shared contact condition](../shared/RHSharedTests.lean#L13) makes it possible to pin pairwise witnesses to the same row. Here the paired motion changes with $c$. Agreement of incident counts follows once the common column is given.
* [The critical line](../incidence-line/RHIncidenceLine.lean#L61) supplies a mode for each Gaussian prime. [First encounters](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/fe8b724b12f5a8f1963a34989a81b03f012052b8/concise-ch2-cp2-rh/odd-perfect-landau/OPFirstRatio.lean#L19) give a selected input beyond each bound. Neither conclusion supplies a single column before every selected height.
* [The uniform exponent comparison](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/fe8b724b12f5a8f1963a34989a81b03f012052b8/concise-ch2-cp2-rh/odd-perfect-landau/OPOrbitUniform.lean#L21) applies when the divisor sum of a prime power is one less than twice a count, and a prime power dividing that count has divisor sum a power of the original prime. A general coprime sum supplies neither of these two divisor sum readings by definition. Applying the comparison here would require deriving both for the same candidate and transferring its conclusion to the selected heights.

* [The support count](AbcParcelLaws.lean#L32) bounds the number of sums in each interval for fixed support. [The count at a repeated part $z$](AbcSliceWideCount.lean#L22) gives $(W+1)^{K+1}<z^K$ under its support restriction. [The exclusion argument](AbcOutputRoot.lean#L20) needs $(W+1)^{K+1}\le z$ at $K=2k+1$ across all sufficiently large $z$. These are different bounds.

The [public conclusion](AbcCommonLaws.lean#L18) and [closed instance](AbcModel.lean#L18) include the identification, the prefix theorem and the linear obstruction. **The open implication is that the power comparison forces a common column for each positive index.** The [restricted estimates](AbcPairUniform.lean#L20) and the equivalences with [the two height tests](AbcReturn.lean#L31) remain available.
