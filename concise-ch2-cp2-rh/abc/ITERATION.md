# Recovering the multiplier from repeated readings

**The radical is the least positive multiplier whose iterates ever admit the unit gap.** The [public comparison](AbcMotion.lean#L20) also gives the entire set of multipliers that do so. The [second application](AbcSecondLaws.lean#L19) gives a uniform abc estimate when the two larger terms have cube-free product. The unrestricted estimate remains open.

## What is chosen

We chose to compare the same gap under repeated applications and to ask which positive multipliers ever admit the unit gap. The two return equalities do not specify this investigation. Fix the question and the original three images, and the least positive multiplier is determined up to row equality. The later choice of a cutoff for an estimate is separate.

### Where the radical enters the proof

1. **Define the observation.** The only declarations from this package needed to state the test are [the gap with both coefficients retained](AbcGapProbe.lean#L19), [simultaneous acceptance](AbcAccept.lean#L21) and [iteration](AbcReaches.lean#L21). The [images](AbcGapImage.lean#L20) supplied to it come from motions sending the same unit to the three terms. No prime test occurs in the observation.
2. **Construct the comparison row independently.** The [radical existence proof](AbcRadical.lean#L108) constructs a row from prime visits. Its [characterization](AbcRadical.lean#L114) assigns one visit to each prime present and zero to every other prime. Neither proof uses gap acceptance or iteration.
3. **Identify the two readings.** The [least multiplier theorem](AbcReaches.lean#L48) uses [a package of facts about the triple](AbcPoint.lean#L18) that includes its radical. [The witness proof](AbcPoint.lean#L24) supplies these facts for every admissible pair. The theorem compares the observation to that constructed row. It proves that the test succeeds there and that every successful positive multiplier is at least as large.

The [public proof](AbcReturn.lean#L33) obtains all three steps from the same solution. The [dependency checks](test_abc.py) trace the definitions and proofs separately. No bound on heights, grouping of factors or digit expansion is needed for this identification.

## The multiplier can vary

Start with the recovered positive coprime sum $a+b=c$. Write $n=abc$. Let $A,B,C$ be the images of the counting rows under paired motions sending the unit to $a,b,c$. [Such motions exist](AbcGapImage.lean#L23). Every choice of them gives the same three membership tests by rows.

The [gap of two multiples](AbcGap.lean#L56) has two readings. The gap between $aq$ and $bp$ also occurs between $a(p+q)$ and $cp$. In either order call it $g$. The earlier [three-image argument](README.md#what-the-three-images-determine-together) used the radical to move the coefficients. Here we revisit that choice. For **every** count $s$, [test](AbcAccept.lean#L21) whether some witness of the gap has

$$ A(sp),\qquad B(sq),\qquad C(s(p+q)). $$

Every count $g$ [has witnesses](AbcGapProbe.lean#L25) for every $s$. Since all three tests on those witnesses act on the same scaled gap, [every witness gives the same answer](AbcGapProbe.lean#L43). Write $T_s(g)$ for acceptance. [Combining the readings](AbcAccept.lean#L24) gives

$$T_s(g)\quad\Longleftrightarrow\quad n\mid sg.$$

Thus [composition](AbcAccept.lean#L41) gives $T_{st}(g)\iff T_s(tg)$. There is a unique positive row $u_s$ whose multiples are the accepted gaps. [The proof](AbcResidual.lean#L19) constructs $d=\gcd(n,s)$ and $n=du_s$, $s=dt$, with $u_s$ and $t$ coprime. It uses the common-divisor test after scaling by $g$ and then cancels $d$. In particular $u_0=1$. [Applying a second multiplier](AbcAccept.lean#L78) reads the image of $u_s$ in exactly the same way. The new generator is obtained by dividing $u_s$ by its common divisor with that multiplier.

### What the combined answer loses

The formula for $T_s(g)$ depends only on the product $n$. For example, the coprime sums $1+5=6$ and $2+3=5$ both have product $30$. For every $s,g$ they give the same yes or no answer to the combined test, although their heights are different. The separate images distinguish these sums. This arithmetic illustration is outside Lean. It explains why the size comparisons below use the actual summands again. It gives no counterexample to abc.

## Which multipliers eventually admit the unit?

[Ask whether](AbcReaches.lean#L21) $T_{s^j}(1)$ holds at any count $j$. The question uses the original images, the unit and repeated multiplication. Its definition contains no primes, radical or answer about multiplicities.

If the unit is admitted, $n\mid s^j$. Every immediate prime image containing $n$ then contains $s$. Hence the [intersection generator](AbcRadical.lean#L18) $r$ divides $s$. Conversely, if $r\mid s$, every prime in $n$ is present in $s$. Counting all prime steps in $n$ gives [one exponent that works for all such multipliers](AbcEventual.lean#L44), since each individual tally rises by at most one per step.

[The equivalence](AbcReaches.lean#L33) therefore gives all the multiples of $r$. Zero passes but is excluded when asking for a **positive** minimum. [That minimum](AbcReaches.lean#L48) exists and is $r$ up to row equality. The test does not identify a unique motion or a unique witness of a gap.

[Exactly which indices work simultaneously?](AbcReaches.lean#L71) An index $j$ works for all eventual multipliers if and only if every prime multiplicity in $n$ is at most $j$. A failing index fails already at $s=r$. The total number of prime visits is a sufficient index. This index depends on the triple. It gives no uniform height estimate.

## What the second application forces

For any positive $s$, suppose $T_{s^2}(g)$ holds for some $0<g\le a,b$. Then

$$ (ca)g\le abc\le s^2g,\qquad (cb)g\le abc\le s^2g. $$

[Cancel the positive gap and add](AbcGapSize.lean#L35). The sum gives $c^2\le 2s^2$. Consequently $c\le 2s$, so [one multiplier](AbcSecond.lean#L21) $2^k$ works in $c^k\le 2^k s^{k+1}$ for every triple in this case. Requiring a positive gap prevents the zero witness from certifying every triple.

At $s=r$, testing the unit on this second application is [equivalent](AbcSecond.lean#L70) to cube-freeness of $abc$. Other gaps give more. Write $m$ for the product of $c$ with the larger summand. The smaller summand $g$ satisfies $mg=n$. [Its acceptance](AbcLarger.lean#L50) is exactly $m\mid r^2$. [Cube-freeness of $m$ suffices](AbcPairCube.lean#L19). Thus the [uniform bound for this class](AbcPairUniform.lean#L20) places no restriction on multiplicities in the smaller summand. Both orders and the tie are covered.

For example, outside Lean, $8+9=17$ gives $n=1224$, $r=102$ and $m=153$. The unit fails at the second application since $8$ does not divide $102^2$. The gap $8$ succeeds since $153$ divides $102^2$. In fact the least accepted positive gap at that step is $2$.

## A cutoff for the comparison with multiplier one

For $s^{k+1}<c^k$, a small positive gap would give

$$ c^2(c^k)^2=(c^2)^{k+1}\le 2^{k+1}(s^{k+1})^2<2^{k+1}(c^k)^2. $$

[Cancellation](AbcCutoff.lean#L44) yields $c^2<2^{k+1}$. At or above that threshold, [every accepted positive gap](AbcSecond.lean#L49) exceeds at least one summand. It suffices to check [the least gap](AbcCutoff.lean#L28). If $s$ eventually admits the unit, [a prime cube must already divide the larger pair's product](AbcLarger.lean#L64). The proof produces the prime, its multiplicity and the actual cube.

## Using the extra power in the target

Write $v=s^2$. The argument comparing both summands at the same gap also works if we move the coefficients once more by a positive count $q$. If $T_{vq}(g)$ holds for $0<g\le a,b$, it gives $c^2\le 2s^2q$. Raising to the target exponent gives

$$ (c^k)^2\le 2^k(s^k)^2q^k. $$

Whenever $q^k\le s^2$ the right side is at most $2^k(s^{k+1})^2$. Since $2^k\le(2^k)^2$, [comparison of the squares](AbcSquarePower.lean#L19) gives the [same multiplier](AbcFurther.lean#L39) $2^k$ for every such $q$. We chose this sufficient cutoff for $q$ to use the extra power in the target. The proof uses count powers only and makes no claim of optimality.

For $s=r$ take the smaller summand as $g$. The test then asks whether the larger pair product $m$ divides $r^2q$. [The exact least positive factor is constructed](AbcPairResidual.lean#L19) for every triple,

$$ q_0=\frac{m}{\gcd(m,r^2)}. $$

All feasible factors are multiples of $q_0$. Some feasible positive factor has $q^k\le r^2$ exactly when $q_0^k\le r^2$. This condition suffices for $c^k\le 2^k r^{k+1}$. No multiplicity cap is part of this test.

For an illustration outside Lean, $1+8=9$ has $r=6$, $m=72$ and $q_0=2$. The larger pair contains a prime cube, yet $2^k\le36$ at indices one through five. At $k=6$, only $q=1$ has $q^6\le36$ among positive counts. Only $g=1$ fits both summands, and $72$ does not divide $36$. This gives an instance of the remaining case below. The estimate with multiplier $2^6$ still holds since $9<2\cdot6$.

## What is left for ordinary abc

The [remaining question](AbcOutside.lean#L21) asks for one positive multiplier $H_k$ at each positive index $k$. It must give $c^k\le H_k s^{k+1}$ for every coprime positive sum and every positive $s$ with both of the following properties.

1. Some iterate of $s$ admits the unit gap.
2. For **every** positive $q$ with $q^k\le s^2$, every positive gap admitted at $s^2q$ exceeds at least one summand.

The same three motion images must be used throughout. The unit is [always allowed](AbcFurther.lean#L26) as $q$, so the second property implies the earlier prime cube obstruction. [The residual of the larger pair](AbcFurther.lean#L63) must also satisfy $(m/\gcd(m,s^2))^k>s^2$. Failure of a single sufficient test does not imply the two properties.

[Both implications](AbcOutside.lean#L99) hold at the same index. The ordinary multiplier works here because $r\mid s$. Conversely take $s=r$. If $2^k$ fails on a triple, [all the tests in the second property must fail to find a small positive gap](AbcOutside.lean#L54). The proposed $H_k$ would then work on that triple. Consequently $H_k+2^k$ works on every triple. The proof makes no choice of a preferred coefficient pair and needs no decision procedure for the entire family of $q$.

## One family misses all the allowed tests

[The same triple works at every index $k\ge 2$](AbcFaceOutside.lean#L45). Choose any count $L$. The [construction](AbcFaceGrowth.lean#L18) supplies a coprime sum $1+b=c$ with $c>Lr$ and $c>9r$. Every prime dividing $c$ divides $3$. The radical $r$ is still the least positive multiplier whose iterates admit the unit gap. To show that an iterate succeeds, [the proof](AbcEventual.lean#L44) derives a bound on multiplicities from the factor length of this particular product. The length can vary with the sum.

Take any positive gap $g$ admitted at $r^2$. Then $c\mid r^2 g$. Every prime dividing $bc$ divides $3b$, so $r\mid 3b$. Now $c\mid 9b^2 g$. Since $b$ and $c$ are coprime, [cancel $b$ twice](AbcFaceDivisor.lean#L19) to obtain $c\mid 9g$. This forces [every such $g$ to exceed $r$](AbcFaceOutside.lean#L19), since $9r<c$.

For $k\ge 2$, a positive $q$ with $q^k\le r^2$ satisfies [$q\le r$](AbcFacePower.lean#L18). If a gap $g$ within both summands were admitted at $r^2 q$, then $g\le 1$ and composition would admit $qg\le r$ at $r^2$, a contradiction. The [proof](AbcFaceOutside.lean#L57) uses the same images throughout.

Thus the remaining class contains sums with arbitrarily large $c/r$ even when every allowed $q$ is tested. This says nothing about unboundedness of $c^k/r^{k+1}$ at a fixed $k$. The uniform estimate for that class remains open.

The [distinct-prime calculation](DISTINCT.md#the-family-that-misses-the-gap-tests) applies to the same squaring construction. At every step from index $54$ in the sequence starting at $9$, all the tests above miss a small gap. A uniform bound on the odd part of the predecessor would suffice for these heights.
