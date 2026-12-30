# Two residue tests for repeated prime factors

[The comparison at the original sum](DIRECT.md) also applies when the endpoints have no prescribed residues. Its restricted square test uses the transfer in this chapter.

**Ordinary abc is open.** The [public laws](AbcFoldLaws.lean) prove three reductions and an exact way to read repetitions. The [last reduction](AbcFoldPrime.lean) uses only the primes of a root product and two comparisons of powers. The outstanding estimate is stated below.

The [odd-power calculation](ODD-LIFT.md) left sums without a sufficiently high power representation. Here we first transform **every** positive coprime sum. Choosing a degree and a cutoff is part of the question. The datum supplies the operations, the transformed sum and the comparisons at those choices. No preference for a particular degree is attributed to the datum.

## The new test

Fix a prime degree $d$ and write $H=d^2$. Use positive coprime counts $u,g$ with $u+g=v$. Require $u$ and $v$ to read as the unit modulo every positive count through $H$. Write

$$n=ugv,\qquad x=u^d,\qquad z=v^d,\qquad
a=\prod_{\substack{p\mid n\\p>H}}p.$$

Here $a$ is local to this test. Each prime occurs once. The [root data](AbcFoldSource.lean) and [divisibility test for $a$](AbcFoldRough.lean) use rows of the recovered arithmetic. The product notation abbreviates the common divisibility test.

For each prime $p$ and positive $j$, compare two pairs of powers. The [reading](AbcFoldReading.lean) requires

$$
p^j\mid U\quad\Longleftrightarrow\quad
p\nmid n,\qquad u^d\equiv v^d\pmod p,\qquad
u^{p-1}\equiv v^{p-1}\pmod {p^{j+1}},
$$

with all three conditions on the right required together. This test uses no radical of a powered sum. A positive $U$ [exists and is unique up to rows](AbcFoldSource.lean). Every divisor of $U$ reads as one modulo $d$.

For example, take $d=2$, $u=1$ and $v=49$. Both roots are one modulo each of $1,2,3,4$. We have $g=48$, $a=7$ and $v^2-u^2=2400$. The prime $5$ misses $ugv$ and the squares agree modulo $5$. The fourth powers agree modulo $25$ and differ modulo $125$, since $49^4$ leaves remainder $51$ modulo $125$. This gives one copy of $5$ in $U$. In fact $U=5$ by the factorization below. This is an arithmetic illustration. The Lean result quantifies over all the indicated rows.

## The estimate still needed

Let $\tau$ be the least positive simultaneous return exponent for all units modulo all positive counts through $d^2$. Put

$$j+1=4\tau^2d(d+1),\qquad \ell=2(j+1).$$

For every positive $k$, find **one prime $d>k$** and **one positive $N$** such that for all the root data above,

$$ vU>Na\quad\Longrightarrow\quad (vU)^\ell\le a^\ell v^d. $$

The [equivalence](AbcFoldPrime.lean) proves this statement in both directions **relative to ordinary abc**. It does not prove either assertion outright. In particular the order of the choices forbids selecting $N$ after seeing $u,g,v$. To refute this statement one would need a positive $k$ for which every prime $d>k$ and every $N$ admit a violating example. One large ratio at a single degree would be insufficient.

## How the two tests see every repetition

Write $x+y=z$. For all positive degrees, including composite degrees, [recover the roots and their gap](AbcFoldRoots.lean) from a qualifying sum. Coprimality of $x,y$ forces that of $u,g$. The gap $g$ divides $y$. For $gq=y$ the [quotient recurrence](AbcFoldQuotient.lean) gives
$uq\equiv du^d$ modulo every positive divisor of $g$.
In particular $q\equiv d$ at every positive modulus through $d^2$. The modulus $d$ gives $q=dE$. For $i\le d$, the modulus $di$ gives $di\mid d(E-1)$. [Cancelling $d$](AbcFoldResidue.lean) yields $E\equiv1\bmod i$.

A common prime of $E$ and $ugv$ must divide $g$, since it divides $y$ and misses the two endpoints. The quotient recurrence at this prime forces it to divide $d$, contrary to the unit reading of $E$. Thus [the two products are coprime](AbcFoldFresh.lean). Every prime through $H$ divides $g$. In particular all primes of $E$ exceed $H$. Let $t$ be the product of the distinct primes of $xyz$ above $H$. [Splitting their support](AbcFoldSplit.lean) now gives

$$y=gdE,\qquad b=\operatorname{rad}(E),\qquad E=bU,\qquad t=ab.$$

The [record](AbcFoldRecord.lean) constructs these factors before any estimate is used. [Strict power growth and cancellation](AbcFoldUnique.lean) fix $v,a,U$ up to rows even if the witnesses for the roots change.

Suppose now that $d$ is prime. A prime $p$ meets $E$ precisely when it misses $ugv$ and the powers $x,z$ agree modulo $p$. The forward direction [keeps every power of $p$](AbcFoldWitness.lean). The [converse](AbcFoldTest.lean) uses $d\mid g$ to exclude both factors of $gd$.

For such a prime the roots are distinct units modulo $p$. If $d$ missed $p-1$ it would be invertible modulo $p-1$. Raising the equal powers by this inverse would restore both roots, a contradiction. Thus [$d\mid p-1$](AbcFoldOrder.lean). [Prime induction](AbcStageGrowth.lean) extends the unit reading modulo $d$ to every divisor of $E$.

Write $p-1=dk$. The multiplier $k$ is positive and smaller than $p$. In passing from $z-x$ to $z^k-x^k$, the quotient recurrence at $p$ shows that the new quotient misses $p$. Consequently [all $p$-power divisibility tests agree](AbcFoldFermat.lean) on $E$ and $v^{p-1}-u^{p-1}$. [Removing the radical](AbcFoldPeel.lean) shifts the exponent by exactly one. This proves the two tests for every positive exponent without a bound on multiplicity. The same file proves that the positive prime-power tests determine a positive row.

## Why it suffices to study these sums

Start with an arbitrary coprime positive $a_0+b_0=c_0$. Fix any cutoff $H$ and any positive degree $d$.

1. [Construct a simultaneous period](AbcFoldPeriod.lean). A common multiple of the positive counts through $H$ works. Otherwise the first $n+1$ powers of a unit modulo some $n\le H$ would have distinct remainders below $n$. The proof uses the recovered pigeonhole argument and cancellation. [Testing the candidates](AbcFoldMinimumTest.lean) and [dividing by the first positive return](AbcFoldMinimum.lean) give $\tau$. The periods among counts are exactly its multiples.
2. Form $a_0^\tau+(c_0^\tau-a_0^\tau)=c_0^\tau$. The old product divides the new one. Every prime through $H$ [meets this product](AbcFoldHit.lean), either at an endpoint or by return of the two units.
3. Reorder the new sum as $a'+b'=c'$ with $b'$ odd. [The first square](AbcFoldOuter.lean) gives $A+B=C$ with $A=4a'c'$, $B=(b')^2$, $C=(a'+c')^2$. [The second square](AbcFoldInner.lean) gives $X+Y=Z$ with $X=4AB$, $Y=|A-B|^2$, $Z=C^2$. The opposite parities prevent a zero difference. Both constructions preserve coprimality. [The full preceding product divides $X$](AbcFoldCollect.lean).
4. Set $u=Y^\tau$, $v=Z^\tau$, $x=u^d$, $z=v^d$, and form the differences $g=v-u$ and $y=z-x$. No small prime divides $Y$ or $Z$. Hence $u,v$ return to one at every positive modulus through $H$, including prime powers. The [image theorem](AbcFoldSend.lean) gives $a_0b_0c_0\mid g\mid y$ and $c_0\le z$. This constructs a new sum from every starting sum. It makes no claim that the starting endpoints were already powers.

For any such trial, each positive modulus through $H$ divides $y$. The [product $B_H$ of the primes through $H$](AbcFoldBase.lean) and the large-prime part $t$ [satisfy exactly](AbcFoldExact.lean)
$\operatorname{rad}(xyz)=B_Ht$. Both factors are uniquely determined up to rows. A bound using the ordinary radical therefore gives a bound using $t$ with the coefficient multiplied by $B_H^{k+1}$. In the other direction one can replace $t$ by the full radical by divisibility.

For a degree $D$, [the power difference](AbcFoldDifference.lean) divided by the old gap is at most $D c^{D-1}$. The [radical comparison](AbcFoldPower.lean) gives at most $D r c^{D-1}$ where $r$ is the old radical. [Transferring the estimate](AbcFoldTransfer.lean) from index $D(k+1)-1$ to $k$ multiplies its coefficient by $D^{k+1}$. Each square passes from $2k+1$ to $k$ with unchanged coefficient. Combining $\tau$, the two squares and $\tau d$ gives the [index and factor](AbcFoldCost.lean)

$$j+1=4\tau^2d(k+1),\qquad F=\tau^{k+1}(\tau d)^{4\tau(k+1)}.$$

They are fixed by this construction before choosing the starting pair. No optimality is asserted. A trial estimate at index $j$ with coefficient $I$ gives an ordinary estimate with coefficient $IF$. Thus [each fixed cutoff and positive degree suffices](AbcFoldReturn.lean) if the trial estimate is available at every positive index.

## The remaining comparison in detail

For $H=d^2$ put $V=vU$. [Two bounds on the same quotient](AbcFoldRatio.lean) give

$$tV=avE\ \le\ az\ \le\ d\,tV.$$

The lower comparison follows from $q\le dv^{d-1}$. The other follows from the power gap $gz\le vy$. This also shows how much is already uniform.

* For **any** positive $N$, if $V\le Na$ then [$z\le Nd\,t$](AbcFoldBound.lean), independently of the roots and multiplicities. For each index $j$ this gives $z^j\le t^{j+1}$ once $z>(Nd)^{j+1}$.
* On the complementary range $V>Na$, the comparison $tV\le az$ forces $z>N$. For $L=J+1$, the [two exchanges](AbcFoldMeasure.lean) give
  $$z^J\le t^L\ \Longrightarrow\ V^L\le a^Lz\ \Longrightarrow\ z^J\le d^Lt^L.$$

Use $J=2j+1$, $L=2(j+1)$. Above $d^L$ the last estimate [implies](AbcFoldSlack.lean) $z^j\le t^{j+1}$. The [combined threshold](AbcFoldDemand.lean) can be taken as $(Nd)^{j+1}+d^L$. Conversely ordinary abc at a higher index gives a [threshold for the coefficient-one estimate](AbcFoldTail.lean) on every trial. Taking that threshold as $N$ works in the test because $V>Na$ forces $z>N$.

The [single-index reduction](AbcFoldReturn.lean) uses $k=d$ in the index formula. A threshold $T$ at index $j$ gives a uniform coefficient $T^j$ including the small heights. Transfer gives $FT^j$ at index $d$. [Lowering the index](AbcFoldLower.lean) gives the same coefficient at any requested $k\le d$. [Unbounded primes](../number-theory/CountInfinitude.lean) allow the choice of $d>k$ in the forward direction. [The test on the roots](AbcFoldPrime.lean) is equivalent to the trial comparison because [every root input gives a trial](AbcFoldAttach.lean), and conversely [every trial gives roots](AbcFoldRoots.lean).

## Proof boundary

All letters denote recovered counts and all equalities are by rows. Differences, quotients and products in this explanation abbreviate proved sum, product and divisibility relations. The public result uses [the unchanged input](AbcReturn.lean) and [the inherited closed instance](AbcModel.lean). The [dependency report](FOUNDATIONS.md) tracks remaining host rules. These constructions use no additional arithmetic library. The open estimate occurs only in equivalences. It has no supplier in the general result or the model. The tests and audit commands are in the [package overview](README.md).
