# What one successful depth forces on the original totals

[The general rank equality](../bsd-general/BUClaim.lean#L26) remains open.
The [direct result](BDvDirect.lean#L23) compares two actual divisor layers
of the same coefficient. For two distinct earlier layers, a single later
fade forces their signed totals to reverse order. No marked curve,
fitted list, assumed lower fade or freely chosen remainder enters this result.

## Which choices survive the conjunction?

Start at [polar_select](../polarization/RHPolarSelection.lean#L46). One
relation, one positive entry and two return equalities give the same two
tables used throughout. On a fixed short equation the [common section](../bsd-block/BBSection.lean#L24)
reads the difference $x^3+Ax+B-y^2$. The [point test](../bsd-general/BUDetect.lean#L21)
keeps the same rational pair as the prime changes. The [count](../bsd-general/BUCount.lean)
adds a unit for each hit on a prime grid and a further unit for infinity.
The recurrence reads this count. The [normalized prime edges](../bsd-block/BBProjection.lean#L22)
force the signed row at every positive index. Its [mask](../bsd-general/BUMask.lean#L25)
is fixed up to row agreement.

[BIvJoint](../bsd-inversion/BIvJoint.lean#L24) already places both tests
on the same row $H$. Agreement at one prime pins the depth. At that
depth it identifies independence with [constructing and fitting a
family of points](../bsd-signal/BSgRank.lean#L29) on $H$, and fading
with the square bound on $H$. These are two equivalences with
different right sides. Fixing $H$ leaves no parameter to adjust in
the signed totals. The [fit](../bsd-signal/BSgResidue.lean#L27)
checks divisibility for totals restricted to particular inputs.
The growth test controls the size of the full signed totals.

The choice to ask about short equations, [successive spans](../bsd-general/BUChain.lean#L20)
and [the square bound](../bsd-order/BOThin.lean#L20) enters the question.
The proofs above establish uniqueness of the readings once those tests
are specified. They do not derive that particular question from exact
return. In the earlier [common remainder test](../bsd-column-rank/BKrTogether.lean)
one value could be proposed at each endpoint. Here the actual scans of
the specified coefficient supply both remainders.

Write $F$ for [BUCoeff](../bsd-general/BULocal.lean#L26) and use the
[existing three scans](../bsd-order/BOScan.lean) in ordinary notation,

$$
G_0=F,\qquad G_{i+1}(n)=\sum_{d\mid n}G_i(d),\qquad
T_i(n)=\sum_{d=1}^n(n+1-d)G_i(d).
$$

Fading at $k$ means that for each positive count $m$ there is one cutoff
beyond which $m|T_k(n)|\le n^2$ at **every** positive endpoint.

### Does the joint prime test already prove the equality?

One apparent shortcut is [BWsRun](../bsd-depth-signs/BWsRank.lean#L22).
It tests many primes on the same chain. Its
[step](../bsd-paired-powers/BPySteps.lean#L43) requires the two points
of [BSgMeet](../bsd-signal/BSgMeet.lean#L22) in the challenger's span.
The second must stay outside the span enlarged by the first. By
[bsg_meet](../bsd-signal/BSgMeet.lean#L33) this recovers the actual
[freedom test](../bsd-general/BUSpan.lean#L41). Even one direction
can supply arbitrarily many [strict drops at fixed depth](../bsd-general/BUChain.lean#L72).

For the very same equation and nonzero mask,
[bwy_split](../bsd-weight-return/BWySplit.lean#L24) proves exactly

$$
\operatorname{BWsRun}(k) \iff
\operatorname{BUIndependent}(k) \land \operatorname{BWsRun}(0).
$$

[bwy_start](../bsd-weight-return/BWySplit.lean#L37) gets the second
factor from a fade at **any** depth. The first factor is still required.
In particular, starting with a fade at $k$ and using
[bws_chain](../bsd-depth-signs/BWsRank.lean#L34) would require the
very chain one wanted to recover. I found no proof of the eventual
square bound at $k$ from this run. This explains why keeping the
same prime and the same chain through every insertion did not settle
the question. It makes no assertion of logical independence.

The [moving prime test](../bsd-moving-prime/BMvMeet.lean#L23) puts a
point chain and a small total together at each late endpoint.
Its [computed meaning](../bsd-moving-prime/BMvMeet.lean#L33) under the
supplied prime restriction is $I(k) \land D(k)$, where $I$ means
independence and $D$ means fading. To get $I(k) \iff D(k)$ this way,
one would have to supply the joint test from each side separately.
At zero, [the result](../bsd-moving-prime/BMvReturn.lean#L46)
identifies that test with the unproved initial fade. Only the empty
chain is automatic.

**What if we impose both tests at once?** Fix one admissible prime
restriction and the same equation and depth $k$. The moving prime test
gives both $I(k)$ and $D(k)$. The latter gives the zero run by
`bwy_start`, so `bwy_split` supplies the run at $k$. Thus adding
the run to the moving prime test leaves that test unchanged.
Conversely, adding $D(k)$ to the run also gives exactly the moving
prime test, by [bws_rank](../bsd-depth-signs/BWsRank.lean#L47).
This is a logical consequence of the cited Lean statements. It
explains which conjunct is redundant and why the growth clause
survives. The [existing curve criterion](../bsd-weight-return/BWySplit.lean#L48)
still asks whether the run alone is equivalent to fading for all $k$,
together with a run at zero.

## A strict comparison

* For $i<j$, [bdv_two](BDvOrder.lean#L22) gives $T_i(2)<T_j(2)$
  unconditionally. The [value at two](../bsd-order/BOIndex.lean#L39)
  is $2+i$ at depth $i$.
* Suppose $i<j<k$ and only assume fading at $k$.
  [bdv_reverse](BDvLayers.lean#L56) gives a positive $n$ with
  $T_j(n)<T_i(n)$. This includes $i=0$. The first case compares the
  original row and its first divisor pass given a fade at depth two.
* In fact, for $j<k$ and any $i$, [bdv_order](BDvOrder.lean#L40) proves

$$
\left(\forall n>0,\ T_i(n)\le T_j(n)\right)
\quad\Longleftrightarrow\quad i=j
$$

under the same single fading hypothesis. This gives a direct obstruction.
If the totals of two distinct lower depths stay ordered at every
endpoint, every depth strictly above that pair fails. Testing a finite prefix cannot establish
such global order.

### Why the difference has to change sign

First [advance both rows together](BDvBack.lean#L49) by as many passes as
the later row needs to reach $k$. Addition of rows survives each pass
and both running sums. The later row now obeys the square bound on a
tail. The earlier row has [recurring one-sided comparisons](../bsd-excursion/BExBack.lean#L65)
and a [small first sum](../bsd-crossing/BCrDown.lean#L101) from the
remaining passes to $k$. [Crossing](BDvCross.lean#L48) puts both signs
inside the bound at one endpoint on that tail, at twice the requested
magnification. Subtraction and cancellation of the factor two give a
comparison on the difference. [Descent](../bsd-excursion/BExBack.lean#L23)
now applies to that difference through every preceding pass. Intersecting
two arbitrary sets of late successful endpoints would not justify this step.

For strict reversal put $R=G_j-G_i$. Apply this argument to the difference
of the **next** two rows. It gives recurrence on $DR$, with $D$ the original
divisor pass. At each prime, [the entry of R is live](BDvLayers.lean#L37)
because the unit contributes once per pass. [bdv_negative](BDvNegative.lean#L37)
uses a nonzero cleared prefix of

$$
\sum_{n\le r}\frac{T_R(n)}{n(n+1)(n+2)}.
$$

If the prefix already contains a negative total, the required endpoint
has been found. Otherwise its mass is positive. The [existing forced
comparison](../bsd-excursion/BExForce.lean#L65) with a multiplier of the
opposite sign gives a later negative total. The proof produces one reversal.
It gives no frequency of reversals.

## How the change appears at prime intersections

Take the positive depths $i+1$ and $i+j+1$. For a count $t$ split off
exactly the inputs $p$ prime with $p\nmid t$ **before the last pass**.
Let $U_t$ be the double total of the number of these distinct primes
dividing each index. For example the entry at 30 contributes three for
$t=1$ and one for $t=6$. Let $R_t(G)$ be the [actual complementary
total](../bsd-prime-growth/BPgBalance.lean#L21), which includes the unit,
composites and omitted primes. [bdv_prime](BDvPrime.lean#L32) gives

$$
R_t(G_i;n)+\underbrace{T_{i+j+1}(n)-T_{i+1}(n)}_{\delta(n)}
=R_t(G_{i+j};n)+jU_t(n).
$$

The endpoint and signed difference are fixed before $t$. The proof
supplies readings and covers every representative of them. For $j>0$
and one fade strictly beyond $i+j+1$, [bdv_excess](BDvPrime.lean#L57)
supplies one positive endpoint where $\delta(n)<0$ simultaneously
for all $t$. Thus the decrease in the remaining terms strictly exceeds
the entire gain $jU_t(n)$.

On $y^2=x^3-4x+1$ the [finite scan](../verification/bsd-depth-return/readings.txt)
first finds $T_2<T_1$ at 449, where $T_1=331$ and $T_2=275$.

| $t$ | $R_t(G_0)$ | $R_t(G_1)$ | $U_t$ | $\delta$ |
|---:|---:|---:|---:|---:|
| 0 | 331 | 275 | 0 | −56 |
| 1 | 312782 | 120364 | 192362 | −56 |
| 210 | 195747 | 121519 | 74172 | −56 |
| 449 | 312796 | 120379 | 192361 | −56 |

Every prime divides zero. The first row therefore keeps the entire sum
in the complement. [The finite tests](readings.py) check 252 pairs of
depths and 784,784 positive-depth splits through endpoint 1,000, on
seven equations. They make no assertion about fading on these examples.

## Growth on intervals

For $i\le j\le k$ and a fade at $k$, [bdv_runs](BDvRuns.lean#L30) gives,
for every $m,C>0$, arbitrarily late starts $n$ with

$$
m|T_j(x)-T_i(x)|\le x^2
\qquad(n\le x\le n+C\lfloor\sqrt n\rfloor).
$$

[bdv_flat](BDvFlat.lean#L24) subtracts changes computed at the same
start and offset. The [window proof](../bsd-windows/BWnFlat.lean#L88)
then extends a crossing of the difference to the stated interval.
Its start can depend on the pair and precision. Both totals could be
large there.

[bdv_mixed](BDvMixed.lean#L23) also handles the earlier split that
removes **every positive prime power**. For fixed $t>0$ restrict $G_i$
first to indices coprime to $t$. Split off its prime powers, leaving
the unit and the surviving indices with at least two distinct prime
divisors. Apply the last pass and both sums separately to get
$C_i$ and $V_i$. This split omits all inputs meeting $t$ and differs
from the prime-only split above.

From one fade at $k\ge j+1$, for $i\le j$ and any prescribed length,
arbitrarily late intervals satisfy
$m|(C_j-C_i)+(V_j-V_i)|\le x^2$ throughout. For $i<j$ the
[previous column estimate](../bsd-column-rank/BKrAcross.lean#L107)
and [bdv_drop](BDvDrop.lean#L56) give a positive exclusion $s$ before
choosing $k$. For each fixed positive multiple $t$ of $s$ and every
fixed $K$, arbitrarily late intervals of any prescribed length satisfy
$V_j(x)+Kx^2\le V_i(x)$. Both remainders come from the same equation
and exclusion.

## What remains open

[The original step theorem](../bsd-general/BUClaim.lean#L37) still
requires the eventual bound on $T_0$ and both implications between
the bound on $T_{i+1}$ and an extension over the actual preceding
span at depth $i$. The direct result compares two growth readings.
It assumes no rank information. The strict reversal uses a later
fade, and the interval result does not bound the starts uniformly
in the length. Neither supplies a first fade or a free chain.

## Verification

The [build](../verification/bsd-depth-return/build.txt) compiled all
13 new modules. The guard discarded three stopped attempts at
`BDvBack` and ran it again successfully. Each of the 23 theorems
and five definitions has an axiom report with no dependencies on axioms.

The [fresh replay](../verification/bsd-depth-return/replay.txt) verified
the compiled objects against all 2,531 sources and the inherited build
patch, replayed 12,251 declarations in an empty kernel, checked 9,725
theorem statements, and rejected a corrupted `bdv_return`. It compared
the three input domains of [bdv_direct](BDvDirect.lean#L61) and
[bdv_return](BDvReturn.lean#L28) with `polar_select`. The aggregate
general proof uses 8,999 declarations and 7,284 theorems without
`Nat` or the concrete field model. The [closed instance](BDvModel.lean#L21)
uses `polar_closed`. The [inventory](../verification/bsd-depth-return/summary.json)
records the 82 inherited Lean declarations and 14 project primitives.
Eliminating the host foundations remains open.

The [statement and proof review](../verification/bsd-depth-return/review.txt)
lists 32 innermost occurrences of independence with fading, including
the claim itself. This is a search for joint restrictions in the checked
closure. It cannot certify that no mathematical proof is possible.
The order proof depends on neither the independence test nor a
prime exclusion applied to its input. The growing interval proof
uses earlier estimates with exclusions internally. The aggregate
also retains the earlier results separately. The unconditional
inputs of the direct theorem do not make the fading hypotheses in
its conclusion automatic.

The [saved inventory check](../verification/bsd-depth-return/inventory.txt)
reproduced the theorem counts. All [23 package tests](../verification/bsd-depth-return/tests.txt),
[57 earlier BSD tests](../verification/bsd-depth-return/previous-tests.txt)
and [141 datum and thermal tests](../verification/bsd-depth-return/audit.txt)
passed.

Run these commands from the project root. The first two use the
shared single-process guard and a 9,536 MiB limit. The replay expects
the shared compilation cache, checks every object and recreates the
kernel driver. The inventory command checks the saved evidence.

```sh
python3 -B bsd-depth-return/check_depth_return.py --build
python3 -B bsd-depth-return/replay_checked.py
python3 -B bsd-depth-return/check_depth_return.py --inventory
python3 -B bsd-depth-return/review_depth_return.py
python3 -B bsd-depth-return/test_depth_return.py -v
python3 -B bsd-depth-return/readings.py
```
