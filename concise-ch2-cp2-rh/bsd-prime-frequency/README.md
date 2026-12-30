# Prime divisors in the same signed table

**The [general internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open.**
Two consequences of the unchanged datum address different parts of the question.

* [bpf_depth](BPfDepth.lean#L50) detects the length of a given cube of
  successive free choices. When the length agrees with the layer of the
  signed table, almost every index has more than any fixed number of
  distinct prime divisors matching the cube. The converse uses the same
  cube and the same table.
* [bpf_rate](BPfRate.lean#L37) bounds the original signed totals through
  every earlier endpoint. The bound also holds with exactly the same
  constant after taking magnitudes. Lean proves those magnitudes fail
  the square-scale test at every layer.

The [entry](BPfReturn.lean#L66) uses the input of
[polar_select](../polarization/RHPolarSelection.lean#L46) verbatim.
[bpf_result](BPfReturn.lean#L53) retains the [previous result](../bsd-prefix-energy/BEnReturn.lean)
and proves the new conclusions before the recording rule is applied.
[bpf_model](BPfModel.lean#L21) gives a closed instance.

## What the datum already fixes

Fix the nonsingular equation, its [mask](../bsd-general/BUMask.lean) $h$
and [coefficient](../bsd-general/BULocal.lean#L26) $F$. Write $G=D^iF$,
where $D$ sums over divisors. The original first and second scans are

$$
P_G(n)=\sum_{a=1}^n G(a),\qquad T_G(n)=\sum_{j=1}^n P_G(j).
$$

[bu_reading](../bsd-general/BUReading.lean#L20) supplies every layer.
Two total tables of this equation agree exactly when their depths agree.
At a retained prime $p$ the grid count $N_p$ satisfies $N_p+G(p)=1+p+i$.
The table itself supplies $i=T_G(2)-2$ and $G(p)=\Delta^2 T_G(p)$.

Consider a [genuine cube](../bsd-cube/BCuDouble.lean#L43) with corner marks
$R$ and length $j$. At each successive adjoining the new point must pass
[BUFree](../bsd-general/BUSpan.lean#L41) **over the whole span so far**.
Let $c_p$ count the remaining affine hits after deleting the marked cells.
[BEnMatch](../bsd-prefix-energy/BEnMatch.lean#L23) reads $k=T_G(2)-2$ and tests

$$
c_p + 2^k + \Delta^2 T_G(p) = 1+p+k.
$$

[ben_nodes](../bsd-prefix-energy/BEnNodes.lean#L23) gives one finite
exclusion for this cube. Elsewhere $c_p+2^j=N_p$. Substitute this and
[$k=i$](../bsd-prefix-energy/BEnMatch.lean#L30) into the test. Its
left side minus its right side is exactly

$
\underbrace{N_p+\Delta^2 T_G(p)-(1+p+i)}_{0} + 2^i-2^j = 2^i-2^j .
$

This calculation pinpoints what survives the joint conditions. The
signed entry cancels against the grid count at each of these primes.
The remaining difference detects the length of a cube that already
satisfies the successive choices. Even perfect agreement here gives
no size estimate for the sum of signed entries across indices. The
[same tallies](../bsd-prefix-energy/BEnCompare.lean) can occur on
different spans.

## How the overlaps are counted

Write $X_t(a)$ for the number of distinct prime divisors of $a$ that do
not divide $t$. In Lean this is `BODiv (BPgUnit t)`. Let
$S_t(n)=\sum_{a\le n}X_t(a)$ and $Q_t(n)=\sum_{a\le n}X_t(a)^2$,
with positive indices throughout. The count for the original mask uses $t=h$.

1. [bpf_hit](BPfHit.lean#L38) shows that $X_t(pa)-X_t(a)$ is one exactly
   for a new eligible prime. Inserting its [entire power](BPfHit.lean#L53)
   into a coprime cofactor has the same effect. Thus at $25,35,175$ the
   counts for $h$ divisible only by 2 and 3 are $1,2,2$.
2. [bpf_turn](BPfFloorTurn.lean#L103) gives
   $S_t(n)=\sum_{p\le n,\ p\nmid t}\lfloor n/p\rfloor$ by reversing
   the two scans. For $m=\lfloor n/p\rfloor$,
   [bpf_floor_copies](BPfFloor.lean#L60) gives $p S_t(m)\le S_t(n)$.
3. [bpf_square](BPfCell.lean#L45) counts ordered pairs of divisors including
   the diagonal. The column of a retained prime is
   $\sum_{b\le m} X_t(pb)\le m+S_t(m)$. Multiply by $n$ and use
   $n S_t(m)\le (m+1)S_t(n)$. Summing the
   [column bounds](BPfMoment.lean#L24) yields [bpf_moment](BPfMoment.lean#L64).

$$
n Q_t(n) \le S_t(n)^2 + 2 n S_t(n).
$$

No independence hypothesis enters this estimate. Repeated visits to a
single prime and overlaps of different primes are distinguished before
any estimate on the coefficients.

## From matching primes to a density statement

For a test $C$ on primes and a fixed cap $r$,
[BPfFew](BPfFew.lean#L25) permits a unit at $a$ if every subcollection
of its prime divisors passing $C$ has size at most $r$. The precise Lean
test ranges over every positive $t$ for which every prime dividing $a$
but not $t$ passes $C$. For each such $t$ the count $X_t(a)$ must be at
most $r$. In usual finite counting language one can exclude the other
prime divisors by their product.

A zero is always permitted. This describes finite selections of qualifying
positions. The estimates hold for **every** permitted scan. There is no
need to assume that the prime test is decidable or to choose one
favorable list. The qualification and the optional zero apply only to
this auxiliary count. Every coefficient of $G$ remains fixed.

If $C$ holds outside the divisors of $t$, a charged index satisfies
$X_t(a)\le r$. [bpf_restore](BPfMask.lean#L22) bounds $X_h(a)$ there by
$r+t$. For any allowed first sum $Y(n)$, [bpf_few](BPfFew.lean#L40)
gives

$$
S_h(n)Y(n) \le 2(r+t+1)n^2 .
$$

The [original prime growth proof](../bsd-prime-growth/BPgPrefix.lean#L25)
gives $S_h(n)/n\to\infty$. Thus [bpf_flat](BPfFlat.lean#L23) gives
$Y(n)=o(n)$ for each fixed cap. [bpf_extend](BPfThin.lean#L22) pads
earlier finite selections with zeros and [bpf_thin](BPfThin.lean#L56)
bounds the double sums even when the selections differ between prefixes.

Conversely, if $C$ fails away from the divisors of $t$, all indices coprime
to $t$ have no passing divisors. [bpf_dense](BPfDepth.lean#L22) uses the
existing [nonfading result](../bsd-paired-powers/BPyDense.lean) on these
indices. This rules out fading of the exception count for every cap.

[bpf_chain](BPfDepth.lean#L70) and [bpf_independent](BPfReturn.lean#L24)
apply the two cases to the actual table. The first keeps the span fixed,
the second quantifies over the span. The cap is arbitrary and fixed before
the cutoff varies. These results use the length criterion of `ben_nodes`.
They add a quantitative estimate on the frequency of the matches.

## The signed bound and its limit

The [linear bound](../bsd-collisions/BCvPowers.lean#L45) and the
[prime-power estimate](../bsd-windows/BWnShiftSaving.lean) hold at every
fixed depth. Removing full powers one at a time gives
$(d+X_t(a))|G(a)|\le d c a$ for suitable positive $c,d,t$ in
[bpf_save_total](BPfSaving.lean#L39). Restoring the exceptional primes
in [bpf_mask](BPfMask.lean#L45) leaves a bound
$X_h(a)|G(a)|\le (d+t)c a$. The mask in the final measurements is $h$.

The common estimate [bpf_average](BPfAverage.lean#L25) applies both to
this calculation and to the count of exceptional indices. For $X=X_h$,
$S=S_h(n)$, $0\le y_a\le N$ and $X(a)y_a\le d' N$, it gives

$$
S \sum_{a\le n} y_a \le 2(d'+1)N n^2 .
$$

To see the cancellation, write $x=X(a)$, $y=y_a$. Multiply
$2S(nx)\le S^2+(nx)^2$ by $N-y$ and use the bound on $xy$ in the
remaining part. [bpf_young](BPfYoung.lean#L45) gives

$$
S^2 y + 2S n N x \le 2S n N d' + S^2 N + n^2 N x^2.
$$

On summing and using the ordered pair bound, the two copies of
$S^2 n N$ cancel. [bpf_cancel](BPfCancel.lean#L23) handles $S=0$ too.
Taking $N=1$ gives the exception estimate. Taking $N=cn$ and
$d'=d+t$ gives the [magnitude bound](BPfPrefix.lean#L24).

[BPfRate](BPfTotal.lean#L50) uses a single positive $K$ per equation and
layer, before either endpoint is chosen. For all $0\le j\le n$,

$$
S_h(n)\sum_{a\le n}|G(a)|\le K n^3,\qquad
S_h(n)|T_G(j)|\le S_h(n)\sum_{a\le j}|P_G(a)|\le K j n^3.
$$

In particular $T_G(n)=o(n^3)$. The same $K$ works for $|G|$, which
[bmd_uniform](../bsd-depth-mass/BMdUniform.lean#L26) proves fails
`BOThin`. That is a limit on inferring cancellation from this estimate.
It gives no counterexample for the original signed layer.

## Review of the conjunctions

The short version is that **the table is already fixed**. A shared
formula for the two kinds of growth is still needed.

| Declaration | What is fixed | What still requires proof |
| --- | --- | --- |
| [bu_unique](../bsd-general/BUData.lean#L45), [bo_total_iff](../bsd-order/BOBack.lean#L63) | The coefficient is unique up to row agreement, and two scans preserve and reflect agreement. | No estimate on the size of either table follows from uniqueness alone. |
| [bsr_match](../bsd-span-growth/BSrMatch.lean#L85) | Its first clause detects independence from a supported reading. | Its second clause requires a reading on the complement with the **same denominator**. Only the joint condition gives independence and fading. |
| [ben_chain](../bsd-prefix-energy/BEnNodes.lean#L58) | One table detects the length of a cube generated by successive choices. | A mere tally supplies no fresh choice over the preceding span. |
| [bpf_independent](BPfReturn.lean#L24) | Independence is equivalent to a cube whose exceptional indices pass `BOThin`. | The argument of `BOThin` is `BPfFew`. In [BOFades](../bsd-order/BOThin.lean#L27) it is $G$. |
| [bpf_rate](BPfRate.lean#L37) | Bounds apply to $G$ and $|G|$ simultaneously. | Reaching $o(n^2)$ requires an argument that uses signs. |

One can see the restriction already at cap zero. For a matched cube,
take $t$ from [ben_nodes](../bsd-prefix-energy/BEnNodes.lean#L23). A
charged index $a$ then has $X_t(a)=0$. If some prime dividing $a$ failed
to divide $t$, it would contribute one, contradicting
[bsz_scan_zero](../bsd-saturation/BSzScan.lean#L49). Thus the charged
indices lie inside [BFsInside](../bsd-finite-support/BFsBase.lean#L34)
for this $t$. This observation about support is a reading of the proofs.
It does not supply [BGeRead](../bsd-grid-rate/BGeWalk.lean#L32), which
first keeps the signed entries on a specified support, then takes a
divisor pass and tests a [scaled difference](../bsd-grid-rate/BGeBase.lean).
[bge_layer](../bsd-grid-rate/BGeLayer.lean#L22) requires the opposite
rate on the complement for the original next layer to fade.

The [paper's common-span argument](../../papers/bsd-compact-dual/tex/main.tex#L325)
presupposes two evaluations of the same span. Its
[local comparison](../../papers/bsd-compact-dual/tex/main.tex#L586)
identifies the curve at each prime. In the internal formulation, the
corresponding issue is what identifies the two *global tests* after
the curve and all its local counts have been fixed.

For instance, [bo_thin](../bsd-order/BOThin.lean#L36) transports fading
using agreement of the complete total rows. Already at one, the original
layer has [unit entry](../bsd-growth/BKCancel.lean#L71) and total one,
while the auxiliary selection can have total zero. Thus one cannot
silently apply this transport to the two arguments. The original
[one-step theorem](../bsd-general/BUClaim.lean#L37) isolates the remaining
work with no reference to the new count.

* At depth zero, [the empty chain](../bsd-general/BUChain.lean#L34)
  always exists. One needs $T_F(n)=o(n^2)$ for every nonsingular equation.
* At a successor, one needs $T_{DG}(n)=o(n^2)$ exactly when a
  [free enlargement](../bsd-general/BUChain.lean#L55) exists at depth $i$.

[review_prime_frequency.py](review_prime_frequency.py) follows the
types and definition bodies in the verified closure. Its
[report](../verification/bsd-prime-frequency/review.txt) includes the
first joint statements as well as the direct appearances of `BUBSD`.
All [ten theorem statements](../verification/bsd-prime-frequency/review.txt#L331)
that mention it directly give equivalences. The
[thirteen definitions](../verification/bsd-prime-frequency/review.txt#L424)
that use it directly also put it in equivalences.
Together with the [conjunction index](../bsd-prefix-descent/CONJUNCTIONS.md)
this makes the scope checks reproducible. This syntactic search cannot
decide every consequence of the proofs taken together.

## Finite example

For $y^2=x^3+8$ delete the single affine cell of $(-7/4,13/8)$ at
the retained primes through 1,000. The table at depth one matches all
166 such primes. At depths zero, two and three it matches none.
Depth zero still has the empty chain. This example tests a
particular set of marks, without identifying its span.

| Endpoint | $S_h$ | $Q_h$ | Indices with no retained prime | With at most one | With at most two |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 35 | 23 | 25 | 13 | 34 | 35 |
| 100 | 88 | 104 | 20 | 92 | 100 |
| 1,000 | 1,293 | 1,977 | 40 | 676 | 991 |

At depth one and endpoint 1,000 the signed total is $-13,222$.
The double total of magnitudes is $2,995,024$. The
[finite checks](../verification/bsd-prime-frequency/readings.txt)
include all endpoints through 1,000 on six equations, five layers and
both choices of signed or magnitude entries. They supply no proof data.

## Verification

The [build](../verification/bsd-prime-frequency/build.txt) recompiled all
22 new modules under the shared 9,536 MiB guard. All 51 theorems and six
definitions reported no axioms. The [datum and thermal audit](../verification/bsd-prime-frequency/audit.txt)
checks the locked inputs independently.

The [fresh replay](../verification/bsd-prime-frequency/replay.txt)
checked 2,359 compiled modules, matched the three entry domains with
`polar_select`, replayed 11,925 declarations, recorded 9,458 complete
theorem statements and rejected a deliberately corrupted proof of
`bpf_return`. Its general proof uses 8,673 declarations and 7,017
theorems without Lean natural numbers or the concrete field model.
The [inventory](../verification/bsd-prime-frequency/summary.json)
records the inherited logic, kernel digest and individual source hashes.
These are Lean checks within that foundation. All 18 [regression tests](../verification/bsd-prime-frequency/tests.txt#L21) passed.

From the compact-dual checkout, use the project guard for both Lean steps.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-prime-frequency/check_prime_frequency.py --build
python3 -B bsd-prime-frequency/replay_checked.py
python3 -B bsd-prime-frequency/check_prime_frequency.py --inventory
python3 -B bsd-prime-frequency/test_prime_frequency.py -v
python3 -B bsd-prime-frequency/review_prime_frequency.py
python3 -B bsd-prime-frequency/readings.py
```

The replay requires a complete hash-checked compilation cache. The
checker also supports `--replay` for a fresh elaboration and replay.
The [checker](check_prime_frequency.py) enforces the prior package
digest, verifies direct dependencies and tests that the overlap
calculation uses neither independence nor fading. The [tests](test_prime_frequency.py)
also check the binders, the row receiving each growth test, and coverage
of the joint statements.
