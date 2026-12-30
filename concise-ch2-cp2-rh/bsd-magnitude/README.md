# How much signed cancellation is required?

**The [general internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open.** The datum fixes enough of the prime entries to prove that **taking absolute values before the two scans cannot give the required depth-zero bound**, for every nonsingular equation in the question. The [review of shared constraints](REVIEW.md) traces where the choice of observations enters and which conjunctions already determine their values.

[bmag_return](BMagReturn.lean#L58) takes the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). It derives [BMagResult](BMagReturn.lean#L23) before applying the membership rule. [bmag_model](BMagModel.lean#L21) gives a closed instance. The proof keeps the [earlier conclusion](../bsd-lifts/BLfReturn.lean#L23) and its hypotheses on possible extensions intact. No choice of a free point, rank or growth rate is needed for the magnitude estimates.

## One row, two sums

Fix any whole $A,B$ with nonzero [mask](../bsd-general/BUMask.lean) $h$. Write $F$ for the [original coefficient](../bsd-general/BULocal.lean#L26), $D$ for its divisor pass, and

$$
P_G(n)=\sum_{j\le n}G(j),\qquad
T_G(n)=\sum_{j\le n}(n+1-j)G(j).
$$

The notation abbreviates the existing first and second scans over positive indices. The statements in Lean use counts and multiplication to express each bound. For instance $T_F=o(n^2)$ means that for every positive count $k$ there is a cutoff after which $k|T_F(n)|\le n^2$ at **every** endpoint.

| Reading | What follows |
|---|---|
| Any depth $i$, $G=D^iF$ | [bmag_small](BMagShift.lean#L101) gives $P_{\lvert G\rvert}(n)=o(n^2)$. [bmag_shift](BMagShift.lean#L46) bounds all shorter prefixes of any sufficiently long shifted interval of length $\ell$ starting after $z$, at scale $\ell(z+\ell)$. |
| Original row | [bmag_large](BMagObstruction.lean#L81) rules out $P_{\lvert F\rvert}(n)=o(n)$. The first scan can pass the square bound and still fail the linear bound. |
| Original row, double total | [bmag_flat](BMagFlat.lean#L22) and the preceding result rule out $T_{\lvert F\rvert}(n)=o(n^2)$. For a nonnegative row $H$, the last $n$ terms of the double scan through $2n$ already contribute at least $nP_H(n)$. |
| If $T_F=o(n^2)$ | The positive and negative parts separately fail the linear first-scan test, and even allowing either sign to pass at each endpoint cannot give eventual square bounds at every magnification. |

The last row is conditional. [bmag_parts](BMagSigns.lean#L55) uses the existing positive-part reading cleared by its own index. The weight is then one. With $U=\max(F,0)$ and $V=\max(-F,0)$ the same entries give $F+V=U$ and $U+V=|F|$. [bmag_signs](BMagSigns.lean#L79) applies these equalities under the scans. [bmag_together](BMagTogether.lean#L24) rejects the following assertion under signed thinness

$$
\forall k>0\ \exists c\ \forall n\ge c,\qquad
  kT_U(n)\le n^2\ \lor\ kT_V(n)\le n^2 .
$$

The endpoints are positive. The rejected assertion allows the cheaper sign to change with $n$. The proof gives a negation directly, without extracting a sequence of bad endpoints.

## How distinct inputs force mass

The answer uses the prime recurrence already present in $F$. At a retained prime $p$, write $a=F(p)$. [bmag_primes](BMagPrimes.lean#L46) uses the [earlier saving](../bsd-collisions/README.md) to supply one positive $t$ such that every prime outside its divisors is retained and satisfies $a=0$ or $p\nmid a$. The exception is used only to choose inputs to a lower bound. **All totals still use the original mask.**

1. At $p\nmid a$, reduction of the recurrence modulo $p$ preserves nonvanishing at every exponent. At $a=0$, the even powers have $F(p^{2j})=(-p)^j$. [bmag_local](BMagLocal.lean#L86) supplies the nonvanishing and the two possible signs needed below.
2. Take $n$ coprime to $t$. Put every whole prime power of $n$ whose first entry is zero into $d$, and the remaining prime powers into $c$. Thus $n=cd$. [bmag_pair](BMagPair.lean#L23) sends $n$ to $m=nd=cd^2$. Here $F(m)$ is a nonzero multiple of $d$, so $|F(m)|\ge d$. [bmag_unique](BMagUnique.lean#L51) recovers the input row from the output row even when the representatives differ.
3. Put $s=t+1$ and $n=tk+1$. For $1\le k\le x$ we have $n\le sk$, $m\le(sx)^2$ and $m\le sk|F(m)|$. Because the images are distinct, [bmag_pack](BMagPack.lean) can count each contribution once. [bmag_cover](BMagCover.lean#L26) yields

$$
\sum_{k\le x}\frac1k
\ \le\ s\sum_{m\le(sx)^2}\frac{|F(m)|}{m}.
$$

Both sides in Lean are multiplied by the same clearing $L$. [bmag_rule](BMagRule.lean) works for every covering multiple, using the existing multiplication rule. The scale $s$ is fixed before choosing $x$ or $L$.

## Why the bound fails

Let $U(x),V(x)$ denote the left and right sides of the last inequality after clearing. Suppose $16s P_{\lvert F\rvert}(n)\le n$ for all $n$ beyond a fixed cutoff. Start at a positive $x$ with $m=(sx)^2$ beyond that cutoff. When $x$ doubles, $m$ quadruples. [bmag_step](BMagStep.lean#L23) gives

$$
4\bigl(U(2x)-U(x)\bigr)\ge 2L,\qquad
4\bigl(V(2x)-V(x)\bigr)\le L.
$$

The first bound counts $x$ new terms each at least $L/(2x)$. The second bounds the new reciprocal weights by $1/m$ and uses the supposed prefix bound at $4m$. [bmag_start](BMagStage.lean) pays for the initial right side with a fixed multiple $cL$ before choosing a clearing. [bmag_grow](BMagLead.lean) proves that after $j$ doublings we have $jL+4V\le cL+4U$. The induction uses the final clearing at the earlier endpoints. A positive common multiple exists for every finite endpoint. Taking $j=c+1$ contradicts $U\le V$. This proves [bmag_obstruction](BMagObstruction.lean#L23) at the single magnification $16s$.

## A finite example

On $y^2=x^3-x$, the entries at 7 and 13 are zero and 6 respectively. The input $91=7\cdot13$ goes to $637=7^2\cdot13$, whose entry is $-7\cdot6=-42$. Only the exponent at 7 doubles. The input 25 stays at 25 even though its coefficient is negative. The choice uses the first entry at 5, which is nonzero.

At endpoint 1,000 the two double totals of the positive and negative parts are 666,280 and 663,848. The signed total is 2,432 and the double total of the magnitudes is 1,330,128. These numbers illustrate the cancellation the question asks about. The [finite diagnostics](readings.py) check the index map, the cleared inequality when the required indices fit, and the two identities at every prefix for four equations. They supply no premise to Lean.

## Verification

From the project root, run the two Lean commands in sequence under the shared guard

~~~sh
python3 -B bsd-magnitude/check_magnitude.py --build
python3 -B bsd-magnitude/check_magnitude.py --replay
python3 -B bsd-magnitude/check_magnitude.py --inventory
python3 -B bsd-magnitude/test_magnitude.py -v
python3 -B bsd-magnitude/review_magnitude.py
python3 -B bsd-magnitude/readings.py
~~~

The [fresh source log](../verification/bsd-magnitude/replay.txt) covers 1,697 modules, including 21 here. All 36 new theorems and five definitions reported no axioms. The shared guard discarded 17 interrupted object writes across 14 modules and repeated those compilations. The first kernel driver printed its results but the guard stopped it during shutdown when its memory check failed. No audit output from that attempt was accepted.

[resume_kernel.py](resume_kernel.py) rechecked all 1,697 module signatures and object hashes against the compiler, flags, patch, sources and imports. It ran a new kernel driver in a fresh directory under the same 9,536 MiB guard. The [successful rerun](../verification/bsd-magnitude/replay.txt#L6732) matched the three input domains to the lock, replayed 10,591 declarations in an empty kernel including 8,348 theorems, and rejected a corrupted proof of `bmag_return`. The [inventory](../verification/bsd-magnitude/summary.json) has 7,339 declarations and 5,907 theorems in the general proof, without Lean natural numbers or the concrete model. There are 82 inherited host declarations, 14 project primitives and 13 generated recursors in that proof. Elimination of these dependencies remains open.

The directions, views and selection files matched commit `4fe8bb34e` byte for byte. The datum lock and thermodynamics checks passed with 7 and 134 tests respectively. All 14 [package tests](../verification/bsd-magnitude/tests.txt) passed, including the saved inventory comparison, checks for extra premises and missing dependencies, and [finite calculations](../verification/bsd-magnitude/readings.txt).
