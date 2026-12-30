# How much of the prime cube is needed to test the totals?

Keep the original coefficient $F$ of a nonsingular short integral equation, with its original omissions. Write $G=D^iF$ after $i$ divisor passes and put

$$
P(n)=\sum_{j=1}^n G(j),\qquad
M(n)=\sum_{j=1}^n P(j).
$$

The [growth test](../bsd-order/BOThin.lean) asks whether for every positive integer $m$ the bound $m|M(n)|\le n^2$ holds at every sufficiently large $n$.

**One fixed base is enough to test growth** at depth zero, at any independent depth, and at *every* depth once there is a single free enlargement. Choose any integer $p>1$, including a product of primes. For each fixed $c,m$ it suffices to check the original double totals at large indices $n$ for which

$$
d=p^k,\qquad d\mid n,\qquad d^2\le n\le c d^2
$$

for some $k\ge0$. The cutoff can depend on $c$ and $m$. For example $p=6$ follows the equal exponents of two and three. This works even though both primes are omitted from the original coefficient. Every term from 1 through $n$ still contributes to the scans. The [earlier slice theorem](../bsd-slices/README.md) instead fixes exponents in the summands and reads every endpoint.

[The result](BGrReturn.lean) leaves the [general equality](../bsd-general/BUClaim.lean) open. It does not establish cancellation on these indices. A single free enlargement already gives the estimates at all later depths, so the estimates alone do not count independent directions.

## How much can a coefficient grow?

[At depth zero](BGrInitial.lean), $|F(n)|\le n$ for every positive input. No rational point is needed. The omitted case gives zero. At a retained prime $p$, the two-ordinate bound on each abscissa gives $|a|\le p$ for $a=F(p)$. A single occurrence of $p$ uses the product rule. For $n=p^2b$, [combine two steps](BGrPair.lean) of the existing recurrence. With $U=pF(b/p)$ when $p\mid b$ and zero otherwise,

$$
F(p^2b)+aU=(a^2-p)F(b).
$$

By descent $|U|,|F(b)|\le b$. Since $p\ge2$ and $0\le a^2\le p^2$, we have $|a^2-p|\le p^2-p$. The resulting bound $(p^2-p)b+pb=p^2b$ closes the induction.

[One free enlargement](../bsd-growth/BKMarks.lean) supplies arbitrarily many distinct marks. Fix $i$ and use that fact at depth zero with margin $i+1$. At every retained prime outside a finite set it gives $a\le p-i-1$. [Two cases](BGrPrimes.lean) cover all powers of these primes.

* When $|a|\le p-i-1$, the [recurrence](BGrMiddle.lean) first bounds $|F(pd)|$ by $(p-i)d$ for every power $d$ of $p$. Each pass adds at most one to this multiplier.
* Otherwise $a=-x$ with $p-i-1\le x\le p$. Put $s=i+2$. For $p\ge 2(s+i+1)$ the [size calculation](BGrSize.lean) gives $s(x-s)\ge p$. The [successive entries](BGrNegative.lean) alternate signs, with each magnitude at least $s$ times its predecessor and at most the index. Each [prefix sum on this prime](BGrAlternate.lean) keeps the sign of its last term, has no larger magnitude, and lowers that ratio bound by at most one.

Thus $|G(n)|\le n$ [away from the exceptions](BGrRough.lean). For any exceptional prime the [bound on its powers](BGrLocal.lean) can double at each pass, independently of the exponent. [Removing the entire power](BGrGlobal.lean) before continuing through the other primes gives one positive $K$ with $|G(n)|\le Kn$ for **every** positive $n$. The coefficient row and its omitted primes have stayed fixed.

## Why a missed large total would persist

Choose a sign $k=\pm m$. If $kP(n)\ge0$, go right from $n$. If $kP(n)\le0$, go left. On either chosen side take an endpoint $b$ at distance $h$ with $4mKh^2\le n$. All entries used between $b$ and $n$ have magnitude at most $2Kn$. Applying [the interval estimate](BGrWindow.lean) first to the slope and then to the total yields

$$
kM(n)\le kM(b)+2mKnh^2.
$$

The [error](BGrBudget.lean) is at most $n^2/2$. Since $b\le2n$, a test $8m|M(b)|\le b^2$ would also give $kM(b)\le n^2/2$. Therefore if $kM(n)>n^2$, **every** such endpoint on that side fails the test at $8m$. The [two-sided conclusion](BGrCenter.lean) uses one endpoint on each side to handle either sign.

For sufficiently large $n$, [choose a power](BGrScale.lean) with

$$
4mK d^2\le n\le 4mK p^2d^2.
$$

The [neighboring multiples](BGrBrackets.lean) of $d$ are at distance at most $d$. Both [belong to the band](BGrMesh.lean) with $c=8mKp^2$, and both eventually exceed the cutoff for that fixed band. This proves [recovery](BGrRecover.lean). Restricting a successful test to any set of indices gives the other direction.

## Finite example

For $y^2=x^3-x$, $n=997$ and $p=2$, the [integer checks](readings.py) give $K=1$ through 1000 at each of these depths. With $m=1$, take $d=8$. The two neighbors are 992 and 1000.

| Depth | $M(992)$ | $M(997)$ | $M(1000)$ |
| ---: | ---: | ---: | ---: |
| 0 | 2608 | 2405 | 2432 |
| 1 | 434859 | 439115 | 441832 |
| 2 | 2888596 | 2920351 | 2939628 |

Both neighbors pass at magnification eight for depth zero. At depth one both fail at eight while the middle still passes at one. At depth two the middle fails at one. These are finite checks only.

## What the projection supplies

The [compact table](../bsd-block/BBReturn.lean) supplies the same cubic test for a rational pair and for an individual grid cell. The growth side uses the number of successful cells at each prime. The question suggested by the [prime cube](../bsd-slices/README.md) was whether one could follow a single growing direction of this existing arithmetic. The band in [BGrMesh](BGrMesh.lean) is a choice of indices for that question. The proof works for **every** base greater than one. It selects no distinguished base, cutoff or best multiplier.

The [public theorem](BGrReturn.lean#L61) starts with the three original inputs. It includes the previous result and keeps exactly the same mask, coefficient and divisor passes. The coefficient and scans are single valued up to agreement of rows. [bo_replace](../bsd-order/BOThin.lean) identifies the test on any such presentation of a layer with the original existential test at its depth. The count $K$ and the finite exceptional set are witnesses to bounds. They need not be unique. For a positive independent depth the last step gives an enlargement by [bu_advance](../bsd-general/BUChain.lean). At zero, the [empty chain](../bsd-general/BUChain.lean) and the direct coefficient estimate suffice.

The first unresolved implication already concerns the empty chain. Take $p=2$ and $K=1$. For each $m>0$ we need $8m|M(n)|\le n^2$ at all sufficiently large multiples of $d=2^k$ in $d^2\le n\le32m d^2$. The proof of [bgr_recover](BGrRecover.lean) uses just that band at this magnification. A fixed magnification with violations arbitrarily far out in such a band would disprove the depth-zero assertion. At positive depth we still need the comparison in both directions between the next successful pass and a free enlargement. The existence of many marks inside a single enlargement explains why the bound alone does not supply this comparison.

## Verification

From the parent directory run

~~~sh
python3 -B bsd-bounds/check_bounds.py --build
python3 -B bsd-bounds/check_bounds.py --replay
python3 -B bsd-bounds/check_bounds.py --inventory
python3 -B bsd-bounds/test_bounds.py -v
~~~

The [fresh replay](../verification/bsd-bounds/replay.txt#L4474) rebuilt 1,031 source modules, including the 27 here. The single-process guard discarded and retried 18 object writes. All 37 new theorems and nine definitions reported no axioms. The checker compared the three binder domains of [bgr_return](BGrReturn.lean#L61) with those of the locked theorem and rejected a corrupted proof.

The [inventory](../verification/bsd-bounds/summary.json) records 6,015 declarations including 4,804 theorems in the general proof, without Lean natural numbers or the field model. The proof imports the [previous package](../bsd-slices/BSlReturn.lean) and uses the prepared base archive. The inherited foundation includes 82 host declarations, 14 project primitives and 13 generated recursors. Lean supplies types, propositions, binding, predicate quantification, reduction and kernel checking. The [closed instance](BGrModel.lean) uses the concrete tower in `polar_closed`. With that instance the empty kernel replay checked 9,267 declarations including 7,245 theorems.

All six [evidence tests](test_bounds.py), seven [finite checks](readings.py) and 556 inherited regression tests passed. The negative controls reject an extra premise, dependent measurements, missing conclusions, removed proof steps and changes to the inherited proof inventory.
