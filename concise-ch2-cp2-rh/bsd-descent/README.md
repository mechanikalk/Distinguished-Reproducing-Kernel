# Can a divisor pass conceal a large total?

An independent selection of length $s+1$ contains a selection of length $s$. For [BUBSD](../bsd-general/BUClaim.lean) to hold, the growth test must also pass at $s$ whenever it passes at $s+1$. The [ordered cube](../bsd-cube/README.md) identifies the local counts. To study the remaining cancellation, keep the same coefficients and compare adjacent passes.

## The result in Lean

Write $F$ for [BUCoeff](../bsd-general/BUProduct.lean), $G=D^s F$ and
$$
DG(n)=\sum_{a\mid n}G(a),\qquad
M_G(N)=\sum_{a\le N}(N+1-a)G(a).
$$
The [size test](../bsd-order/BOThin.lean) says that for every positive integer $m$, eventually $m|M_G(N)|\le N^2$. The [public theorem](BDsReturn.lean) uses the original three inputs of [polar_select](../polarization/RHPolarSelection.lean#L46).

Assume the size test holds for $DG$. Then the following consequences hold for $G$.

* **Opposite signs at separated indices.** Fix any positive magnification $m$, any nonnegative linear bound $c$, any cutoff $d$ and any positive separation $r$. There is a single threshold for both $k=m$ and $k=-m$. For all $N$ beyond it, [bds_far](BDsFar.lean) proves
  $$
  k M_G(N)>N^2\quad\Longrightarrow\quad
  \exists i>d,\quad r i\le N,\qquad -kM_G(i)>ci.
  $$
  The witness is produced by the finite comparisons in the proof. Even an arbitrarily large fixed initial segment can be excluded.
* **Descent under a one-sided bound.** If either $M_G(i)\le C i$ eventually or $-M_G(i)\le C i$ eventually for some fixed $C$, [bds_down](BDsDown.lean) proves the size test for $G$. The same sign must work throughout that tail. An eventual fixed sign is a special case with $C=0$.
* **A choice of omissions.** For the original equation, [bds_layer](BDsLayer.lean) applies the first result after any fixed finite enlargement of the omission mask. If the one-sided bound holds at depth $s$ for even one such enlargement, then the original coefficient passes at depth $s$. This includes the single mask used to [separate the signed corners](../bsd-cube/BCuLoss.lean) of any fixed cube. The one-sided bound itself is an open condition.

The one-step argument works for any total, single-valued signed reading. The last comparison uses the actual short equation and [finite omission in both directions](../bsd-omission/BEFinite.lean).

## Why spacing one can be isolated

In the [original divisor transfer](../bsd-growth/BKTransfer.lean) the last pass adds copies of $G$ at every spacing $a$. Keep the spacings which avoid the prime divisors of a positive count $t$. Write
$$
U_t(a)=[\gcd(a,t)=1],\qquad R_t(N)=\sum_{a\le N}U_t(a),\qquad
V_t(n)=\sum_{a\mid n}U_t(a)G(n/a).
$$
These are the existing exclusion test, first scan and [weighted scan](BDsPass.lean). For $t=1$ we have $V_1=DG$. For a new prime $p\nmid t$,
$$
V_{pt}=V_t-S_p V_t,
\qquad S_p H(n)=\begin{cases}H(n/p)&p\mid n,\\0&p\nmid n.\end{cases}
$$
A repeated prime leaves the reading alone. [Interchanging the two factors](BDsTurn.lean) and [following the quotient](BDsDifference.lean) proves this equality. Since a [spaced difference](../bsd-spacing/BSpDiff.lean) preserves the size test, [every fixed $V_t$ passes](BDsFilter.lean) if $DG$ does. Here we remove spacings from the last pass. Removing multiples from the *input* instead gives $D(U_t G)$, which can have a different value already at $p$.

### Making the number of retained spacings small

[The sparse count theorem](BDsSparse.lean) gives a fixed $t$ covering any prescribed $1,\ldots,r$ and satisfying $kR_t(N)\le N$ at every $N\ge t$, for any prescribed count $k$. Here covering means every positive index in that range divides $t$.

1. [Periodicity](BDsPeriod.lean) gives $R_t(qt)=qR_t(t)$ by shifting the prime tests.
2. Choose a length $b$ and let $t$ cover $1,\ldots,b$. For $i\le b$ let $Y_i=R_t(t^2/i)$. Every product $a=i u\le t^2$ with $U_t(u)=1$ determines $i$ uniquely, since $\gcd(a,t)=i$. [Reading the rectangle by products](BDsPack.lean) gives $\sum_{i\le b}Y_i\le t^2$. Reading by spacings gives $iY_i=tR_t(t)$.
3. Whenever $i Y_i=L$ on the whole prefix, [each doubling](BDsHarmonic.lean) of the prefix adds at least $L$ to twice its sum. Indeed, on $j<i\le 2j$, every $2jY_i\ge L$. After $4k$ doublings, $4k tR_t(t)\le 2t^2$. [Cancelling](BDsDensity.lean) gives $2kR_t(t)\le t$. The Lean proof chooses the length before choosing $t$.
4. For $N\ge t$, rounding up to the next multiple of $t$ costs at most $2N$. Monotonicity and periodicity give the claimed bound. No estimate of the number or sizes of the primes enters the argument.

### The signed comparison

Choose $t$ covering the first $r$ spacings and making $2cR_t(N)\le N$ for $N\ge t$. The spacing one contributes exactly $M_G(N)$. [Split it off](BDsSplit.lean), writing $M_{V_t}(N)=M_G(N)+W(N)$.

For each surviving spacing $a>1$, write $N=aq+h$ with $0\le h<a$. [Interpolation](../bsd-growth/BKInterpolate.lean) gives
$$
M_{S_a G}(N)=(a-1-h) M_G(\max(0,q-1))+(h+1) M_G(q).
$$
If either endpoint $i$ satisfies $-kM_G(i)>ci$, it supplies the desired witness, since $a>r$. Otherwise the contribution after multiplication by $-k$ is at most $acq\le cN$. [Summing those charges](BDsCost.lean) gives $-kW(N)\le cN R_t(N)$. For large $N$ the size test for $V_t$ also gives $2|k M_{V_t}(N)|\le N^2$. [Combining the two bounds](BDsSwing.lean) yields
$$
2 k M_G(N) = 2k M_{V_t}(N)-2k W(N)\le 2N^2.
$$
Thus a violation produces an opposite-sign witness. To enforce $i>d$, [bound the first $d$ totals](BDsSide.lean) by $H$ and run the argument with $c+mH$. For one-sided descent, magnify the known bound by $m$. It excludes large totals on that side directly and excludes the required witnesses on the other side.

## Checks on the original totals

The [finite calculations](readings.py) include the base coefficient for $y^2=x^3-x+1$, with $t=6$, $r=3$ and $c=1$.

| $N$ | $k$ | $M_G(N)$ | $M_{V_6}(N)$ | $R_6(N)$ | $i$ | $M_G(i)$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 30 | −6 | −156 | −38 | 10 | 6 | 2 |
| 245 | 256 | 235 | −102 | 82 | 61 | −518 |

Both rows satisfy $2|kM_{V_6}(N)|\le N^2$, $2R_6(N)\le N$ and $kM_G(N)>N^2$. Each displayed witness has $3i\le N$ and $-kM_G(i)>i$. The tests check the finite inequalities directly. They supply no asymptotic assumption. In this example the base mask already omits 2 and 3, yet the filtered pass at 30 gives $-38$ while the full pass gives $42$.

## What remains

The [adjacent layer comparison](BDsLayer.lean) shows that a failure followed by a pass would contradict the proposed rank equality. At such a pair of depths every fixed finite enlargement of the mask would have to fail the one-sided bound at the earlier depth. The argument neither produces such a pair nor excludes all such pairs. The unchanged [general goal](../bsd-general/BUClaim.lean) still requires the size test at depth zero and the equivalence of one more passing divisor scan with a free enlargement of some chain at the current depth. Downward closure alone would leave the location of the common endpoint to prove.

## Verification

Run from the parent directory.

~~~sh
python3 -B bsd-descent/check_descent.py --build
python3 -B bsd-descent/check_descent.py --replay
python3 -B bsd-descent/check_descent.py --inventory
python3 -B bsd-descent/test_descent.py -v
~~~

The [fresh replay](../verification/bsd-descent/replay.txt#L4290) rebuilt 984 source modules, including all 21 here. The guard discarded and retried nine object files. All 42 new theorems and seven definitions reported no axioms. The checker compared the three input domains of [bds_return](BDsReturn.lean#L44) to the original theorem and rejected a corrupted proof.

The [inventory](../verification/bsd-descent/summary.json) records 5,924 declarations including 4,732 theorems for the general proof, without Lean natural numbers or the concrete field model. The inherited dependencies include 82 host declarations, 14 project primitives and 13 generated recursors. Lean still supplies types, propositions, binding, predicate quantification, reduction and kernel checking. The [closed instance](BDsModel.lean) uses the concrete tower in `polar_closed`. With this instance, the empty-kernel replay checked 9,176 declarations including 7,173 theorems.

The [six evidence tests](test_descent.py), [eight finite checks](readings.py) and 529 inherited regression tests passed. The evidence tests include rejection of extra premises, missing conclusions, removed proof steps, changed inherited declarations and dependence of the one-sided test on the size test.
