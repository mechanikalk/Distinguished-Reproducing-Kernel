# What the prime cube tells us about a further divisor pass

[The general rank equality](../bsd-general/BUClaim.lean) remains open. The [previous calculation](../bsd-block/README.md#extending-the-prime-cube) recovered the coefficient at every positive input by keeping the predecessor along each prime direction. Here we follow those directions through every divisor pass. The [joint result](BSpReturn.lean) starts from the same three inputs as [polar_select](../polarization/RHPolarSelection.lean#L46).

Write $F$ for the original [BUCoeff](../bsd-general/BUProduct.lean) of a nonsingular short integral equation with mask $h$. Write $G_i=D^iF$, where $DG(n)=\sum_{d\mid n}G(d)$. In these formulas the index $1$ has value $1$ at every layer. Each layer [factors by whole prime powers](BSpFactor.lean). At a repeated prime, the previous layer supplies the increment
$$
G_{i+1}(p^a)=G_{i+1}(p^{a-1})+G_i(p^a),\qquad a\ge1.
$$

## What the marks determine

Choose $i$ rational marks of distinct abscissas once. For all primes outside one finite exception, let $c$ be the number of affine hits left after those marks are removed. [The marked column calculation](BSpMarked.lean) gives
$$
v=G_i(p)=p-c,\qquad a_p=F(p)=v-i.
$$
In particular $c$ determines the trace in the comparison at **every** positive input. If $I$ is the layer at the same depth after adjoining $p$ to the mask, the original [filter identity](../bsd-omission/BEBase.lean) reads
$$
G_i(n)+pG_i(n/p^2)=I(n)+a_pG_i(n/p),
$$
where a nonintegral argument contributes zero. For example take the mark $(3,5)$ on $y^2=x^3-2$ at $p=11$. The remaining affine count is 10. Hence $G_1(11)=1$ and $a_{11}=0$. At $121$ the same identity gives $G_1(121)=1-11=-10$.

[Two choices of marks](BSpSame.lean) expose the issue with identifying this lattice directly with rank.

* Given an independent chain of length $i$, take the marks in order from that chain.
* Given one free enlargement $C\subset C[x]$, take any number $i$ of distinct marks in $C[x]$ outside $C$. The same enlargement works for every $i$ by [bk_marks](../bsd-growth/BKMarks.lean).

The same column calculation works for both choices. Distinct surviving cells measure how many marks we removed. The extra information in [BUFree](../bsd-general/BUSpan.lean) concerns the intermediate spans of those marks. The second construction gives no assertion that a particular curve has bounded rank.

## The signed sum in the original total

Fix $G=G_i$. A signed prefix keeps all earlier contributions, including the unit,
$$
P_d=\sum_{a\le d}\frac{G(a)}a.
$$
Lean uses [a common multiple](BSpMix.lean) $l$ of $1,\ldots,n$ and accumulates $(l/a)G(a)$ through $d$. This gives $lP_d$ with only the recovered sums and products.

To see where the weights come from, count the multiples at one spacing in the double running sum of the unit row. Set
$$
T_d(n)=\sum_{1\le b\le n/d}(n+1-db),\quad U_d=dT_d(n),\quad r_d=U_d-U_{d+1}.
$$
[Moving the endpoint by $d$](BSpSlope.lean) increases the gap $r_d$ by $d-((n+1)\bmod(d+1))$, with $n$ the new endpoint. Before the first multiple the gap vanishes. Consequently $0\le r_d\le n$. The [simultaneous scan](BSpAbel.lean) gives the exact identities
$$
\sum_{d=1}^n r_d=T_1(n),\qquad
l M_{DG}(n)=\sum_{d=1}^n r_d\, lP_d,
\qquad M_H(n)=\sum_{m=1}^n(n+1-m)H(m).
$$
At a partial endpoint $d$ the two remaining terms are $U_{d+1}$ and $U_{d+1}lP_d$. Both vanish at the last spacing. A gap of zero costs nothing.

**A sufficient condition.** If for every positive integer $k$ all sufficiently late prefixes satisfy $k|P_d|\le1$, then [the next double total fades](BSpSmall.lean). Test the prefixes at $2k$ and let $c$ be a cutoff. A [uniform finite bound](BSpBound.lean) $h'$ for $2k|P_d|$ through $c$ is independent of the common multiple. The [early cost](BSpCost.lean) gives
$$
2k|M_{DG}(n)|\le T_1(n)+cnh'\le 2n^2\quad(n\ge ch',\ n>0).
$$
This proves the original [BOFades](../bsd-order/BOThin.lean) at depth $i+1$ under the prefix condition. This condition is stronger than the one-sided test below.

## What fading forces at every earlier layer

For any positive $t$ write $R_tG$ for $G$ with multiples of the prime divisors of $t$ set to zero. For a single prime $p$, the [cut calculation](BSpCut.lean) gives
$$
R_p DG = (1-S_p) D R_pG,\qquad S_pH(n)=H(n/p).
$$
In particular the position of the cut matters. At $p$ the left side is zero while $D R_pG(p)=1$. The [difference](BSpDiff.lean) preserves fading. The [finite omission law](BSpLayer.lean) transports the cut through arbitrarily many earlier passes.

Assume $F$ fades at depth $i+j$ with $j>0$. The [layer theorem](BSpTest.lean) gives all of the following for every fixed $t>0$.

* $R_tG_i$ fades at depth $j$.
* For every positive $k$ there is a **positive** endpoint with $\sum_{a\le d}R_tG_i(a)/a<1/k$. If $j\ge2$ some such prefix is [strictly negative](BSpBelow.lean). The gap identity transfers a small upper reading of the total to one of its signed prefixes.
* [The negative contributions](BSpTail.lean) have unbounded reciprocal sum. Beyond every positive cutoff there is an interval contributing at least $1/4$ to $\sum_a\max(0,-R_tG_i(a))/a$. The proof temporarily cuts every prime through that cutoff and measures the contributions back on the fixed row.
* There is a **single prime** $p\nmid t$ such that at every depth from $0$ to $i$ some positive power of $p$ has negative coefficient. First find a [surviving negative entry](BSpEntry.lean), then a negative prime-power factor. [Descending through divisor passes](BSpEarlier.lean) preserves that prime, with the exponent allowed to change. The selected prime can also avoid the entire exception for the fixed marks above.

As a finite example, take $y^2=x^3+217^3$ and $t=13\cdot37\cdot61$. Through 1,000, the first negative reciprocal prefix occurs at 67 for $R_tF$, at 695 for $R_tDF$, and at 974 for $D R_tF$. In the last two cases the next double totals stay nonnegative through 1,000. The [finite calculations](readings.py) do not decide an eventual condition.

## Remaining rank question

The quantifiers matter. A small upper reading somewhere does not give control of both signs at all late endpoints. Nor has a free enlargement been shown to force that control. [The original step theorem](../bsd-general/BUClaim.lean) still requires fading at depth zero and the equivalence between a further free enlargement and fading after one more pass, at every depth. None of the growth hypotheses in the implications above are added to the locked input.

## Verification

Run from the parent directory.

~~~sh
python3 -B bsd-spacing/check_spacing.py --build
python3 -B bsd-spacing/check_spacing.py --replay
python3 -B bsd-spacing/check_spacing.py --inventory
python3 -B bsd-spacing/test_spacing.py -v
~~~

The [fresh replay](../verification/bsd-spacing/replay.txt#L4131) rebuilt 944 source modules including the 27 here. The memory guard discarded and retried nine object files. All 73 new theorems and 16 definitions reported no axioms. The checker compared all three input domains with the locked theorem and rejected a corrupted proof of [bsp_return](BSpReturn.lean). The [closed model](BSpModel.lean) instantiates that same theorem.

The [inventory](../verification/bsd-spacing/summary.json) records 5,812 declarations including 4,643 theorems without Lean natural numbers or the field model in the general proof. The general proof inherits 82 host declarations, 14 project primitives and 13 generated recursors. Including the model, the empty-kernel replay checked 9,064 declarations and 7,084 theorems. Lean supplies types, propositions, binding, predicate quantification, reduction and kernel checking.

The [five evidence tests](test_spacing.py), [ten finite checks](readings.py) and 502 inherited regression tests passed.
