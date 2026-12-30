# Where can the choice of an endpoint enter?

**The general internal [BUBSD](../bsd-general/BUClaim.lean#L26) is open.** The new result fixes one source of freedom. A successful depth gives arbitrarily late intervals on which **both signs** of each earlier double total pass the square test. For any fixed set of primes a single interval works across every pattern of exponents, with endpoints multiplied by the pattern's factor. The exact growth test asks whether, at each magnification, intervals of every length can also be found with bounded starts.

[BCrResult](BCrReturn.lean#L24) states the conclusions. [bcr_return](BCrReturn.lean#L67) takes the unchanged input of [polar_select](../polarization/RHPolarSelection.lean#L46). [bcr_model](BCrModel.lean#L21) gives a closed example. The first conjunct of the result retains [BExResult](../bsd-excursion/BExReturn.lean). The rank comparison appears inside an equivalence. Neither side of that equivalence is asserted on its own.

## Which choices did the datum remove?

For a fixed allowed unit, the two selected tables are unique up to their readings. The [projection](../bsd-block/BBProjection.lean#L22) uses one frame to test rational pairs, count residue cells and constrain each edge of the prime cube. A row satisfying those edges with value one at the unit agrees on every positive index with the specified coefficient $F$. The [mask](../bsd-general/BUMask.lean) is fixed by the equation. The [layer calculation](../bsd-general/BUReading.lean#L20) uses this same $F$ and distinguishes depths by the complete double totals.

There are still two different requirements on this one equation.

* [BUChain](../bsd-general/BUChain.lean#L20) changes the current family after **each** free choice. The [earlier comparison](../bsd-excursion/BExControl.lean#L42) supplies a list of points which pass over the starting family but all lie in the span after its outer mark is chosen. The order of choices matters.
* [BOThin](../bsd-order/BOThin.lean#L18) uses one cutoff for **all** later endpoints at each magnification. The [earlier sign tests](../bsd-excursion/BExBack.lean#L65) allow the two signs to pass at different endpoints. The proof here brings them to the same endpoint and then keeps them together on a prescribed interval.

The definition of the question chooses the line rule and the square comparison. The uniqueness theorem for the two tables does not itself compare those predicates.

## The original two sums

In ordinary arithmetic notation for the recovered operations, write

$$
DG(N)=\sum_{a\mid N}G(a),\qquad
P_G(N)=\sum_{a=1}^N G(a),\qquad
M_G(N)=\sum_{a=1}^N P_G(a).
$$

The square test on a reading $V$ means that for every positive integer $m$, all sufficiently large $N$ satisfy $m|V(N)|\le N^2$. The target uses $M_G$. The proof uses [the same inequality on $P_G$](BCrSmall.lean#L20) to control each step of $M_G$.

1. [Differencing](BCrStart.lean#L21) two adjacent double totals at magnification $2m$ gives the bound on the first sum at $m$.
2. [Exchanging the two finite scans](BCrFirst.lean#L21) gives
   $P_{DG}(N)=P_G(N)+\sum_{a=2}^{N}P_G(\lfloor N/a\rfloor)$.
   All terms after the first use strictly smaller indices.
3. The [adjacent odd factors](BCrEdge.lean#L38) satisfy $(2a-1)(2a+1)+1=(2a)^2$. Equivalently
   $1/a^2\le 2/(2a-1)-2/(2a+1)$.
   This gives $\sum_{a=2}^{N}\lfloor N/a\rfloor^2\le 2N^2/3$. Lean [keeps the difference after multiplication](BCrGap.lean#L52) by the odd factors. Thus [the whole sum after spacing one](BCrCost.lean#L38) costs at most $2rN^2+cN$ if each earlier summand costs at most $3r\lfloor N/a\rfloor^2+c$.
4. [Induction on the endpoint](BCrBound.lean#L64) gives an initial bound on $P_G$ from the square test on $P_{DG}$. The finite prefix has a single cost $c$. Once $N\ge c$ its accumulated cost fits in $N^2$. The next row costs another $N^2$. [One improvement](BCrDown.lean#L21) reduces $3(r+1)$ squares to $3r$ for $r\ge4$, since $2(r+1)+2\le3r$. [Starting at magnification $12m$](BCrDown.lean#L60) absorbs the final factor of twelve. [Adding the spacings](BCrUp.lean#L22) proves the reverse direction.

Consequently [the first-sum test is invariant under every number of divisor passes](BCrUp.lean#L76). If any depth passes the double-total test, the first sums pass at **all** depths, including later ones. This first-sum property alone cannot distinguish the last successful depth.

For $G=D^iF$, suppose depth $i+j$ passes, $j\ge0$. The two one-sided comparisons recur on $G$. Start far enough out that each increment of $m M_G$ has size at most the current square. If the first comparison lands above the square, move toward the later opposite comparison. The first crossing into the nonpositive side cannot jump below the negative square. [bcr_cross](BCrCross.lean#L20) produces a simultaneous hit. [bcr_run](BCrRun.lean#L20) applies this at $(\ell+1)m$ and pays for the starting total and at most $\ell$ more steps. This proves the interval result on the unaltered $G$.

## All exponents at once

Fix $t>0$ and let $U$ keep $G$ at indices coprime to $t$, with zeros elsewhere. Take **every** $d>0$ whose prime divisors divide $t$. The old [slice](../bsd-slices/BSlSlice.lean#L20) $S_d$ keeps $G(du)$ at $du$ when $u$ is coprime to $t$, with zeros elsewhere. The support condition permits $d\nmid t$.

[Factorization](BCrWindow.lean#L21) gives the value $G(d)U(u)$ at $du$. [One constant $k$](BCrSupport.lean#L21) bounds $|G(d)|\le kd$ for every such $d$ by stripping complete prime powers. It uses the [local bound](../bsd-bounds/BGrLocal.lean) for this actual layer, with no independent point supplied. For $N=dq+h$, $0\le h<d$, $q\ge1$, the earlier [interpolation](../bsd-growth/BKInterpolate.lean) gives

$$
M_{S_d}(N)=G(d)\big((d-1-h)M_U(q-1)+(h+1)M_U(q)\big).
$$

[One magnification $km$](BCrAlign.lean#L21) suffices before choosing $d$ or $N$. Two extra steps at the start of the interval cover both interpolation points. Zero, positive and negative values of $G(d)$ are all included.

Write $W_m(n,\ell)$ for [the same condition](BCrCube.lean#L22) in both rows below. For every supported $d$ and every positive $N$ with $dn\le N\le d(n+\ell)$ require $m|M_{S_d}(N)|\le N^2$.

| What is known for the actual layer $G$ | Quantifiers for each $m>0$ |
|---|---|
| [Any successful depth $i+j$ gives this](BCrCube.lean#L35) | $\forall c,\ell\;\exists n>c,\ W_m(n,\ell)$ |
| [Success at depth $i$ is equivalent to this](BCrFixed.lean#L55) | $\exists c\;\forall\ell\;\exists n\le c,\ W_m(n,\ell)$ |

In the second row the witnesses may vary with $\ell$. Given $dc\le N$, take $\ell=N$. Then $dn\le N\le d(n+\ell)$. This [recovers the common cutoff](BCrFixed.lean#L30) at every such endpoint. Conversely a common cutoff works as the start at every length. The [unit pattern](BCrUniform.lean#L37) returns to the original growth test by the earlier omission theorem. The cutoff is common in **cofactor units**, so the lower endpoint for $d$ is $dc$.

For a finite example, take $y^2=x^3+8$, $i=0$, $t=35$. At indices $14$ through $20$ the double totals of $U$ are $10,9,8,7,6,-3,-12$. At $d=25$ the coefficient is $-5$. With $437=25\cdot17+12$, the double total of this slice is $-5(12\cdot8+13\cdot7)=-935$. The [finite checks](test_examples.py) verify the bound at $m=19$ throughout $[16d,20d]$ for all supported factors within the scan. This calculation makes no claim about eventual growth.

## What remains open?

For any fixed $t>0$, [bcr_bridge](BCrFixed.lean#L66) proves that [the original BUBSD](../bsd-general/BUClaim.lean#L26) is equivalent to identifying [BUIndependent](../bsd-general/BUChain.lean#L26) with the **second row** at every depth of every nonsingular equation. It does not prove either implication between independence and that row. In particular, taking arbitrarily late intervals does not bound their starts as their lengths grow. At depth zero the empty chain is already available. The general growth bound at that depth is still needed.

## Verification

The [saved replay](../verification/bsd-crossing/replay.txt) checks 9,908 declarations in an empty kernel. The [inventory](../verification/bsd-crossing/summary.json) records 5,314 theorems in the general proof without Lean natural numbers or the concrete field model. All 41 declarations in this package have empty axiom reports. The first attempt stopped on a process monitor timeout. The complete replay restarted from scratch and the shared guard discarded and rebuilt four inherited objects.

Run from the parent of this directory. The first command builds incrementally under the shared guard. The second rebuilds the full closure and replays the declarations from an empty kernel. The inventory command checks the saved evidence.

~~~sh
python3 -B bsd-crossing/check_crossing.py --build
python3 -B bsd-crossing/check_crossing.py --replay
python3 -B bsd-crossing/check_crossing.py --inventory
python3 -B bsd-crossing/test_crossing.py
python3 -B bsd-crossing/test_examples.py
~~~
