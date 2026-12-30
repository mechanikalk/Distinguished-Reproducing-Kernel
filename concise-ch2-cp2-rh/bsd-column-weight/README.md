# How much negative weight must survive?

The general [internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open. The new result concerns the growth of the original signed totals. At depth zero an empty chain always exists. The missing implication there is the eventual square test for **every** positive magnification.

## Result from the locked datum

Fix the short integral equation, its nonzero mask $h$ and the [original coefficient](../bsd-general/BUReading.lean#L35) $F$. Write $G_i=D^iF$ for its divisor passes. Using ordinary integer notation for the existing scans, set

$$
 T(n)=\sum_{m\le n}(n+1-m)F(m),\qquad
 V_i(t,n)=\sum_{\substack{p^a\le n,\ a\ge1\\ p\nmid t}}
               \frac{\max(0,-G_i(p^a))}{p^a}.
$$

The exclusion $t>0$ affects only the weight in this comparison. Lean uses [BACharge](../bsd-tail/BACharge.lean) with a common multiple of the denominators and proves the comparison for every permitted clearing.

[**bxy_level**](BXyDirect.lean#L24) proves an inclusive alternative. Given $t>0$ and **any** nonnegative counts $k,K,J$, at least one of the following holds.

* There is a cutoff $b$ such that $V_0(t,n)\ge k$ at **every** $n\ge b$.
* There is an actual positive $n\ge J$ with $|T(n)|>K n^2$.

Thus a failure to reach a single level eventually, for even one finite exclusion, forces arbitrarily large violations of every fixed quadratic bound on the original row. The theorem places the disjunction inside the quantifiers on $k,K,J$. It does not select a global branch by excluded middle.

[**bxy_mass**](BXyDirect.lean#L37) shows that one eventual bound $|T(n)|\le K n^2$ suffices for unbounded negative weight after **every** finite exclusion. [**bxy_joint**](BXyJoint.lean#L80) carries that conclusion to every divisor depth. For each depth the full test [BWsRun](../bsd-depth-signs/BWsRank.lean#L22) then holds exactly when the independent chain exists. The fixed bound remains a premise of this implication. The alternative above has no such premise.

## Why the distinction matters

The [previous column test](../bsd-column-test/BXqJoint.lean#L28) gives one surviving negative prime power or a violation of the signed bound. Individual negative entries could have arbitrarily small reciprocal weight. The [earlier weight proof](../bsd-depth-signs/BWsTail.lean#L22) used the stronger fading hypothesis. To compare the two, we kept the period, positions of zero entries, and the actual signed sums through a **common finite endpoint**.

The formula for $V_i$ and the span comparison are earlier observables. No probability law on prime values or choice of a new coefficient enters the proof. The choice to investigate this weight is motivated by the existing signed versus absolute prefix comparison. Neither the weight nor its growth is substituted for [BOFades](../bsd-order/BOThin.lean#L27).

## The two cases of one period

[**bxy_period**](BXyPeriod.lean) uses the row's own zero test to split the finite period from [bmc_period](../bsd-depth-excess/BMcChoose.lean). The two sets of prime factors are disjoint. The product rule for counts of coprime positions supplies a period $P$ with as small a surviving fraction $m/P$ as requested, outside the fixed exclusions. Its prime entries are either all zero or all nonzero.

### Zero entries

At a retained prime with $F(p)=0$ the [same two-step law](BXyZero.lean#L42) gives $F(p^2)=-p$. Its contribution at $p^2$ is $1/p$. [bxy_zero_sum](BXyZeroSum.lean#L19) proves the finite bound

$$
 P L\ \le\ m L + P W,
$$

where $W$ is the negative weight through $P^2$ cleared by $L$. On first encountering a prime factor, remove its square from the scan before induction. A repeated prime changes the period and contributes no new square. Therefore $2m\le P$ supplies a half unit, with no assumption on the size of the signed totals.

### Nonzero entries

Fix the previous exclusions and write $R$ for $F$ with the requested finite exclusion applied. For this paragraph set

$$
 H_x=\sum_{j\le x}1/j,\quad W_m=\sum_{j\le m}|R(j)|/j,\quad
 A_n=\sum_{j\le n}(n+1-j)R(j)/j.
$$

1. [bxy_scale](BXyScale.lean#L27) fixes a positive clearing factor $v$ before the requested amplification $a$. The existing [magnitude comparison](../bsd-depth-excess/BMcCover.lean) on a period with nonzero prime entries gives some $s>0$ with $aH_x\le vW_{(sx)^2}$ for every positive $x$.
2. [bxy_upper](BXyUpper.lean#L55) fixes $d=8(C+1)$ before choosing $n$. If $|T_R(j)|\le C j^2$ for every $1\le j\le n$, the [center identity](BXyUpper.lean#L18) gives $A_n\le d n H_n$. Here $C$ is the finite bound on the cut row, obtained from the fixed bound on the original row as described below.
3. Choose $a=128dv+1$. Now $s$ may be arbitrarily large. Use **$x=s$**, $m=s^4$ and $n=2m$. [bxy_harmonic](BXyHarmonic.lean) applies the existing estimate $H_{2x^2}\le4H_x$ twice to get $H_n\le16H_s$. This constant is independent of $s$.
4. Unless a prefix supplies a half unit, [bws_lower](../bsd-depth-signs/BWsLower.lean) gives $m aH_s\le4v A_n$. With the finite bound, this would give

$$
 m a H_s \le 4v A_n \le 8vd m H_n \le 128vd m H_s.
$$

[**bxy_stop**](BXyStop.lean) excludes this inequality by positivity of $m$ and $H_s$. [**bxy_force**](BXyForce.lean#L25) consequently supplies a half unit or failure of the finite bound. All comparisons in Lean use products, sums and order on the recovered rows.

## Returning to all endpoints and to the marked points

[**bxy_choice**](BXyChoice.lean#L25) first covers the original finite segment through $J$ using [bxq_pad](../bsd-column-test/BXqSpike.lean). It then transfers the resulting bound to the cut row with [bxq_transfer](../bsd-column-test/BXqTransfer.lean#L75). Both constants are chosen before the endpoint. A failed finite comparison on the cut row now yields a violating endpoint on the original row beyond the prescribed cutoff.

[**bxy_block**](BXyBlock.lean) includes all primes through a requested starting position in the exclusion. Thus all the returned weight occurs strictly beyond that position. [**bxy_stack and bxy_late**](BXyLevel.lean) concatenate these intervals by induction while keeping a single alternative, the same violation on the uncut row. After $2k$ successful intervals the level is reached. Nonnegativity extends it to every later endpoint, even with a different common clearing.

The [marked comparison](BXyJoint.lean#L25) uses the original [strict span test](../bsd-general/BUSpan.lean#L41). Fix an old closed family, a live free seed, a fresh challenger and a number of centers. The centers are chosen before the old box, divisor layer $E$ and requested exclusion. The proof combines those restrictions with [the column test](../bsd-column-test/BXqLink.lean) before asking about weight.

* A single exclusion works at **every** requested weight and scale. At each surviving prime the full [extension of any old marking](../bsd-uniform-span/BXwGain.lean) and the [signed grid test](../bsd-column-test/BXqGrid.lean) use that same prime.
* Under an eventual quadratic bound at zero, negative weight becomes arbitrarily large even at layer $E$ on those primes. [BWsTogether](../bsd-depth-signs/BWsTogether.lean#L22) restricts the earlier layers to the same columns showing negative entries at layer $E$ through the chosen endpoint. One threshold works for every layer through $E$. The columns selected from this fixed set may vary with the endpoint.
* The [run equivalence](../bsd-weight-return/BWyRun.lean#L48) keeps the entire strictness test. Its weight requirement follows already from a fixed bound at zero. This explains why it cannot by itself justify the additional depth-specific estimate in [BUStep](../bsd-general/BUClaim.lean#L32).

## Checks and limits

[readings.py](readings.py) uses the existing finite grids and exact rational arithmetic, separately from Lean. For $y^2=x^3-x+1$ the first half unit occurs at 7. Omitting $5,7,11$ moves it to 29. For $y^2=x^3+1$ the product of the first 33 retained zero primes, through 311, leaves fewer than half its positions coprime to it. Repeating a prime twice scales the period and survivor count equally without paying its negative square again. The [example log](../verification/bsd-column-weight/readings.txt) includes all twelve cut and curve comparisons.

The [direct theorem](BXyDirect.lean#L64) uses the exact input of [polar_select](../polarization/RHPolarSelection.lean#L46). The [combined result](BXyReturn.lean) keeps the old results and the marked comparison on the same solution. Both prove the consequence before invoking membership. The [closed instance](BXyModel.lean) uses the existing tower in `polar_closed`. Its construction uses `Nat`. The general proof retains the type and logical rules of the locked datum. No new foundational dependency, Mathlib import or external proof data is introduced. The shared checker uses the existing direct-cycle patch in its temporary build directory. The guard discarded an interrupted write of `BXyModel.lean` and rebuilt it successfully.

[Build log](../verification/bsd-column-weight/build.txt) · [Kernel replay](../verification/bsd-column-weight/replay.txt) · [Inventory](../verification/bsd-column-weight/summary.json) · [Proof and statement review](../verification/bsd-column-weight/review.txt) · [Mutation and example tests](../verification/bsd-column-weight/tests.txt) · [Datum and previous package checks](../verification/bsd-column-weight/audit.txt)

Run from the compact-dual checkout. The replay script checks the hashes of the compiler inputs, imports and compiled objects and runs a fresh driver against the empty kernel. It checks the original binder domains on both public entries. The replay checked 12,387 declarations and 9,826 entire theorem statements, including 7,385 theorems in the general proof without `Nat` or the field model. It rejected a corrupted proof of `bxy_return`. The tests cover the finite cutoff order, the original row in the violation, the common prime, and attempts to change the proof or premises.

```sh
python3 -B bsd-column-weight/check_column_weight.py --build
python3 -B bsd-column-weight/replay_checked.py
python3 -B bsd-column-weight/review_column_weight.py
python3 -B bsd-column-weight/test_column_weight.py -v
python3 -B bsd-column-weight/readings.py
```

**First remaining implication.** The alternative above does not force even the one fixed quadratic bound. At depth zero the full target asks for $m|T(n)|\le n^2$ eventually for every $m>0$. At successors it asks for the equivalence of fading on the next scan and strict enlargement over some actual preceding chain. No derivation of either assertion is claimed here.
