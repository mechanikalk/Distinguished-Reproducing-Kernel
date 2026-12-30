# What can one free step supply?

[The general equality BUBSD](../bsd-general/BUClaim.lean#L26) remains open. The new proof removes a choice of point at each ordinate. **One replacement inside the original free span supplies every positive ordinate in any sufficiently late finite interval.** The signed sum at each observed cell has an exact multiplication rule. That rule counts divisor passes. Deciding which passes correspond to independent extensions still requires a growth argument.

[bsim_return](BSimReturn.lean#L96) derives [BSimResult](BSimReturn.lean#L24) from the original input of [polar_select](../polarization/RHPolarSelection.lean#L46) and records it by the existing membership rule. [bsim_model](BSimModel.lean#L21) supplies a closed instance. The new definitions record one interval, a sequence of such intervals, and the result. The only imports outside the package lead to [BAmReturn](../bsd-amplification/BAmReturn.lean). The proof uses the existing line rule, count arithmetic, prime observations and signed scans.

## Which choices are forced together?

Fix the equation, its nonzero mask, and an actual earlier selection of length $i$. Write $C$ for the closed family, $F$ for the selected signs, $G=D^i F_0$ for the signed row, $F_0$ for [BUCoeff](../bsd-general/BULocal.lean#L26), and $D$ for one divisor pass. In [BUClaim](../bsd-general/BUClaim.lean#L20) both tests use the same equation and depth. The growth test takes no list of marks as input. Writing both tests down is a choice made in the question. The proof does not claim the datum selects that question uniquely.

1. **Keep the earlier span fixed.** Suppose $u_0$ is free over $C$. For every positive $t$, [bsim_meet](BSimMeet.lean#L47) finds one position $x$ in $C[u_0]$ free over $C$ with a pole at every prime dividing $t$. The pole condition means the reduced abscissa denominator is divisible by that prime. The proof uses [closure of the pole family](BSimLine.lean#L58) at an arbitrary prime. The [extraction step](BSimExtract.lean#L41) uses the original mask times this prime to force a pole on a mark or a chord. [bsim_order](BSimOrder.lean#L21) keeps all marks inside the previously reached closed family. This preserves earlier pole conditions without assuming that the previous family contains $C$.
2. **Choose one point before scanning the interval.** [bsim_supply](BSimSupply.lean#L25) fixes a lower cutoff. For each later interval $[b,\ell]$ and prime threshold $t$, it supplies one $x$ and both signs $y=u/d$ and $z=-y$, with $d>0$, $u\ge 0$ and coprime numerator and denominator. We have $x\in C[u_0]$, $x$ free over $C$, and $u_0\notin C[x]$. The replacement can depend on the interval and threshold. In fact [bam_list](../bsd-amplification/BAmList.lean#L23) shows why a fixed finite list of signs cannot cover the entire tail at primes above each ordinate.
3. **Use every prime of this observation.** For each positive $c\in[b,\ell]$, [bsim_factor](BSimFactor.lean#L38) and [BSimRange](BSimRange.lean#L24) give the equivalence $p\mid dc+u\iff z\equiv c\pmod p$. There is at least one such prime. All lie in $(t,s]$ for a common bound $s$, and a prime can serve only one $c$ in the interval. At each such prime [bsim_cells](BSimPair.lean#L22) gives two distinct cells with the same abscissa and ordinates $c$ and $p-c>\ell$. Each deletion is made separately from the **same** earlier grid left by $F$. The count drops by one and the index sum drops by the index of the deleted cell.
4. **Update with the original generator.** [BSimRun](BSimRun.lean#L24) updates $C$ and $F$ with $u_0$ and its original sign, advances $G$ to $DG$, and passes $s$ as the next threshold. Thus every later replacement has poles at the earlier observed primes. The intervals of observed primes are disjoint across steps, even at the same $c$. The bound $s$ need not be the largest observed prime. [bsim_run](BSimRun.lean#L46) proves that one lower cutoff works for all steps for a fixed multiplier. [bsim_ordered](BSimOrdered.lean#L31) recovers the same selection. [bsim_independent](BSimOrdered.lean#L49) consequently characterizes independence by these runs.

The last equivalence retains the test of freedom over **each updated span**. Its converse reads those very steps from the run. Counting the disjoint prime intervals by itself supplies no such converse. In particular, [bsp_span](../bsd-spacing/BSpSame.lean#L91) supplies lists of arbitrary finite length in just one free extension. Applying `bsim_supply` to these lists requires only their list property. This distinguishes the requirement on successive spans from the availability of many observations.

## What does the multiplicity multiply?

For $H=D^jG$ write $T_H(N)=\sum_{q=1}^{N}(N+1-q)H(q)$. Let $H_p(q)=H(pq)$. The measured sum at spacing $p$ and endpoint $n$ is

$$
A_p(H;n)=\sum_{1\le pq\le n}(n+1-pq)H(q).
$$

For every prime observed above, [bsim_total](BSimTotal.lean#L25) proves all three equalities with the same $p$, $G$, $j$ and $H$.

$$
\begin{aligned}
H(p)&=G(p)+j,\\
T_{H_p}(N)&=G(p)T_H(N)+jT_H(N) &&(N\le\ell),\\
A_p(H_p;n)&=G(p)A_p(H;n)+jA_p(H;n).
\end{aligned}
$$

Both prime values are second differences of their respective totals. The last equality holds at either cell with [BOrLoss](../bsd-ordinates/BOrLoss.lean#L22). Its left side is exactly the part of $T_H(n)$ on indices divisible by $p$. The index $n+1$ is on the grid, so $n<p^2$. Consequently every cofactor $q$ reached in that sum is below $p$. [bsim_at](BSimAt.lean#L22) uses this restriction to apply the original prime factor rule and distribute its value through both scans. No free point is needed in this calculation once the cell is given.

For one more pass, write $L$ for the count before deleting the cell. The two jumps in the loss satisfy $G(p)+L=p$ and $DG(p)+(L-1)=p$. Substitution in the displayed identity gives

$$
p A_p(DG;n)=A_p((DG)_p;n)+(L-1)A_p(DG;n).
$$

This last display is an arithmetic consequence of the checked equalities. It exposes the contribution left after the deletion. Neither summand comes with the required eventual estimate.

## Where does the proof still need a restriction?

[bsim_test](BSimTest.lean#L22) uses a free step over the preceding family. At that step, fading at $i+1$ is equivalent to **one cutoff for each positive $k$** such that, for every later starting ordinate $c$, every strict replacement as above, and every observed prime at that starting ordinate,

$$
k p\,|A_p(DG;n)|\le n^2.
$$

The test includes the actual cell of $(x,z)$ at index $n+1$, together with its loss and its spacing. In reverse, the proof supplies a replacement on $[c,c]$ with threshold $c$, takes a prime divisor of $dc+u$, and uses the [one-observation criterion](../bsd-ordinates/BOrCriterion.lean). Hence no choice of a particularly favorable replacement is required in this version of the test.

[bsim_size](BSimSize.lean#L37) gives the bound with $g$ in place of $p$ simultaneously throughout the interval when $g\ell\le t$. The cutoff is independent of $g$, $\ell$ and $t$. But the same prime satisfies $t<p$. For positive $g$ it follows that $p/g>\ell$. Increasing $t$ to allow a larger $g$ moves the observation beyond the new threshold too. This is a difference in quantifiers and scale, even with all choices coupled.

The original [bu_step](../bsd-general/BUClaim.lean#L37) still requires the depth-zero double sum estimate and both implications between a free extension and the next double sum estimate, for every allowed equation. The zero-length run has no observations. The new growth test already assumes a free step and proves an equivalence with the full bound, leaving the bound itself open.

## Finite example

On $y^2=x^3-2x+36$, take $(1/36,1295/216)$ and its opposite. For the interval $[2,4]$ and threshold $4$ the gaps $216c+1295$ are $11\cdot157$, $29\cdot67$ and $17\cdot127$. With an empty earlier list, $G=F_0$ and $H=DG$, the actual cells give the following values.

| $c$ | $p$ | $n$ | $G(p)$ | $A_p(H;n)$ | Multiples of $p$ in $T_H(n)$ | Full bound at $k=3$ |
|---:|---:|---:|---:|---:|---:|:---|
| 2 | 11 | 26 | 1 | 21 | 42 | fails |
| 2 | 157 | 362 | 1 | 255 | 510 | passes |
| 3 | 29 | 112 | 6 | 165 | 1155 | fails |
| 3 | 67 | 255 | −4 | 366 | −1098 | fails |
| 4 | 17 | 77 | −3 | 142 | −284 | fails |
| 4 | 127 | 568 | −4 | 1006 | −3018 | fails |

At $p=17$ the count drops from 20 to 19. The identity above gives $17\cdot142=-284+19\cdot142$. Both observations at $c=2$ pass the comparison with $g=1$ and yield different answers at the full weight. [readings.py](readings.py) checks 468 finite signed identities, including the complementary cells when they fit the existing 1,000-entry row. These checks concern the arithmetic of the cells. They make no assertion about freeness of this example or any eventual bound.

## Review of the conjunctions

[The dependency index](../verification/bsd-simultaneous/review.txt) follows definition bodies and theorem types first, then looks at the actual proofs. The checked graph contains 124 statements or definitions reaching both `BUIndependent` and `BOThin`. Removing enclosing statements leaves eight definitions and five theorems. Following `BUFree` instead brings in four more theorems, including the new `bsim_test`. All ten theorem types naming `BUBSD` directly place it on one side of an equivalence. The occurrence of `BUBSD` in the dependency graph of `bsim_return` comes through the earlier results. It does not assert the proposition. A theorem mentioning both tests can transport a condition without supplying it. A helper that calculates an observable without mentioning rank cannot by itself be credited with proving a rank implication.

| Existing result | What must be checked before using it |
| --- | --- |
| [bv_totals](../bsd-removal/BVCompare.lean#L22) | Two fitted selections of equal length give agreeing totals. Their growth tests are equivalent. Either growth test still needs a proof. |
| [bcn_marks and bcn_pick](../bsd-center/BCnMark.lean#L34) | The selection determines the branch at each retained prime outside a finite exception. The branch test concerns a specific prime or its square. |
| [bam_joint](../bsd-amplification/BAmJoint.lean#L25) | The same selection gives two signs and a growth criterion on a single progression. The growth clause is an equivalence. |
| [bop_slice](../bsd-opposite/BOpSlice.lean#L32) | The unconditional bound applies to individual entries with a coprime cofactor. The last implication uses fading at the next depth. |
| [bsp_pick and BSpMarked](../bsd-spacing/BSpSame.lean#L62) | The first clause supplies columns. The second **takes later fading as a premise**. |
| [bex_checks](../bsd-excursion/BExChecks.lean#L22) | The checks at every positive depth characterize independence at depth one. The [sampling clause](../bsd-center/BCnSample.lean#L37) equates two tests and does not assert that either holds. |
| [bfs_order](../bsd-finite-support/BFsOrder.lean#L54) and [bfs_uniform](../bsd-finite-support/BFsPrefix.lean#L36) | Fading at depth zero of each restricted row has a cutoff for that fixed support. Returning to the whole row requires one cutoff valid as the support changes. |
| [BMkResult](../bsd-remainders/marks/BMkReturn.lean#L21) in the separate marks branch | On the same equation a free mark and a dependent mark fit the same first pass. They have equal remaining counts and unequal remaining index sums. This rules out identifying the freedom of a specified mark by its count alone. It says nothing against the existence of a free selection. |

There is a further restriction on the observations above. When $t\ge\ell$, every prime $q\le c$ is a pole of this replacement. By [bsim_pole](BSimOrd.lean#L19) its ordinate cannot be cleared away from $q$. Since $dy=u$ is integral, $q$ must then divide $d$. At the cell of ordinate $c$, $n=pc+a$ with $0\le a<p$, so the sum $A_p(H;n)$ reads only cofactors at most $c$. Their prime factors are therefore among those of $d$, whereas the observed $p\mid dc+u$ is coprime to $d$. This deduction uses only the pole and fraction facts. It does not require every integer through $c$ to divide $d$. This explains why all the low-ordinate observations at fixed $c$ read the same prefix. The complementary cell reaches $p-c>\ell$, beyond the guarantee from $t\ge\ell$ alone.

## Verification

Run from the compact-dual directory.

```sh
python3 -B bsd-simultaneous/check_simultaneous.py --build
python3 -B bsd-simultaneous/check_simultaneous.py --replay
python3 -B bsd-simultaneous/check_simultaneous.py --inventory
python3 -B bsd-simultaneous/test_simultaneous.py -v
python3 -B bsd-simultaneous/review_simultaneous.py
python3 -B bsd-simultaneous/readings.py
```

The [replay](../verification/bsd-simultaneous/replay.txt#L6563) checked all three input domains against `polar_select`, replayed 10,518 declarations including 8,283 theorems, and rejected a corrupted proof. The shared guard discarded 22 interrupted outputs and repeated the affected compilations. The [inventory](../verification/bsd-simultaneous/summary.json) includes 7,266 declarations and 5,842 theorems in the general proof, with no Lean natural numbers or concrete field model in that proof. This package contributes 35 theorems and three definitions. The inherited 82 host declarations, 14 project primitives, generated recursors, and dependence on the Lean kernel remain recorded.

The saved inventory matched the fresh proof. All 13 [package tests](../verification/bsd-simultaneous/tests.txt) passed, including changes to the premise list, suppliers and required statement components. The [finite calculations](../verification/bsd-simultaneous/readings.txt) use no Lean proof inputs. The datum-lock and thermodynamics checks passed along with their 7 and 134 tests respectively. The original directions, views and selection files match commit `4fe8bb34e` byte for byte.
