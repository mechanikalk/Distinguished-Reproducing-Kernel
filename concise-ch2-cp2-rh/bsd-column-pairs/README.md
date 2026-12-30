# What the prime grid forces about the signed totals

**The general [BUBSD](../bsd-general/BUClaim.lean#L26) equality is open.** The strongest new conclusion for a fixed equation is [byz_square](BYzSquareBound.lean#L23). For $y^2=x^3+B$ and every retained prime it gives $a_p^2\le 12p$. At every depth, [byz_tests](BYzTests.lean#L36) removes the previous restriction on the quotient of the endpoint by the prime in the omission tests. [byz_meet](BYzMeet.lean#L54) puts a single cutoff before **all** splits, lists and successful primes for the same equation and depth.

## What is fixed

[byz_direct](BYzDirect.lean#L20) takes the inputs of [polar_select](../polarization/RHPolarSelection.lean#L46). It derives [BYzCore](BYzCore.lean#L23) on the selected rows. [byz_return](BYzReturn.lean#L24) includes the preceding results and [BYzJoint](BYzJoint.lean#L22) for that same solution. In both proofs membership records the conclusion after the proof. [byz_model](BYzModel.lean#L21) instantiates the result on the closed model.

[BYzSum](BYzScan.lean#L21) visits residue zero at the first positive scan index. [BYzData](BYzScan.lean#L24) requires totality, integral output and agreement up to `SameRow`. [byz_trace](BYzTrace.lean#L34) proves these requirements for the signed counts. Multiple permissible representatives of a residue therefore supply the same answer.

The grid, scans, multiplication, masks and divisor passes all come from earlier proofs. In particular, for $y^2=x^3+Ax+B$ the coefficient $a_p$ is the value of the original `BUCoeff` at $p$. The depth-$i$ reading there is $a_p+i$. [byz_prime](BYzTrace.lean#L52) identifies $a_p$ with the signed affine count whenever the mask retains $p$. No success, independence or growth premise enters the column count or the pointwise estimate.

## What changes when we count a pair of columns

Fix an odd prime $p$ and $A$. In the complete grid put $f(x)=x^3+Ax$ and let $R_b(x)$ count ordinates satisfying $y^2=f(x)+b$. The translations $b$ run through the prescribed $p$ residues. For fixed $x,z$ the same $b$ must work in both columns. The difference of the squares of the ordinates is therefore $f(x)-f(z)$. [byz_mix](BYzMix.lean#L23) counts exactly

$$
\sum_b R_b(x)R_b(z)=
\begin{cases}
2p-1 & f(x)=f(z)\pmod p,\\
p-1 & \text{otherwise}.
\end{cases}
$$

Write $a(b)=p-\sum_xR_b(x)$ and let $d$ be the number of **ordered** pairs $x\ne z$ with equal cubic labels modulo $p$. [byz_moment](BYzMoment.lean#L53) and [byz_bound](BYzBounds.lean#L23) give

$$
\sum_b a(b)=0,\qquad \sum_b a(b)^2=p\,d,\qquad 0\le d\le 2p.
$$

Every column has itself as a match. At most two other columns match it. Removing the diagonal is precisely what the centering at $p$ does to the square total.

The complete translation sum includes singular labels. For $p=5,A=2$ the five signed counts are $(4,-1,-1,-1,-1)$. Omitting $b=2,3$ changes the sum from zero to two and the square total from 20 to 18. Thus the identity cannot be transferred directly to the masked coefficients or to a sum over different primes.

## Returning to a single equation

For $A=0$ the column at zero has only itself as a match, giving $d\le 2(p-1)$. For each nonzero scale $u$, the grid change $(x,y)\mapsto(u^2x,u^3y)$ takes the fixed equation to the column label $u^6B$. [byz_scale_cube](BYzScale.lean#L66) proves the equality of readings. The original mask forces $B$ nonzero modulo a retained prime. At most six nonzero scales can give one label. Keeping their multiplicities in [byz_paid](BYzPoint.lean#L27) gives

$$
(p-1)a_p^2\le6\sum_b a(b)^2=6pd\le12p(p-1).
$$

Canceling $p-1$ gives the stated bound. For general $A$ the same change also moves the linear coefficient to $u^4 A$. The proved fixed-$A$ sum does not cover this whole family. This is the precise restriction on the pointwise argument.

## Consequences at every depth when the linear term is zero

Fix $B$, its nonzero mask $h$, and an actual depth-$i$ row $G$. Write $T(n)$ for its double running total. Write $U_p(n)$ for the total obtained by using mask $ph$ **before** the same $i$ passes. For a precision $m>0$ the test on a value $V$ at $n$ is $m|V|\le n^2$. The three statements below are equivalent. The mask $h$ and depth $i$ stay fixed in each.

| Statement | Quantifier order |
| --- | --- |
| Fading at $i$ | For each $m$, the test on $T(n)$ holds at every sufficiently late positive endpoint. |
| [BYzOne](BYzTests.lean#L23) | For each $m$ and each positive exclusion $t$, eventually at every $n$ there is a prime $p\le n$ with $p\nmid t$ for which $U_p(n)$ passes. Taking $t$ divisible by $h$ ensures retention. |
| [BYzAll](BYzTests.lean#L29) | For each $m$ there is a single cutoff after which $U_p(n)$ passes for every retained prime $p$ and every representative of that omitted row. |

The previous [BMvSome](../bsd-moving-prime/BMvBase.lean#L35) required the existential test at every requested lower bound on $n/p$. The new existential test uses only $p\le n$. The previous [BMvAll](../bsd-moving-prime/BMvBase.lean#L42) required $n\ge bp$ for its chosen $b$. The new universal cutoff is independent of $p$.

The estimate connecting these orders is [byz_shift](BYzShift.lean#L19). If every earlier endpoint $s<n$ satisfies $m|T(s)|\le R s^2$ and $R(|a_p|+1)\le p$, then $m|T(n)-U_p(n)|\le n^2$. [byz_save](BYzSave.lean#L22) supplies the second inequality for all sufficiently large retained primes. [byz_pick](BYzPick.lean#L25) obtains a finite radius from the first omission test and then chooses an exclusion covering the remaining small primes. [byz_uniform](BYzUniform.lean#L24) treats those small primes with the earlier quotient bound. Both arguments retain the signed coefficients of the original equation.

## Reading the conjunction

[byy_rank](../bsd-cross-difference/BYyRank.lean#L48) characterizes independence by the existence of picks passing every replacement test. A successful test at one prime forces the marked total to agree with $U_p$ by [byy_test](../bsd-cross-difference/BYyMatch.lean#L23). This cancels a difference, leaving the whole value of $U_p$ to estimate.

[BYzMarks](BYzMeet.lean#L22) places a common cutoff **before** the endpoint, split, lists and prime. Its bound applies to every successful marked reading. The two sides of [byz_meet](BYzMeet.lean#L54) have the following content.

| Left | Right |
| --- | --- |
| Independence **and** fading | Picks passing all replacement tests **and** the common bound on successful readings |

In the reverse direction the unchanged picks give a successful prime, so the bound is used on an actual reading. In the forward direction the proof of the bound uses fading. No implication from independence to the bound is proved here.

For example, take the two rational positions in [BYjStart](../bsd-grid-split/BYjStart.lean#L23) on $y^2=x^3+8$. The first, $-7/4$, is free over the empty family. The second, $-2$, fails that test. At $p=7$ the marks $(-7/4,13/8)$ and $(-2,0)$ occupy cells 43 and 6. Removing one cell leaves 10 cells in either case, with position sums 192 and 229 respectively. The [finite check](test_totals.py) finds the same marked value at depth one throughout the first 330 endpoints.

| Endpoint | Original total | Mark at 43 | Mark at 6 |
| ---: | ---: | ---: | ---: |
| 7 | 24 | 28 | 28 |
| 20 | 94 | 178 | 178 |
| 49 | 3 | 610 | 610 |
| 100 | −777 | 1364 | 1364 |

These readings illustrate why the replacement tests matter. They give no eventual bound. At depth zero [bu_begin](../bsd-general/BUChain.lean#L34) already supplies independence, and [BOThin](../bsd-order/BOThin.lean#L20) still needs an estimate across all positive endpoints. At successive depths [bu_step](../bsd-general/BUClaim.lean#L37) still requires the next estimate exactly when a free enlargement exists.

### Which earlier conclusions could supply the first bound?

The review under [Depth zero on the original coefficient](../verification/bsd-column-pairs/review.txt#L4) finds seven declarations mentioning the initial square test directly on the original coefficient. Reading their logical positions gives the following breakdown.

| Declarations | Role of the estimate |
| --- | --- |
| `BUStep`, `BKQuestion`, `BMoTest`, `BRvTest` | A required conjunct of a criterion |
| `BMagResult`, `BYqJoint` | A premise of an implication |
| `BMvResult` | Equivalent to a further test of the omitted totals at depth zero |

The same search found 53 statements mentioning both independence and fading with the same depth name. The only literal equivalence between those two tests on the original coefficient was the definition [BUClaim](../bsd-general/BUClaim.lean#L20). The search also checked the new zero-linear-term statements. It cannot by itself decide whether theorems with other formulations can be combined.

## Verification

The only direct import from the preceding package is its local Lean model module. The guard uses the project's prepared Lean compiler, checked local objects and existing replay patch. The model proof uses the concrete field supplied by `polar_closed`. The general proof does not use that field. The [inventory](../verification/bsd-column-pairs/summary.json) lists inherited host rules and project primitives. Lean still supplies types, propositions, binding, reduction and kernel checking.

[The source search](../verification/bsd-column-pairs/search.txt) includes files outside the proof graph. [The dependency review](../verification/bsd-column-pairs/review.txt) distinguishes a definition or an implication with a growth premise from a supplied proof. It also checks the order of the prime, endpoint, split and cutoff in the same statement. These checks do not exclude a different proof from the same datum.

The [guarded build](../verification/bsd-column-pairs/build.txt) covered 3,207 modules, including 52 new files. All [119 new declarations](../verification/bsd-column-pairs/axioms.txt) reported no axioms. Intermediate checks discarded some objects and repeated the checks under the guard. The [fresh kernel replay](../verification/bsd-column-pairs/replay.txt) compared the three binder domains, rejected a corrupted proof and replayed 13,601 declarations. The general proof reaches 10,349 declarations including 8,305 theorems without `Nat`. The model brings the inventory to 10,746 theorems. The [independent comparison](../verification/bsd-column-pairs/inventory.txt) reproduced the saved inventory. All [35 package tests](../verification/bsd-column-pairs/tests.txt) passed. The [upstream checks](../verification/bsd-column-pairs/upstream.txt) cover the datum lock, saved thermodynamics inventory, their tests and the preceding package.

Run the following from the repository root. The two Lean commands use the shared guard. The replay verifies the signatures and hashes of all cached modules before launching a fresh kernel driver. Tests include changes to hypotheses, cutoff order and proof dependencies. The finite checks use [the existing readings](../bsd-general/readings.py).

```sh
python3 -B bsd-column-pairs/check_column_pairs.py --build
python3 -B bsd-column-pairs/replay_checked.py
python3 -B bsd-column-pairs/check_column_pairs.py --inventory
python3 -B bsd-column-pairs/review_column_pairs.py > verification/bsd-column-pairs/review.txt
python3 -B bsd-column-pairs/test_column_pairs.py -v
```
