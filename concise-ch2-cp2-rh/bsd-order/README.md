# How many times can we repeat the divisor reading?

**[BOClaim](BOClaim.lean) is the open rank equality for the current family.** Read a rational position on either cubic, or repeat the divisor scan on the original coefficients. At every depth $j$ ask whether the answers agree.

| Arithmetic | Coefficients |
| --- | --- |
| Can we make $j$ independent choices from actual points? | After $j$ divisor passes, does the double running sum become negligible compared with the square of the endpoint? |
| [BOIndependent](BOChoice.lean) | [BOFades](BOThin.lean) |
| $j\le\operatorname{rank}E_d(\mathbb Q)$ | $j\le\operatorname{ord}_{s=1}L(E_d,s)$ |

The last line uses [ordinary mathematics outside Lean](IDENTIFICATION.md). Each side has its own identification. The Lean proofs construct both readings, show what can be recovered from them, and equate three formulations of the **question**. They leave the equality itself open.

## Why these readings?

The [paper](https://zenodo.org/records/20807682) asks for rank and determinant order from the same data. The [previous finite comparison](../bsd-directions/BNCompare.lean) shows why even two orders on one RH graph can miss a distinction between curves. The [rotation calculation](../bsd-rotation/README.md) compares the coefficients of several members to detect independent rational directions. Here the order test observes just the original member.

The [complexity work](../bsd/README.md#what-survives-a-repeated-reading) asks what distinctions survive a repeat. The [number theory scan](../number-theory/CountDivisorRead.lean) already reads divisors from the unit through an endpoint. Keep its hits, replacing the contribution of each hit by the coefficient at the same index. Running it again uses those sums as the next contributions. Each pass has the same rule. The choice of test is exploratory. The analytic identification explains why one such pass measures one order at the center.

[bo_return](BOReturn.lean) starts at the three original domains of [polar_select](../polarization/RHPolarSelection.lean#L46). For each diagonal unit, the origin and the two returned tables supply [BTResult](../bsd-rotation/BTReturn.lean). Every turn selects the RH prime $1+i$ of norm two. For every positive count $d$ and all representatives of its earlier constants, [BOOrder](BOOrder.lean) applies alongside the preceding point, coefficient and chord observations. The proof records the result only after constructing it. [bo_model](BOModel.lean) gives a closed instance.

## How to count a new direction

Write $c=d^3$, $A=3d$ and $J=3d^2$. On $Y^2=X^3+c$ use the nonzero distance $R=X+d$. On $B^2=V(V^2+2AV-J)$ use the nonzero position $V$. Admit either sign of $V$.

1. Start with two tests. The first accepts squares up to the factor three. The companion accepts squares up to the factor minus three.
2. Choose an actual position $g$ that fails its test. On that side alone replace the test $L$ by the rule that accepts $x$ if $L(x)$ or $L(gx)$. This is the existing [BNLift](../bsd-directions/BNLift.lean).
3. Count the number of such steps. An independent reading of length $j$ requires one sequence of choices reaching that length.

[bo_law](BOChain.lean) proves that every accepted live rational acts reversibly on its own test. Removing the last choice [preserves independence at the preceding depth](BOChain.lean). A first choice exists exactly when one of the two chord measurements [fails to return a point or its partner](BOEscape.lean). Two independent original distances suffice for two steps. One on each side suffices too, even if the two positions are represented by the same rational number.

There is an internal bound. [bo_labels](BOLabel.lean) supplies a positive divisor of $J$ representing the position for **every subsequent test**. On the companion it can use the opposite position because their product $-J$ was accepted initially. Cross the unit off both divisor lists. [bo_balance](BOBound.lean) shows that each step can cross off a fresh label from one list. The length plus the number of uncrossed labels stays equal to $2(\tau(J)-1)$, where $\tau$ is the number of divisors. This gives a finite upper bound without deciding which divisors actually arise from rational points. Uncrossed labels may already pass or may never occur.

## How to read the order

Start with the [original coefficients](../bsd-twists/BYCounts.lean) $b_0(n)$. At a positive endpoint $N$ write
$$
 b_{j+1}(N)=\sum_{m\mid N}b_j(m),\qquad
 M_j(N)=\sum_{x=1}^N\sum_{n=1}^x b_j(n).
$$
In [BOScan](BOScan.lean), a row is read if it divides a target. Taking the target equal to the endpoint gives the first operation. Taking the target zero reads every row and gives the running sums. The omission of multiples of primes dividing $6d$ applies only to $b_0$. At later stages all divisors contribute.

* [bo_reading](BOReading.lean) supplies every depth, proves the readings exist at every positive index, and proves uniqueness up to row agreement. The signed outputs use the recovered whole rows.
* [bo_prime](BOPrime.lean) proves $b_j(p)=b_0(p)+j$ for every prime. At retained primes the local count plus this number is $1+p+j$. At two the starting coefficient is zero, so the two running sums give $M_j(2)=2+j$.
* [bo_recover](BOIndex.lean) proves that agreeing at **every** endpoint is equivalent to having the same depth and the same original coefficients, for inputs with the same unit and omission at two. Each scan includes the newest row. [bo_back](BOBack.lean) cancels all earlier contributions by induction on the endpoint. The result concerns exact readings before taking the size comparison.
* [BOThin](BOThin.lean) compares every fixed positive multiple of the double sum with the box of radius $N^2$ at all sufficiently large counts $N$. It uses multiplication and the [signed bound](../RHBounds.lean). No real number, limit value or analytic continuation is an input.

## Three ways to ask the same question

[bo_present](BOClaim.lean) allows any single-valued integer reading satisfying the prime update. [bo_step](BOAdvance.lean) starts with the size test at zero passes and asks at each depth whether one more divisor pass stays small exactly when some chain at that depth can admit a new position. The latter condition uses the two **current** tests. [bo_advance](BOAdvance.lean) proves it equivalent to reaching the next depth. No chosen list of generators or maximal chain enters these statements.

## What finite data can miss

For $d=2$ and $d=37$ the initial coefficients agree through 30. All the scans tested agree through that endpoint too. The totals first differ by $-8$ at 31. These members have different numbers of independent choices in the [ordinary interpretation](IDENTIFICATION.md). Even an exact zero at a finite endpoint is inconclusive. For $d=2$ the first pass gives a positive total at 49, zero at 50 and a negative total at 51.

The following are exact values of $M_j(10000)/10000^2$ from [integer tests](readings.py). These are finite observations. In particular the visible values at $217$ have not settled.

| $d$ | $j=0$ | $j=1$ | $j=2$ | $j=3$ |
| ---: | ---: | ---: | ---: | ---: |
| 1 | −0.00054024 | 0.35044110 | 3.32695284 | 17.68288748 |
| 2 | 0.00424504 | −0.00079382 | 0.96936692 | 8.43069120 |
| 37 | 0.08593776 | 0.05266919 | 0.03088217 | 4.34892780 |
| 217 | −0.03502288 | −0.47315305 | 0.40075722 | 11.05317035 |

## Verification

From the project root run

~~~sh
python3 -B bsd-order/check_order.py --build
python3 -B bsd-order/check_order.py --replay
python3 -B bsd-order/check_order.py --inventory
python3 -B bsd-order/test_order.py -v
~~~

The separate build covered all 21 new modules. Lean reported no axioms for their 63 theorems and 25 definitions. The [completed replay](../verification/bsd-order/replay.txt#L3255) rebuilt 744 sources, compared all three input domains of [bo_return](BOReturn.lean#L58) with the original theorem and rejected a deliberately corrupted proof. The general proof checked 5,190 declarations including 4,170 theorems without Lean natural numbers or the field model. Including the closed instance gave 8,442 declarations and 6,611 theorems in the empty kernel. The [inventory](../verification/bsd-order/summary.json) lists 82 inherited host declarations and 14 project primitives. Their elimination remains open.

An earlier replay ended at BNOffset when the guard's process-list command timed out. The successful run started afresh. During that run the guard discarded the first output for BMCancel and repeated the module successfully.

The inventory comparison and [11 tests](test_order.py) passed, including six [exact arithmetic tests](readings.py). The evidence tests check the public inputs, closed instance, measurement dependencies, required conclusions and inherited supplier. The preceding 420 tests also passed, including the datum lock checks. These checks cover the Lean statements above. The proof using ordinary analytic continuation and two-isogeny descent in [the identification](IDENTIFICATION.md) is separate.
