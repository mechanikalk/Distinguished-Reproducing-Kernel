# Proper divisor totals from one fade

[The internal rank equality](../bsd-general/BUClaim.lean#L20) remains open.
This branch removes the hypothesis of fading at **all earlier depths**
from the [previous sign argument](../bsd-recovery/BRvProper.lean#L47).
It also determines the effect of every further full divisor pass on
the prime-cube reading.

## What is fixed

The [direct theorem](BVuDirect.lean#L53) takes the original
[polar_select](../polarization/RHPolarSelection.lean#L46) input. The
[aggregate theorem](BVuReturn.lean#L25) uses the same tables for the
previous results, the new signed totals and the [corners of each
independent chain](BVuJoint.lean#L23). The [closed instance](BVuModel.lean#L21)
uses the existing model. Both public proofs establish their conclusions
before recording membership.

The question specifies short equations, the span test and the growth
scale. For an equation and its nonzero mask the
[existing comparison](../bsd-inversion/BIvJoint.lean#L24) fixes the
coefficient row from the normalized prime readings, up to agreement.
A change of presentation preserving those readings and the depth
preserves all the signed totals.

Write $F$ for that [coefficient](../bsd-general/BULocal.lean#L26).
The following notation abbreviates the existing
[full](../bsd-order/BORepeat.lean) and
[proper](../bsd-intersections/BInPass.lean) divisor passes and the
[double sum](../bsd-order/BOScan.lean).

$$
D F(n)=\sum_{d\mid n}F(d),\qquad
P F(n)=\sum_{d\mid n,\ d<n}F(d),\qquad H_{i,j}=D^j(P^i F).
$$

$$
T_H(n)=\sum_{d=1}^n(n+1-d) H(d).
$$

The rank question at depth $k$ uses $T_{H_{0,k}}$.
For $i>0$, $H_{i,j}$ is a difference of actual full rows, with highest
depth $i+j$. This distinction matters when interpreting a growth bound.

## Forced multiplicities

The weight row $W=P^i 1$ counts proper paths. The test
[BSzStop](../bsd-saturation/BSzStop.lean#L22) at $m$ says $P W(m)=0$.
At every such index [bvu_last](BVuLast.lean#L43) and
[bvu_core](BVuDirect.lean#L39) give $H_{i,j}(m)=W(m)$ for **every** $j$.
Further proper passes there vanish. There is a single $W$ before the
choice of full depth or independent chain.

Put $r=2^i$. At every odd prime $p$, including an omitted prime whose
label is zero, [bvu_jump](BVuJump.lean#L29) gives

$$
T_H(pr)-2T_H(pr-1)+T_H(pr-2)
= F(p)+i^2+j(i+1),\qquad H=H_{i,j}.
$$

The [existing square contribution](../bsd-saturation/BSzJump.lean#L24)
gives the first two terms. Inserting $p$ into the stopped power has
[exactly $i+1$ positions](BVuSlope.lean#L53).
[Each full pass adds that same amount](BVuSlope.lean#L24).
This formula needs neither fading nor any chosen points. Given a chain,
[bvu_joint](BVuJoint.lean#L38) makes $r$ its vertex count including the
empty corner. At primes outside a single finite exclusion for that
list, the complement count and this jump use the same prime label at
every full depth.

## Consequences of a single fade at depth k

For $i+j\le k$, [bvu_growth](BVuGrowth.lean#L37) gives arbitrarily
late intervals from $n$ through $n+C\lfloor\sqrt n\rfloor$ on which
$m|T_H(t)|\le t^2$ throughout. The positive integers $m,C$ and the
lower cutoff for $n$ are specified before choosing $n$. The starting
point may depend on the row and those three parameters.

For $i+j<k$ the same theorem forces a negative total at some $n>2^i$.
The [first unit](BVuLast.lean#L51) survives all full passes.
At the negative endpoint the stopped contribution $x$ is
[strictly positive](BVuNegative.lean#L45), and the exact remainder $y$
satisfies $x+y=T_H(n)<0$. This endpoint works for every presentation of
the stopped weights. It can depend on $i,j$. The argument proves a
reversal, without a bound on its frequency.

The key step is [subtraction before choosing endpoints](BVuSubtract.lean#L23).
Two arbitrarily late sets of endpoints need not meet. The proof uses
[BVuBack](BVuStep.lean#L22) to induct on computations that descend
divisor passes and add terms with a proved tail bound. Subtraction
commutes with the common divisor scan. At each stage the two thin
terms have a common tail. The [crossing](BVuCross.lean#L22) is taken
inside that tail. [bvu_layers](BVuLayers.lean#L36) builds this proof for
each actual difference from the single terminal fade. All auxiliary
rows are discharged inside the proof.

## A test of the conjunction

For each positive depth $i$, [bvu_single](BVuSingle.lean#L64) proves

$
\operatorname{BUIndependent}(1)\quad\Longleftrightarrow\quad
\text{the joint list test at depth }i.
$

The [test](BVuSingle.lean#L45) retains the earlier
[point positions](../bsd-positions/BPtSingle.lean#L24), the complementary
prime count, the stopped-weight grid and **every** full-pass jump on
the same list. The grid and jumps share one finite exclusion. Each
positional challenge can further restrict the primes, with all
comparisons still made together. The forward implication first obtains
the list, then proves the new tests on that list. The reverse implication
forgets the extra measurements and recovers a first direction.

[The public statement](BVuJoint.lean#L23) supplies the proper row and
weight row used here for every depth. It also records what an actual
chain supplies. The extra clause is the history of points chosen
successively over larger spans. The list test has no such history.
This result does not assert existence of any particular curve with
only one direction, or disprove the rank equality.

## Which conjunction is still missing

* [BUChain](../bsd-general/BUChain.lean#L20) requires freedom over each
  **enlarged** span. [bin_nested](../bsd-intersections/BInNested.lean#L59)
  constructs finite cubes of arbitrary dimension inside a single free
  enlargement. Its marks are free over the original span. The prime
  formula itself is already available before asking for any chain.
* [bwy_split](../bsd-weight-return/BWySplit.lean#L24) proves that the
  earlier simultaneous run at depth $k$ is equivalent to independence
  at $k$ **and** a run at zero. A fade supplies the second conjunct.
  Recovering the first from a fade remains open.
* For the other direction [BOThin](../bsd-order/BOThin.lean#L20)
  requires the bound at **every** endpoint after one cutoff for each
  $m$. The intervals above are conditional on a fade and do not give
  that tail from independence. At depth zero the empty chain already
  exists, so the universal initial fade is itself part of the goal.

The [review](../verification/bsd-proper-return/review.txt) lists the
actual statement bodies and the proof dependencies separately.

## Verification

Run from the parent directory. The build and kernel driver use the
shared single-process guard. The driver checks every cached module
against its source, compiler, flags, imports and object hash. It uses
the project's [direct-cycle patch](../audit/direct-cycle.patch) only
on the staged copy. The [fresh replay](../verification/bsd-proper-return/replay.txt)
checked 12,286 declarations including the closed model and rejected
the deliberately corrupted return proof. The general proof uses
7,310 theorems without the field model or `Nat`. The driver compares the actual binder
domains of both public theorems with the locked input.

```sh
python3 -B bsd-proper-return/check_proper_return.py --build
python3 -B bsd-proper-return/replay_checked.py
python3 -B bsd-proper-return/check_proper_return.py --inventory
python3 -B bsd-proper-return/review_proper_return.py
python3 -B bsd-proper-return/test_proper_return.py -v
python3 -B bsd-proper-return/readings.py
```

[Finite checks](../verification/bsd-proper-return/readings.txt) compare
the proper scans with direct differences of full passes through index
1,000. For $A=-4,B=1$, the row $H_{1,1}$ first reverses at 449,
where $21{,}418-21{,}474=-56$. These finite calculations are separate
from the proofs.
