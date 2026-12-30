# What one line forces on the original grid

[The general internal question](../bsd-general/BUClaim.lean#L20) remains open.
This extension uses the existing line, two grid outputs and signed totals.
The main finding is that **multiplicity is visible in the sum of positions.
The signed check charges the same count for every genuine singleton.**
The common-prime result [blo_common](BLoChain.lean#L31) applies this distinction
at every step of an arbitrary independent chain.

## Begin with the original free step

Fix an earlier closed family $C$ and a new live row $x$ satisfying
[BUFree](../bsd-general/BUSpan.lean#L41). Its condition at $x$ supplies
a row $t$ in the enlarged span, outside $C$, from which $x$ cannot be
recovered over $C$. Thus $t$ cannot be another representative of $x$.

[**blo_free**](BLoFree.lean#L24) proves directly by the span induction that
there is a line through $x,y,z$ with $y\in C$ or $y=x$, and $z\ne x$.
Before any such line is used, an old pair stays in $C$ and moving along a
row cannot leave $C$ or the row of $x$. Those two possibilities cannot
account for $t$. If $C$ is empty, both inputs to this line have the same
row. The conclusion does not say that $z=t$ or that $z$ is outside $C$.

The line, its slope $a$, intercept $b$ and a bounding box can all be fixed
[before specifying a prime or a depth](BLoStep.lean#L24). The box for
comparing the evaluated expressions [exists for every starting radius](BLoRoom.lean#L34).
It uses the original common clearing of each coordinate pair. Three rounds
of the [sum and product bound](BLoBound.lean#L30) suffice. The width tests
are uniform over the boxes.

## Keep both outputs of the same scan

At a sufficiently large retained prime $p$, write $(c,S)$ for the affine
count and the sum of the indices of the hits. Each of the three occurrences
is deleted separately from this **same** original scan. If the remaining
outputs are $(k_i,s_i)$, [blo_balance](BLoBalance.lean#L51) proves

$$
 k_i+1=c,\qquad d_i=S-s_i=1+\bar x_i+p\bar y_i,\qquad
 \sum_{i=1}^3 d_i\equiv a^2+3\pmod p.
$$

The bar denotes the grid representative of the coordinate. The last equality
uses $x_1+x_2+x_3=a^2$ from the original line. A repeated position contributes
its index twice. There is no count of a second deletion from a grid already
missing the same cell. This proof uses no fading, signed test or coefficient
premise.

[**blo_common**](BLoChain.lean#L31) combines the exceptional counts along
the given chain. Outside one finite set, each step has a line record at the
same retained prime. [BLoChain](BLoChain.lean#L23) preserves the predecessor
and the original freedom test at each step. Its converse in
[blo_rank](BLoChain.lean#L53) forgets the extra observations. The observations
alone have not been used to infer freedom.

## Run the test in reverse

[BLoLine](BLoLine.lean#L33) takes three proposed positions, a slope and an
intercept. It requires modular incidence, three signed singleton checks on the
same layer and endpoint, and the displayed congruence for the measured losses.
It does not test point membership, require a position sum to change, assume
the undeleted grid passes, or insert the exact three-input sum rule.

[**blo_exact**](BLoExact.lean#L38) proves that at a positive endpoint with
both width conditions the conjunction is equivalent to the original bounded
line rule **and** [BSqFace](../bsd-square-return/BSqFace.lean) at that same
endpoint. The latter gives the correct signed test for every admissible list.

1. A changed sum on any passing singleton [forces the full grid check](../bsd-finite-span/BZkMark.lean#L44).
2. If none changed, the balance would read $a^2+3\equiv0$. The second
   width condition then forces $a^2+3=0$, impossible for this rational
   slope. This is the [calibration step](BLoLine.lean#L63).
3. Calibration recovers all three points. The [cell index](BLoCell.lean#L24)
   gives the residue of each $x_i+1$. The same bounded comparison lifts
   modular incidence and [the sum rule](BLoLift.lean#L50) to row equalities.

The original [line rule](../bsd-general/BULine.lean) permits all three
inputs to coincide. That case adds nothing to the span. No assertion of
triple tangency follows from the rule.

## The signed total and the endpoint

Use the very same $G$ at depth $i$ of the masked coefficient. Write
$X$ for the double total at $n$ after retaining entries with a prime factor
other than $p$ and taking the next divisor scan. Write $T=n(n+1)/2$ for
the unit triangle and $N=c+1$ for the count including infinity.
[**blo_scale**](BLoScale.lean#L23) proves that for every genuine line in the
box its entire signed line test is equivalent to

$$
 |8R|\le T,\qquad R=N(p-1)^iX+p^{i+1}T .
$$

Each singleton has $k_i+2=N$. Neither the slope nor the removed cell index
remains in this inequality. A second direction can change the positions while
testing exactly the same two signed totals. In particular, intersecting these
checks does not multiply their force by the number of directions.

For $i>0$, [blo_limit](BLoLimit.lean#L23) proves a necessary bound even for
one proposed singleton without a true count. The expression with the
proposed count in place of $N$ has the form $R=T+(p-1)H$ for a whole $H$.
This follows [by induction on powers](BLoPower.lean#L22). At a positive
endpoint $H=0$ violates the signed check. Hence

$$
 8(p-1)\le 8|R-T|\le 9T.
$$

[**blo_escape**](BLoEscape.lean#L23) excludes an entire bounded interval
of positive endpoints at once, allowing the positive previous depth and
the three candidates to vary with the prime. The proof excludes all $n\le c$
when $p>2c^2+1$. The original growth test allows a threshold depending on
the prime. This result rules out interchanging those quantifiers.

## A finite check

On $y^2=x^3+8$ at $p=11$ the original pair is $(11,669)$. The first
signed scan at $n=35$ has $X=-577$ and $T=630$.

| Proposed line | Abscissas in order | Removed indices | Surviving counts | Residuals |
| --- | --- | --- | --- | --- |
| $y=3x/2+1$ | $2,2,-7/4$ | 47, 47, 90 | 10, 10, 10 | 6, 6, 6 |
| $y=x+2$ | $2,-2,1$ | 47, 10, 35 | 10, 10, 10 | 6, 6, 6 |

Using $2,2,-2$ on the same secant instead gives losses $47,47,10$.
All three points are genuine and pass the signed test, yet their abscissas
sum to 2 while the square of the slope is 1. The position balance rejects
this repetition. The signed tests alone cannot supply that balance.

At $n=34$ the secant still has the same position balance, while its residual
is 113 and $8\cdot113>595$. Small primes can also give false positives.
At $p=7$, $n=54$, $y=2x$ and $x=-1,0,1$, the three proposals all miss,
yet $2^2+3$ vanishes modulo 7 and the unchanged count passes the signed
check. These are [finite examples](readings.py). They illustrate the
arithmetic and do not invoke the sufficient width bounds.

## Review of the joint hypotheses

The [paper's common-span comparison](../../papers/bsd-compact-dual/tex/main.tex#L325)
motivates keeping the same inputs throughout. The Lean argument above uses
the original row operations and grid. It introduces no Gram form, lattice or
choice of projection.

* [bzk_rank](../bsd-finite-span/BZkRank.lean#L57) and
  [bsq_joint](../bsd-square-return/BSqJoint.lean#L23) identify joint
  observations with independence **and** fading. Having one conjunct does
  not supply the joint observation.
* [bmd_rank](../bsd-depth-mass/BMdRank.lean#L40) assumes fading and still
  requires the successive span tests. [bpf_independent](../bsd-prime-frequency/BPfReturn.lean#L24)
  proves thinness of a different row that already uses chosen corners.
  The rank conjecture concerns the unmodified repeated coefficient row.
* [bcl_both](../bsd-cancellation/BClPair.lean#L54) exhibits a free and a
  dependent choice with the same surviving count. The new calculation
  explains precisely what the additional line balance recovers.
* [blo_direction](BLoDirection.lean#L23) supplies a fixed line for every
  free step. For this line, success on **every sufficiently late square**
  at unbounded retained primes is equivalent to fading at the next depth.
  The line itself is obtained before specifying that depth. Seeing a
  position balance, or finitely many passing squares, does not establish
  the tail.

[The review](review_line_positions.py) follows statement types and definition
bodies separately from proof dependencies. Its [report](../verification/bsd-line-positions/review.txt)
includes all direct mentions of the target and the innermost statements
combining the rank and growth tests. The scan finds 28 innermost statements for independence with fading,
31 for independence with thinness and five for advancement with thinness.
The sets overlap. All three sets are unchanged from the preceding package.
Ten theorem types and thirteen definitions mention the target directly,
all within equivalences. This search checks for missed explicit results.
It does not decide what can follow by a new proof.

At depth zero the empty chain exists and the initial double-total estimate
is still needed. At a successor the missing result is exactly
[BUStep](../bsd-general/BUClaim.lean#L32). A free extension must force the
eventual estimate, and fading must furnish an extension satisfying the
strict test over its actual predecessors. Neither implication is assumed
or established here.

## Verification

[blo_return](BLoReturn.lean#L77) keeps the three domains of
[polar_select](../polarization/RHPolarSelection.lean#L46), constructs
[BLoResult](BLoReturn.lean#L24) and only then records membership.
[blo_model](BLoModel.lean#L21) instantiates it using the inherited closed
model. The previous package and all original definitions are unchanged.
The line lemmas import only local grid and span proofs. The previous
aggregate is imported at the final result.

From the project root, with the shared guard available, run

```sh
python3 -B bsd-line-positions/check_line_positions.py --build
python3 -B bsd-line-positions/replay_checked.py
python3 -B bsd-line-positions/check_line_positions.py --inventory
python3 -B bsd-line-positions/review_line_positions.py
python3 -B bsd-line-positions/readings.py
python3 -B bsd-line-positions/test_line_positions.py -v
```

The [build](../verification/bsd-line-positions/build.txt) covers all 19
local modules and reports no axioms for 33 theorems and nine definitions.
The fresh kernel checked 9,535 theorem statements. The general proof
covers 7,094 theorems without Lean natural numbers or the field model.
The driver compared all three binder domains with the original input
and rejected an intentionally corrupted return proof.
See the [empty-kernel replay](../verification/bsd-line-positions/replay.txt),
[source and proof inventory](../verification/bsd-line-positions/summary.json),
[negative controls](../verification/bsd-line-positions/tests.txt),
[datum audits](../verification/bsd-line-positions/audit.txt) and
[finite readings](../verification/bsd-line-positions/readings.txt).
The finite readings supply no proof data.
