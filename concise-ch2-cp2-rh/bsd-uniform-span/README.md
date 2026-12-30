# Fixed directions across all earlier markings

**[The general rank equality](../bsd-general/BUClaim.lean#L26) remains open.**
The [new proof](BXwRank.lean#L23) fixes one set of centers before the
radius, prime, divisor layer and marking of the earlier span. The
signed totals recover the number of marked hits. The [one-hit
test](BXwDrop.lean#L21) still places a geometric restriction on which
hits can certify a new direction.

## What the datum fixes

[Start at the direct theorem](BXwDirect.lean#L47). Its input is the
original [polar_select](../polarization/RHPolarSelection.lean#L46).
The proof obtains both tables for the same solution and proves the
[conclusion](BXwDirect.lean#L22) before applying the recording rule.
[The aggregate](BXwReturn.lean#L25) keeps the preceding results on the
same solution. [The closed model](BXwModel.lean#L21) instantiates the
general statement.

The short equation, the line closure and the scale of the growth test
belong to the existing question. No argument here selects those questions
uniquely among all questions about the datum. Within the question the
[normalized edge test](../bsd-inversion/BIvJoint.lean#L24) fixes the
coefficient up to row agreement. The [grid comparison](../bsd-grids/BGdSame.lean#L42)
also compares different presentations of the equation within the proved
range. There is no adjustable weight in the totals once the equation and
depth are fixed.

Write $F$ for the original [BUCoeff](../bsd-general/BULocal.lean#L26),
$G_i=D^i F$ for the full divisor passes and $T_i$ for the double sum of
$G_i$. At a prime $p$ retained by the original mask, let $c$ count the
affine hits. The [prime reading](../bsd-cell-return/BCeTally.lean#L26)
gives

$$
J_i(p)=T_i(p)-2T_i(p-1)+T_i(p-2)=p+i-c.
$$

For a marking $M$, let $u$ be the number of affine hits left after
omitting the marked cells. [BXwRead](BXwRead.lean#L22) takes the original
complement scan and the jump at this prime. Its charge $a$ satisfies

$$
u+J_i(p)+a=p+i,\qquad a=c-u.
$$

Thus a fixed marking has the same charge at every layer. The depth term
cancels. A positive charge forces an actual hit even if several marked
cells miss the equation.

## The quantified comparison

Write $C[y]$ for the [original span](../bsd-general/BUSpan.lean)
of $C$ and $y$. Assume $C$ is closed and $x$ is live. For an adjoining
that passes the original freedom test, the following choices are ordered
by [BXwRoom](BXwBelow.lean#L21) and [BXwGrid](BXwGain.lean#L33).

1. For **each** $y$ in $C[x]$ outside $C$, ask for any count $k$.
   [Descend once](BXwBelow.lean#L29) and fix $k$ signed centers inside
   the smaller span. Distinct centers occupy distinct mutual recovery
   classes over $C$. They lie in the same adjoining.
2. Take any inner radius $s$. There is one finite exclusion of primes
   for the entire box. Its size may depend on $s$ and the chosen centers.
   The [finite scan](BXwFinite.lean#L47) and [bound](BXwBound.lean#L50)
   cover every eligible secant from the centers before an earlier
   marking has been specified.
3. For every prime outside the exclusion, take the [largest eligible
   radius](../bsd-pole-growth/BHwMax.lean#L21) $r$ and the full charge
   $L$ of all hits with a pole at two in that box. Both work for
   **every** input below. The box bounds a common positive denominator
   and both signed numerators separately for each pair.
4. Choose any layer $i$ and any marking in the inner box with a pole at
   two. The marked cells must be decidable on this grid, and all actual
   hits of the marking must be in $C$. There is no decision procedure
   assumed for membership in $C$. The marking can depend on the prime,
   and can have misses or repeated descriptions of a point.
5. If its charge is $a$, [extract every marked hit](BXwExtract.lean#L22)
   once. [Copy](BXwCopy.lean#L22) the resulting list through the opposite
   of each fixed center, retaining the center and the earlier list.
   [The new marking](BXwGrid.lean#L22) has a single charge $b$ at
   **all** layers and satisfies
   $$
   b+1=(k+1)(a+1),\qquad b\le L.
   $$
   Every new hit lies in $C[y]$ outside $C$ and cannot recover $y$ over
   $C$. Each class contributes exactly $a+1$ hits. The gain is strict
   for $k>0$. The output list may depend on the input.

[Every nonempty preceding chain](BXwBase.lean#L21) supplies actual old
charges of arbitrarily large size as the radius grows. The proof uses
its last free step. The comparison also covers the empty starting
family with charge zero.

## How much of the comparison is needed in reverse?

[Use $k=1$, $s=0$ and the empty marking](BXwDrop.lean#L29). Then $b=1$.
The [reverse proof](BXwDrop.lean#L52) uses only a positive charge on
one retained maximal grid at the specified layer for each challenger.
It extracts a hit from the scan. The restriction on its position in
[BXwOne](BXwDrop.lean#L21) is essential. It says that any actual
marked hit $z$ lies in $C[y]$ outside $C$ with $y$ outside $C[z]$.
This is where the strict drop comes from. A scalar charge alone
contains no such statement.

[At successor depth](BXwRank.lean#L35) the witnessing $C$ must still be
the end of an actual chain of the preceding length. The integer $k$
counts classes over that same $C$. It cannot be read as the length
of a chain. In particular a single free enlargement gives every $k$.

## Review of the joint restrictions

The [review](../verification/bsd-uniform-span/review.txt) follows the
types of theorems and the bodies of the definitions they use. The
direct-use checks separately follow proof dependencies.

* [BLCompare](../bsd-affine/BLCompare.lean#L22) uses one layer. Its two
  equivalences ask for realization and a uniform estimate respectively.
  The shared layer does not identify those tests.
* [bwy_split](../bsd-weight-return/BWySplit.lean#L24) reduces the
  simultaneous prime test to independence at the given depth together
  with a common depth-zero condition. [bwy_start](../bsd-weight-return/BWySplit.lean#L37)
  gives the common condition from a fade. This still leaves independence.
* [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) identifies a common
  witness with the conjunction of independence and fading.
  Establishing the witness from either side alone would add information.
* The literal depth-zero search on the original coefficient finds
  [BUStep](../bsd-general/BUClaim.lean#L32), [BKQuestion](../bsd-growth/BKGrowth.lean#L59),
  [BMoTest](../bsd-moments/BMoBridge.lean#L23) and
  [BRvTest](../bsd-recovery/BRvBridge.lean#L21) placing the estimate in a
  conjunction. [BMagResult](../bsd-magnitude/BMagReturn.lean#L31) uses
  it as an antecedent. [BMvResult](../bsd-moving-prime/BMvReturn.lean#L46)
  gives an equivalence. This search is a source index. It cannot rule out
  an indirect derivation.

The unresolved comparison is [BOThin](../bsd-order/BOThin.lean#L20)
on the **full** $G_i$. It asks for $m|T_i(n)|\le n^2$ at every
sufficiently large endpoint for each positive $m$. The empty chain
already exists at depth zero. Its matching estimate is still needed.
At positive depth neither the estimate from the chain nor the marked
strict drops and preceding chain from the estimate have been proved here.

## Reproduction

From the compact-dual source root, run the guarded checks in order.

```sh
python3 -B bsd-uniform-span/check_uniform_span.py --build
python3 -B bsd-uniform-span/replay_checked.py
python3 -B bsd-uniform-span/review_uniform_span.py
python3 -B bsd-uniform-span/test_uniform_span.py -v
python3 -B bsd-uniform-span/readings.py
```

The [build](../verification/bsd-uniform-span/build.txt) checked 28 declarations
in 14 modules. The guard discarded an interrupted output for BXwBound
and repeated that module successfully. The [empty-kernel replay](../verification/bsd-uniform-span/replay.txt)
verified the final objects, compared the input domains with polar_select
and rejected the corrupted proof. The [source inventory](../verification/bsd-uniform-span/summary.json),
[datum checks](../verification/bsd-uniform-span/audit.txt) and
[branch tests](../verification/bsd-uniform-span/tests.txt) are separate.

The [numerical example](readings.py) checks signed pairs on
$y^2=x^3-4x+1$. With two old marks and two centers at $p=17$, the
eight marks occupy distinct cells. There are 24 affine hits and 16
left. The jumps at depths zero through four are $-7,-6,-5,-4,-3$.
Each gives the same charge of eight. The small grids use directly
checked injectivity. The singleton at $p=9221$ also meets the uniform
width test. The [finite checks](../verification/bsd-uniform-span/readings.txt)
make no inference about freedom or fading.
