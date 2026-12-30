# What one free enlargement determines

[The direct proof](BDrDirect.lean#L57) starts at the original datum and
returns [these conclusions](BDrDirect.lean#L23) on the selected solution.

Four instances of the original [line rule](../bsd-general/BULine.lean#L31)
determine both coefficients of the short equation. The comparison shares only
the abscissas. The two presentations may use different ordinates, slopes and
intercepts. No prime or size bound is needed for this identification.

[One free step](BDrFree.lean#L30) supplies the four instances. A smaller span
remains free over the same earlier family. Even the last step of a nonempty
independent chain therefore contains [two disjoint sets of witnesses](BDrChain.lean#L25).
Each set determines the same [coefficient and signed totals](BDrRead.lean#L27)
at every fixed depth.

The [general internal BSD equality](../bsd-general/BUClaim.lean#L26) is still
open. The new result rules out varying the equation or totals while keeping
these line incidences fixed. Counting disjoint copies of the incidences would
already count the same free enlargement more than once.

## What is shared

Start with the zero row of $x^3+Ax+B-y^2$ and the existing sum test for
three abscissas on a line. [BDrLines](BDrLines.lean#L26) abbreviates four
such tests with the indicated inequalities.

| First two abscissas | Third abscissas |
| --- | --- |
| $x,u$ | $a,b$ with $a\ne b$ |
| $x,v$ | $c,d$ with $c\ne d$ |

The three inputs $x,u,v$ are pairwise distinct. A third abscissa may repeat
an input. Equality here means agreement of rows. [bdr_four](BDrFour.lean#L45)
allows arbitrary competing coefficients. It requires no integrality,
nonsingularity, independence, growth or condition on the competing signs.

Write $Y,V$ for ordinates at $x,u$. The [first output](BDrGap.lean#L36)
gives $(u-x)^2(x+u+a)=(V-Y)^2$. Each ordinate at a fixed abscissa agrees
with one of its two signs. Since $a\ne b$, the second squared difference
must be $(V+Y)^2$. [The two-sign calculation](BDrSigns.lean#L24) covers
all four possibilities. [Expanding both squares](BDrDouble.lean#L23)
uses only distributivity and the additive rules on the rows. Thus
[the two outputs together](BDrSigns.lean#L46) give

$$
(u-x)^2(2(x+u)+a+b)=2(Y^2+V^2).
$$

[Remove the two cubes](BDrReduce.lean#L23) to obtain the shared value

$$
L(x,u)=\frac{(u-x)^2(2(x+u)+a+b)}{2}-x^3-u^3=A(x+u)+2B .
$$

The second pair gives $L(x,v)$. Their difference is $A(u-v)$.
[Cancel the nonzero gap](BDrFour.lean#L23) to fix $A$, then cancel the
doubling to fix $B$. Lean uses the original products and sums throughout.

### A check on the need for a second pair

On $y^2=x^3+8$, take $(2,4)$ and $(1,3)$. They give third abscissas
$-2,46$. On $y^2=x^3-14x+29$, take $(2,3)$ and $(1,4)$. These give
the very same two outputs. In both cases $3A+2B=16$. At depth zero the
two totals agree at 2 and differ at 11, with values $-9$ and $-32$.

On the first equation use $(-7/4,-13/8)$ with $(2,4)$ as the second pair.
The outputs $2,34/225$ give $A/4+2B=16$. Together the pairs force
$A=0$ and $B=8$. This example includes a repeated input as a third
abscissa. The [exact checks](readings.py) also reverse the order of the
outputs. The [numbers](../verification/bsd-line-recovery/readings.txt)
supply no proof data.

## Why a single step suffices

Fix a closed family $C$ and a live $y$ free over it. Write $C[y]$ for
[BUSpan](../bsd-general/BUSpan.lean#L19). Each use of
[BUFree](../bsd-general/BUSpan.lean#L41) gives a new position with a
strictly smaller span over $C$. Keep $C$ unchanged throughout.

1. [bdr_drop](BDrDrop.lean#L30) finds such a position with nonzero ordinate
   in at most four strict descents. Four distinct zero ordinates are
   impossible. For three distinct roots the two divided differences
   vanish, so [their abscissas sum to zero](BDrRoot.lean#L44).
   Holding the first two fixed forces the third. This step needs neither
   a pole condition nor a mask.
2. Repeat to obtain $x,u,v$ with successively smaller spans and nonzero
   ordinates. Take a further strict drop to $k$ below $v$. For each of
   $(x,u)$ and $(x,v)$, [reversing the first sign](BDrSecants.lean#L24)
   gives distinct outputs. Equal outputs would force one input ordinate
   to vanish.
3. All four outputs are in $C[y]$. A return to $C[u]$ would recover
   $x$ there by [the same line](BDrLines.lean#L41), contradicting strict
   descent. Thus all seven displayed positions lie in $C[y]$ outside
   $C[k]$. The statement [BDrBetween](BDrFree.lean#L23) allows repeated
   positions. It does not prescribe seven different rows.
4. The new $k$ remains free over $C$. Apply the very same construction
   there. The second set lies inside $C[k]$, disjoint from the first.
   [bdr_chain](BDrChain.lean#L25) applies this argument to the last
   enlargement of every positive chain. Neither construction supplies
   a free point over the *enlarged* family $C[y]$.

## Which freedom survives

[The earlier inversion result](../bsd-inversion/BIvJoint.lean#L24)
fixes a normalized row once all its local relations are given. Here
[bdr_inside](BDrChain.lean#L47) starts even earlier. A competing equation
need only preserve lines in one direction on the indicated part of the
span. The four lines already force the original coefficients.
[bdr_read](BDrRead.lean#L71) derives integrality of the competitor and
existence of its mask, then compares **every** such mask. The coefficient
predicates agree at every input and output.

Since the mask omits two, the original double total at 2 is $2+i$ at
depth $i$. [bdr_second](BDrRead.lean#L40) uses this one reading to
identify the depth. At that depth every exact total agrees, and any original
chain transports with pointwise agreement of its final family.
[BDrRead](BDrRead.lean#L27) preserves independence between presentations
and preserves fading between presentations. Neither equivalence compares
independence **with** fading.

The [paper's finite argument](../../papers/bsd-compact-dual/tex/main.tex#L324)
starts with one span. [The application](../../papers/bsd-compact-dual/tex/main.tex#L614)
requires both evaluations to measure that span with the same multiplicity.
The new theorem establishes common input data even after discarding the
ordinates. It leaves the growth issue in [bu_step](../bsd-general/BUClaim.lean#L37)
unchanged. First show that the original signed total satisfies the eventual
square bound at depth zero. Then show that one further divisor pass satisfies
it exactly when some chain of the current length admits a free enlargement.
[bws_tail](../bsd-depth-signs/BWsTail.lean) already proves unbounded negative
prime-power weight at the very depth that fades. It takes fading as input.
The [statement review](../verification/bsd-line-recovery/review.txt) lists
the restrictive conjunctions and the difference between type and proof
dependencies. A finite numerical discrepancy cannot decide the eventual bound.

## Verification

[bdr_direct](BDrDirect.lean#L57) and [bdr_return](BDrReturn.lean#L28) use
the binder domains of the unchanged
[polar_select](../polarization/RHPolarSelection.lean#L46).
The direct theorem constructs the new facts before recording membership.
The second theorem attaches the earlier results to the same unit, origin
and tables. [bdr_total](BDrRead.lean#L61) copies each of the two scans
using the original recurrence. The larger conjunction in
[biv_exact](../bsd-inversion/BIvMatch.lean) was unnecessary here.
The direct proof uses no pole condition, auxiliary list fit, cleared
reciprocal row, or previous BSD result bundle.
[bdr_model](BDrModel.lean#L21) instantiates the result using the inherited
closed model. This supplies a realization of the input. The free-step
theorem quantifies over actual free steps, with no universal existence
claim. The general argument uses the inherited relational arithmetic,
logical rules and Lean kernel. The concrete tower uses Lean natural
numbers. The only imports are local Lean sources. The preceding aggregate
is used in the result wrapper. No external proof data is introduced.

From the project root run

~~~sh
python3 -B bsd-line-recovery/check_line_recovery.py --build
python3 -B bsd-line-recovery/replay_checked.py
python3 -B bsd-line-recovery/check_line_recovery.py --inventory
python3 -B bsd-line-recovery/review_line_recovery.py
python3 -B bsd-line-recovery/readings.py
python3 -B bsd-line-recovery/test_line_recovery.py -v
~~~

The [guarded build](../verification/bsd-line-recovery/build.txt) checked
16 local modules. All 27 new theorems and five definitions reported no
axioms. The [fresh replay](../verification/bsd-line-recovery/replay.txt)
verified the 2,420 compiled modules and checked 9,560 theorem statements
in an empty kernel. Replay compared both sets of three input domains with
the locked theorem and rejected a deliberately corrupted return proof.

| Proof including dependencies | Declarations | Theorems |
| --- | ---: | ---: |
| Original `polar_select` | 3,266 | 2,712 |
| Direct `bdr_direct` | 3,548 | 2,933 |
| Additional dependencies and new results beyond `polar_select` | 282 | 221 |
| With the preceding results, `bdr_return` | 8,796 | 7,119 |

The [review](../verification/bsd-line-recovery/review.txt) ends with the
full difference between the first two sets. It counts everything the direct
proof uses beyond the starting theorem, including earlier local results.
The general proof does not depend on Lean natural numbers or the field model.

See the [source and proof inventory](../verification/bsd-line-recovery/summary.json),
[negative controls](../verification/bsd-line-recovery/tests.txt) and
[datum checks](../verification/bsd-line-recovery/audit.txt).
