# Which readings determine a cube?

[The general internal BSD equality](../bsd-general/BUClaim.lean#L26) is open.
For an actual cube of independent choices, a small part of the signed table
identifies the length of the cube. A second theorem pinpoints a limitation.
Disjoint sets of marked cells can give **identical remaining counts** on
every prime outside one finite exclusion, even when only one set can
generate the specified span.

The [general theorem](BEnReturn.lean#L66) uses the original three inputs of
[polar_select](../polarization/RHPolarSelection.lean#L46).
[ben_result](BEnReturn.lean#L51) proves the consequence before the membership
rule records it. [ben_model](BEnModel.lean#L21) supplies a closed instance.
The [previous result](../bsd-prime-multiplicity/BRcReturn.lean#L24) and the
original mask, coefficient, chain, divisor passes and double sums are unchanged.

## The two measurements

Fix a nonsingular short integral equation, its mask and the [coefficient
row](../bsd-general/BULocal.lean#L26) $F$. For $G=D^i F$ write the existing
double total as $T(n)=\sum_{a=1}^n(n+1-a)G(a)$. The [prime rule](../bsd-general/BUReading.lean#L35)
gives $N_p+G(p)=1+p+i$ at each retained prime. Two is always omitted.
Hence $G(1)=1$, $G(2)=i$, and [ben_two](BEnMatch.lean#L30) gives
$T(2)=2+i$. At any prime the [second difference](../bsd-grids/BGdJump.lean#L21)
$\Delta^2 T(p)=T(p)-2T(p-1)+T(p-2)$ reads $G(p)$.

For given marks $R$ let $c$ count the remaining affine hits at $p$.
[BEnMatch](BEnMatch.lean#L23) uses the following two equalities.

$$
k=T(2)-2,\qquad c+2^k+\Delta^2T(p)=1+p+k.
$$

The definition has no supplied depth, full grid count, independence or
growth hypothesis. In Lean both equalities are written as additions.
The prime must be retained for the identification.

* [ben_corners](BEnCorners.lean#L22) starts with **any** prescribed
  [corner construction](../bsd-cube/BCuDouble.lean#L43) of length $j$.
  It derives a list with exactly the same pairs and length $2^j-1$.
  Each step keeps the old corners, adds the chosen point and produces
  the opposite side by chords. Including infinity gives $2^j$.
* [ben_nodes](BEnNodes.lean#L23) fixes one finite exclusion for this cube
  before varying the layer. At each remaining prime, $c+2^j=N_p$.
  Subtraction in ordinary notation gives $2^k=2^j$ precisely when the
  measurement succeeds. In Lean [ben_match](BEnMatch.lean#L56) cancels
  the common terms. The test is equivalent both to $i=j$ and to agreement
  of **all** signed totals with any layer at depth $j$ of this equation.
* [ben_chain](BEnNodes.lean#L58) recovers a chain with a prescribed
  span $C$. The witness on the right can have any length initially.
  One prime outside both exclusions fixes the length. Freedom of each
  successive choice is part of the corner construction.

## Why the span condition matters

For every nonempty cube $R$ of length $j$ and span $C$,
[ben_compare](BEnCompare.lean#L32) constructs a proper closed subfamily
$H\subsetneq C$ reached by a chain of the **same length**. It gives a
second list $U$ inside $H$ satisfying all the following conditions.

* The marked cells of $R$ and $U$ are disjoint outside one finite exclusion.
* Their remaining counts agree there. For **every** table, even before
  choosing its depth, the two local tests are equivalent.
* There is no corner construction at any length with marks $U$ and final
  span $C$. A position $x$ of $C$ is missing from $H$. If $U$ were the
  corners, its generators would all lie in $H$, forcing $x$ into $H$.

[ben_lower](BEnProper.lean#L22) applies the existing freedom condition
to the last chosen point itself. It replaces that point by a lower
position that cannot recover it and supplies the other marks inside this
smaller span. [ben_exclude](BEnProper.lean#L46) uses the definition of
the generated span. This comparison rules out recovering **that span**
from the tallies and table alone. It leaves the existential rank question
intact. In particular both spans in this construction have a chain at $j$.

[ben_eight](BEnEight.lean#L22) instantiates the comparison on $y^2=x^3+8$
at depth one. For a separate [finite illustration](../verification/bsd-prefix-energy/readings.txt),
the point $(-7/4,13/8)$ and its double reduce to $(3,4)$ and $(14,4)$ at
19. Either deletion leaves 26 affine hits. At depth one the jump is $-7$,
and $26+2-7=21=1+19+1$. The finite calculation makes no claim about
the spans of those two particular points.

## What the same additions force about growth

Write $l$ for any positive common multiple of the indices through $n$.
Use $f_a=(l/a)G(a)$ from the [existing divided row](../bsd-spacing/BSpMix.lean).
For this paragraph use $P_i=\sum_{a\le i} f_a$ and $A_i=\sum_{a\le i}P_a$.
[BEnRead](BEnRead.lean#L23) fixes the three quantities

$$
V_n=\sum_{a\le n}|f_a|,\qquad
W_n=\sum_{a\le n}|P_a|,\qquad
E_n=\sum_{a\le n}P_a^2.
$$

[Existence](BEnRead.lean#L30) and [uniqueness up to row agreement](BEnRead.lean#L57)
hold before any growth condition. The same quotient and signs are used
throughout. To see why earlier swings matter, take the unweighted original
row for $y^2=x^3-x$. Through index eight the first sums are
$1,1,1,1,-1,-1,-1,-1$. Their sum is zero and their absolute sum is eight.
On the divided row for $y^2=x^3+25x+67$ one has
$0<7000000 |A_{48}|<W_{48}$.

The proof takes the [change of the product](BEnProduct.lean#L23) of the two
running sums,

$$
A_i P_i-A_{i-1}P_{i-1}=P_i^2+A_{i-1} f_i.
$$

If $s=b^2$ and $s|A_i|\le c$ up through $n$, the
[simultaneous induction](BEnTrack.lean#L53) gives
$s E_n\le c V_n+s A_n P_n\le 2c V_n$. It also gives
$b B W_n\le n B^2+s E_n$ by [comparing the two squares](BEnYoung.lean#L22)
at each step. The multipliers are proof variables eliminated in the
conclusion. The argument uses the existing order, sums and products.

[ben_layer](BEnLayer.lean#L50) applies the estimates to the actual row and
also after keeping only indices coprime to any fixed positive $t$. In both
cases fading refers to the same original $F$. The thresholds are uniform
over the permitted clearing counts. Write $F_i$ for fading at depth $i$.

| Hypothesis | Consequence |
| --- | --- |
| $F_{i+1}$ | [Relative cancellation](BEnRelative.lean#L33), $W_n=o(nV_n)$ and $E_n=o(nV_n^2)$ |
| $F_i$ and $F_{i+1}$ | [Sharper estimate](BEnAdjacent.lean#L33), $E_n=o(nlV_n)$ |
| $E_n=o(nl^2)$ | [Small absolute mean](BEnSmall.lean#L31), $W_n=o(nl)$, hence [both depths fade](BEnLayer.lean#L32) |

The first row uses [the earlier signed estimate](../bsd-harmonic-sign/BHsLayer.lean)
at every preceding cutoff. [ben_uniform](BEnUniform.lean#L84) handles the
initial segment, then [ben_cancel](BEnCancel.lean#L23) removes the positive
factors with $b=3k$ and $B=V_n$ at precision $k$. The second row uses the
[adjacent-depth identity](../bsd-center/BCnDescent.lean#L29). In the last
row take $b=2k$ and $B=l$. The [existing implication](../bsd-prefix-descent/BPzLoss.lean#L76)
applies to the resulting bound on $W_n$.

The factors $V_n$ and $l$ cannot simply be interchanged in these estimates.
The first two bounds do not supply the hypothesis in the last row. The last
row is a sufficient condition and is not assumed in the general theorem.

## Where the conjunctions stop

The [definition of independence](../bsd-general/BUChain.lean#L26) quantifies
over the final span. [Fading](../bsd-order/BOThin.lean#L27) tests the same
coefficient after a specified number of divisor passes. The new result
distinguishes identification of that number from control of the tail.

The [conjunction index](../bsd-prefix-descent/CONJUNCTIONS.md) tracks the
first statements that depend on both properties. The most direct comparison is
[bsr_match](../bsd-span-growth/BSrMatch.lean#L85). The first clause
identifies independence from a rate on the supported positions. Its
second clause adds the rate on the complementary positions and concludes
independence **and** fading. The support, candidate, depth and rate
denominator must stay the same. The first clause alone supplies no rate
on that complement.

Three later statements are also important.

* [bzk_rank](../bsd-finite-span/BZkRank.lean#L57) at positive length
  identifies a chain of tail tests with the conjunction of independence
  and fading. Obtaining this chain from either part separately would
  require a further proof.
* [bhw_peaks](../bsd-pole-growth/BHwPeaks.lean#L23) assumes fading at a
  sufficiently high depth and tests independence at **one**.
* [bhw_high](../bsd-pole-growth/BHwHigh.lean#L58) assumes both a small
  divisor total and a first independent direction.

The [one-step form](../bsd-general/BUClaim.lean#L32) exhibits the gap
without introducing any new observable. At zero, [the empty chain](../bsd-general/BUChain.lean#L34)
is automatic. A proof of $T_F(n)=o(n^2)$ for every nonsingular equation
is still needed. At a successor one must show both implications between
a free enlargement at $i$ and $T_{DG}(n)=o(n^2)$ for $G=D^iF$.
No implication here rules out a proof using other consequences of
the datum.

## Verification

The [guarded build](../verification/bsd-prefix-energy/build.txt) recompiled
20 modules and reported no axioms for 34 theorems and ten definitions.
The [empty-kernel replay](../verification/bsd-prefix-energy/replay.txt)
verified 2,337 compiled modules, replayed 11,870 declarations, checked
9,409 theorem statements and rejected a corrupted proof. The general
proof uses 8,618 declarations and 6,968 theorems without Lean natural
numbers or the concrete field model. The kernel and inherited logical
primitives remain part of verification.

The [review](../verification/bsd-prefix-energy/review.txt) distinguishes
statements from their proof dependencies. The 13 definitions and ten
theorems directly referring to the universal equality retain it in an
equivalence. [Regression tests](test_prefix_energy.py) check the original
binders and inherited declarations, the span restriction, the three
different estimates and the dependencies used in each direction.
The [finite examples](readings.py) are independent checks outside Lean.

To reproduce from the project root, run these commands in order.

~~~sh
python3 -B bsd-prefix-energy/check_prefix_energy.py --build
python3 -B bsd-prefix-energy/replay_checked.py
python3 -B bsd-prefix-energy/test_prefix_energy.py -v
python3 -B bsd-prefix-energy/review_prefix_energy.py
~~~

The replay driver checks the compiler, flags, patch, source, imports and
object hashes before using the cached objects. The checker's `--replay`
option rebuilds the whole dependency closure from source under the guard.
