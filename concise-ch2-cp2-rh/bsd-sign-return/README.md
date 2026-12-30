# What the sign test across depths actually imposes

[The direct theorem](BLjDirect.lean#L34) starts at the unchanged
[datum](../polarization/RHPolarSelection.lean#L46). It proves
[BLjPrimes](BLjDirect.lean#L23) before applying the membership rule.
The [general BSD equality](../bsd-general/BUClaim.lean#L26) remains open.

Fix any whole $A,B$ with nonzero mask $h$ and put $F=$
[BUCoeff](../bsd-general/BULocal.lean). For a chosen depth bound $E$,
exclude one finite set of primes. At each remaining prime $p$ the following
three tests are equivalent.

* $F$ takes a negative value on some positive power of $p$.
* The same holds on **every** layer $D^iF$ for $0\le i\le E$.
* The first negative second differences of the signed totals on that
  column occur at **one of two fixed powers**, as described below.

This answers the question about restrictive conjunctions for
[BSpSame](../bsd-spacing/BSpSame.lean#L23). Requiring all these signs
together gives exactly the original sign test. [blj_prime](BLjPrime.lean#L33)
requires no independence, fading, point, sign witness or choice of lattice.
It does not assert that all columns have a negative entry.

## Why test this conjunction?

The [paper's rank argument](../../papers/bsd-compact-dual/tex/main.tex#L324)
starts with one span. [Its application](../../papers/bsd-compact-dual/tex/main.tex#L614)
uses the two readings of the same local nodes. The question here is whether
the simultaneous sign tests on just such a node distinguish how many times
an independent enlargement occurred.

[Equation recovery](../bsd-line-recovery/BDrRead.lean#L71) already
forces the same coefficients and totals from four line incidences.
[The second endpoint](../bsd-line-recovery/BDrRead.lean#L40) even fixes
the depth, since its value is $2+i$. Fixing an exact total and asking
only about the sign of an entry are different operations.

For $G=D^i F$ the original [signed total](../bsd-order/BOScan.lean) is

$$
T_G(m)=\sum_{n=1}^m (m+1-n)G(n).
$$

[blj_jump](BLjExtend.lean#L40) uses the existing [three endpoints](../bsd-intersections/BInJump.lean#L25)
to read $G(m)=T_G(m)-2T_G(m-1)+T_G(m-2)$ at a negative entry.
The unit is positive. Agreement here and in the proof is agreement of rows.
Different names for the same row cannot change the sign.

## A single extra exponent for all the passes

The new definitions [BLjClear and BLjGrow](BLjBasic.lean#L23) abbreviate
nonnegativity through one exponent and a comparison between adjacent
entries in that prefix. They add no adjustable data to the equation.

Write $X_k=G(p^k)$, $R_k=G(2^k)$ and $v=F(p)$. The mask omits two.
[The exact column relation](../bsd-paired-powers/BPyBalance.lean#L98)
and [the omitted column](../bsd-paired-powers/BPyColumn.lean#L23) give

$$
X_{k+2}+pX_k=v X_{k+1}+R_{k+2},
\qquad 0\le R_{k+1}\le iR_k,\qquad X_0=R_0=1 .
$$

[blj_tail](BLjTail.lean#L36) takes $J=E+1$ and omits the primes dividing
the mask and a common multiple through $(4J)^2+2J^2$. This suffices to
make $p$ large enough for **both** comparisons. The common multiple can
vary. No weight or entry of $F$ changes. Fix any layer $i\le E$ and
suppose that $X_0,\ldots,X_{a+1}$ are nonnegative.

1. When $2Jv\le p$, [blj_small_step](BLjSmallStep.lean#L24) starts with
   $R_k\le X_k$. Then $2R_{k+2}\le 2J^2X_k\le p X_k$. The column
   relation and $X_{k+2}\ge0$ give $p X_k\le 2v X_{k+1}$, hence
   $JX_k\le X_{k+1}$. This also propagates $R_{k+1}\le X_{k+1}$.
   [The induction](BLjSmall.lean#L23) stops at $X_a$ using only the
   one additional sign at $X_{a+1}$.
2. When $p\le2Jv$, put $t=4J$. Then $t^2\le p$ and $2p\le tv$.
   At the first power $X_1=v+i\ge t$. If $tX_k\le X_{k+1}$, then
   $t^2 X_{k+1}+ptX_k\le 2pX_{k+1}\le tv X_{k+1}$.
   [blj_large](BLjLarge.lean#L24) uses $R_{k+2}\ge0$ in the very same
   relation to propagate $tX_{k+1}\le X_{k+2}$ through the prefix.

In either case $iX_{k-1}\le X_k$ through exponent $a$. Now remove a
divisor pass. If $X$ is the column after a pass and $Y$ the column
before it, [bv_power](../bsd-removal/BVPower.lean) gives
$X_k=X_{k-1}+Y_k$ for $k>0$. Both units equal one.
For $i>0$, $0\le Y_k\le X_k$ and

$$
(i-1)Y_{k-1}\le (i-1)X_{k-1}\le Y_k .
$$

[blj_strip_step](BLjStrip.lean#L24) spends one unit of the multiplier.
[blj_strip](BLjStrip.lean#L61) removes all passes with **no further
loss of exponents**. Thus $F$ is nonnegative through exponent $a$.

## Exactly where a first negative can go

[blj_first](BLjFirst.lean#L19) searches a finite prefix ending at a
known negative entry. If the entry came from any later layer, the
[earlier-column proof](../bsd-spacing/BSpEarlier.lean) first supplies
one on $F$. No decision about an infinite search is made.

Let $a$ be the first negative exponent of $F$. All earlier entries stay
nonnegative [under every divisor pass](BLjForward.lean#L24). If a layer
through $E$ were nonnegative through $a+1$, the preceding argument would
give $F(p^a)\ge0$. Hence the first negative is at $p^a$ or $p^{a+1}$.
[BLjPair](BLjPair.lean#L25) fixes both locations before any layer or
representative is selected. Once a layer is nonnegative through $a$,
[blj_later](BLjForward.lean#L48) gives that same nonnegative prefix at
every later layer. Within the chosen range a switch can occur only once.

The [finite checks](readings.py) use $y^2=x^3-4x+1$, $E=3$. The
sufficient cutoff is $288$. At $p=307$ the original grid gives $v=-1$.

| Depth | Entry at 307 | Entry at $307^2$ | First negative exponent at 307 | First negative exponent at 5 |
| ---: | ---: | ---: | ---: | ---: |
| 0 | -1 | -306 | 1 | 1 |
| 1 | 0 | -306 | 2 | 1 |
| 2 | 1 | -305 | 2 | 1 |
| 3 | 2 | -303 | 2 | 4 |

The first column of values is also recovered from the double totals at
305, 306 and 307. At 5 the fourth layer displayed has initial entries
$0,1,7,-11$. A fixed first power would be too restrictive at 307.
Dropping the prime exception altogether would fail at 5.
[These examples](../verification/bsd-sign-return/readings.txt) are
independent checks. They supply no Lean proof data.

## Which implications are still missing?

[The combined result](BLjCore.lean#L26) distinguishes three facts.

* [blj_same](BLjSame.lean#L25) gives positive cancellation
  $C_G(m)=T_{|G|}(m)-|T_G(m)|$ for every $m\ge p^{a+1}$ at **all**
  the prescribed layers. At each layer there are also arbitrarily late
  endpoints with $m^2\le uC_G(m)$ and $T_{|G|}(m)\le v'C_G(m)$.
  The multipliers and those later endpoints may depend on the layer.
* [blj_joint](BLjJoint.lean#L26) takes fading at **one** depth $s$.
  The [existing negative entry theorem](../bsd-depth-mass/BMdNegative.lean#L22)
  then supplies such pairs outside any finite exclusion for every chosen
  $E$, even $E>s$. It only needs fading at $s$.
* [blj_chain](BLjJoint.lean#L41) under that same premise adds the signs
  to every step of the [common-prime line test](../bsd-line-positions/BLoChain.lean#L23).
  Its reverse direction uses the freedom condition still inside the
  line chain. A prime with the signs supplies no chain by this argument.

The first open implication in [bu_step](../bsd-general/BUClaim.lean#L37)
is the eventual bound $T_F(m)=o(m^2)$ at depth zero. Even if that holds,
the signs above will then be available through **every finite depth**.
One must still show that the actual residual after the next pass satisfies
the bound exactly when a chain can be enlarged freely. Positive cancellation
alone leaves its size undetermined. A counterexample would have to separate
the two predicates on the same nonsingular equation and depth. One finite
endpoint cannot refute an eventual estimate.

### Read the five closest appearances of the next-step comparison

The [statement review](../verification/bsd-sign-return/review.txt)
follows definitions in theorem types separately from proof dependencies.
Five first occurrences bring BUAdvance and BOThin together. These are
the innermost joint occurrences under that traversal, so a larger result
that merely includes one of them is counted at its inner occurrence.

| Occurrence | What has actually been proved |
| --- | --- |
| [BUStep](../bsd-general/BUClaim.lean#L32) | Defines the initial and next-step obligations. [bu_step](../bsd-general/BUClaim.lean#L37) proves equivalence to the question. |
| [bcn_marks](../bsd-center/BCnMark.lean#L34) | An advance and a list supply marked columns. The embedded [active slice](../bsd-slices/BSlActive.lean#L21) transports fading between tests and assumes later fading for its final implication. |
| [bcn_sample](../bsd-center/BCnSample.lean#L43) | An independent selection or an advance gives an equivalence with a sampled size test. This does not supply that size test. |
| [bop_slice](../bsd-opposite/BOpSlice.lean#L32) | An advance supplies active slices. In [BOpSlice](../bsd-opposite/BOpSlice.lean#L22) the last implication assumes the next layer fades. |
| [bsp_span](../bsd-spacing/BSpSame.lean#L91) | One free step supplies lists of arbitrary length. [BSpMarked](../bsd-spacing/BSpSame.lean#L62) assumes further fading to supply simultaneous negative columns. The direct proof above shows why that sign requirement alone cannot select a depth. |

## A further weight comparison, outside the Lean result

The [existing negative weight](../bsd-depth-signs/README.md) is more
restrictive than sign presence at a single prime. Here is a calculation
toward testing that conjunction. Only the underlying identities and the
sign results above have been checked in Lean. The following bound has
[finite arithmetic checks](readings.py).

Take $i\ge1$. In the same column let $Y_k=(D^{i-1}F)(p^k)$. Substitute
$X_{k-1}=X_k-Y_k$ in the column relation. For $k\ge1$ this gives
$$
pY_k=(p-v)X_k+X_{k+1}-R_{k+1}.
$$
The [original grid bound](../bsd-omission/BEColumnKeep.lean#L40)
gives $0\le p-v\le 2p$. Write $x^-=\max(0,-x)$. Thus
$$
\frac{Y_k^-}{p^k}\le 2\frac{X_k^-}{p^k}
 +\frac{X_{k+1}^-}{p^{k+1}}+\frac{R_{k+1}}{p^{k+1}} .
$$

Fix the same prime exclusion on each side, including the mask and all
primes through $2i$. Let $V_i(N)$ be the sum of the negative weights
of layer $i$ on surviving positive prime powers through $N$. As $p^k$
runs through these indices, the successors $p^{k+1}$ are distinct and
at most $N^2$. At each prime the omitted column contributes at most
$2i^2/p^2$, since $R_j\le i^j$ and $i/p<1/2$. Summing the latter bound
over even all integers $n>2i$ gives at most $i$, by
$1/n^2\le 1/(n-1)-1/n$. Consequently

$$
V_{i-1}(N)\le 3V_i(N^2)+i .
$$

Together with [bws_tail](../bsd-depth-signs/BWsTail.lean#L22) this
suggests that the unboundedness test too can propagate to all later
depths. This calculation bounds negative weight. It gives no upper bound
on the magnitude of the signed double total.

## Verification

[blj_return](BLjReturn.lean#L28) attaches the previous conclusions on
the **same** unit, origin and tables returned by the direct proof.
[blj_model](BLjModel.lean#L21) uses the closed realization to witness
the public conclusion. This verifies that the input has an instance.
It does not give a fading witness or a point of infinite order.

The [guarded build](../verification/bsd-sign-return/build.txt) checked
17 new modules with reports of no axioms for 24 theorems and six definitions.
All imports are local. The [replay](../verification/bsd-sign-return/replay.txt)
verified the cached objects for all 2,437 sources, checked both public
inputs against the three domains of the locked theorem, replayed 12,075
declarations in an empty kernel and rejected a deliberately corrupted
proof. The 9,581 recorded theorem statements include the model.
The proof uses the inherited logical rules and Lean kernel. Only
the concrete tower requires the natural-number model. No external
proof data was added.

| Closure | Declarations | Theorems |
| --- | ---: | ---: |
| Original datum | 3,266 | 2,712 |
| Direct proof | 3,590 | 2,971 |
| Additional dependencies and results beyond the datum | 324 | 259 |
| With the preceding results | 8,823 | 7,140 |

The [review of conjunctions](../verification/bsd-sign-return/review.txt)
compares statement bodies and proof dependencies. The direct sign proof
uses neither rank nor fading, even transitively. The later cancellation
proof uses an existing estimate whose proof dependencies include BOThin.
Its own statement has no such premise. Among the 23 direct mentions
of BUBSD in the replayed definitions and theorem statements, 13 definitions
package equivalences and ten theorems prove equivalences. None asserts the
unconditional equality.

The [inventory](../verification/bsd-sign-return/summary.json) checks
the preceding declaration graph apart from its replaced public wrappers
and model. See also the [negative controls](../verification/bsd-sign-return/tests.txt)
and [datum and thermal checks](../verification/bsd-sign-return/audit.txt).
The latter checked the saved thermal inventory and tests. The fresh
kernel run here covers the BSD proof.

Run these checks from the root of the compact-dual development.

~~~sh
python3 -B bsd-sign-return/check_sign_return.py --build
python3 -B bsd-sign-return/replay_checked.py
python3 -B bsd-sign-return/check_sign_return.py --inventory
python3 -B bsd-sign-return/review_sign_return.py
python3 -B bsd-sign-return/readings.py
python3 -B bsd-sign-return/test_sign_return.py -v
~~~
