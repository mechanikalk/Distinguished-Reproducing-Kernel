# Repeated intersections in the original signed totals

The [internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open.
The new [result](BRcReturn.lean#L24) concerns the same equation, original
coefficient and depth on both sides. An eligible prime can occur many times
in an intersection. No independent directions are needed to obtain the
decay per occurrence. This distinction matters when counting directions.

## Where the choice disappears

The [mask](../bsd-general/BUMask.lean#L25) and [products of local
entries](../bsd-general/BUData.lean#L45) are unique up to the existing row
relation. More strongly, [BUReading](../bsd-general/BUReading.lean#L20)
already gives agreement of the two full total rows **if and only if**
their depths agree. Thus at a fixed depth there is no choice of signed
total left to tune. Agreement of rows is a different condition from
smallness of one row at all sufficiently late endpoints.

Write $F$ for the [original coefficient](../bsd-general/BULocal.lean#L26), $D$ for
one divisor pass and $G=D^i F$. Write the existing double total in ordinary
notation as $T_G(n)=\sum_{a=1}^n(n+1-a)G(a)$. For an eligible product $u$ put

$$
H_u=D^i(F\,1_{u\mid\cdot}),\qquad R_u=D^i(F\,1_{u\nmid\cdot}).
$$

The restriction is made **before** the passes. The
[split](../bsd-prime-intersection/BIcParts.lean#L21) gives
$T_G=T_{H_u}+T_{R_u}$ at the same endpoint. Deleting the multiples of a product
is different from deleting every multiple of each of its prime factors.
For instance, deleting multiples of $25$ keeps the entry at $5$.

[brc_fixed](BRcFixed.lean#L22) proves for **every** prescribed nonempty
[product](BRcProduct.lean#L22) of primes outside one finite exclusion

$$
T_G(n)=o(n^2)\quad\Longleftrightarrow\quad T_{R_u}(n)=o(n^2).
$$

The equivalence uses the original `BOFades` at exactly depth $i$. It allows
no change of equation, mask, signs or depth. The cutoff and the choice to
inspect particular multiples are proof devices. They do not enter the
definition of the coefficient or the question.

## What multiplicity contributes

For a retained prime $p$, put $a=F(p)$ and
$A_p(H)(n)=\sum_{pm\le n}(n+1-pm)H(m)$ with $m$ positive.
The [coefficient identity](BRcColumn.lean#L23), [pass through the same
depth](BRcWalk.lean#L22) and [double scan](BRcScan.lean#L68) give

$$
T_{H_{p^2u}}(n)=a A_p(H_{pu})(n)-p A_{p^2}(H_u)(n).
$$

For a first occurrence, $p\nmid u$, both strides use $H_u$ and the result
is $T_{H_{pu}}$. At each later occurrence the correction goes two steps
back. For $y^2=x^3-x+1$ at $p=5$, $a=-2$, this gives
$T_{H_{25}}(25)=(-2)^2-5=-1$. Using $H_5$ for both strides would give $4$.
The [finite readings](../verification/bsd-prime-multiplicity/readings.txt)
illustrate the correction through depth three. No finite data enters Lean.

[brc_gap](BRcGap.lean#L32) obtains positive $d,t$ and $s=d+1$ such that
$s(|F(p)|+2)\le dp$ for every prime $p\nmid t$, all retained by the mask.
The extra unit covers the second stride. Neither the constants nor the
exclusion depend on the depth, the product or the endpoint.
[brc_sub](BRcProduct.lean#L36) removes any occurrence of a specified prime.
[brc_local](BRcScale.lean#L24) follows both strides back through the same
product. Its [prefix consequence](BRcScale.lean#L118) is

$$
(\forall m\le M,\ k|T_G(m)|\le r m^2)
\ \Longrightarrow\
(\forall n\le uM,\ s^j k|T_{H_u}(n)|\le d^j r n^2),
$$

where $j$ is the length with multiplicity. The
[late version](BRcWindow.lean#L32) uses only the earlier readings with
$m+4\ge b$ whenever $n+4\ge b u^2$. Four units absorb the two adjacent
endpoints used in the stride estimates.

[brc_band](BRcBand.lean#L22) gives an unconditional estimate. For every
positive $k$, all sufficiently large $M$ and every product with
$M d^j\le s^j$, one has $k|T_{H_u}(n)|\le n^2$ for all $n\le u M$.
[brc_single](BRcBand.lean#L56) includes a single eligible prime raised
to any $j\ge dM$. Thus a long product and a long chain of free choices
have different requirements.

## Which conjunctions restrict the same candidate?

* [brc_corners](BRcCorners.lean#L55) attaches the same marked cells to all
  the prime factors of all the products after one enlargement of the
  exclusion. The trace read from these cells is exactly $F(p)$ in the
  recurrence at every depth. Conversely the joint condition recovers a
  chain. [BCuCorners](../bsd-cube/BCuDouble.lean#L43) includes freedom at
  each step. Independently, [bpy_chain](../bsd-paired-powers/BPySteps.lean#L79)
  recovers it from the [test of the span](../bsd-signal/BSgMeet.lean#L33).
  A bare corner count supplies neither witness.
* [brc_forward](BRcForward.lean#L22) shows that if the original total fades,
  then for each precision $k$ there are thresholds $B,c$ giving the bound
  $n^2/k$ on **both** parts for every nonempty product and positive $n\ge B$
  with $j\ge c$ **or** $n+4\ge c u^2$.
* [brc_reverse](BRcReverse.lean#L117) needs only the
  [complementary bound](BRcChange.lean#L30). For every positive $k$ and
  every $b$, each sufficiently late $n$ must admit one nonempty product
  $u\le n$ with $j\ge b$ or $n+4\ge b u^2$, and $k|T_{R_u}(n)|\le n^2$.
  The product may change at every endpoint. [brc_first](BRcReverse.lean#L23)
  first gets a global bound by descent. The
  [improvement](BRcReverse.lean#L68) uses $d(m+1)+1\le (d+1)m$ for
  $m\ge d+1$. This gives [equivalence](BRcForward.lean#L104) without an
  assumed bound on the full total.

The unconditional estimate controls $H_u$. For a finite illustration take
$y^2=x^3-x+1$, $i=3$ and $n=u=5^4=625$. The [direct
calculation](../verification/bsd-prime-multiplicity/readings.txt) gives

| Reading | Signed total |
| --- | ---: |
| Multiples of 625 before the three passes | $-19$ |
| All other positions before the three passes | $1{,}900{,}617$ |
| Full row | $1{,}900{,}598$ |

Here $n^2=390{,}625$. The first part lies inside the bound at precision
one while the second part exceeds it. This illustrates why an identity
between the three totals still needs a cancellation estimate. One endpoint
cannot decide eventual fading. The sample uses a local check of the gap
at 5 and 11, without asserting these primes avoid the existential exclusion. The [previous pole count](../bsd-pole-growth/README.md) detects
one independent direction by a difference that persists at every depth.
It gives no bound on that remainder.

The [paper's packet-rank argument](../../papers/bsd-compact-dual/tex/main.tex#L324)
compares two evaluations on a common finite span and treats the possible
radical separately. Here the same coefficient in both strides is proved.
That identity alone establishes no identification between an enlargement
of the span and cancellation of the original signed totals. The proof
imports no common-span or nondegeneracy hypothesis from the paper.

The [original step test](../bsd-general/BUClaim.lean#L32) still asks for
fading at depth zero, and at each successor for fading of the next divisor
pass exactly when a chain can advance. Both are internal obligations.
An identification with an external lattice is unnecessary for either.

## Verification

[brc_return](BRcReturn.lean#L92) has the same three input domains as
[polar_select](../polarization/RHPolarSelection.lean#L46).
[brc_result](BRcReturn.lean#L71) constructs the consequence before the
membership rule records it. [brc_model](BRcModel.lean#L21) instantiates
that same proof with the existing closed witness.

The [guarded build](../verification/bsd-prime-multiplicity/build.txt)
recompiled all 21 new modules and reported no axioms for 42 theorems and
eight definitions. The guard discarded and repeated two module builds
after object write. The first replay was also discarded after a guard
stop at shutdown. The successful [fresh replay](../verification/bsd-prime-multiplicity/replay.txt)
verified 2,317 compiled modules, checked 11,828 declarations and 9,377
theorem statements in an empty kernel, and rejected a corrupted proof.
The general theorem uses 8,576 declarations and 6,936 theorems. It does
not depend on Lean natural numbers or the concrete field model. Lean's
kernel and inherited logical primitives remain part of verification.

The [review](../verification/bsd-prime-multiplicity/review.txt) distinguishes
statement and definition dependencies from dependencies in proofs.
It found 34 distinct first meetings of the three pairs in the
[conjunction index](../bsd-prefix-descent/CONJUNCTIONS.md), including the
later finite-span and pole-growth contributions. The 13 definitions and
ten theorems directly mentioning the universal equality still state
equivalences. The [regression tests](test_prime_multiplicity.py) check the
actual binders, the inherited declarations, the directions of the tests
and the absence of cross-dependence between the new estimates and rank.
[Finite checks](readings.py) are illustrative only.

To reproduce from the project root, run the following commands in order.

~~~sh
python3 -B bsd-prime-multiplicity/check_prime_multiplicity.py --build
python3 -B bsd-prime-multiplicity/replay_checked.py
python3 -B bsd-prime-multiplicity/test_prime_multiplicity.py -v
python3 -B bsd-prime-multiplicity/review_prime_multiplicity.py
~~~

The replay checks the compiler, flags, source, patch, imports and object
digests before using the compilation cache. The checker's `--replay`
option instead rebuilds every module from source under the same guard.
