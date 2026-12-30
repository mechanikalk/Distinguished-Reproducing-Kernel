# Which indices can cancel the change from a divisor pass?

The [internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open.
The datum determines both the grid count and the signed coefficient.
The condition that a new point extend the old family is still separate.
See [the test for independence](../bsd-weight-return/README.md) for
the precise conjunction in the existing prime test.

There are two questions about freedom. Once $A,B,h$ and the depth
are fixed, [BUReading](../bsd-general/BUReading.lean#L20) gives
agreement of the coefficients and totals on equal rows. There is no
independent choice of signs, grids or scan values. Choosing to ask
about [these particular two predicates](../bsd-general/BUClaim.lean#L20)
is a choice in the statement of the problem. The comparison here
preserves both predicates. It does not prove that the bare input
singles them out among all possible readings.

This calculation asks what can cancel *within a prime column* before
we try to read a rank from the totals. It keeps the signs of every power.
[The previous comparison](../bsd-prime-growth/BPgChange.lean#L49)
retained only the primes themselves.

## The signed comparison

Take any nonsingular short integral equation. Write $F$ for its
[original masked coefficient](../bsd-general/BULocal.lean#L26),
$D$ for the divisor pass and $G=D^iF$ for any of its layers.
The following notation describes existing Lean scans.

* $T_H(n)$ is the [double running total](../bsd-order/BOThin.lean#L20)
  of $H$ through $n$.
* $P_t H$ keeps $H(p^a)$ for $a\ge 1$ and $p\nmid t$, and gives zero elsewhere.
* $U_t$ has value one at primes outside $t$ and zero elsewhere.
* $C_t(H,n)=T_{D(P_t H)}(n)$. The restriction comes **before** the last
  divisor pass. A retained power contributes at all its multiples.

[BCdDrift](BCdDirect.lean#L25) says that one positive $g$ and one positive
exclusion $s$ work for the layer. For every positive multiple $t$ of $s$
and every $n$,

$$
g\big(C_t(DG,n)-C_t(G,n)\big)\ \ge\ T_{D U_t}(n).
$$

By [growth on the primes](../bsd-prime-growth/BPgGrowth.lean),
for each such $t$ and every count $k$, at every sufficiently late $n$,

$$
C_t(DG,n)-C_t(G,n)\ \ge\ k n^2.
$$

The threshold can depend on $k$ and $t$. Neither inequality assumes
fading or independence. The [direct theorem](BCdDirect.lean#L52)
starts from the same input as
[polar_select](../polarization/RHPolarSelection.lean#L46).

## Where cancellation has to occur

Apply the same exclusion to $G$ and $DG$ and split each restricted
row into positive prime powers and their complement. The split is
[exact under the divisor pass and both running sums](BCdForced.lean#L40).
Write $R_t(H,n)$ for the [complementary total](BCdForced.lean#L22).
It includes the unit. Both layers read one there. Whenever an input to
this complementary scan changes, [bcd_mixed](BCdMixed.lean#L21)
exhibits two distinct prime divisors, both outside the exclusion.

If **both** $DG$ and $D(DG)$ are thin in the sense of
[BOThin](../bsd-order/BOThin.lean#L20), then for each such $t$ and
each $k$, at every sufficiently late endpoint,

$$
R_t(DG,n)+k n^2\ \le\ R_t(G,n).
$$

This follows from [preservation of fading under exclusion](BCdThin.lean#L23)
and [bcd_forced](BCdForced.lean#L60), joined on the same layer and exclusion
by [bcd_result](BCdReturn.lean#L54). The conclusion concerns the sum.
It imposes no common sign on the individual terms.

There are two limits to this argument. A large decrease alone does
not give the accuracy of cancellation required by $\mathrm{BOThin}$.
And two distinct prime factors do not supply the nested family required
by [BUFree](../bsd-general/BUSpan.lean#L41). The estimate locates the
terms that must do the cancelling. It leaves open why their sum should
cancel to the required accuracy exactly at depths with an independent family.

In particular the [zero-depth chain](../bsd-general/BUChain.lean#L34)
exists unconditionally. [The exact one-step formulation](../bsd-general/BUClaim.lean#L37)
still asks for $T_F(n)=o(n^2)$ even there. The comparison above concerns
$DG$ and $D(DG)$, so it cannot substitute for the base estimate.

## How the calculation stays tied to the datum

For a retained prime $p$, the existing grid gives $N$ with $N+F(p)=1+p$.
Write $d=p a$ with $a$ a power of $p$, including one. The
[uniform saving](BCdRule.lean#L63) supplies
$N a\le g(d-G(d))$ for all these powers. For an endpoint $n$,
[choose a count](BCdCover.lean#L18) $l>0$ divisible by all the relevant
grid counts through $n$. Set $K=lg$. The [auxiliary count](BCdBase.lean#L33)
is fixed by

$$
N\big(V(d)+l a\big)=K\big(d-G(d)\big).
$$

[Uniqueness](BCdSame.lean#L24) uses the same prime divisor, grid and
layer reading on equal input rows. At the first power
[the exact identity](BCdFirst.lean#L20) gives
$N(V(p)+l)+K(i+1)=NK$.
At the next power [the column identity](BCdEdge.lean#L44) gives

$$
N V(pd)+K r=N\big(K(DG)(d)+pV(d)\big).
$$

Here $r$ is the nonnegative reading in the column at two at the matching
exponent, supplied by [the original mask](BCdAdvance.lean#L25).
The endpoint weight $W_n(d)=\sum_{1\le j\le n/d}(n+1-jd)$
satisfies [the spacing inequality](BCdSpacing.lean#L56)
$pW_n(pd)\le W_n(d)$. Thus each higher power uses at most the
amount at its immediate predecessor. Each predecessor is used at most
once. [Summing](BCdPack.lean#L25) and [cancelling](BCdBound.lean#L41)
removes the auxiliary counts and $l$. The Lean proofs use sums,
multiplication and comparisons of rows throughout.

## Finite check

[readings.py](readings.py) checks the identities using the existing
finite coefficient reader and independently recomputes each double
total from divisor sums. It uses one exclusion and multiplier per sample
through 1,000. Its finite search supplies no proof data to Lean.
For $y^2=x^3-4x+1$, $i=0$ and $n=1000$, it gives

| Change after one pass | Value |
| --- | ---: |
| 177 retained powers, including 12 higher powers | +524,612 |
| Complement under the same exclusion | −522,613 |
| Combined restricted total | +1,999 |

This one endpoint cannot establish eventual fading.

## Verification

[The combined theorem](BCdReturn.lean#L75) proves the new comparison
and the preceding results on the same unit, origin and tables, then
records the conjunction. [The closed instance](BCdModel.lean) uses the
existing model. The [clean build](../verification/bsd-column-drift/build.txt)
checked 24 Lean files and reported no axioms for 43 theorems and
eight definitions.

The [independent replay](../verification/bsd-column-drift/replay.txt)
checked the 2,490 compiled modules, compared both general inputs
against the three domains of `polar_select` and replayed
12,170 declarations including the model. The general proof uses
7,221 theorems and no natural-number model.

| Proof dependencies | Declarations | Theorems |
| --- | ---: | ---: |
| Original datum | 3,266 | 2,712 |
| Direct theorem | 3,912 | 3,246 |
| Direct beyond datum | 646 | 534 |
| With previous results | 8,918 | 7,221 |

The [review](../verification/bsd-column-drift/review.txt) separates
statement dependencies from proof dependencies. It traces how the
earlier conjunction recovers freedom. The proof of `bcd_direct`
uses neither rank, fading, nor the prime run test. The thinness
hypotheses enter the separate consequence about the complementary
totals. See also the [source and proof inventory](../verification/bsd-column-drift/summary.json),
[negative controls](../verification/bsd-column-drift/tests.txt),
[finite readings](../verification/bsd-column-drift/readings.txt)
and [datum and thermal checks](../verification/bsd-column-drift/audit.txt).
The thermal check uses its saved inventory.

Run from the root of the compact-dual development.

~~~sh
python3 -B bsd-column-drift/check_column_drift.py --build
python3 -B bsd-column-drift/replay_checked.py
python3 -B bsd-column-drift/check_column_drift.py --inventory
python3 -B bsd-column-drift/review_column_drift.py
python3 -B bsd-column-drift/readings.py
python3 -B bsd-column-drift/test_column_drift.py -v
~~~
