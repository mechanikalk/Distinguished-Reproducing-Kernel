# What can vary in the signed test?

The [general internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open.
The [public statement](BXdReturn.lean#L24) uses one equation, mask and coefficient
row at the same diagonal of [polar_select](../polarization/RHPolarSelection.lean#L46).
Two apparent choices can be removed.

* For a prime already omitted from the coefficient row, [an exact identity](BXdMove.lean#L51)
  identifies two placements of the restriction entry by entry, including the signed totals.
* Even the prime support can change with the endpoint. The [forward](BXdAll.lean#L32)
  and [reverse](BXdReverse.lean#L23) implications quantify how much variation the
  original fading test permits. They use the coprime count already present in
  the [two consecutive grid readings](../bsd-grid-rate/BGePair.lean).

## The same equation and the same chain

Write $F=\mathrm{BUCoeff}(A,B,h)$, $G=D^\ell F$, $j=\ell+1$, where $D$ is the
original divisor pass. The [inversion theorem](../bsd-inversion/BIvJoint.lean#L47)
fixes the readings under agreement of representatives. Each side of the rank
question has a separate test even after the equation and depth are fixed.

The period three in [the earlier span calculation](../bsd-span-growth/BSrThree.lean#L67)
is available for every equation. Three divides $h$ and its coprime count is two.
At this period let $S$ retain the unit and the powers of three.
For a measured chain with proposed length $i$ the [existing decision](../bsd-span-growth/BSrMatch.lean#L53)
compares two rates on the same $G$.

| What is established | What it forces |
| --- | --- |
| A span measurement and its supported rate on $SG$ | $i=j$ and the actual chain at that depth |
| An independent chain at $j$ | Existence of such a measurement with the supported rate |
| The same measurement with the supported rate, and the opposite rate on $(1-S)G$ | Fading at $j$ |
| Fading at $j$ together with that matching measurement | The opposite rate |

Write $T_H(n)=\sum_{d=1}^n(n+1-d)H(d)$ and $U(n)=n(n+1)/2$.
The two rates for a matching measurement reduce to

$$
\begin{aligned}
2^\ell T_{D(SG)}(n)-3^\ell U(n)&=o(n^2),\\
2^\ell T_{D((1-S)G)}(n)+3^\ell U(n)&=o(n^2).
\end{aligned}
$$

Adding gives fading. The [supported rate at the prescribed depth](../bsd-span-growth/BSrThree.lean#L67)
is already available from the equation alone. The extra content in the first
two rows of the table is the existence of the span measurement. The supported
rate by itself supplies no such measurement in the reverse implication.
Likewise the [one-span construction](../bsd-span-growth/BSrSingle.lean#L58)
shows why fresh cells need not extend the enlarged span.

The [last clause of the new theorem](BXdReturn.lean#L40) identifies the opposite
rate on a matching measurement with the moving test below. It keeps the
measurement and supported read as hypotheses. At depth zero the empty chain
exists and the initial signed growth bound remains to be proved. At positive
depths we still need the implication from a measured independent chain to
signed smallness, and a construction of such a chain from signed smallness.
These are internal implications. Neither requires a comparison with an
external definition of rank.

## Where the restriction belongs

Let $R_t$ zero out entries at indices sharing a prime with $t$. The complement
of $S$ and the operation $R_3$ are different. For instance, the complement
retains index 6 and discards the unit. $R_3$ discards 6 and retains the unit.
Apply the existing [spacing scan](../bsd-descent/BDsPass.lean) to $G$ and write

$$
V_t(G)(n)=\sum_{a\mid n,\ \gcd(a,t)=1}G(n/a).
$$

For each prime $p\mid h$, [bxd_origin](BXdOrigin.lean#L38) uses the original
zero entries at multiples of $p$. Both $V_p(F)$ and $R_p(DF)$ are obtained
by removing the same spaced copy from the same full pass. The [commutation
proof](BXdMove.lean#L22) then gives, at every index and endpoint,

$$
V_p(D^\ell F)=D^\ell(R_p(DF)),\qquad
T_{V_p(D^\ell F)}(n)=T_{D^\ell(R_p(DF))}(n).
$$

For example, $V_3(DF)=D(R_3(DF))$. Moving the restriction to the input of the
last pass at an arbitrary depth would give $D(R_3G)$ instead. Already at
index three, $V_3(G)(3)=G(3)=\ell$ while $D(R_3G)(3)=G(1)=1$.
This explains the depth found by the [finite check](readings.py).
The [earlier slice theorem](../bsd-slices/BSlLayer.lean#L38) concerns fading
under fixed exclusions. Here the identity concerns individual entries.

## How the choices are removed

The shorthand $o(n^2)$ below means the original [BOThin](../bsd-order/BOThin.lean#L20)
test against every positive count $k$. Write $m$ for the number of positions
coprime to $t$ in one period of length $t$. The [comparison at the next
depth](BXdFixed.lean#L56) proves the equivalence of all three statements.

1. $T_{DG}(n)=o(n^2)$.
2. For each $k$, **one** cutoff works at every later $n$ and every $t>0$ for
   $km|T_{V_t(G)}(n)|\le t n^2$.
3. For each $k$, at every sufficiently late $n$, **some** $1<t\le n$ has
   $2t\le 3m$ and $k|T_{V_t(G)}(n)|\le n^2$.

The third test excludes the unit period. Three supplies an actual witness
from the second test. The third allows a different successful period at each
endpoint and magnification. It requires success at all sufficiently late
endpoints. Arbitrarily late successes alone do not supply it. The fraction
two thirds is a sufficient bound used in the proof. No optimality or selection
of this fraction by the datum is asserted.

### A finite check of the quantifiers

Take $y^2=x^3+2x-1$, $\ell=0$, $k=6$. Both $t=3$ and $t=35$ qualify,
with $m=2$ and $m=24$. Here are the actual signed totals.

| $n$ | $n^2$ | Full | Period 3 | Period 35 |
| --- | ---: | ---: | ---: | ---: |
| 272 | 73984 | 25274 | **12317** | 12344 |
| 273 | 74529 | 25460 | 12440 | **12417** |

Only the bold entries satisfy the bound at this magnification among the
three columns. The successful choice can switch in one step. The full
reading misses both times. The reverse proof needs the eventual statement
for every magnification, so this [test](test_spacing_density.py) makes
no inference about rank.

### Why one cutoff works

Write $L=\sum_{d\mid t,\ d\le n} t/d$ and $s=\#\{d\mid t:d\le n\}$.

* [Disjointness](BXdPack.lean#L46) uses the fact that $a=du$, $d\mid t$ and
  $\gcd(u,t)=1$ force $d=\gcd(a,t)$. Counting these slots up to $t^2$ gives
  [the bound](BXdPrice.lean#L71) $mL\le t^2$.
* [The divisor count](BXdCount.lean#L23) proves $cms\le tn$ beyond one
  cutoff for each $c$, uniformly in $t$. It splits a fixed period of small
  coprime fraction according to which of its primes divide $t$. Every
  divisor of $t$ avoids the other part.
* In the [difference](BXdDifference.lean#L45) only nonunit divisors of $t$
  can contribute. Their [interpolation endpoints](BXdStrict.lean#L22)
  lie strictly below $n$. [Separating the unit](BXdRaw.lean#L24) retains
  its full charge on the left of the comparison.

If earlier totals satisfy $k|T_{DG}(a)|\le r a^2$ apart from a fixed finite
prefix, the [signed comparison](BXdLate.lean#L22) eventually gives

$$
mk|T_{DG}(n)-T_{V_t(G)}(n)|\le (t(r+1)-mr)n^2 .
$$

The extra $t$ pays for that prefix. For the forward implication take $r=1$
and test first at $2k$. The triangle inequality gives the second statement.
For the reverse implication, at a successful endpoint the two-thirds bound
limits the new radius to $(r+5)/2$. For $r\ge7$ this is at most $r-1$.
[Descent on the endpoint](BXdStart.lean#L22) supplies the first global bound
using only earlier endpoints. [Repeated improvement](BXdReverse.lean#L23)
reaches radius six. Starting at $6k$ proves the required unit bound at $k$.

## Verification and scope

The [entry theorem](BXdReturn.lean#L102) calls the original selection rule.
It obtains the two tables of the same solution and proves the result before
recording membership. The [closed witness](BXdModel.lean#L20) uses the
existing model. The [build](../verification/bsd-spacing-density/build.txt)
checked 43 new theorems and nine definitions in 25 modules, each with an
empty axiom report. The [replay](../verification/bsd-spacing-density/replay.txt)
verified the compiled objects against 2,268 sources, compared the three
input domains, and rejected a deliberately corrupted return proof. The
general argument has 8,449 declarations and 6,836 theorems without Lean
natural numbers or the field model. Including the closed model, the empty
kernel checked 11,701 declarations and 9,277 theorems. The inherited host
rules and Lean kernel remain part of the verification boundary.

The [audit](check_spacing_density.py) pins the preceding ledger and checks
direct proof dependencies. The [review](../verification/bsd-spacing-density/review.txt)
expands joint conditions hidden in definitions. All 13 result definitions
and 10 theorem types mentioning BUBSD directly in this closure put it on one
side of an equivalence. The [tests](test_spacing_density.py) also check
the [earlier list of nested conjunctions](../bsd-prefix-descent/CONJUNCTIONS.md)
and reject a changed input or missing dependencies. This audit is a check
on the existing proofs. It cannot rule out a new deduction.

From the project root, run the following in order.

~~~sh
python3 -B bsd-spacing-density/check_spacing_density.py --build
python3 -B bsd-spacing-density/replay_checked.py
python3 -B bsd-spacing-density/test_spacing_density.py -v
python3 -B bsd-spacing-density/review_spacing_density.py
~~~

The replay script needs the verified object cache of the preceding packages.
For a source-only replay use the checker's `--replay` option. The
[finite readings](../verification/bsd-spacing-density/readings.txt) test
256,000 signed comparisons on the four inherited equations. They supply
no data to Lean.
