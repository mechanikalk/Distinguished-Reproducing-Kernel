# Which part of the prime test counts directions?

[The general internal equality](../bsd-general/BUClaim.lean#L26) is open.
The [locked input](../polarization/RHPolarSelection.lean#L46) gives an
exact answer for the existing [BWsRun](../bsd-depth-signs/BWsRank.lean#L22)
test. For every nonsingular short integral equation and every depth $k$,
[bwy_split](BWySplit.lean#L24) proves

$$
\mathrm{BWsRun}(k)\ \iff\
\mathrm{BUIndependent}(k)\ \land\ \mathrm{BWsRun}(0).
$$

There is **no fading premise**. In a run at depth $k$, one span, one list
of marks and one divisor reading must work before *any* exclusion is
requested. Every retained negative entry has to come from a prime carrying
the simultaneous tests of [BPySteps](../bsd-paired-powers/BPySteps.lean#L43).
Those tests keep the actual enlargement of the preceding span, the two
cell and total readings and the tests on powers of two. The split theorem
includes this whole conjunction.

The [earlier result](../bsd-depth-signs/BWsRank.lean#L47) obtained a run
from independence given fading at the same depth. Now
[bwy_start](BWySplit.lean#L37) shows that fading **anywhere** supplies
the zero run. Once that happens, at *every* depth a run is equivalent to
independence. Consequently one cannot identify a special fading depth
just by counting the layers that satisfy the negative weight requirement.

### Where a run recovers freedom

The key clause is [BSgMeet](../bsd-signal/BSgMeet.lean#L22).
For each fresh challenger $y\in C[x]$, it requires $u,z\in C[y]$
with $u\notin C$ and $z\notin C[u]$. The second must stay fresh
**after adjoining the first**. Thus $C\subsetneq C[u]\subsetneq C[y]$.
This allows $C[y]=C[x]$ and $z=y$. [bsg_meet](../bsd-signal/BSgMeet.lean#L33) identifies
this test with [BUFree](../bsd-general/BUSpan.lean#L41) over the fixed
preceding chain. [bpy_chain](../bsd-paired-powers/BPySteps.lean#L79)
uses just the first threshold at two to recover that requirement. The two
local insertion comparisons are unused in this direction. This explains
how the run recovers a chain even though its definition never names
`BUFree`. A negative entry supplies a prime at which to use the tests.
The condition on the nested spans supplies the independence.

## Which choices affect the totals?

Use one equation $y^2=x^3+Ax+B$, its [fixed mask](../bsd-general/BUMask.lean)
$h$, the [original coefficient](../bsd-general/BULocal.lean#L26) $F$ and
the divisor pass $D$. [BUReading](../bsd-general/BUReading.lean#L20)
already fixes all their readings up to row agreement. Even the full
double totals agree exactly when their depths agree.

At depth $i$, write $G=D^iF$. The test in [BOThin](../bsd-order/BOThin.lean#L20)
uses every sufficiently late endpoint of the signed double total

$$
T_G(n)=\sum_{a\le n}(n+1-a)G(a).
$$

The weight in the existing run keeps only negative contributions on
positive prime powers. For a positive exclusion $t$ its value is

$$
V_i(t,n)=\sum_{\substack{p^a\le n,\ a\ge1\\p\nmid t}}
                    \frac{\max(0,-G(p^a))}{p^a}.
$$

The displayed division expresses an existing cleared count. Lean uses
[BACharge](../bsd-tail/BACharge.lean) with a common multiple $l$ and
compares the resulting counts. No limit, division or arithmetic
library is imported. In particular, the proof works for **every**
allowed clearing at the two endpoints.

[bwy_run](BWyRun.lean#L48) identifies the second factor in the split
with the following property at **any prescribed** $i$, unrelated to $k$.
For each positive $t$ and each level, $V_i(t,n)$ reaches that level for
all sufficiently large $n$. The earlier and later depths have the same
answer even if no depth has been shown to fade.

The proof uses both directions of the conjunction.

* To recover independence, [bws_chain](../bsd-depth-signs/BWsRank.lean#L34)
  takes a genuine negative entry of the run. To recover the weight for
  any requested $t$, [bwy_run_mass](BWyRun.lean#L25) uses the prime already
  attached to each negative entry. An exclusion $s$ returned by the run
  need not be a multiple of $t$. Every prime divisor of the index is the
  very prime which the test says avoids $t$.
  [Preserving those entries](BWySupport.lean#L25) suffices.
* For the converse, take the actual chain and use its
  [simultaneous insertion tests](../bsd-paired-powers/BPySteps.lean#L53).
  Transfer the weight to the depth of that chain and
  [restrict once](BWyRestrict.lean#L24) to the primes passing the tests.
  [BWsTogether](../bsd-depth-signs/BWsTogether.lean#L22) supplies one
  threshold. At each later endpoint the retained columns and clearing are
  shared across all earlier layers. The columns can vary with the endpoint. All primes, levels and endpoints have their original quantifiers.
* The empty chain always exists. Taking $k=0$ now identifies the weight
  property with the zero run.

## The comparison between consecutive layers

[The direct proof](BWyDirect.lean#L45) derives [the bound](BWyDirect.lean#L25)
from the original input. Given a requested exclusion and $j=i+1$,
[enlarge the exclusion](BWyTransferCut.lean#L25) by the mask and the primes
through $2j$. Fix that $t$ before choosing either endpoint. Then
[bwy_step](BWyStep.lean#L25) gives

$$
V_i(t,n)\ \le\ 3V_j(t,n^2)+j.
$$

On a surviving column write $Y_a=(D^i F)(p^a)$,
$X_a=(D^j F)(p^a)$, $R_a=(D^j F)(2^a)$ and $v=F(p)$. The mask omits
two. At $a\ge1$ the [column identity](../bsd-paired-powers/BPyBalance.lean#L98)
and [divisor pass](../bsd-removal/BVPower.lean) give

$$
pY_a=(p-v)X_a+X_{a+1}-R_{a+1}.
$$

The coefficient $v$ is always the **original** prime value.
The prime grid gives $0\le p-v\le 2p$. For $x^-=\max(0,-x)$,
[bwy_term](BWyTerm.lean#L26) therefore gives

$$
\frac{Y_a^-}{p^a}\le 2\frac{X_a^-}{p^a}+
    \frac{X_{a+1}^-}{p^{a+1}}+\frac{R_{a+1}}{p^{a+1}}.
$$

1. The source $p^a$ [is determined](BWySum.lean#L52) by its successor.
   The latter is at most $n^2$. [bwy_pack](BWyPack.lean#L25) counts
   each successor at most once, in addition to the two original copies.
2. The [omitted column](../bsd-paired-powers/BPyColumn.lean#L23)
   has $R_0=1$ and $0\le R_{a+1}\le jR_a$. Its first payment
   $R_2/p^2$ is at most $j^2/p^2$. Each later payment is at most half
   its predecessor, since $p>2j$.
   [bwy_decay](BWyDecay.lean#L26) charges the first payments to
   [the telescoping sum](BWySquare.lean#L19) of $j^2/((d-1)d)$ over
   *all* counts $2j<d\le n$, bounded by $j/2$. If the payments sum to
   $E$, this gives $2E\le j+E$ and hence $E\le j$.
3. [bwy_lift](BWyLift.lean#L25) requests level $3k+j$ on the earlier
   layer to get level $k$ on the next. [Restoring primes](BWyTransferPrefix.lean#L34)
   preserves the lower bound. The [reverse transfer](BWyTransferBase.lean#L25)
   uses the earlier simultaneous bound on the very same terminal
   contributors. [bwy_transfer_mass](BWyTransfer.lean#L47) combines the two.

## Check against the signed totals

On $y^2=x^3-4x+1$, the [finite calculation](readings.py) gives

| Depth $i$ | $D^iF(307)$ | $T_{D^iF}(307)$ | $T_{D^iF}(1000)$ |
| ---: | ---: | ---: | ---: |
| 0 | −1 | 13,337 | 7,708 |
| 1 | 0 | −7,214 | −19,622 |
| 2 | 1 | −4,288 | −27,085 |
| 3 | 2 | 173,862 | 1,830,622 |
| 4 | 3 | 839,300 | 11,032,962 |

The local entry is the second difference of the corresponding total.
Already at depth one the prime entry vanishes while the total is negative.
These endpoints decide no asymptotic question. [The checks](../verification/bsd-weight-return/readings.txt)
also compare the complete divisor scans for 350 choices of equation,
depth, exclusion and endpoint. They supply no proof data.

[bwy_claim](BWySplit.lean#L48) states exactly what is outstanding in
terms of the old run. One still needs the zero run and the equivalence
of a run with fading **at the requested depth**. At depth zero the
empty chain is known and the initial signed estimate remains open.
At each successor [bu_step](../bsd-general/BUClaim.lean#L37) asks whether
the next double total fades exactly when the preceding family admits a
free enlargement. Passing to negative weight forgets the balance with
positive and mixed entries. No implication from that weight alone to
fading or to a free enlargement was proved.

The [paper's span argument](../../papers/bsd-compact-dual/tex/main.tex#L324)
uses one span. The [rank application](../../papers/bsd-compact-dual/tex/main.tex#L614)
compares readings at the same primes. In Lean the coefficients and totals
are already fixed. An independent extension changes the family against
which the next candidate must be free. The new theorem locates precisely
which part of this prime test retains that requirement.

## Verification

[The return](BWyReturn.lean#L28) keeps the results of
[the sign comparison](../bsd-sign-return/README.md) on the same unit,
origin and tables. Both return theorems construct the conclusion before
recording it by the membership rule. [The model](BWyModel.lean#L24)
witnesses that the input has an instance.

The [guarded build](../verification/bsd-weight-return/build.txt) checked
29 new modules with axiom reports for 44 theorems and six definitions.
No axioms were reported. The [fresh replay](../verification/bsd-weight-return/replay.txt)
checked all 2,466 compiled modules, compared both inputs with the three
domains of `polar_select`, replayed 12,122 declarations in an empty kernel
and rejected an intentionally corrupted proof. The general result uses
the inherited logic and Lean kernel, without the natural-number model.
The working copies of [Directions](../Directions.lean), [views](../profiles/RHViews.lean)
and [polar selection](../polarization/RHPolarSelection.lean) match the Git
blobs in the original reference `4fe8bb34e` byte for byte.

| Proof dependencies | Declarations | Theorems |
| --- | ---: | ---: |
| Original datum | 3,266 | 2,712 |
| Direct comparison | 3,629 | 3,003 |
| Direct comparison beyond the datum | 363 | 291 |
| Combined general result | 8,870 | 7,181 |
| Including the model | 12,122 | 9,622 |

The [conjunction review](../verification/bsd-weight-return/review.txt)
follows theorem statements through definition bodies. It also records
proof dependencies separately. Neither `bwy_split` nor `bwy_run` uses
`BOThin`, `BOFades`, `BUClaim` or `BUBSD`, even indirectly.
The ten theorem statements directly referring to `BUClaim` and the ten
directly referring to `BUBSD` all give equivalences. This is a check on
the current proofs. It cannot decide whether a new argument is possible.

See the [inventory](../verification/bsd-weight-return/summary.json),
[tests](../verification/bsd-weight-return/tests.txt) and
[datum and thermal checks](../verification/bsd-weight-return/audit.txt).
The thermal checks use its saved inventory. The fresh kernel run covers
the BSD development.

Run from the root of the compact-dual development.

~~~sh
python3 -B bsd-weight-return/check_weight_return.py --build
python3 -B bsd-weight-return/replay_checked.py
python3 -B bsd-weight-return/check_weight_return.py --inventory
python3 -B bsd-weight-return/review_weight_return.py
python3 -B bsd-weight-return/readings.py
python3 -B bsd-weight-return/test_weight_return.py -v
~~~
