# What a failed square bound forces in the same divisor sum

[The internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open. Suppose the next divisor pass fades. Every sufficiently late failure on the current row forces a sequence of spacings, each at least twice the preceding one. Each selected term has sign opposite to the original total. Their weighted sum must exceed **any prescribed multiple** of the endpoint square. The cutoff and the required prime exclusions depend on that multiple. One very large term can suffice.

## Fixed readings

[byi_direct](BYiDirect.lean#L36) takes the three original clauses of [polar_select](../polarization/RHPolarSelection.lean#L46). It recovers the arithmetic, proves [BYiCore](BYiDirect.lean#L24), then records membership. The finite implication needs neither rank nor fading. [byi_return](BYiReturn.lean#L43) retains the [earlier joint intervals](../bsd-joint-window/README.md) at the same unit, origin and tables. [byi_model](BYiModel.lean#L21) gives a closed instance.

Fix whole $A,B$ with nonzero [mask](../bsd-general/BUMask.lean#L25) $h_0$. Write $F=\operatorname{BUCoeff}(A,B,h_0)$, $G=D^i F$ and $(DG)(N)=\sum_{s\mid N}G(N/s)$. The [coefficient and passes](../bsd-general/BUReading.lean#L20) are fixed up to row agreement. The short equation, line closure and square test specify the question. I found no proof that the return identities single out this question.

Use the existing double total and [spacing identity](../bsd-growth/BKTransfer.lean#L28),

$$
T_G(n)=\sum_{a=1}^n(n+1-a)G(a),\qquad
U_s(n)=\sum_{1\le sa\le n}(n+1-sa)G(a),\qquad
T_{DG}(n)=\sum_{s=1}^n U_s(n).
$$

The unit term is $T_G(n)$. Let $V_h(n)$ retain the terms with $\gcd(s,h)=1$ for a positive count $h$. Only the outer spacings are filtered. The equation, $h_0,F,G$ and individual $U_s$ stay fixed.

## The finite theorem

For $r>0$ and a lower bound $d$, [byi_force](BYiFinite.lean#L34) supplies $l\ge d$ before the endpoint, magnification and observations. Use any positive $h$ divisible by every positive count through $l$. At $n>0$ with $k=\pm m$, suppose

$$
kT_G(n)>n^2,\qquad 2m|V_h(n)|\le n^2.
$$

Then [BYiFinite](BYiFinite.lean#L23) gives nonunit spacings through $n$ coprime to $h$ with $2s_a\le s_{a+1}$, satisfying

$$
X_s=(-k)U_s(n)>0,\qquad \sum_{\text{selected }s} sX_s > r n^2.
$$

[BYiRun](BYiRun.lean#L35) starts empty, enforces doubling and adds the actual product $sX_s$. The divisor pass remains the unweighted sum of the $U_s$. The factor $s$ in this estimate comes from the width of a half interval.

Each [selected term](BYiRun.lean#L23) carries an earlier reading. For $n=sq+u$, $0\le u<s$, [interpolation](../bsd-growth/BKInterpolate.lean#L20) gives

$$
U_s(n)=(s-u-1)T_G(q-1)+(u+1)T_G(q).
$$

[byi_peak](BYiPeak.lean#L25) uses the sign of the first running total at $q$ after multiplication by $-k$ to choose a positive $a\in\{q-1,q\}$ with $sa\le n$ and $0<X_s\le s(-k)T_G(a)$. Thus $sX_s/n^2\le(-k)T_G(a)/a^2$. The earlier [byf_far](../bsd-doubling-tail/BYfFar.lean#L34) gave one witness weighted by its number of doublings. The new comparison controls a sum, keeping the spacings. The associated indices $a$ are counted with multiplicity.

## Why one list must be large

1. Put $c=8r$. [bds_sparse](../bsd-descent/BDsSparse.lean#L18) supplies $t$ such that the count $R(i)$ of positive positions coprime to $t$ through $i$ satisfies $cR(i)\le i$ for $i\ge t$. Take $l=t+d$. In the filtered sum, nonunit terms through $t$ vanish. Every survivor is coprime to $t$.
2. Write $S_i$ for the sum of $(-k)U_s(n)$ over surviving nonunit spacings through $i$, retaining both signs. [byi_top](BYiTop.lean#L23) and [byi_band](BYiBand.lean#L22) give $S_i\le S_b+R(i)v$ where $b=\lfloor i/2\rfloor$ and $v$ is the greater of zero and the largest contribution on $(b,i]$. A positive $v$ comes with an actual spacing $s$. Then $cR(i)v\le iv\le2sv$.
3. [byi_pair](BYiPair.lean#L22) proves $cS_i\le2(A+B)$ for two lists with weighted sums $A,B$. At $b$ the first ends by $b$ and the second by $b/2$. [byi_extend](BYiExtend.lean#L23) appends $s>b$ to the second list when $v>0$. The two lists exchange roles. Both retain the doubling condition.
4. [byi_rest](BYiForce.lean#L26) uses the [two factor orders](../bsd-descent/BDsTurn.lean#L19) and the [unit split](../bsd-descent/BDsSplit.lean#L31) to force $2S_n>n^2$. If both lists had sums at most $r n^2$, then $8rS_n\le4r n^2$, a contradiction. [byi_large](BYiLarge.lean#L22) supplies the larger witness.

## What the joint restrictions give

[byi_joint](BYiJoint.lean#L24) takes any **prescribed** [chain](../bsd-general/BUChain.lean#L20) at depth $i$. It first fixes a [family of marked pairs](../bsd-removal/BVPick.lean#L19) realizing that chain and a pass $G$ at that depth. This fixes the final family and the marks, without asserting uniqueness of the insertion order. Then it enlarges the required prefix to include the exceptional factors from [bpy_steps](../bsd-paired-powers/BPySteps.lean#L53) and [bxq_link](../bsd-column-test/BXqLink.lean#L30). For every eligible spacing and every prime divisor of it, the grid, column identity and insertion tests hold on these same data. Each [insertion](../bsd-paired-powers/BPyStep.lean#L22) removes one remaining position and increases the second difference of the signed total at that prime by one. An eligible spacing can have several prime divisors. The number of spacings does not count independent directions.

The proof of the large sum uses only the readings. Its joint use with the insertion tests fixes the same coefficient and pass throughout. The step fixes the jump at that prime. The theorem gives no upper bound on the weighted sum of opposite contributions.

## When the next pass fades

Let $\phi(h)$ count positive spacings coprime to $h$ through $h$. Under the hypothesis that $DG$ passes [BOThin](../bsd-order/BOThin.lean#L20), [byi_filter](BYiFilter.lean#L24) uses [bxd_all](../bsd-spacing-density/BXdAll.lean#L32) to give a cutoff for $2m|V_h(n)|\le n^2$. For fixed $m,D_0>0$ it works simultaneously for every $h>0$ with $h\le D_0\phi(h)$.

Thus [byi_late](BYiLate.lean#L36) says that at every sufficiently late $n$, either $m|T_G(n)|\le n^2$ or one orientation $k$ works for **all** such $h$ covering the prefix. Each gives a list as above. For a fixed $h$, [byi_fixed](BYiFixed.lean#L30) takes $D_0=h$ since $\phi(h)\ge1$. [byi_layer](BYiLayer.lean#L24) constructs an actual common multiple, so the fixed case always has a support. It also shows precisely where fading at $i+1$ supplies the hypothesis on $DG$.

[byi_down](BYiDown.lean#L35) deduces fading on $G$ from that hypothesis and one **unproved** [additional bound](BYiDown.lean#L24). For each $m>0$ choose $r>0$ **before** the prefix $l$. For each $l$ choose $D_0>0$ and a cutoff. At every later $n$, for each orientation, some $h$ covering $l$ with $h\le D_0\phi(h)$ must keep every such sum at most $rn^2$. Here $h$ may depend on $n$ and the sign. Such a choice contradicts the large list in the failure case.

Even this descent would leave the two tests in the proved [bu_step equivalence](../bsd-general/BUClaim.lean#L37) to establish. At zero the [empty chain](../bsd-general/BUChain.lean#L34) is automatic and the original signed square estimate is still needed. At each successor we need both that a strict enlargement forces the corresponding tail bound and that the bound forces a strict enlargement. These statements refer to the original equation. No identification with an external theory enters either test.

## Why depth can disappear from the count

At a retained prime $p$ let $c$ be the number of affine grid hits. The relation is
$c+\Delta^2 T_{D^iF}(p)=p+i$. The jump and the depth both increase by one. Thus recovering $c$ cancels the shift. [byg_fixed](../bsd-grid-gains/BYgFixed.lean#L22) proves that the same grid, radius and terminal count work at every layer. [byg_rank](../bsd-grid-gains/BYgChain.lean#L43) uses recovery and strict gains on such grids to detect independence. [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) already puts insertion and growth on a common prime. Its witness includes the square estimate at every sufficiently late endpoint. Recovering the grid alone does not discharge that clause.

For example, take $y^2=x^3-x$, $n=892$. The [finite check](../verification/bsd-spacing-sum/readings.txt) uses the common multiple through 211, also excluding primes in $(223,661]$. The original, next and filtered next totals are respectively $-2872$, $342609$ and $1358$. At $m=278$ the two selected spacings give the following readings.

| Spacing $p$ | $X_p$ | Affine count $c$ | Jump at depth zero | Jump at depth one |
| --- | ---: | ---: | ---: | ---: |
| 223 | 186260 | 223 | 0 | 1 |
| 673 | 61160 | 719 | −46 | −45 |

The weighted sum is $82696660$. The grid count at 673 is both $673-(-46)$ and $674-(-45)$. Despite the same counts, the original total passes the single square comparison at $m=3$ while the next fails it. This observation concerns one endpoint only.

The [script](readings.py) also finds 456 finite comparisons at $r=1$ on four equations through 1000 with common multiples through 211, 311 or 503. It checks the required sparsity directly through each endpoint. These cutoffs need not equal the ones from the existence proof. The examples supply no asymptotic estimate and are never read by Lean.

## Checking restrictive conjunctions

The [review of direct references](../verification/bsd-spacing-sum/review.txt#L22) matches kernel dependencies in theorem types and definitions against the source. In the replayed inventory, all **25** direct references to BUBSD are on one side of an equivalence. Of the [23 references to BUClaim](../verification/bsd-spacing-sum/review.txt#L48), 19 are direct equivalences. The other four are the definition of BUBSD itself, the [negative consequence](../bsd-descent/BDsLayer.lean#L20) of a failure of descent, and two appearances of the [restriction to large masks](../bsd-scale/BXzRestrict.lean#L23) inside another equivalence. All [four uses of BUStep](../verification/bsd-spacing-sum/review.txt#L72) occur in reformulations. This checks the direct occurrences. A proof by combining other results could still be available.

One separate six-file branch lies outside this replay. Its [two-mark comparison](../bsd-remainders/marks/BMkReturn.lean#L21) is particularly relevant. On $y^2=x^3+5x$, removing either $(0,0)$ or $(1/4,9/8)$ lowers the count by one at **every** retained prime. The same first divisor pass fits both changes. The first mark is dependent and the second is free. The second output of the original scan, the position sum, distinguishes them. Thus the count change does not certify an individual mark. This gives no counterexample to the existential rank claim. I checked the [separate saved inventory and nine tests](../verification/bsd-spacing-sum/marks.txt). Its earlier replay is separate from this package's new kernel run.

* [Recovery](../bsd-inversion/BIvJoint.lean#L47) fixes the coefficient and totals under the stated agreements. [bsm_identify](../bsd-smooth/BSmIdentify.lean#L24) also fixes the cofactor when the changes are required to match at every prefix. The coefficient is already fixed.
* [bsm_advance](../bsd-smooth/BSmAdvance.lean#L22) gives a test for strict advance on this very pass. The matched equality is for a change of the total. The two bounds in [bsm_square](../bsd-smooth/BSmGrowth.lean#L70) concern its size and remain hypotheses when proving fading.
* [byc_alternative](../bsd-layer-growth/BYcAlternative.lean#L23) gives a relative comparison **or** a spike. Finding an endpoint past each requested start does not supply one cutoff valid at every subsequent endpoint. The [joint intervals](../bsd-joint-window/README.md) still allow the start to depend on the length.

The [expanded signatures](../verification/bsd-spacing-sum/review.txt#L11) distinguish a proof dependency from a required hypothesis. The proof of [byi_joint](BYiJoint.lean#L24) projects the second conjunct of [byi_layer](BYiLayer.lean#L24). The first conjunct mentions the additional bound, so the name occurs in the proof graph. The joint theorem needs no such bound. Its late conclusion still takes successor fading as a premise.

## Verification

From the parent directory, the Lean commands use the shared single-process guard with a 9536 MiB ceiling.

~~~sh
python3 -B bsd-spacing-sum/check_spacing_sum.py --build
python3 -B bsd-spacing-sum/replay_checked.py
python3 -B bsd-spacing-sum/check_spacing_sum.py --inventory
python3 -B bsd-spacing-sum/review_spacing_sum.py
python3 -B bsd-spacing-sum/test_spacing_sum.py -v
python3 -B bsd-spacing-sum/readings.py
python3 -B bsd-remainders/marks/check_marks.py --inventory
python3 -B bsd-remainders/marks/test_marks.py -v
~~~

Replay checks each local object against the compiler, flags, [inherited cycle patch](../audit/direct-cycle.patch), source and import signatures. A new kernel driver checks the declarations, compares the inputs of both public entries with the locked datum and tests rejection of a corrupted proof. The inventory pins the [preceding ledger](../verification/bsd-joint-window/summary.json). The general proof uses the project's inherited logical operations. The separate closed example uses the existing tower indexed by Lean natural numbers. Replacing Lean's own logical operations remains open.

The original selection, directions and views files match commit 4fe8bb34e byte for byte. All inherited source fingerprints match the preceding inventory. The guarded incremental build compiled 18 new modules. The guard discarded one output for BYiLarge and successfully retried it. Empty-kernel replay checked 12,784 declarations including 10,137 theorems. The general entry used 9,532 declarations with 7,696 theorems and no Lean natural numbers. The finite entry alone used 3,556 declarations with 2,943 theorems. Its [proof dependencies](../verification/bsd-spacing-sum/review.txt#L212) exclude independence, fading and the proposed bound. All 21 package tests passed.

See the [datum audit](../verification/bsd-spacing-sum/audit.txt), [incremental build](../verification/bsd-spacing-sum/build.txt), [kernel replay](../verification/bsd-spacing-sum/replay.txt), [source inventory](../verification/bsd-spacing-sum/summary.json), [inventory check](../verification/bsd-spacing-sum/inventory.txt), [dependency review](../verification/bsd-spacing-sum/review.txt) and [tests](../verification/bsd-spacing-sum/tests.txt).
