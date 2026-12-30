# What the same span can contribute to the signed totals

[The original goal](../bsd-general/BUClaim.lean#L26) remains open. Start with the same
[error](../bsd-general/BUGrid.lean#L18) $x^3+Ax+B-y^2$ on both sides.
Its zero row gives [rational points](../bsd-general/BULine.lean#L19).
Its prime cells supply the [counts](../bsd-general/BUCount.lean#L17) for the signed row $F$.
[The earlier uniqueness proof](../bsd-inversion/BIvJoint.lean#L47) already rules out tuning
the row while retaining its unit and prime relations. The freedom tested here is in
**which positions a count can represent**.

## A comparison with no choices of period or rate

Read [bsr_fixed](BSrThree.lean#L67) first. Take $j=\ell+1$ and use the actual
$G=D^\ell F$, with $D$ the [divisor pass](../bsd-order/BOScan.lean).
Let $S$ retain the indices whose prime factors all divide three, including the unit.
Split $G$ **before** the next pass. Write $P=D(SG)$ and $R=D((1-S)G)$, so $DG=P+R$.
Write $T$ for the double running sum and $U(n)=n(n+1)/2$.

[Three always divides the mask](BSrThree.lean#L22). [Its scan](BSrThree.lean#L40)
has two coprime positions and gives rate one at the first pass. Consequently, for
every nonsingular equation and every positive pass the first line below holds. The second
line is equivalent to [fading at $j$](../bsd-order/BOThin.lean).

$$
\begin{aligned}
2^\ell T_P(n)-3^\ell U(n) &= o(n^2),\\
2^\ell T_R(n)+3^\ell U(n) &= o(n^2).
\end{aligned}
$$

The little-o notation abbreviates the original internal test. For each positive
multiplier, all sufficiently late endpoints must satisfy the squared bound.
Adding the residuals gives exactly $2^\ell T_{DG}(n)$. The second line carries
the dependence on the individual curve that the first line cannot detect.

## What must be kept together

The [level](BSrWalk.lean#L27) uses two lists of signed points, one included in
the other. At period three the larger list has two new representatives and
the smaller one keeps one of those representatives. Both use the original
old family $C$. The second list cannot use unrelated centers.

* For a new center $u$, take its [class](BSrBlock.lean#L21) of positions $z$
  with $C[u]=C[z]$. [Copying by secants](BSrBlock.lean#L65) places the new
  center and one image of each old signed mark in this class. The
  [partition](BSrGrow.lean#L22) separates classes. Each copy has the old
  list size plus one, including the center.
* The [walk](BSrWalk.lean#L44) requires the same split above $C$ inside
  **every** $C[y]$ with $y\in C[x]\setminus C$. The old lists also stay
  fixed. Two distinct centers $u,p$ there have $p\in C[u]$ and cannot
  recover each other. If $p$ recovered $y$, it would recover $u$.
  [This proves a strict drop](BSrWalk.lean#L56) constructively. Applying
  the argument to every such $y$ gives exactly the original
  [freedom test](../bsd-general/BUSpan.lean#L41). Conversely,
  [bsr_build](BSrBuild.lean#L35) constructs these lists for every
  original chain, using all prime divisors of the period simultaneously.
* The next step uses the entire family $C[x]$. [bsr_size](BSrSize.lean#L112)
  counts the classes of any such list. [bsr_count](BSrCount.lean#L23)
  derives the powers from the partitions. [bsr_read](BSrGrid.lean#L39)
  recovers both powers from removing the marks on the same prime grids
  outside a finite exceptional set. Each loss includes the point at infinity
  once, since the full count is projective and the remaining hits are affine.

For a period $t\ge3$ let $m$ be the actual [coprime count](BSrPeriod.lean#L22).
At depth $i$ the two losses are $x=t^i$ and $y=m^i$. The walk includes
no power identities, coefficient data or assumed independence. The number
of representatives used at each step, $t-1$ and $m-1$, is an exploratory choice
for comparing with this scan. The datum supplies all these choices.
It does not select a unique list or assert that these exhaust a span.

## How much of the rank question the rate detects

Fix the initial supported rate $a/b$ once using [bge_supply](../bsd-grid-rate/BGeSupply.lean).
The [rate](../bsd-grid-rate/BGeWalk.lean#L32) is measured after one divisor
pass on the restricted row. For a walk of length $i$, use the two observed
losses to form
$$
\frac{p}{q}=\frac{mxa}{tyb}=\frac{a}{b}\left(\frac{t}{m}\right)^{i-1}.
$$
The shift by one comes from that last divisor pass. The proof clears
products and uses no negative powers. [bsr_exact](BSrExact.lean#L23)
and [bsr_shift](BSrShift.lean#L22) show that this is the actual supported
rate on $G=D^{j-1}F$ exactly when $i=j$. This holds for every admissible
choice of lists. The equation, mask, period and pass are the same on
both sides.

[bsr_match](BSrMatch.lean#L74) leaves $i$ unspecified. At each positive $j$
the following equivalences hold.

| Test on one candidate | Exact conclusion |
| --- | --- |
| A walk whose observed losses give the supported rate | $\mathrm{BUIndependent}(j)$ |
| The same test and the opposite rate on the complement | $\mathrm{BUIndependent}(j)\land\mathrm{BOFades}(F,j)$ |

**Why the distinction matters.** [bsr_single](BSrSingle.lean#L23)
produces any two ordered positive losses inside one free extension.
[bsr_flat](BSrSingle.lean#L58) specializes them to the correct powers at
every positive pass, with the actual supported rate. All the marks can be
free over $C$ and none free over $C[z]$. This rules out inferring that
these particular marks supply a subsequent independent direction. It says
nothing about other points outside $C[z]$.

The [finite check](readings.py) uses $y^2=x^3+8$ and
$P=(-7/4,13/8)$. The first 24 multiples of $3P$ have distinct first
coordinates modulo 283. The projective count is 316. Removing prefixes
of these same multiples gives $(3,2)$ and $(9,4)$ as well as $(5,4)$
and $(25,16)$. The [output](../verification/bsd-span-growth/readings.txt)
also checks the finite signed residual identities at 1,001 endpoints for
each of four passes and three periods. No numerical output enters Lean.

## Review of the original implications

The [review](../verification/bsd-span-growth/review.txt) expands definition
bodies and theorem statements separately from proof dependencies.
The [direct mentions](../verification/bsd-span-growth/review.txt#L301)
of BUBSD in the ten theorem types all put it on one side of an equivalence.
The [rate comparisons](../verification/bsd-span-growth/review.txt#L387)
show which joint tests actually concern the same rate.
The [previous review](../bsd-square-return/README.md) catalogues the
joint comparisons with thinness. A reference to thinness can be about a
residual row. In particular it need not concern $D^j F$ itself.

* [bge_rank](../bsd-grid-rate/BGeRank.lean#L21) supplies a supported
  reading together with an admissible trial. [bge_origin](../bsd-grid-rate/BGeOrigin.lean#L21)
  already shows why fitting the supported reading alone can accept a bad trial.
* [bge_joint](../bsd-grid-rate/BGeJoint.lean#L37) uses the same trial
  throughout. Its last implication takes the complementary reading as a
  premise. Its preceding implication makes that reading equivalent to fading
  once the trial is realized. Neither implication supplies that premise.
* [bsq_joint](../bsd-square-return/BSqJoint.lean) needs the endpoint estimate
  and the point test together. Identifying their indices leaves both tests.

[bu_step](../bsd-general/BUClaim.lean#L37) states the two remaining obligations.
Prove thinness of $F$ at depth zero. At every successor show both directions
between an actual free extension and the second rate at three above.
The dependency review describes the proofs in this checkout. It gives no
impossibility result for the remaining implications.

## What comes from the input

[BSrResult](BSrReturn.lean#L24) keeps the previous square comparison and
constructs the fixed two and three before varying the equation. It also
works for every larger period. The general construction starts at the
[empty span](../bsd-general/BUChain.lean#L34), with both lists empty and
both losses one. [bu_mask](../bsd-general/BUMask.lean#L25) supplies the
mask and its uniqueness. [bu_reading](../bsd-general/BUReading.lean#L35)
supplies every requested divisor pass. The nonzero mask restricts the
equations exactly as in the original goal. The hypothesis of a free
position occurs only in statements about a specified extension. The
[prime cube](../bsd-poles/BPoEight.lean#L46) supplies a nontrivial
example of a first extension at the recovered turn.

All count equalities use row agreement. A rate is unique up to equality
of cross products. A count of admissible indices determines the smaller
list size at a step. The selection of its individual representatives
is exploratory. [bsr_restrict](BSrNest.lean#L23) permits any appropriate
sublist of the original representatives, and [bsr_decide](BSrMatch.lean#L53)
applies to every measurement, including choices made before specifying
the pass. [bsr_ratio](BSrRatio.lean#L21) uses strict growth to exclude
every wrong depth.

The new modules import one another and the previous BSqReturn. Their
general proofs use the inherited logical rules of the locked Lean
development. The concrete field construction and host natural numbers
used for nonvacuity enter through the separate closed model. No external
arithmetic library, point table, fitted rate or numerical proof data is
imported. The recording rule is used after constructing the result.

A counterexample to the goal would need a nonsingular equation and a
depth with exactly one of the two original predicates. A family of bad
marks cannot exclude all independent choices. A failed bound at a
single endpoint cannot refute eventual smallness.

## Verification

[bsr_return](BSrReturn.lean#L95) has the locked input of
[polar_select](../polarization/RHPolarSelection.lean#L46).
[bsr_model](BSrModel.lean#L21) instantiates it separately.
The [guarded build](../verification/bsd-span-growth/build.txt) checked 19
modules with 45 distinct declarations. The guard discarded and successfully
repeated the writes of BSrTrim and BSrPeriod. The
[replay](../verification/bsd-span-growth/replay.txt) checks all 2,201 modules,
including the imports, in a new kernel. The replay checked 11,572 declarations,
including 9,176 theorem statements, and rejected the corrupted return proof.
The general argument uses 8,320 declarations, including 6,735 theorems.
The ledger records 82 inherited host declarations. Replacing the host
rules and kernel remains open. The [checker](check_span_growth.py)
compares the predecessor's declaration and theorem records, the original
input binders and the dependencies of the individual arguments. See the
[ledger](../verification/bsd-span-growth/summary.json),
[tests](../verification/bsd-span-growth/tests.txt) and
[datum audit](../verification/bsd-span-growth/audit.txt).

From the directory containing this package, use the shared Lean guard
through the first two commands. The test suite also recomputes the inventory.

```sh
python3 -B bsd-span-growth/check_span_growth.py --build
python3 -B bsd-span-growth/replay_checked.py
python3 -B bsd-span-growth/test_span_growth.py -v
python3 -B bsd-span-growth/review_span_growth.py
python3 -B bsd-span-growth/readings.py
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
```
