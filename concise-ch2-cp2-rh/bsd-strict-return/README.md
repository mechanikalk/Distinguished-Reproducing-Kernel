# What the same strict replacement determines

**The next signed row is fixed. We still need to prove exactly when its double sum cancels at the required scale.** The [original rank equality](../bsd-general/BUClaim.lean#L20) remains open. This package keeps the [previous result](../bsd-grid-split/README.md) and all its input definitions.

## Start at the datum

[byk_direct](BYkDirect.lean#L39) and [byk_return](BYkReturn.lean#L46) have the input of [polar_select](../polarization/RHPolarSelection.lean#L46). They recover the same two tables, prove their respective conclusions and then record membership. [byk_model](BYkModel.lean#L21) gives a closed instance. [BYkStart](BYkReturn.lean#L23) supplies a live free point on $y^2=x^3+8$ at the empty pick, so the strict replacement theorem has an actual application.

Fix a short equation and its nonzero mask $h$. Let $a$ be its original signed coefficient row, $G=D^i a$ and $H=DG$, with $D$ the existing divisor sum. [BUReading](../bsd-general/BUReading.lean#L20) already fixes both the row and its double totals at each depth, up to row agreement. At a retained prime $p$ it gives

$$
G(p)=p+1+i-N_p,\qquad H(p)=G(p)+1.
$$

Here $N_p$ is the count for this equation. This increment also occurs when no independent prefix is supplied. At the omitted prime 2 the value of $G$ is $i$ by [bo_index](../bsd-order/BOIndex.lean#L26).

Two distinct constraints on $G$ appear in the proofs.

| Test | What is bounded by $n^2/m$ eventually for every positive $m$ |
|---|---|
| [BCrSmall](../bsd-crossing/BCrSmall.lean#L20) | $\left\lvert \sum_{r\le n} G(r)\right\rvert$ |
| [BOThin](../bsd-order/BOThin.lean#L20) | $\left\lvert \sum_{r\le n} (n+1-r)G(r)\right\rvert$ |

[bcv_first](../bsd-collisions/BCvFirst.lean#L69) already proves the first test at all depths. [byk_first](BYkFirst.lean#L23) obtains it directly from the sum of magnitudes. The difference matters even inside this development. [BMagResult](../bsd-magnitude/BMagReturn.lean#L23) proves the **same magnitude row** $|a|$ passes the first test and fails the second. That rules out a general inference from the first test alone. It says nothing negative about the signed row $a$.

## One strict replacement, with all comparisons on that point

Fix the chosen independent prefix at depth $i$ with closed span $C$, and a live direction $x$ free over $C$. For any requested finite prefix length, [byk_joint](BYkJoint.lean#L41) finds one point $(z,v)$ in $C[x]$ with $z$ free over $C$ and $x$ outside $C[z]$. This is a strict decrease from $C[x]$ to $C[z]$. The same point extends the chosen prefix to depth $i+1$ and supplies the [two grid observations](../bsd-grid-split/BYjJoint.lean#L26), the [prefix test](BYkPrefix.lean#L24) and the [depth test](BYkDepth.lean#L22). The original coefficient mask $h$ stays fixed. The common exclusion used to read this point can omit additional primes.

[byk_pole](BYkPole.lean#L26) first uses strict descent, then the existing simultaneous pole theorem. The ordinate is nonintegral and there is no cell at any prime dividing a prescribed positive $d$. A common multiple makes this work for all $d$ in the desired prefix. At retained primes use the actual position $t_p=1+\bar z+p\bar v$, with zero elsewhere. For a clearing denominator $b$ of $v$, [byk_width](BYkWidth.lean#L22) gives $p^2\le k t_p$ with $k=2b$ outside a finite exclusion.

### Which freedom was introduced?

The [split](BYkSplit.lean#L25) is an exploratory way to compare readings. It uses the existing divisor sum and the observed cells. There is no claim that the datum singles out this particular split. Write

$$
V(n)=\sum_{s\mid n}\left(1-\sum_{p\mid s}t_p\right)G(n/s),
\qquad P_R(n)=\sum_{p\mid n}t_p R(n/p).
$$

The inner sums range over distinct primes. [byk_split](BYkSplit.lean#L29) proves $V+P_H=H$ entry by entry. Hold $V$ fixed and allow an arbitrary whole, single-valued row $R$ on the positive counts in the second part. Call its output $W=V+P_R$. For this comparison only the reading on the quotients varies. No growth, factorization or support assumption is made on $R$.

* [byk_early](BYkMark.lean#L51) gives $W=H$ throughout the hidden prefix for **every** trial. There is no information about $R$ in those output entries.
* At $n=dp$, all other prime divisors are blank. [byk_isolate](BYkIsolate.lean#L52) yields $W(dp)-H(dp)=t_p(R(d)-H(d))$.
* If the first sums of $W$ pass the square bound, [byk_term](BYkFirst.lean#L38) gives that bound for single entries by adjacent differences. Use $m=2kd^2+1$ for both $H$ and $W$, then take a common retained prime after both cutoffs. The difference multiplied by $m$ has size at most $2(dp)^2$, yet $m t_p>2(dp)^2$. The readings are whole, so [byk_force](BYkForce.lean#L26) gives $R(d)=H(d)$.

Thus a tail test fixes the input entries that the early output could not see. [byk_trial](BYkTrial.lean#L31) fixes $R$ **before** testing every strict replacement. An exclusion and output may be chosen separately for each replacement. Applying the prefix argument at each $d$ then gives agreement on every positive count. For actual divisor passes $R=D^\ell a$, a single replacement hiding 2 suffices at every trial depth, by [byk_depth](BYkDepth.lean#L28).

| Rows tested | First-sum test on the output | Double-sum test on the output |
|---|---|---|
| One fixed $R$ across all strict replacements | $R=H$ | $R=H$ and $a$ fades at $i+1$ |
| Actual passes with one fixed replacement | $\ell=i+1$ | $\ell=i+1$ and $a$ fades at $i+1$ |

Both equivalences for arbitrary trials assume the fixed independent prefix and a live free extension. The depth argument itself only needs the mark and the prefix test through 2, once those have been obtained. [byk_output](BYkSplit.lean#L51) shows that when $R=H$, every output agrees with $H$. Uniqueness leaves the original double-sum question intact.

### A finite check

In the [finite calculation](../verification/bsd-strict-return/readings.txt), take $G=a$ for $y^2=x^3+8$ and use the position of $(-7/4,13/8)$ at 11. Here $t_{11}=35$. All five trials give the same output at 2. At 22 the common complement is $-34$ and the outputs are $-34,1,36,71,106$ at depths zero through four. The true successor gives 1. The [script](readings.py) also tests a point with denominators supported at both 2 and 13. These checks illustrate the arithmetic. They supply no Lean premises and do not verify asymptotic bounds.

## Review of restrictive conjunctions

The [review](../verification/bsd-strict-return/review.txt#L4) compares kernel references with the source. It prints [the entire candidate statements](../verification/bsd-strict-return/review.txt#L461) including surrounding hypotheses. The search found 44 statements or definitions mentioning both tests with matching depth names. Reused bound names can refer to different quantifiers. The only literal match for a pass, advancement at its depth and the next double-sum test was [BUStep](../bsd-general/BUClaim.lean#L32) itself. A text search cannot decide which proofs can be composed.

* [BCrResult](../bsd-crossing/BCrReturn.lean#L24) is especially easy to misread. Fading is equivalent to the fixed test. The comparison of independence with that test occurs **inside** an equivalence with BUBSD. Extracting that side in the forward direction would require BUBSD.
* [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) characterizes the conjunction of independence and fading. To derive either one from the other one must still construct the joint witness.
* [bcv_gaps](../bsd-collisions/BCvGaps.lean#L71) can fill bounded gaps between successful double-sum readings when the first sums are small. It still needs successful readings with bounded gaps at each precision.
* [byk_prefix](BYkPrefix.lean#L33) works over any closed family with a live free direction. Its applicability does not determine how long an independent chain is. The stronger joint statement requires the actual pick at the given depth.

The remaining obligations are exactly those of [bu_step](../bsd-general/BUClaim.lean#L37). Prove the double-sum bound at depth zero for every nonsingular equation. For every actual pass $G$ at depth $i$, prove that $DG$ has that bound exactly when some chain of length $i$ admits a [strict extension](../bsd-general/BUChain.lean#L30). No external identification is required by these statements.

## Verification

These 15 Lean files contain 8 definitions and 23 theorems. The [build log](../verification/bsd-strict-return/build.txt) collects the successful incremental checks. All 31 declarations report no axioms. The guard discarded the first object for BYkJoint and rebuilt it. The [datum checks](../verification/bsd-strict-return/audit.txt) also cover the predecessor. The entry proof retains the inherited Lean logic and recursors. Only the closed model uses the concrete field construction. The fresh kernel replay verified 2,867 compiled modules and checked 12,861 declarations including 10,189 theorems. It compared the three input domains with the locked datum and rejected a deliberately corrupted proof. The general proof uses 7,748 theorems without Nat or the field model.

All 20 tests passed, including checks for extra premises and for changes to the order of quantifiers, the common point, the coefficient row and the two tests.

Run from the parent directory. The build and replay use the shared single-process guard with a 9536 MiB ceiling. The [cycle patch](../audit/direct-cycle.patch) is applied in staging. The driver checks compiler settings, sources, import signatures and object hashes before replay.

~~~sh
python3 -B bsd-strict-return/check_strict_return.py --build
python3 -B bsd-strict-return/replay_checked.py
python3 -B bsd-strict-return/check_strict_return.py --inventory
python3 -B bsd-strict-return/review_strict_return.py
python3 -B bsd-strict-return/test_strict_return.py -v
python3 -B bsd-strict-return/readings.py
~~~

[Kernel replay](../verification/bsd-strict-return/replay.txt) · [Inventory](../verification/bsd-strict-return/inventory.txt) · [Tests](../verification/bsd-strict-return/tests.txt)
