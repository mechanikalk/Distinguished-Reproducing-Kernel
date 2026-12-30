# What the paired positions force

The [general internal rank equality](../bsd-general/BUClaim.lean#L26) remains open. This package proves a specific restriction on how changing the position can affect the signed totals. Its only general input is the original [polar_select](../polarization/RHPolarSelection.lean#L46) datum. The formulas below abbreviate operations on its rows.

## The same point in both scans

Keep the old list $F$ fixed. Remove $(x,y)$ and $(x,-y)$ **separately** from the same grid. At a retained prime $p$, let $i,j$ be the two positions and $d,g$ the losses from the corresponding double prefix scans. [BYtCell](BYtCells.lean#L19) retains both readings, their common horizontal remainder $a$ and the two vertical quotients that add to $p$.

The deletion identities give $i+d=j+g=p^2+1$. Since $i+j=p^2+2a+2$, [byt_area](BYtCells.lean#L96) gives

$$W_p=i+j-d-g=4a+2.$$

For example, on $y^2=x^3-7x+10$ with $(-3,2)$ already marked, the point $(-2,4)$ at $p=5$ gives $(i,j,d,g)=(24,9,2,17)$. The paired loss is $14$. The formula retains the horizontal position, even though the terms of order $p^2$ have cancelled.

[BYtMark](BYtPosition.lean) uses this reading on the retained primes and zero elsewhere. [byt_pair](BYtPair.lean#L33) uses one finite exception for two distinct fresh positions, both signs, and the required prime restriction. Every retained prime distinguishes the two readings. Freshness and nonzero ordinates suffice for this part. A free extension supplies these conditions for itself and for its proper tangent over the same old family by [bys_all](../bsd-tangent-drop/BYsDirect.lean) and [byr_live](../bsd-chord-return/BYrFree.lean).

## An estimate before cancellation

Fix an actual row $G$ obtained by any count of divisor passes on the original coefficient. The equation and its mask stay fixed. Let $X_t(a)$ count distinct prime divisors of $a$ outside the divisors of $t$. [byt_saving](BYtSaving.lean#L116) supplies positive $t,k$, before the index, with

$$(1+X_t(a))^2 |G(a)| \le k a.$$

The proof removes one full prime power at a time. The recovered bound $(d+1)|G(p^r)|\le d p^r$ pays for replacing $j(j+1)$ by $(j+1)(j+2)$ because $d(j+2)\le (d+1)j$ for $j=2d+X_t(a/p^r)$. The same shift $d$ works throughout a given row. The constant at the start is $2d(2d+1)$ times its linear bound.

For every fixed positive $L$, consider all readings supported on these primes with $0\le W_p\le Lp$. The paired positions have $L=4$. With $Y(a)=\sum_{p\mid a}W_p|G(a/p)|$, [byt_collect](BYtCollect.lean#L99) proves **both**

$$Y(a)\le Lka,\qquad X_t(a)Y(a)\le Lka.$$

Deleting one $p$ removes at most one distinct incidence. For $X_t(a)>0$, each term multiplied by $X_t(a)^2$ costs at most $Lka$, and at most $X_t(a)$ terms contribute. If the frequency is zero, the sum vanishes. [byt_average](BYtAverage.lean) uses the earlier bounds on the first and second moments of this very frequency to obtain $\sum_{a\le n}Y(a)=o(n^2)$ uniformly. The [second prefix scan](BYtDouble.lean) costs at most another factor $n$.

Write $U_p(G;n)=\sum_{pa\le n}(n+1-pa)G(a)$ and $T_G(n)=U_1(G;n)$. [BYtBound](BYtFold.lean#L24) gives

$$\sum_{p\le n} W_p\, U_p(|G|;n)=o(n^3).$$

The inequality in Lean is stated for every count multiplier with a threshold **before** the endpoint and the choice of $W$. The absolute values already occur inside the two scans. [BYtCore](BYtDirect.lean#L23) keeps the same $t$ for the frequency, the bound and the admissibility of the two actual readings.

## The remaining signed total

Write $DG$ for one further divisor pass. Applied to $DG$, the bound clears the total by $n$ instead of the earlier $n^2$. [BYtTogether](BYtTogether.lean) keeps the following equality and both comparisons at the same endpoint.

$$n T_{DG}(n) = \underbrace{\sum_{p\le n} W_p U_p(DG;n)}_{P_W(n)} +
\underbrace{\sum_{a\le n}\left(n-\sum_{p\mid a} W_p\right)U_a(G;n)}_{R_W(n)}.$$

[byt_major](BYtMajor.lean) bounds $|P_W|$ first by the sum of absolute prime contributions and then by the scan on $|DG|$. Both bounds are $o(n^3)$. Hence $R_H-R_W=P_W-P_H$ is uniformly $o(n^3)$, even when both readings are chosen after the endpoint. [BYtGap](BYtGap.lean) proves this without either rank test. Thus every such reading gives the same answer to the [remainder test](BYtSmall.lean#L21).

[BYtJoint](BYtJoint.lean#L25) specializes the conclusion to **both** the actual extension and its proper tangent. They have strictly nested spans, different paired readings at every retained prime, and the same successor fading test. Both are extensions by one step. This does not compare two different ranks.

For a finite check, the first successor on the example above at $n=100$ gives $T=-2168$, $P_W=185840$, $R_W=-402640$ when using the horizontal reading outside the mask. The two absolute bounds are $203644$ and $282428$. These numbers test the identity and inequalities at one endpoint.

## What the conjunction leaves open

* The [paper](../../papers/bsd-compact-dual/tex/main.tex#L324) compares two evaluations on a common realized span. [Local agreement](../../papers/bsd-compact-dual/tex/main.tex#L585) identifies the same local equation. The [original Lean predicates](../bsd-general/BUClaim.lean#L20) still require a relation between strict span enlargement and eventual signed growth.
* The [magnitude result](../bsd-magnitude/BMagReturn.lean#L23) proves that the absolute double total of the original coefficient **fails** the square test. Its signed clause assumes the square test. The new estimate only controls the weighted contribution at the cubic scale. Removing the weights and asking for the square scale changes the assertion.
* The [moving prime test](../bsd-moving-prime/BMvReturn.lean#L46) is equivalent to fading at zero. At general depth `bmv_meet` identifies it with **independence and fading together**. Independence at zero discharges just the first conjunct.
* [BYpJoint](../bsd-grid-response/BYpJoint.lean) recovers all independent depths from observations at any chosen layer. Its eventual test concerns that chosen layer. Reconstruction permits the excluded primes to vary with the stage. Eventual quiet fixes the prime before taking the late stages.
* The [tangent split](../bsd-tangent-drop/BYsTogether.lean) determines the intersection of the actual signed lists. The [strict replacement test](../bsd-strict-return/BYkTrial.lean) constrains one row across all replacements. The new comparison removes the freedom to affect fading by switching the paired readings, even with a common cutoff. A bound on their **difference** leaves the common term $nT_{DG}$ undetermined at this scale.
* [bu_step](../bsd-general/BUClaim.lean#L37) identifies the exact remaining requirements. They are fading at depth zero and, for every actual $G$ at depth $i$, both implications between a free extension at $i$ and $T_{DG}(n)=o(n^2)$. No estimate here assumes a rank, supplies one of these implications or proves impossibility.

The [conjunction review](../verification/bsd-paired-loss/review.txt) found seven direct mentions of a depth-zero test on the literal coefficient. Four occur as requirements in definitions, two as hypotheses and one in an equivalence. The review separately checks the general-row zero test and the two-pass hypothesis in `bcn_read`. All 25 direct mentions of `BUBSD` in replayed definitions and theorem types occur in equivalences. Of the 47 statements mentioning both tests at matching depth names on this coefficient, only `BUClaim` states their literal equivalence. These are checks on the recorded statements. They cannot exclude a proof by composing results.

## Verification

The [direct proof](BYtDirect.lean#L46), [combined proof](BYtReturn.lean) and [closed instance](BYtModel.lean) keep the previous sources intact. The [empty-kernel replay](../verification/bsd-paired-loss/replay.txt) checked 3,024 modules, 13,193 declarations and 10,425 theorem statements. The general proof uses 7,984 theorems without the field model or Lean natural numbers. The direct proof has 3,951 declarations. Its dependency graph excludes `BUFree`, `BUIndependent`, `BOThin`, `BOFades` and `BUBSD`. The checker pins the preceding tangent proof and its sources, checks the original input binders and rejects an intentionally corrupted proof.

The [inventory](../verification/bsd-paired-loss/inventory.txt) matched the replay. All [30 tests](../verification/bsd-paired-loss/tests.txt) passed, including the two chosen positions on a common support, the exact gap identity, the order of the cutoffs and rejection of missing proof dependencies. The [upstream checks](../verification/bsd-paired-loss/upstream.txt) cover the datum lock, thermodynamics and the preceding tangent package.

Run the following from the parent directory. Lean execution uses the shared single-process guard with the 9,536 MiB limit.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-tangent-drop/test_tangent_drop.py
python3 -B bsd-paired-loss/check_paired_loss.py --build
python3 -B bsd-paired-loss/replay_checked.py
python3 -B bsd-paired-loss/check_paired_loss.py --inventory
python3 -B bsd-paired-loss/review_paired_loss.py
python3 -B bsd-paired-loss/test_paired_loss.py -v
~~~
