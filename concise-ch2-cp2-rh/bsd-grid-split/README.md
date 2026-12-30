# Which choices affect the BSD comparison?

**A free point and a dependent point can give the same growth test on the same signed row.** Their positions in the grid can still be distinguished. [BYjTwo](BYjPair.lean#L25) proves both facts together. This rules out reading individual freeness from that test. The [internal BSD question](../bsd-general/BUClaim.lean#L20) asks whether **some** independent chain reaches a depth exactly when the signed total fades there. That question remains open.

## Fixed data and the restrictive conjunction

[byj_direct](BYjDirect.lean#L45) starts with the three clauses of [polar_select](../polarization/RHPolarSelection.lean#L46). It proves [BYjCore](BYjDirect.lean#L26) before recording rule membership. [byj_return](BYjReturn.lean#L34) includes the [earlier result](../bsd-spacing-sum/README.md) on the very same unit, origin and two tables. [byj_model](BYjModel.lean#L21) is a closed instance.

Fix $A,B$ and a nonzero mask $h$ as in [BUBSD](../bsd-general/BUClaim.lean#L26). Write $F=\operatorname{BUCoeff}(A,B,h)$, $G=D^i F$ and $H=DG$, where $D$ is the existing divisor sum. The short cubic, span rule and growth condition specify the internal question. The proofs use those definitions. They do not establish that these are the only possible definitions one could give from the return identities.

* [BUReading](../bsd-general/BUReading.lean#L20) supplies each pass, fixes the count and fixes the totals up to row agreement at each depth. The existential row in [BOFades](../bsd-order/BOThin.lean#L27) offers no opportunity to tune the signed total. [byj_layer](BYjLayer.lean#L32) works for **every** prescribed path to $G$ and its actual successor $DG$.
* [BUFree](../bsd-general/BUSpan.lean#L41) first excludes membership in the old span. Its second clause requires a further strict decrease from **each** new element of the enlarged span. Freshness only rules out previously marked coordinates. Forgetting the span therefore admits extra candidates.
* [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) identifies one joint reading with independence **and** fading. Projecting either fact from the conjunction is valid. To obtain the equivalence from that theorem, one would have to produce the joint reading from each fact separately.
* [bu_step](../bsd-general/BUClaim.lean#L37) isolates the two obligations. They are fading at depth zero, and for every actual $G$ at depth $i$, the equivalence between [advance](../bsd-general/BUChain.lean#L30) at $i$ and [smallness](../bsd-order/BOThin.lean#L20) of $DG$. [bsm_advance](../bsd-smooth/BSmAdvance.lean#L22) controls a change of these totals under its grid condition. The full size bound does not occur in that statement.

## What one grid already forces

Through position $N$, let $c$ count the hits, let $s$ sum their positions and let $u$ sum the prefix counts. [byj_area](BYjArea.lean#L20) proves

$$
u+s=(N+1)c.
$$

At $N=p^2$, deleting a hit at $t$ lowers the count by one and the position sum by $t$. The lost prefix total $d$ therefore satisfies $t+d=p^2+1$. [byj_cell](BYjCell.lean#L47) derives these losses, their bounds $1\le t,d\le p^2$ and a rise of one in the prime second difference from $G$ to $DG$. The two losses encode one choice of cell. They cannot be varied independently.

[byj_joint](BYjJoint.lean#L50) already obtains this comparison for a **fresh** point outside a finite prime exclusion. [byj_picked](BYjJoint.lean#L60) keeps a prescribed independent prefix and its free extension. For every such extension of a nonempty prefix, [byj_pair](BYjPair.lean#L67) uses [ba_alternative](../bsd-tail/BAAlternative.lean#L44) to find a fresh point **in the old span**. The proof fixes a single exclusion for both points before quantifying over primes. Their remaining counts coincide and their position sums differ at every retained prime. The extra exclusion affects only the observations. The original mask $h$ stays in $F$ throughout.

At depth zero the old span is empty. [byj_start](BYjStart.lean#L31) instead uses the [existing cubic](../bsd-long/selection/BRootReturn.lean#L22) $y^2=x^3+8$. The point with $x=-7/4$ is free. The point $(-2,0)$ fails the second freeness clause. Here are two separate first removals from the same grid at $p=11$, using one choice of sign in the [finite check](readings.py).

| Point | Remaining count | Remaining position sum | Position lost | Prefix total lost |
|---|---:|---:|---:|---:|
| $(-7/4,13/8)$ | 10 | 634 | 35 | 87 |
| $(-2,0)$ | 10 | 659 | 10 | 112 |

## Where the position enters the signed total

Write $T_G(n)=\sum_{a=1}^n(n+1-a)G(a)$ and $U_d(G;n)=\sum_{1\le da\le n}(n+1-da)G(a)$. [The spacing sum](../bsd-growth/BKTransfer.lean#L28) gives $T_H(n)=\sum_{d\le n}U_d(G;n)$.

Take $t_p$ from the [actual marked cell](BYjMark.lean#L20), with zero off the retained primes. The estimate holds uniformly for all [prime weights](BYjWeight.lean#L23) in $[0,p^2]$. This is an exploratory choice of how to split the sum. [byj_transfer](BYjRest.lean#L45) proves the following identity at scale $n^2$.

$$
n^2 T_H(n)
=\sum_{d\le n}\left(n^2-\sum_{p\mid d} t_p\right)U_d(G;n)
+\sum_{p\le n}t_p U_p(H;n).
$$

The inner sum counts each distinct prime divisor of the spacing once. All composite spacings are still present. Changing the mark changes the two parts by exactly opposite amounts.

For $|H(a)|\le Ka$, [byj_cost](BYjCost.lean#L44) gives $|t_p U_p(H;n)|\le Kn^3$. Indeed at each prefix the quotient $j$ satisfies $pj\le n$ and its first sum is bounded by $Kj^2$. The [linear bound](../bsd-collisions/BCvPowers.lean#L45) is proved for every actual pass. [byj_sparse](BYjSparse.lean#L20) gives $m\pi(n)\le n$ eventually for each fixed $m$, using the recovered prime count. Hence [byj_scale_all](BYjScale.lean#L43) bounds even the sum of absolute values by $o(n^4)$, with the cutoff fixed before the weights.

[byj_together](BYjTogether.lean#L38) compares the two tests in both directions at the same endpoint, spending a factor of two in precision. [byj_small](BYjSmall.lean#L27) proves that the first part is $o(n^4)$ exactly when $T_H(n)=o(n^2)$. Consequently the two position tests agree for the pair of points whether or not fading holds. No equality of the separate weighted sums is asserted. In particular the $o(n^4)$ estimate does not give $o(n^2)$ for the isolated position sum.

## An estimate at the original scale

There is also an unconditional bound directly at scale $n^2$. Let $m>0$ and use the proved $K$ for $H$. For **every** positive cutoff $r$ satisfying

$$
r^2\ge n,\qquad r^2\ge mK n\pi(n),
$$

[byj_bound](BYjBound.lean#L23) gives

$$
m\sum_{r<p\le n}|U_p(H;n)|\le n^2.
$$

Apply the same cost bound with multiplier $r^2$ at each $p>r$. The unscaled estimate follows by cancellation of $r^2$. [byj_choose](BYjCut.lean#L47) supplies cutoffs from the actual prime count. For every fixed positive $L$ and $m$, all sufficiently late $n$ admit such an $r$ with $L\le r$ and $Lr\le n$. This permits a moving cutoff. It gives no bound here for the unrestricted choice $r^2=n$.

No spacing $d\le n$ can have two prime factors greater than $r$, even with multiplicity. [bsm_transfer](../bsd-smooth/BSmOuter.lean#L41) identifies the entire contribution of spacings having such a factor with $\sum_{r<p\le n}U_p(H;n)$. The signed contribution of the other spacings is

$$
V_r(n)=\sum_{\substack{1\le d\le n\\p\mid d\Rightarrow p\le r}}U_d(G;n).
$$

[byj_inside](BYjInside.lean#L32) proves that fading of $H$ is equivalent to finding, for each $m>0$ at **every** sufficiently late endpoint, some eligible $r$ with $m|V_r(n)|\le n^2$. The forward proof can choose $r$ subject to a lower bound. The reverse proof combines this estimate at $2m$ with the absolute bound at $2m$. The existential test itself even admits $r=n$ when eligible. The estimate on the removed part holds uniformly. Controlling the remaining sum from the existence of an independent direction, and recovering existence from such control, are still open.

## Reproduction and scope

The [review](../verification/bsd-grid-split/review.txt#L25) checks the kernel dependencies of declarations separately from the terms that occur in their types. In the replayed inventory, all 25 direct uses of BUBSD in types or definitions are sides of equivalences. Of 23 uses of BUClaim, 19 are direct equivalences. The other four are the definition of BUBSD, a negative consequence in BDsLayer and the two occurrences of a restriction to large masks in BXzCore and bxz_restrict. The four uses of BUStep belong to bu_step, BUGeneral, bu_universal and BUResult. This is a check of direct occurrences. It cannot exclude a new proof obtained by composing existing results.

The [20 direct references to BUAdvance](../verification/bsd-grid-split/review.txt#L80) include definitions and theorem statements. Looking through definitions, four of the **theorems** among them also mention fading or the square test. Each retains a restriction.

| Theorem | What the growth clause supplies |
|---|---|
| [bcn_marks](../bsd-center/BCnMark.lean#L34) | The [slice](../bsd-slices/BSlActive.lean#L21) transfers fading by shifting its depth. |
| [bcn_sample](../bsd-center/BCnSample.lean#L43) | Fading is equivalent to a test on a sampled slice. One still needs that test. |
| [bop_slice](../bsd-opposite/BOpSlice.lean#L32) | The descent clause assumes fading at the successor and requires an extra condition on the slice. |
| [bsp_span](../bsd-spacing/BSpSame.lean#L91) | The extra points belong to the same enlarged span. At any requested length they form a fresh list. [BSpMarked](../bsd-spacing/BSpSame.lean#L62) assumes further fading to obtain a prime witness. |

The six Lean files in the [separate marks branch](../bsd-remainders/marks/BMkReturn.lean#L21) are outside this replay. The proof here uses BRootResult from the main chain. The [numerical checks](../verification/bsd-grid-split/readings.txt) use the finite maximum of $\lceil |H(a)|/a\rceil$ through the endpoint. They supply no premises to Lean.

The 24 new Lean files contain 16 definitions and 35 theorems. The build log combines the successful incremental runs. The guard discarded the first objects for BYjStart, BYjReturn and BYjModel and rebuilt them automatically. All 51 declarations report no axioms. The fresh replay checked 12,832 declarations including 10,169 theorems and rejected the deliberately corrupted proof. The general result uses 7,728 theorems without Nat or the field model. The closed instance uses the inherited concrete model. All 18 tests passed, including checks that reject a changed datum, missing dependencies, moved quantifiers and mismatched point or row arguments.

Run from the parent directory. The first two commands use the shared single-process guard with a 9536 MiB ceiling. The established [cycle patch](../audit/direct-cycle.patch) is applied in staging. The driver verifies the compiler settings, source, patch, import signatures and object hashes before a fresh kernel replay.

~~~sh
python3 -B bsd-grid-split/check_grid_split.py --build
python3 -B bsd-grid-split/replay_checked.py
python3 -B bsd-grid-split/check_grid_split.py --inventory
python3 -B bsd-grid-split/review_grid_split.py
python3 -B bsd-grid-split/test_grid_split.py -v
python3 -B bsd-grid-split/readings.py
~~~

[Build](../verification/bsd-grid-split/build.txt) · [Replay](../verification/bsd-grid-split/replay.txt) · [Inventory](../verification/bsd-grid-split/inventory.txt) · [Tests](../verification/bsd-grid-split/tests.txt) · [Predecessor checks](../verification/bsd-grid-split/audit.txt)
