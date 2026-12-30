# How much cancellation the same divisor row forces

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** The [new theorem](BYcDirect.lean#L34) starts at the exact input of [polar_select](../polarization/RHPolarSelection.lean#L46). It applies to every nonsingular short integral equation and every divisor depth. It imposes no prior square bound and takes no independent point as input. The [joint theorem](BYcJoint.lean#L23) also tests a prescribed chain on that row. The [combined return](BYcReturn.lean#L25) records these results with the preceding proofs on the same selected tables.

## Where the choices enter

The [paper's finite-span argument](../../papers/bsd-compact-dual/tex/main.tex#L324) starts with one span. Its [application to elliptic curves](../../papers/bsd-compact-dual/tex/main.tex#L614) identifies the local nodes. To use that argument here one must show how both global tests detect the same independent enlargements with the same multiplicity. Postulating such a span would assume the point at issue.

Here are the constraints that already work together.

* The original return equations [fix the two tables](../polarization/RHPolarSelection.lean#L58) at each admissible unit. For given $A,B$, [bu_mask](../bsd-general/BUMask.lean#L25) fixes $h$ up to row agreement. The mask, the coefficient $F$ and every divisor layer $G$ are the existing ones. The [original reading](../bsd-general/BUReading.lean#L20) gives $N_p+G(p)=1+p+i$ at each retained prime for the depth-$i$ row. Agreement of entire double-total rows is equivalent to agreement of depths for this coefficient. [bcl_forced](../bsd-cancellation/BClForced.lean#L60) checks the total magnitudes and loss across representatives.
* [bu_detect](../bsd-general/BUDetect.lean#L21) tests the **same rational pair** at all relevant primes. [bu_interval](../bsd-general/BUInterval.lean#L30) tests a whole interval of closed families above the previous span. [BPySteps](../bsd-paired-powers/BPySteps.lean#L43) records a full chain at one prime. At each insertion, one remaining cell disappears and the signed prime entry increases by one. The joint theorem keeps all these constraints on the same chain.
* The position of the inserted point carries information. On $y^2=x^3+8$, [bcl_both](../bsd-cancellation/BClPair.lean#L54) gives a free point and a dependent point. Outside any finite exclusion there is a common prime at which the remaining counts agree and the position readings differ. [bmv_pair_read](../bsd-moving-prime/BMvPair.lean#L39) gives equal moving-prime readings at every positive endpoint. These readings alone cannot decide whether a **particular** point is free. The rank question concerns **existence** of a chain, so this is no counterexample to BSD.
* [bzk_rank](../bsd-finite-span/BZkRank.lean#L57) is a useful check on the finite-span shortcut. Its first chain test recovers independence. At positive chain length the second test gives independence **and** fading at a separately specified depth. Setting the two lengths equal leaves fading as a conjunct. [bwy_split](../bsd-weight-return/BWySplit.lean#L24) similarly identifies the marked prime test with independence and its depth-zero test.

The definitions of the short cubic, the chain test, the coefficient recurrence and the particular tail question are inherited from the problem. The results establish consequences for those definitions. They do not claim the datum singles out this question among all questions about the recovered arithmetic.

## The all-depth comparison

For any actual depth-$i$ row $G$, write

$$
S_G(n)=\sum_{1\le j\le n}G(j),\qquad
T_G(n)=\sum_{1\le j\le n}(n+1-j)G(j),\qquad
A_G(n)=\sum_{1\le j\le n}(n+1-j)|G(j)|.
$$

For any counts $m,K,b$, [byc_alternative](BYcAlternative.lean#L23) supplies at least one of the following.

* A positive $n\ge b$ with $m|T_G(n)|\le A_G(n)$.
* A positive $n\ge b$ with $|T_G(n)|>Kn^2$.

The [earlier comparison](../bsd-signed-growth/BYbAlternative.lean#L25) used $F$ at depth zero. Both outcomes here use $G$ itself. The [direct result](BYcDirect.lean#L21) includes the consequence that a single eventual square bound on $G$ gives the first witness for every $m,b$.

For each specified chain of length $i$, [byc_joint](BYcJoint.lean#L37) fixes its marked family and $G$ before receiving the requested prime exclusion. It chooses a single enlarged exclusion $s$ before receiving any precision, bound, cutoff or weight level. At each prime outside $s$ the insertion, grid and prime-column tests all hold. [byc_meet](BYcMeet.lean#L23) gives one of three outcomes for any $m,K,b,L,N$.

1. There is one positive $n\ge b$ with $m|T_G(n)|\le A_G(n)$, $m|S_G(n)|\le A_G(n)$ and
   $$
   \sum_{\substack{p^a\le n,\ a\ge1\\p\nmid s}}\frac{\max(0,-G(p^a))}{p^a}\ \ge L.
   $$
   The last comparison holds for every permitted clearing at this endpoint.
2. A positive $n\ge b$ violates $|T_G(n)|\le K n^2$.
3. A positive $n\ge b$ violates $|T_F(n)|\le N n^2$.

The third possibility comes from [byc_level](BYcLevel.lean#L22). It transfers a single requested level by asking for $3L+j$ at the preceding layer of a step to depth $j$. This keeps any violation of the original bound explicit, even when there is no bound available. In the first outcome, the two arguments of the inherited comparison [BYbMeet](../bsd-signed-growth/BYbMeet.lean#L22) are both $G$.

## Why the prime calculation has no adjustable multiplicity

All comparisons below take place on finite intervals. With one positive common clearing $\ell$, use the existing scans
$$
U_G(n)=\ell\sum_{1\le j\le n}G(j)/j,\qquad V_G(n)=\ell\sum_{1\le j\le n}|G(j)|/j.
$$
Lean uses products and sums of counts. The clearing is supplied inside the proof. No choice of weighting, sign or period occurs in the statement of the alternative.

1. **Choose the sign once.** [byb_sign](../bsd-signed-growth/BYbSign.lean) gives $z=\pm m$ so each late comparison either supplies the required relative witness or satisfies $zT_G(n)>A_G(n)$. Apply [byb_choose](../bsd-signed-growth/BYbChoose.lean) to $G$ after excluding the mask and small primes. A sufficiently large peak of $A_G$ gives the alternative by [byb_mass](../bsd-signed-growth/BYbMass.lean). The other outcome supplies $t>0$ with $(2m+1)^4\varphi(t)\le t$, where $\varphi(t)$ counts the surviving positions through $t$. Every prime $p$ of $t$ satisfies $G(p)=0$, $p\ge i+1$ and $p\ge2i(i+1)$.
2. **Prepare one interval.** Each step below can already return a witness of the alternative. [byc_cap](BYcCap.lean) bounds the first magnitude sum by $cn$. [byc_mean](BYcMean.lean) gives $V_G(n)\le zU_G(n)+C\ell$ beyond a fixed starting point. Put $d=t^2$. [byc_big](BYcBig.lean) applies the magnitude cover from [bmd_family](../bsd-depth-mass/BMdFamily.lean) and supplies a late $r$ with $V_G(r)\ge3(C+cd+1)\ell$ and one clearing through $N=dr$. [byc_interval](BYcInterval.lean) bounds the increase from $r$ to $N$ by $cd\ell$. Thus [byc_window](BYcWindow.lean#L24) gives $k>0$ with $zU_G(n)\ge k$ throughout $[r,N]$ and $V_G(N)\le 2k$.
3. **Omit one prime before taking divisor passes.** Write $H$ for the current row and $H'$ for the row after this omission. At a fresh prime of $t$, [bo_prime](../bsd-order/BOPrime.lean) gives $F(p)+i=0$. Earlier omissions preserve this starting entry. The local recurrence and the stride equations give the [exact identity](BYcAlign.lean#L19)
   $$
   pU_{H'}(p^2j)=pU_H(p^2j)+iU_H(pj)+U_H(j).
   $$
   Omitting the prime after taking the passes would lose the depth term. The [newly omitted column](BYcUpperColumn.lean) agrees at every power with the original omitted column at two. In particular $|H'(pa)|\le i|H'(a)|$. Off multiples of $p$ the two rows agree. Summing with the same clearing gives [byc_upper](BYcUpper.lean#L32)
   $$
   (p-i)V_{H'}(N)\le pV_H(N).
   $$
4. **Use both readings together.** [byc_period](BYcPeriod.lean#L23) takes the factors of $t$ in one induction. Start $a=x=y=1$. At a fresh $p$ multiply them by $p+1,p+1+i,p-i$, respectively. A repeated prime multiplies all three by $p$ and leaves the mask unchanged. The induction establishes
   $$
   t^3\le\varphi(t)a^2,\qquad at^3\le(xy)^2,\qquad
   xk\le tzU_H(N),\qquad yV_H(N)\le tV_G(N).
   $$
   The first two imply $(2m+1)t^2\le xy$. The other two, with $|U_H(N)|\le V_H(N)$ and $V_G(N)\le 2k$, imply $xy\le 2mt^2$. [byc_end](BYcEnd.lean#L23) excludes that branch. The only outputs left are the two witnesses for the original row $G$.

## What would close the rank equality

[bu_step](../bsd-general/BUClaim.lean#L37) gives the exact obligations. At zero, prove [BOThin](../bsd-order/BOThin.lean#L20) on $F$. At each depth $i$, for every actual $G$, prove that the next row passes that test exactly when there is an enlargement [BUAdvance](../bsd-general/BUChain.lean#L30) at $i$. In particular a test that works for every row without using a chain cannot by itself distinguish which depths admit such an enlargement.

| Test | Quantifiers on the endpoint | Right side of $m\lvert T_G(n)\rvert\le\cdots$ |
| --- | --- | --- |
| Relative witness, given one eventual square bound | For each $m$ and each $b$, some positive $n\ge b$ | $A_G(n)$ |
| Fading at this depth | For each positive $m$, some $b$ and every positive $n\ge b$ | $n^2$ |

The [finite diagnostic](../verification/bsd-layer-growth/readings.txt) checks the difference on $y^2=x^3+x+1$. At depth one, $G(19)=0$ and $n=722=2\cdot19^2$ give $S_G(n)=-116$, $T_G(n)=5795$ and
$$
521284=n^2 < 100|T_G(n)|=579500 \le A_G(n)=1871297.
$$
Both relative comparisons hold at this cutoff. The square test fails there. A single cutoff gives no conclusion about any eventual bound.

### Checking the apparent shortcuts

The source review found six declarations that mention the depth-zero test literally. They play three different roles.

* [BUStep](../bsd-general/BUClaim.lean#L31), [BKQuestion](../bsd-growth/BKGrowth.lean), [BMoTest](../bsd-moments/BMoBridge.lean) and [BRvTest](../bsd-recovery/BRvBridge.lean) include the test in the question being characterized. Using any of their equivalences in reverse requires proving its right-hand side.
* [BMagResult](../bsd-magnitude/BMagReturn.lean#L30) disproves fading of the magnitudes and derives consequences **if** the signed row fades.
* [BMvResult](../bsd-moving-prime/BMvReturn.lean#L46) equates a moving-prime test at zero to fading at zero. At general depth that joint test is equivalent to independence **and** fading. Dropping either conjunct would require its own proof.

There is a useful reduction in [bwn_square](../bsd-windows/BWnSquare.lean#L29). The original fading test is equivalent to the square-endpoint test on this same row when the chord bound holds. [bwn_result](../bsd-windows/BWnReturn.lean#L47) supplies the chord bound at every depth. This reduces the required endpoints to all sufficiently large squares. The relative witnesses obtained here need not occur at squares, and the right side of their inequality is still the magnitude sum.

The [statement index](../verification/bsd-layer-growth/review.txt) separates signatures from proof dependencies. In the literal matches on the same depth, [bsm_advance](../bsd-smooth/BSmAdvance.lean#L22) gives two exact scan identities for an insertion. [BUStep](../bsd-general/BUClaim.lean#L31) states the required equivalence with the next square test. It is a definition. The index can miss an implication proved by composing other results and cannot establish non-derivability.

## Verification

[Clean guarded build](../verification/bsd-layer-growth/build.txt) · [Empty-kernel replay](../verification/bsd-layer-growth/replay.txt) · [Source and theorem inventory](../verification/bsd-layer-growth/summary.json) · [Datum and predecessor audit](../verification/bsd-layer-growth/audit.txt) · [Package tests](../verification/bsd-layer-growth/tests.txt)

All 55 declarations across 34 modules passed with empty axiom reports. Replay verified 2,695 compiled modules and 12,559 declarations in an empty kernel. It checked 9,972 entire theorem statements and rejected a corrupted return proof. The general proof reaches 7,531 theorems without Nat or the field model. The [closed witness](BYcModel.lean#L21) uses the inherited concrete model. The host declarations in the general proof are all in the dependency closure of the original selection. Foundational independence from Lean remains open.

The [checker](check_layer_growth.py) verifies both sets of original input binders, the previous source hashes and the inherited proof graph. The new entry points replace the preceding direct, aggregate and model wrappers. The unconditional comparison and the common-cutoff proof depend on the original count and discrepancy, with no dependence on `BEAfter`, `BOThin`, `BOFades`, `BUIndependent` or `BUBSD`. The joint theorem additionally uses `BUChain`. The occurrence of the rank question in the aggregate comes from the inherited results.

The [finite checks](readings.py) cover 832 signed identities and 780,000 magnitude bounds at depths zero through four. They are separate from the Lean proofs.
