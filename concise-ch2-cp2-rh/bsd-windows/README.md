# What does the same signed row force at different depths?

**The original [rank equality](../bsd-general/BUClaim.lean#L19) is still open.** [bwn_return](BWnReturn.lean#L88) starts from the unchanged input of [polar_select](../polarization/RHPolarSelection.lean#L46). The most useful conclusion for the rank question is that it suffices to test the actual double totals at square indices. A separate comparison proves that two conditions on **changes** in those totals always agree across all depths. They cannot distinguish one depth from the next.

## Where is there still a choice?

Fix one equation and use it throughout. The [same projected difference](../bsd-block/BBImage.lean#L57) is read at rational positions and on the prime grids. The short equation, [line closure](../bsd-general/BULine.lean#L44), divisor passes and [order test](../bsd-order/BOThin.lean#L18) specify the question being asked. The proof of table selection does not single out this question among all possible measurements.

For fixed $A,B$, let $h=6(4A^3+27B^2)^2$ be nonzero. Let $F$ be [the original coefficient](../bsd-general/BULocal.lean#L26) and $G_i=D^i F$, where $DG(n)=\sum_{d\mid n}G(d)$. Define

$$
P_i(n)=\sum_{a=1}^n G_i(a),\qquad
T_i(n)=\sum_{b=1}^n P_i(b),\qquad
r(n)=\max\{u:u^2\le n\}.
$$

All three are readings of the existing rows. [bwn_root](BWnRoot.lean#L20) obtains the last one by count induction. The formulas here use integers for readability. Lean uses only the existing internal counts, sums, products and signed comparisons.

| Joint restriction | What Lean establishes |
| --- | --- |
| Same equation, mask, unit and prime edges | [biv_project](../bsd-inversion/BIvMatch.lean#L22) fixes the coefficient at every positive index up to row agreement. |
| Same depth | [biv_prime](../bsd-inversion/BIvMatch.lean#L43) detects the depth at any prime. [BIvJoint](../bsd-inversion/BIvJoint.lean#L24) keeps the actual double totals, span construction and list tests under a change of representative. |
| Test each adjoining over its own preceding span | [BSgBuild](../bsd-signal/BSgRank.lean#L22) updates the span **after each adjoining**. Using the initial span for an entire list loses this restriction. [bex_checks](../bsd-excursion/BExChecks.lean#L40) shows that a collection of local checks at every positive depth already follows from a single independent direction. |
| Same depth and same signed row on both sides of the proposed equality | [bsg_claim](../bsd-signal/BSgBridge.lean#L24) takes the missing equivalence as `eq j G path` in the reverse direction. It does not supply it. |

The [statement index](review.py) starts at each declaration in the [preceding kernel](../verification/bsd-collisions/summary.json), follows the names in its type and opens definitions. It finds 39 definitions and 64 theorems involving both a rank test (`BUIndependent` or `BUAdvance`) and a growth test (`BOFades` or `BOThin`). The index ignores uses confined to proofs. Eight theorem types directly mention `BUClaim` and ten directly mention `BUBSD`. In each the claim is on the left of an equivalence. Counting occurrences alone would miss a proof stated in different language. The substantive check is to trace the suppliers above and keep the changing span and signed values together.

Three conjunctions deserve particular scrutiny.

* [BKJoint](../bsd-growth/BKJoint.lean#L20) identifies an advance with `BKMore` and a pass with `BKBalance`. Its consequences for marks and cancellation run separately from those hypotheses.
* [BBLayer](../bsd-block/BBLayer.lean#L33) gives `BBGrowth` from positive independence. The condition equivalent to a pass is `BBMiddle`, which compares a signed sum over the preceding indices. [BSpTest](../bsd-spacing/BSpTest.lean#L22) supplies a marked list from independence but needs `BSpSmall` to conclude the next pass.
* [BCrFixed](../bsd-crossing/BCrFixed.lean#L22) asks for one upper bound on the starts of successful intervals of **every** length at a given magnification. An interval beginning arbitrarily late can have unbounded length without satisfying that requirement.

## What must be checked on squares?

For every chosen $i$, [bwn_square](BWnSquare.lean#L29) and [bwn_result](BWnReturn.lean#L47) give

$$
\mathrm{BOFades}(F,i)\quad\Longleftrightarrow\quad
\forall m>0\ \exists b\ \forall u\ge b,\quad m|T_i(u^2)|\le u^4.
$$

Here $u$ is positive. Each $m$ has one cutoff for **all** later squares. No independence or prior growth premise is needed for this equivalence on $F$.

1. [bwn_shift](BWnShift.lean#L53) fixes a length threshold before the starting point $z$ is known. For every longer length $L$ and every $0\le j\le L$, it gives
   $m|P_i(z+j)-P_i(z)|\le L(z+L)$.
   The proof reduces $z$ modulo a fixed product of selected primes. Every selected prime dividing the shifted index also divides the corresponding actual index. [The prime-power saving](BWnShiftSaving.lean#L19) therefore still applies. The [linear bound](../bsd-collisions/BCvPowers.lean#L45) pays for the exceptional entries.
2. [bwn_chord](BWnChord.lean#L30) adds those inequalities. In
   $T_i(z+j)=T_i(z)+jP_i(z)+E_j$
   the signed remainder satisfies $m|E_j|\le jL(z+L)$.
3. [Consecutive squares](BWnSquareCover.lean#L22) give $z=u^2$, $z+L=(u+1)^2$ and $L^2\le4(z+L)$. Eliminate the common $P_i(z)$ from the equations at $j$ and $L$ to get

$$
L T_i(z+j)=(L-j)T_i(z)+jT_i(z+L)+L E_j-j E_L.
$$

   Both endpoint totals keep their original signs. [bop_between](../bsd-opposite/BOpBetween.lean) bounds the interior using a stronger magnification on the endpoints and the two remainders. The interval length tends past the fixed threshold.

For $y^2=x^3+8$, the [finite check](test_readings.py) gives a reason to keep the order of quantifiers.

| $n$ | $T_0(n)$ | $25\lvert T_0(n)\rvert-n^2$ |
| ---: | ---: | ---: |
| 400 | −6,232 | −4,200 |
| 403 | −6,533 | 916 |
| 441 | −7,653 | −3,156 |

The two squares pass at this magnification and an interior count fails. This finite example is consistent with the eventual equivalence.

## What information about depth survives?

At each $i$ the following two statements are [equivalent](BWnReturn.lean#L26). Each has the same truth value at every other depth of the same equation.

* [First sum](BWnBase.lean#L25). For each $m>0$, eventually $m|P_i(n)|\le n r(n)$.
* [Changes in the double total](BWnFlat.lean#L22). For each $m,C>0$, eventually $m|T_i(n+j)-T_i(n)|\le n^2$ for every $0\le j\le C r(n)$.

Use $j=L=r(n)$ in the remainder estimate to [recover the first sum](BWnSlope.lean#L23) from the change in the double total. The [reverse direction](BWnFlat.lean#L30) uses $r(n)^2\le n$ to bound the linear term and the error separately.

For transfer between layers, set $q_d=\lfloor n/d\rfloor$. The [forward scan](BWnForward.lean#L21) adds $P_i(q_d)$ over spacings $d$. The [inverse scan](BWnInverse.lean#L86) separates the spacings divisible by each prime from the remaining spacings. The two branches are disjoint, and repeating a prime costs nothing. In both directions the [same bound](BWnBudget.lean#L68) suffices,

$$
\sum_{d=1}^n q_d r(q_d)\le 6n r(n).
$$

For $d\ge4a>0$ the quotient is at most a quarter of $q_a$ and its root at most half of $r(q_a)$. Group four consecutive terms and use count induction. [bwn_transfer](BWnTransfer.lean#L24) covers the finitely many early quotients by one bound times $n$ and [bwn_same](BWnTransfer.lean#L66) iterates the comparison.

If any depth $k$ passes, [bwn_thin](BWnThin.lean#L21) supplies the change estimate there, so both conditions follow at **all** depths. For each $i\le k$, [bwn_runs](BWnFlat.lean#L88) also supplies arbitrarily late $n$ such that every $t$ from $n$ through $n+C r(n)$ satisfies $m|T_i(t)|\le t^2$. The start may depend on $i,m,C$ and the lower bound requested. This does not cover every late square.

## What is missing?

The final clause of [BWnResult](BWnReturn.lean#L44) retains the original equivalence at each actual depth. At zero the empty chain already exists, so even there we need the eventual bound on $T_0(u^2)$ for every magnification. At a successor, [bu_step](../bsd-general/BUClaim.lean#L37) asks whether some chain at the preceding depth has a free extension over its own span exactly when the next layer passes. The new square test keeps this question about the **values** of the original totals. Control of their changes alone cannot select a depth.

## Verification

Run from `concise-ch2-cp2-rh`.

```sh
python3 -B bsd-windows/check_windows.py --build
python3 -B bsd-windows/check_windows.py --replay
python3 -B bsd-windows/check_windows.py --inventory
python3 -B bsd-windows/test_windows.py -v
python3 -B bsd-windows/test_readings.py -v
python3 -B bsd-windows/review.py
```

The guarded build can reuse matching objects. Replay recompiles from source under the shared guard and checks the proofs in an empty kernel. The [checker](check_windows.py) compares the input domains with the locked theorem, checks the inherited declarations, and audits which inputs each proof uses. [bwn_model](BWnModel.lean) instantiates the same theorem on the closed model. Inventory checks saved evidence. The integer examples run separately.

The [fresh replay](../verification/bsd-windows/replay.txt) rebuilt 1,419 sources. After 23 intermediate guard stops, the runner discarded those outputs and repeated the affected files under the same limit. The empty kernel accepted 10,197 declarations and rejected a deliberately corrupted copy of `bwn_return`. The [general proof](../verification/bsd-windows/summary.json) uses 6,945 declarations, including 5,558 theorems, without Lean natural numbers or the concrete model. All three locked source files matched `4fe8bb34e` byte for byte.
