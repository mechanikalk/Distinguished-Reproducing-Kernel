# Which joint restrictions count independent directions?

**The full internal [BUBSD](../bsd-general/BUClaim.lean#L20) remains open.** The [general return](BExReturn.lean#L77) uses the original binders of [polar_select](../polarization/RHPolarSelection.lean#L46). It carries the previous [signal result](../bsd-signal/BSgReturn.lean) and adds two conclusions. One identifies exactly what a conjunction of prime tests detects. The other bounds the size of an opposite signed total on the unmodified coefficient row when a later depth succeeds.

## Where did a choice enter?

[The development guide](../DATUM-DRIVEN-LEAN-DEVELOPMENT.md#look-for-what-the-constraints-force-together) asks which relationships select a reading. There are three different questions here.

**What do the tables force?** At each allowed unit, [polar_select](../polarization/RHPolarSelection.lean#L46) fixes both tables by their values. In the marked frame, evaluate the row $R=(x-1)e+yf$. The first label is $x^3$. The two transverse readings give $(1+y)^3$ and $(1-y)^3$ after taking the reciprocal of the partner. Their midpoint is $1+3y^2$. For the given $A,B$, [bb_image](../bsd-block/BBImage.lean#L57) recovers the same difference $x^3+Ax+B-y^2$ used in both tests. [bu_detect](../bsd-general/BUDetect.lean#L21) gives a genuine local-to-global identification **with the rational pair fixed before varying the prime**.

**What did we choose to measure?** The unit shift, the short equations, [line closure](../bsd-general/BULine.lean#L43), and the [square bound on two running sums](../bsd-order/BOThin.lean#L18) specify the question. The uniqueness of the tables alone does not select those questions. The universal target ranges over $A,B$ and depth. We cannot tune them separately on the two sides. Once the [mask rule](../bsd-general/BUMask.lean#L18) is specified its value is unique up to row agreement. Once $F(1)=1$ and the [prime edges](../bsd-block/BBUnique.lean#L17) are imposed, [bb_projection](../bsd-block/BBProjection.lean#L22) proves agreement of **every** such reading with the original coefficient on positive indices and equivalence of every depth test. There is no adjustable coefficient at a composite index.

**Which distinction can a comparison miss?** [CountRead](../number-theory/CountDivisorRead.lean#L17) increments two totals at a hit $t$, one by $1$ and one by $t$. Both [BUCount](../bsd-general/BUCount.lean#L17) and [BBLabel](../bsd-block/BBSection.lean#L64) use only the first output in forming the prime label. After a common list of marks, [ba_two](../bsd-tail/BAIdentify.lean#L20) proves that removing either of two fresh points gives identical counts outside finite exceptions. The second outputs agree there exactly when the two rational pairs agree. Given a nonempty independent selection and a free extension, [ba_comparison](../bsd-tail/BAJoint.lean#L21) supplies a competing fresh point *inside* the old span. Both removals fit the [same reading](../bsd-tail/BAShared.lean#L22). This distinguishes two witnesses on **one curve**. It leaves open whether the growth of the full sequence determines the existence of an independent selection.

The direct comparison left by the [one-step theorem](../bsd-general/BUClaim.lean#L30) uses no extra mask, list of marks or threshold. First prove the bound on $F$ itself. Then for each actual $G=D^i F$, prove that $DG$ satisfies the bound exactly when a length-$i$ chain admits a free extension over **its own** span. The auxiliary tests below diagnose what can happen if this last restriction is dropped. They are a selected subset of consequences and do not replace either obligation.

## Audit of the conjunction

Fix a nonsingular equation, its mask $h$, its coefficient $F$ and the actual layer $G=D^i F$. A pass $D$ sends $G(n)$ to $\sum_{d\mid n} G(d)$. The statements below refer to that one choice of data throughout.

| Question | Lean result | What it establishes |
|---|---|---|
| Can two different depths give the same double totals? | [BUReading](../bsd-general/BUReading.lean#L27) | Equality at every index forces equality of the depths. |
| What does a signed list that fits $G$ measure? | [bsg_fit](../bsd-signal/BSgFit.lean#L92) | For a list of distinct signed pairs, its size equals $i$. |
| Which lists test independence? | [BSgBuild and BSgRealize](../bsd-signal/BSgRank.lean#L22) | The current family changes after **each** step. An ordered construction with a fitted list is equivalent to independence at depth $i$. |
| What do simultaneous numerical checks at every positive depth measure? | [bex_checks](BExChecks.lean#L40) | Their conjunction is equivalent to the existence of the **first** independent direction. |
| Does a successful depth force cancellations in earlier rows? | [bex_later](BExBack.lean#L76), [bex_follow](BExForce.lean#L65) | It forces arbitrarily late one-sided comparisons and quantitative excursions opposite to a weighted prefix. |
| What would prove the full equality? | [bsg_claim](../bsd-signal/BSgBridge.lean#L24) | The two observations on $G$ must agree for every layer. The proof uses that agreement as an input in the reverse direction. |

### Keep the original coefficient throughout

The comparison of two removals above can be made on the original $G$, even though [BAShared](../bsd-tail/BAShared.lean#L22) also computes a reading with extra omissions. Here is a deduction from the existing lemmas.

1. Start with an actual selection of length $j>0$ spanning $C$ and a free extension $P$. [ba_alternative](../bsd-tail/BAAlternative.lean#L44) gives a fresh point $Z$ in $C$. Extend the **same** list by $P$ or $Z$. [bsg_marks](../bsd-signal/BSgLists.lean#L87) and [bex_list](BExRoot.lean#L35) give two lists of $j+1$ signed pairs.
2. Fix any actual $G=D^{j+1}F$ with the original mask. Apply [bsg_fit](../bsd-signal/BSgFit.lean#L92) to each list. Both corrected totals pass. Join the two prime tests with [ba_two](../bsd-tail/BAIdentify.lean#L20) using [bv_join](../bsd-removal/BVOutside.lean#L32). The counts agree and the index sums differ on those same primes. The exception only restricts where to compare the outputs. It never changes $F$ or $G$.
3. At that very layer, [bsg_meet](../bsd-signal/BSgMeet.lean#L33) accepts $P$ over $C$ and rejects $Z$ over $C$. It makes the same distinction at **every** positive layer. In [BSgRealize](../bsd-signal/BSgRank.lean#L29), [bsg_build](../bsd-signal/BSgRank.lean#L34) checks the ordered selection independently of the positive depth, while the final fit checks its length. Neither result supplies the square bound.

The rank question asks whether **some** ordered selection exists. It never requires the growth test to tell which of two proposed witnesses is free. Requiring that stronger identification would add a task to BSD.

### One free adjoining supplies the tests together

At one fixed reachable threshold $t=2^{s+1}$, [BExChecks](BExChecks.lean#L22) requires the following for **every** positive depth $i$ and **every** reading of its layer $G$.

* There is a fitted list $V$ of $i$ distinct abscissas contained in a list $H$ of $2^i-1$ distinct signed pairs, with the prescribed pole threshold. A second list of the same size is disjoint from $H$.
* Outside a single finite prime omission for the chosen data, the fit at the prime, all single-insertion comparisons, both stopped-grid calculations, and [the joint signed tests](BExJoint.lean#L23) hold together. The same prime serves all of them. The fit uses $G$ at $i$. The insertion comparison uses the full layer at $2^i$, and the two stopped grids use stacks of proper passes at $i$.
* On every fixed active slice, [BCnSample](../bsd-center/BCnSample.lean#L37) identifies the growth question at $i$ with its mesh test. The conditional growth clauses retain their premises.

For the forward proof, [bex_control](BExControl.lean#L42) gives more information on the actual witnesses. Starting with one free adjoining over $C$, choose a mark $z$ inside it. The [nested construction](../bsd-intersections/BInNested.lean#L19) uses the chord doublings and fits every corner inside $C[z]$. Every corner passes the extension test over $C$. The [outer mark belongs to $V$](BExRoot.lean#L21), and at length at least two another abscissa belongs to $V$. Choosing $z$ first leaves **no** corner fresh over $C[z]$. Thus even testing every corner against the same original family misses a restriction of the ordered construction. This argument makes no assertion about every other ordering or the rank of the equation.

For the reverse proof, take just the layer at $2h+1$. Its list of distinct abscissas supplies the first independent direction by [bpo_first](../bsd-poles/BPoFirst.lean#L30). This step uses the actual rational positions in the list.

When a genuine ordered selection is available, [bex_cube](BExCube.lean#L38) keeps its actual corners. The difference in the two constructions is visible in the family argument of [BCuCorners](../bsd-cube/BCuDouble.lean#L43), which changes to the span after each adjoining.

## What the original totals must do

Write

$$
 M_G(n)=\sum_{d=1}^n(n+1-d)G(d), \qquad
 S_r=\sum_{d=1}^r\frac{M_G(d)}{d(d+1)(d+2)}.
$$

The formulas use ordinary integers and fractions for readability. Lean uses the original count rows and a common clearing $L$ with [cleared mass](../bsd-center/BCnMass.lean) $v=LS_r$. [bex_mass_low](BExMass.lean#L54) transports a signed inequality across different clearings.

Suppose **any** positive number of further passes on $G$ succeeds. Choose a signed integer $j$ with $jS_r\le -4$. For every $k\ge 1$ and $c\ge 0$ with $k^k c\le r$, [the forced hit](BExFind.lean#L21) gives some $n>r$ such that

$$
 j M_G(n)>0,\qquad (j M_G(n))^k > c\,n^{2k-1}.
$$

For instance $k=1$ allows $c=r$. The cutoff, prefix and endpoint all belong to the same original row. [bex_sign](BExSign.lean#L47) shows that a nonzero prefix admits such a $j$, with either $|j|=1$ or $4\le |jS_r|\le 8$. The endpoint may depend on $j,k,c$.

1. [bex_force](BExForce.lean#L25) only needs one sufficiently late comparison $jM_{DG}(N)\ge -N^2$. Cut the double totals after $r$. Two steps later the reciprocal prefix of the cut row is twice the mass. [The head estimate](BExCut.lean#L23) makes its signed contribution after one pass strictly less than $-2N^2$. The complementary tail must exceed $N^2$. [The spacing scan](BExScan.lean#L80) recovers the stated power excess from this tail. It vanishes through $r$ and agrees with $G$ in double totals thereafter.
2. [bex_seek](BExSeek.lean#L24) searches past any bound for a comparison $jM_G(n)\ge -n^2$. If it misses, each later term through the search endpoint contributes at most zero to the harmonic sum plus $6jS_r$, since $(n+1)(n+2)\le 6n^2$. The harmonic sum eventually exceeds the early cost plus 24, so the search instead produces $jS_r\le -4$.
3. [bex_back](BExBack.lean#L23) combines these alternatives. Arbitrarily late one-sided comparisons descend one pass. In the second case the forced hit is even strictly positive. [bex_descend](BExBack.lean#L65) iterates this argument. A successful later layer supplies the initial comparisons.

### How a prime chooses the cut

Write $N$ for the projective count, $u$ and $v$ for the projective tallies left after deleting $V$ and $H$, and $c=u-1$ for the first residual affine count. [bex_cell](BExCell.lean#L30) puts the identities

$$u+i=v+(2^i-1)=N,\qquad c+G(p)=p$$

on one grid outside finite omissions. If $c\ne p$ the first active power is $d=p$. If $c=p$ it is $d=p^2$, with a negative coefficient. The finite omissions matter, including the small primes excluded by [bsl_first](../bsd-slices/BSlFirst.lean).

[bex_window](BExWindow.lean#L38) applies three successive prefix differences. A nonzero $G(d)$ forces some $S_r\ne0$ with $r\le d\le r+3$. The position of this cut and the choice of sign precede the growth test. The later hit is strictly beyond $r$, which need not place it beyond $d$.

For the two additional slices, use a separate cutoff $R$ and a mask divisible by $d>R$ and all positive indices through $R$. Let $X$ be the $d$ slice and $U$ the unit slice. Under the same later success, [bex_gap](BExRoom.lean#L52) gives for every signed $a$ some $n>R$ with

$$
 v=a M_X(n)-M_U(n)>0,\qquad v^k>c\, n^{2k-1}
$$

whenever $R\ge k^k 8^k(c+1)$. [bex_room](BExRoom.lean#L29) supplies this threshold before the equation and the prime. [bex_power](BExPower.lean#L27) removes the contribution of the unit. The additional mask can vary with $R$.

## Finite comparison

At $p=7$ both equations below have 11 affine cells. Remove the indicated point and use $G=DF$. Both give $c=10$, $G(7)=-3$ and $S_4=19/40$. Taking $j=-9$, the first index past 4 satisfying both $j M_G(n)>4n$ and $(jM_G(n))^2>n^3$ differs.

| Equation | Mark | First index | Double total |
|---|---|---:|---:|
| $y^2=x^3+8$ | $(1,3)$ | 61 | −65 |
| $y^2=x^3-x+1$ | $(0,1)$ | 44 | −47 |

[The finite checks](test_examples.py) also exercise $p=5$ on the first equation at depth zero, where $G(5)=0$ and $G(25)=-5$. They supply no data to the proof and make no inference about infinite growth.

## Remaining implication

In the [replayed proof](../verification/bsd-excursion/kernel.json.gz), nine theorem statements refer directly to `BUBSD`. Each is an equivalence. They use [one step](../bsd-general/BUGeneral.lean#L52), [affine counts](../bsd-affine/BLCompare.lean#L70), [finite omissions](../bsd-omission/BECompare.lean#L71), [marked cells](../bsd-removal/BVRemoval.lean#L54), [growth](../bsd-growth/BKJoint.lean#L58), [stopped multiplicities](../bsd-saturation/BSzLaw.lean#L63), [adjacent layers](../bsd-moments/BMoBridge.lean#L97), [consecutive successes](../bsd-recovery/BRvBridge.lean#L78) or [signed tests](../bsd-signal/BSgBridge.lean#L44). Taking the conjunction of those equivalences shows that all nine answers agree. To deduce the affirmative answer requires a proof of at least one of them. The search for direct references alone cannot exclude a proof by combining other results.

For the same $G$, [the return](BExReturn.lean#L43) proves the two identifications

$$
 \mathrm{BUIndependent}(i)\ \longleftrightarrow\ \mathrm{BSgRealize}(G),
 \qquad
 \mathrm{BOFades}(F,i)\ \longleftrightarrow\ \mathrm{BOThin}(G).
$$

The step still needed is $\mathrm{BSgRealize}(G)\leftrightarrow\mathrm{BOThin}(G)$. The descent above provides a separate arbitrarily late endpoint for each signed lower comparison. [BOThin](../bsd-order/BOThin.lean#L20) requires both signs at **every** sufficiently late endpoint for each magnification. Even at depth zero the empty chain is available, while the raw growth bound remains to be proved. The [joint average and stable tail](../bsd-recovery/BRvRead.lean#L22) identify two consecutive successful depths when both conditions are established. The prime tests do not supply those conditions in the proofs reviewed here.

## Reproduction

Run from the compact-dual root. The checkout's shared guard serializes Lean jobs and monitors the 9,536 MiB limit.

    python3 -B bsd-excursion/check_excursion.py --build
    python3 -B bsd-excursion/check_excursion.py --replay
    python3 -B bsd-excursion/check_excursion.py --inventory
    python3 -B bsd-excursion/test_excursion.py -v
    python3 -B bsd-excursion/test_examples.py -v

The replay rebuilds the closure from source and checks the proofs in an empty kernel. The inventory checks the recorded data and source fingerprints. The audit tests alter copies of the records to check that extra premises, missing components and circular dependencies are rejected.

The [fresh run](../verification/bsd-excursion/replay.txt#L5274) compiled 1,269 sources. The guard discarded seven interrupted writes and successfully repeated them. All 51 new theorems and 13 definitions reported no axioms. The empty kernel checked all three input domains against `polar_select`, replayed 9,869 declarations including the closed model and rejected a deliberately corrupted proof of `bex_return`. The [inventory](../verification/bsd-excursion/summary.json) records 7,723 theorem statements, including 5,282 in the general proof without Lean natural numbers.

The saved inventory matched the fresh replay. The eight [audit tests](test_excursion.py), six [finite checks](test_examples.py), 526 earlier BSD tests and 141 datum and thermodynamics tests passed. An earlier incremental build needed a retry when the process monitor timed out.
