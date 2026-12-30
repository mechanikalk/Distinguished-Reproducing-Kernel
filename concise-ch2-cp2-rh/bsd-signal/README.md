# Which marked intersections can the signed totals detect?

**The general internal BSD equality remains open.** [bsg_return](BSgReturn.lean#L78) starts with the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). It retains [the previous result](../bsd-recovery/BRvReturn.lean) and the unchanged [BUBSD](../bsd-general/BUClaim.lean#L20).

There are two different measurements on one layer $G=D^j F$ of the original masked coefficient $F$. Here $DG(m)=\sum_{d\mid m}G(d)$. In the notation below the signed rows are written as integers.

* [bsg_rank](BSgRank.lean#L55) proves that the independent choices at depth $j$ are detected by testing how the **same** reciprocal total responds to different markings of the prime grids. The test also uses the actual rational points and their line closures. Its definition takes no rank or layer index.
* [bsg_slices](BSgSlices.lean#L19) proves that success at **any one** later depth forces a strict reversal between two double totals for every signed multiplier. The earlier depth need not be assumed successful.

[The remaining comparison](BSgBridge.lean#L41) asks whether the first test succeeds exactly when the original double totals of $G$ are small on the square scale. A strict reversal is a necessary consequence of a later success. It does not give this bound.

## What the residue measures

Mark a finite set $H$ of $s$ distinct signed rational pairs on the equation. At a retained prime $p$ write $N_p$ for the projective count and $c$ for the number of unmarked affine cells. [The deletion proof](../bsd-cube/BCuLoss.lean) gives $c+1+s=N_p$ outside one finite set of primes depending on $H$. The original prime rule gives $N_p+G(p)=1+p+j$. Thus

$$c+G(p)=p+j-s.$$

Use a positive clearing $l=pm$ divisible by the indices through $p$, with $p\nmid m$. Form the double total

$$A_p(G;l)=\sum_{d=1}^p (p+1-d)\frac{l}{d}G(d).$$

At every earlier index $p$ divides the cleared contribution. The final contribution is $mG(p)$. [bsg_residue](BSgResidue.lean#L32) and [bsg_balance](BSgFit.lean#L20) therefore give, for a signed whole row $u$,

$$A_p(G;l)+mc=pu+m(j-s).$$

[BSgAt](BSgResidue.lean#L21) tests divisibility of the left side by $p$ for every admissible reading. [bsg_gap](BSgFit.lean#L40) constructs an actual clearing and double total for the converse. [BSgFit](BSgResidue.lean#L27) requires success outside a single finite omission. Since a fixed nonzero $j-s$ cannot be divisible by all those primes, [bsg_fit](BSgFit.lean#L92) gives

$$\mathrm{BSgFit}(H,G)\quad\Longleftrightarrow\quad s=j.$$

The number $s$ counts the distinct signed pairs, including opposite signs when the two ordinates differ. The contribution depends on the number of surviving marks, even if the marks were produced by just one free adjoining.

## Why intersections matter

Take the $k=2^i-1$ affine corners of an actual independent selection of length $i$. Let $C$ be a closed family and let $x$ be any one free choice over it. Write $C[x]$ for its [line closure](../bsd-general/BUSpan.lean). Choose a dyadic threshold $t=2^{s+1}$ for the reduced denominators.

[One adjoining](BSgMany.lean#L29) supplies as many distinct signed marks as desired inside $C[x]$ and outside $C$ at this threshold. There is a free subspan of $C[x]$ containing none of the marks. It is proper when at least one mark was chosen. [bsg_avoid](BSgMany.lean#L54) uses that smaller span to avoid any previously specified finite list. If a trial list contains the last forbidden point, all the marks in a second trial made below the first list necessarily miss it. Only the shorter avoidance is needed there.

[The joint cube theorem](BSgCube.lean#L37) takes an alternative list $F'$ of length $k$ there, avoiding the corner set $H$. Outside a common finite omission the following hold together.

1. The two sets mark **disjoint** cells, yet their remaining counts agree. At each such prime, their unmodified corrected tests agree for every layer.
2. For both sets the [jump in the remaining proper-divisor total](../bsd-saturation/BSzGrid.lean) at $p2^i$ is $a_p+i^2$, where $a_p=F(p)$. The proper scan omits the input at its own index. Its depth $i$ and the number of affine corners $k$ play different roles.
3. At divisor depth $k+1$, choose **any** point of $H$ after the prime is fixed. Adding it to $H$ leaves $k$ marks. Adding it to $F'$ gives $k+1$. [bsg_compare](BSgProbe.lean#L68) proves that the corrected test fails in the first case and passes in the second. The empty cube has no point to insert.
4. For a prescribed cutoff and divisor layer $i$, the same primes support the later-pass comparison below.

One can read off the choice of slice directly from these identities. Let $x_p$ be the common jump. Since $c+2^i=N_p$,

$ (D^i F)(p)=p+i-k-c=x_p-i(i-1). $

Thus [the first active index](../bsd-slices/BSlFirst.lean) is $p^2$ exactly when $x_p=i(i-1)$, equivalently $c=p+i-k$. Otherwise it is $p$. This calculation combines the two grid formulas. It is written here as a consequence, without a separate Lean declaration.

The common omission can depend on the two lists, the readings and the cutoff. This is no uniform bound for an infinite family of points.

### Example on the prime cubic

On $y^2=x^3+8$, successive tangent contacts from $(1,3)$ give

$$P=(-7/4,13/8),\qquad Q=(31073/2704,5491823/140608).$$

At $p=17$ they reduce to $(11,8)$ and $(14,7)$. There are 17 affine cells. Take $G=D^2F$ and $m=\operatorname{lcm}(1,\ldots,16)=720720$. The cleared double total is $973191258$. The [finite check](test_examples.py) gives

| Marks | Remaining affine cells | $(A_{17}+mc)\bmod 17$ |
| --- | ---: | ---: |
| $P$ | 16 | 5 |
| $Q$ | 16 | 5 |
| $P$ followed by $P$ | 16 | 5 |
| $Q$ followed by $P$ | 15 | 0 |

At $p=5$ the two points reduce to the same cell $(2,1)$. This is why the exceptional primes must be allowed. Clearing by an extra factor of $p$ would make every residue zero.

## Recovering an independent selection with one fixed layer

The local correction alone detects length. The following tests retain **which insertion** changed the count.

1. [BSgFresh](BSgFresh.lean#L22) asks, for each old signed point, for a fitted list inside $C$ containing that point which loses its fit upon insertion of the candidate. For $j>0$ each nonempty predecessor from a chain can supply $j$ marks by the smaller-span argument. One can [include the prescribed point](BSgLists.lean) while keeping the length. If the candidate is already in $C$, choosing that very point contradicts loss of fit. If it is outside, a fitted list acquires one more mark. The test on the empty predecessor is vacuous.
2. [BSgMeet](BSgMeet.lean#L22) tests the candidate and each fresh challenger $y$ in $C[x]$. Inside $C[y]$ it asks for two points $u,z$ at the same threshold. The first is fresh over $C$, the second over $C[u]$. If $y$ could be recovered inside $C[u]$, then $z$ would also be there. In the other direction [the intermediate-span calculation](../bsd-moments/BMoMeet.lean) supplies both points. This proves the original freedom test at each step.
3. [BSgBuild](BSgRank.lean#L22) starts empty and adds the same signed candidate to the marks whose abscissa was used to extend the span. [bsg_build](BSgRank.lean#L34) identifies these selections with actual independent picks of arbitrary length at every positive fixed layer. [BSgRealize](BSgRank.lean#L29) requires the final marks to fit that layer, fixing the length to $j$. At depth zero the empty selection suffices on both sides.

In particular, one could test the successive choices with a single positive reference layer, for example $DF$, and apply the final fit at the target layer. This is a consequence of [bsg_build](BSgRank.lean#L34), whose right hand side is independent of the positive reference layer, and [bsg_fit](BSgFit.lean#L92), which checks the final length. In the actual [rank theorem](BSgRank.lean#L55) both use the target layer.

No count of steps, independent-selection predicate or growth test occurs in the definition of $\mathrm{BSgRealize}$. The construction still tests rational line closure, so the result does not recover the span from a sequence of unmarked totals alone.

[The prime-cubic instance](BSgSeed.lean#L34) exhibits the difference. The contact point supplied by [BInSeed](../bsd-intersections/BInSeed.lean), with $4(z+2)=1$, yields a successful independent selection at depth one. Its span also contains fitted lists **at every depth**, at every chosen threshold. None of their marks passes the fresh-point test over that span. This says nothing about the existence of other free directions outside it.

## What a later successful pass forces

For a signed row $V$ write $M_V(N)=\sum_{b=1}^N (N+1-b)V(b)$. Fix $G=D^i F$, an active index $d>1$ with $G(d)\ne 0$ and a positive multiple $t$ of $d$. Let $U$ keep $G(b)$ at indices $b$ prime to $t$, and $R$ keep $G(db)$ at those $db$ with $b$ prime to $t$. All other entries are zero.

Suppose a depth $i+j$ succeeds, with $j>0$. Both [slices](../bsd-slices/BSlActive.lean) pass the same $j$ additional scans. For any signed whole multiplier $a$, [bsg_lower](BSgLater.lean) proves that $U-aR$ passes those scans and has initial value one. [Sign descent](BSgLater.lean) forces a negative double total of this difference. Hence

$$\forall a\in\mathbb Z\quad\exists N>0\quad M_U(N)<aM_R(N).$$

[The aligned dyadic difference](BSgSlices.lean#L39) has the same property at layer $i\ge2$ against its odd slice. Its coefficient at $tb$ for odd $b$ is $(D^{i-1}F)(t)G(b)$, with $t=2^{s+1}$. This comparison includes $t=4$ even though the pole families at 2 and 4 agree.

For any cutoff $r$, [bsg_moving](BSgSlices.lean#L77) chooses, outside finitely many primes, the first active $d=p$ or $p^2$ above $r$ and a common mask divisible by $d$ and the positive counts through $r$. Through that cutoff $R$ contributes zero and $U$ has only its unit. Every strict comparison is therefore later than $r$. The mask is fixed before the later depth and multiplier, but can depend on the cutoff and prime. This does not prove infinitely many reversals for one fixed mask.

For example, take $G=DF$ on the prime cubic, $r=9$, $p=d=17$, $t=42840$. The first visible comparisons in [the finite scans](test_examples.py) are

| $a$ | $N$ | $M_U(N)$ | $M_R(N)$ |
| ---: | ---: | ---: | ---: |
| $-3$ | 31 | $-49$ | 15 |
| $-1$ | 23 | $-9$ | 7 |
| 0 | 22 | $-4$ | 6 |
| 1 | 21 | 2 | 5 |
| 3 | 20 | 8 | 4 |

These examples verify the arithmetic at finite endpoints. They do not establish a growth test.

## What is still open

For any fixed threshold, [bsg_bridge](BSgBridge.lean#L41) proves that the original universal equality is equivalent to the following assertion for every nonsingular equation and every layer $G$ of its original coefficient.

$$\mathrm{BSgRealize}(G)\quad\Longleftrightarrow\quad M_G(N)=o(N^2).$$

In the forward direction, cancellation modulo $p$ of the **corrected** cleared reciprocal totals must be connected to a bound on the **uncorrected** double totals at every sufficiently late endpoint. In the reverse direction one must obtain actual points passing all the extension tests from that bound. At depth zero the empty selection already exists, so the missing direction there is the initial growth estimate. Neither general implication is assumed in the rank calculation.

## Verification

From the parent directory run

~~~sh
python3 -B bsd-signal/check_signal.py --build
python3 -B bsd-signal/check_signal.py --replay
python3 -B bsd-signal/check_signal.py --inventory
python3 -B bsd-signal/test_signal.py -v
python3 -B bsd-signal/test_examples.py -v
~~~

The [checker](check_signal.py) uses the existing single-worker guard with the 9,536 MiB cap. Replay compiles the source closure afresh and checks the recovered declarations in an empty kernel. The inventory command checks the saved evidence. The [evidence tests](test_signal.py) challenge the original binders, the statements, the separate measurements and the inherited proofs. The [finite tests](test_examples.py) provide no data to Lean. The [closed model](BSgModel.lean) instantiates the general result through the existing concrete tower. It witnesses the input and does not supply an analytic bound.

The [fresh replay](../verification/bsd-signal/replay.txt#L5197) compiled 1,240 sources including 17 new modules. The guard discarded 14 object writes across 13 modules and successfully repeated them. All 43 new theorems and 13 definitions reported no axioms. The kernel matched all three binder domains with `polar_select`, replayed 9,806 declarations including the closed model, checked 7,674 theorem statements and rejected a corrupted proof of `bsg_return`. Directions, views and selection matched the locked ref `4fe8bb34e` byte for byte.

The [inventory](../verification/bsd-signal/summary.json) records 6,554 declarations and 5,233 theorems in the general proof without Lean natural numbers or the field model. The inherited foundation retains 82 host declarations, 14 project primitives and 13 generated recursors. Lean supplies the types, propositions, binders, predicate quantification, reduction and kernel checking. Replacing those dependencies remains open. The audit compares inherited declarations and proof records with the [previous inventory](../verification/bsd-recovery/summary.json), checking its two superseded wrappers separately. The proof uses `brv_result` directly.

All 667 tests passed, comprising 508 earlier BSD tests across 46 suites, 7 datum checks, 134 thermodynamics checks, 8 new evidence tests and 10 new finite arithmetic tests.
