# What two consecutive growth tests force on the prime cube

**The general internal rank equality is open.** The [new theorem](BRvReturn.lean) uses the original input of [polar_select](../polarization/RHPolarSelection.lean#L46) and the [same coefficient and rank definitions](../bsd-general/BUClaim.lean). It includes the [earlier intersection and multiplicity theorem](../bsd-moments/BMoReturn.lean). Below, integer notation describes the signed rows in those proofs.

## A necessary comparison between slices

Let $F$ be the masked coefficient of a nonsingular short integral equation. Write $G=D^i F$, where $DG(n)=\sum_{j\mid n}G(j)$, and write

$$M_G(N)=\sum_{j=1}^N (N+1-j)G(j).$$

A successful depth $i$ means $M_G(N)=o(N^2)$. Suppose depths $i$ and $i+1$ both succeed. Choose any $d>1$ with $G(d)\ne 0$ and any positive multiple $t$ of $d$. At that same mask take two [slices](../bsd-slices/BSlSlice.lean).

* $U$ retains the entries of $G$ whose indices avoid every prime of $t$.
* $R$ retains the entries of $G$ at $db$ where $b$ avoids every prime of $t$.

All other entries are zero. At 1 the totals are $M_U(1)=1$ and $M_R(1)=0$. Nevertheless, [brv_slices](BRvSlices.lean) proves

$$\forall a\in\mathbb Z\quad \exists N>0\quad M_U(N)<aM_R(N).$$

For $a=1$ the order of the totals must reverse. For $a=0$ $M_U$ must become negative. The endpoint can depend on $a$. The theorem gives no lower bound on how often the order reverses.

There is a second application to the [difference of adjacent dyadic slices](../bsd-moments/BMoRead.lean). For $i\ge2$, set $H=D^{i-1} F$, $t=2d$ and $d=2^s$. Take $U$ to be the odd part of $G$ and take $R=\Delta_d G$, the $t$-slice minus the $d$-slice stretched by two. Its value at $tb$ for odd $b$ is $H(t)G(b)$, and it is zero elsewhere. [brv_difference](BRvSlices.lean) gives the same strict comparison for this difference, including at $d=2,t=4$ where [the rational point families coincide](../bsd-moments/BMoSame.lean). The multiplier $H(t)$ counts contributions to the divisor scan. Identifying it with the number of independent choices would require a further argument.

For example, the [finite checks](test_examples.py) evaluate $y^2=x^3-7x+10$, $G=D^2F$, $d=2,t=4$. For each $a$ the table gives the first strict comparison with $R=\Delta_2 G$.

| $a$ | $N$ | $M_U(N)$ | $M_R(N)$ | $aM_R(N)$ |
|---:|---:|---:|---:|---:|
| $-3$ | 28 | $-116$ | 38 | $-114$ |
| $-1$ | 20 | $-40$ | 33 | $-33$ |
| 0 | 15 | $-2$ | 20 | 0 |
| 1 | 12 | 8 | 11 | 11 |
| 3 | 7 | 8 | 4 | 12 |

These are finite witnesses for five multipliers. They do not establish success at either depth.

## Why a strict comparison has to occur

For a signed row put

$$
 S_N(G)=\sum_{j=1}^N\frac{M_G(j)}{j(j+1)(j+2)},\qquad
 A_N(G)=\sum_{j=1}^N\sum_{b=1}^j\frac{G(b)}b .
$$

The recovered arithmetic uses a common positive clearing count, which may vary with $N$. The [earlier necessary condition](../bsd-center/BCnAdjacent.lean) gives $S_N(G)\to0$ when two adjacent tests pass.

Suppose $M_V(j)\le M_W(j)$ for $1\le j\le N$ with unequal values at $d\le N$. The [coupled scans](BRvCompare.lean) give

$$d(d+1)(d+2)\,[S_N(W)-S_N(V)]\ge1.$$

This lower bound is sharp. Adding $1,-2,1$ to three consecutive entries beginning at $d$ raises just the double total at $d$ by one. All earlier and later double totals are unchanged. The weighted difference persists at every $N\ge d$.

If both weighted sums vanish, test them at magnification $3d(d+1)(d+2)$. Choose a common late endpoint beyond $d$. The two bounds together contradict the displayed inequality. [Finite search](BRvCross.lean) now supplies a specific index with the reverse strict comparison. In particular, [brv_ordered](BRvReverse.lean) proves that globally ordered double totals and two vanishing weighted sums force equality of the original rows at every positive index. The individual coefficient differences may have mixed signs.

[Scaling](BRvScale.lean) preserves success at both depths for any signed multiple, with a separate proof at zero. Reflection of success requires a nonzero multiplier. The [active slice identities](../bsd-slices/BSlActive.lean) and the aligned difference identity transport both tests back to $F$ at the same depths. Applying the comparison to $aR$ and $U$ at index 1 proves the claimed reversal.

## When the remaining terms outweigh the stopped paths

The [proper divisor scan](../bsd-intersections/BInPass.lean) $T$ omits the input at its own index. The first unit of $M_{T^i F}$ occurs at $2^i$. Let $W_i=T^i\mathbf 1$ and let $J_i$ retain $W_i$ where $T W_i$ is zero. This [stopped contribution](../bsd-saturation/README.md) is nonnegative and agrees there with $T^i F$.

Suppose **all** original growth tests through depth $i+1$ succeed. Then [brv_proper](BRvProper.lean) proves that at some $N>2^i$,

$$
M_{J_i}(N) + M_{T^i F-J_i}(N) = M_{T^i F}(N) < 0.
$$

The earlier-depth hypotheses let the [proper scan identity](../bsd-intersections/BInFade.lean) transfer the two consecutive successes to $T^i F$. Apply the weighted comparison to this row and its zero multiple at $2^i$. The split into the two terms uses the original stopped paths at that very endpoint.

For $y^2=x^3-7x+10$ and $i=1$, the first negative double total occurs at $N=32$. The stopped paths give $203$, the remainder gives $-208$, and the total is $-5$. At $N=2$ it was $1$. As above, these finite equalities alone establish no growth test.

## Recovering a divisor pass

The [reciprocal identity](../bsd-center/BCnMean.lean) gives

$$A_N(G)=2(N+1)S_N(G)+\frac{M_G(N)}{N+2}.$$

[brv_mean](BRvMean.lean) proves the equivalence

$$A_N(G)=o(N)\quad\Longleftrightarrow\quad M_G(N)=o(N^2)\ \text{and}\ S_N(G)\to0.$$

To recover the next test, [cut the double totals](BRvCut.lean) after $r$. Two successive differences construct an input $H_r$ whose double total agrees with $M_G$ through $r$ and is then zero. The [complementary row](BRvPair.lean) $R_r$ has zero total through $r$ and the original total afterwards. The two totals still add after applying $D$. This construction keeps the two boundary entries required by the double scan.

The [reciprocal prefix](BRvPrefix.lean) of $H_r$ at every $d\ge r+2$ equals $2S_r(G)$. If $S_r(G)\to0$, [brv_front](BRvBound.lean) proves that for each positive magnification $m$, all sufficiently late cuts give $m|M_{DH_r}(N)|\le N^2$ for all sufficiently large $N$. The proof tests the weighted sum at $4m$ and uses the original spacing identity on the finitely many earlier prefixes.

[BRvStable](BRvStable.lean) asks for the same eventual test on the complementary row. Its quantifiers are

$$
\forall m>0\ \exists b\ \forall r\ge b\ \exists c\ \forall N\ge c,\ N>0
\quad m|M_{DR_r}(N)|\le N^2 .
$$

Here $c$ may depend on the cut and its row. Recombining the two parts at twice the required magnification gives the [exact joint criterion](BRvRead.lean)

$$
\big(M_G=o(N^2)\ \text{and}\ M_{DG}=o(N^2)\big)
\quad\Longleftrightarrow\quad
\big(A_N(G)=o(N)\ \text{and}\ \mathrm{BRvStable}(G)\big).
$$

It applies to the original layer, any active slice, and the aligned difference in its stated range.

## A sufficient bound for the remaining tail

[BRvUniform](BRvUniform.lean) tests **every endpoint** after choosing a sufficiently late cut. For $r<N<2(r+1)$, the proper divisor contribution of $R_r$ is zero, so [brv_first](BRvFirst.lean) gives $M_{DR_r}(N)=M_G(N)$. Taking $r=N-1$ proves that uniformity itself gives the current growth test.

A [single bound](BRvPower.lean) $|M_G(i)|^k\le c\,i^{2k-1}$ at all sufficiently large $i$, for some fixed $k\ge1$ and $c\ge0$, implies uniformity. With magnification $m$ take $C=m^k c$. Once $r$ is beyond the starting index, a spacing $a$ with $ar>N$ [contributes zero](BRvSilent.lean). The [sum over retained spacings](BRvScan.lean) uses at most $q$ spacings with $rq\le N$. Its bound raised to the power $k$ is at most $q k^k C N^{2k-1}$. For $r\ge k^k C$ this is at most $N^{2k}$. The proof applies to both signs. Thus under the stated power saving, the next growth test is equivalent to $S_N(G)\to0$ alone. No universal power saving is assumed in the comparison with BSD.

## What remains to prove

[brv_bridge](BRvBridge.lean) preserves every equation, its original mask and all depths. Fix any positive dyadic threshold $t>1$. At depth $i$ let $U$ be the odd slice of $G=D^i F$. The original [BUBSD](../bsd-general/BUClaim.lean) is equivalent to all three assertions below for every nonsingular input.

1. $M_F(N)=o(N^2)$.
2. Whenever $M_{DU}(N)=o(N^2)$, also $M_U(N)=o(N^2)$.
3. There exist an $i$-step chain with predecessor $C$ and a live $x$ passing the [intermediate intersection test at $t$](../bsd-moments/BMoMeet.lean) over $C$ exactly when $A_N(U)=o(N)$ and the cut tails satisfy BRvStable.

In particular the forward implication of item 3 still needs a proof that an actual extension forces cancellation. The reverse implication must extract an extension of a chain from cancellation. Matching the threshold or counting occupied powers alone does not supply either implication.

## Verification

Run from the parent directory.

~~~sh
python3 -B bsd-recovery/check_recovery.py --build
python3 -B bsd-recovery/check_recovery.py --replay
python3 -B bsd-recovery/check_recovery.py --inventory
python3 -B bsd-recovery/test_recovery.py -v
python3 -B bsd-recovery/test_examples.py -v
~~~

The [checker](check_recovery.py) pins the [preceding proof](../bsd-moments/BMoReturn.lean) and uses the shared datum and foundation checks. The [closed model](BRvModel.lean) instantiates the same general theorem using the concrete tower of `polar_closed`. It establishes nonvacuity of the datum. It leaves the two growth hypotheses on each individual equation conditional. The [evidence tests](test_recovery.py) challenge its binder domains, dependencies, conclusions and inherited proof records. The finite examples supply no inputs to Lean.

The [fresh replay](../verification/bsd-recovery/replay.txt#L5080) compiled 1,223 sources including 24 new modules. The guard discarded and repeated the object writes for `BGrAlternateSign` and `BPoTangentClear`. All 50 new theorems and 11 definitions reported no axioms. The kernel matched the three input domains with `polar_select`, replayed 9,751 declarations including the closed model, checked 7,633 theorem statements and rejected a corrupted proof of `brv_return`. Directions, views and selection matched the files at `4fe8bb34e` byte for byte.

The [inventory](../verification/bsd-recovery/summary.json) records 6,499 declarations and 5,192 theorems in the general proof without Lean natural numbers or the field model. The foundation retains 82 host declarations, 14 project primitives and 13 generated recursors. Lean still provides types, propositions, binding, predicate quantification, reduction and kernel checking. Replacing those dependencies remains open.

All 649 tests passed across 44 earlier BSD suites (491 tests), the datum lock (7), thermodynamics (134), the evidence checks here (8) and the finite arithmetic checks (9). The audit compares all inherited declarations and theorem records with the preceding inventory except its two outer wrappers, which it checks in the pinned preceding kernel. The new proof uses `bmo_result` directly.
