# Two bounds on the same signed total

[The general internal rank equality](../bsd-general/BUClaim.lean#L26) remains open. This package proves a restriction on the signed totals of every nonsingular equation. If the two bounds below never hold together beyond a cutoff, **one sign forces growth at every higher depth**. The sign is fixed before any higher depth is chosen.

## What the datum fixes

[byh_direct](BYhDirect.lean#L61) takes the three clauses of [polar_select](../polarization/RHPolarSelection.lean#L46). From the selected solution it obtains the original rows and operations. It proves [BYhCore](BYhDirect.lean#L35) before invoking the membership rule. [byh_return](BYhReturn.lean#L31) combines this with the earlier [grid and independence results](../bsd-grid-gains/README.md) at the same origin, unit and pair of tables. [byh_model](BYhModel.lean#L21) gives a closed instance.

The choice to ask about short equations, line recovery and divisor totals belongs to [the original question](../bsd-general/README.md). I found no proof that the return identities single out that question. Once the whole pair $A,B$ is fixed, the [mask](../bsd-general/BUMask.lean#L25) and [coefficient readings](../bsd-general/BUReading.lean#L20) are fixed up to row agreement. [biv_joint](../bsd-inversion/BIvJoint.lean#L47) compares the same recovered reading across admissible presentations. [bcl_forced](../bsd-cancellation/BClForced.lean#L60) fixes its magnitude, absolute signed total and cancellation at each cutoff. There is no choice of a different sequence for a different independent direction.

The direct proof has no dependence on the rank or fading tests. Its proof graph does include the machinery for marked cells. [be_column_box](../bsd-omission/BEColumnKeep.lean#L40) uses [bv_first](../bsd-removal/BVTally.lean#L31) to feed the original count to a bound that works for any marking. The marking in this application is the empty relation. No point is removed and no class of points is fitted to the growth.

In ordinary notation write $F=\operatorname{BUCoeff}(A,B,h)$ for the original coefficient with nonzero mask $h$, $G=D^iF$, $H=D^jF$ and $(DG)(n)=\sum_{d\mid n}G(d)$. The existing double sums are

$$
T_G(n)=\sum_{d=1}^n(n+1-d)G(d),\qquad A_G(n)=\sum_{d=1}^n(n+1-d)|G(d)|.
$$

For $m>0$ and lower cutoff $b$, [BYhHit](BYhHit.lean#L22) asks for a single positive $n\ge b$ satisfying

$$
m|T_G(n)|\le A_G(n) \qquad\text{and}\qquad m|T_G(n)|\le n^2.
$$

[BYhWindow](BYhWindow.lean#L23) asks that for every $m>0,b,L$ there is a positive $n\ge b$ where **both** comparisons hold at every $x$ in $[n,n+L]$, using $T_G(x), A_G(x), x^2$ at that same $x$.

## The consequences in Lean

* [byh_orient](BYhUnit.lean#L55) chooses one $\varepsilon\in\{+1,-1\}$ for fixed $G,m,b$. For every $j>i$ and every $K\ge0$, in the absence of a hit, $\varepsilon T_H(x)\ge Kx^2$ at every sufficiently late $x$. The cutoff may depend on $j,K$. Lean keeps the actual hit as a positive alternative both when finding the cutoff and at each later endpoint, using [BYfRise](../bsd-doubling-tail/BYfRun.lean#L32).
* [byh_sides](BYhSample.lean#L30) proves the window if, for each sign, some higher depth and some fixed $K$ give arbitrarily late observations with $\varepsilon T_H(x)\le Kx^2$. The two signs may use different depths, constants and indices. Apply the growth conclusion with $K+1$ at the depth supplied for the selected sign.
* [byh_sample](BYhSample.lean#L48) needs only one higher depth with $|T_H(x)|\le Kx^2$ at arbitrarily late indices. [byh_first](BYhDirect.lean#L22) supplies such observations from a window with $K=1$. Thus the window property passes to every earlier depth.
* If [BOFades](../bsd-order/BOThin.lean#L27) holds at $j$, [byh_together](BYhTogether.lean#L30) gives the two bounds at $i\le j$ **and** $m|T_H(x)|\le x^2$ throughout one common interval. This includes $i=j$. The choice of interval may depend on $i$. The earlier [byf_pair](../bsd-doubling-tail/BYfPair.lean#L30) gave the magnitude test below and square test above at one endpoint. Intersecting it with a separately obtained [square interval](../bsd-crossing/BCrCross.lean#L20) would leave the indices unmatched.

## Why the two bounds can be required together

1. [bcv_first](../bsd-collisions/BCvFirst.lean#L69) and [byb_sign_jump](../bsd-signed-growth/BYbSignSlope.lean#L68) control the same increment $P_G(n)=T_G(n)-T_G(n-1)$. At any fixed magnification, both tests for that increment hold eventually. [byh_step](BYhStep.lean#L21) and [byh_sign](BYhSign.lean#L23) propagate a sign. In the absence of a hit, $z=\pm m$ is fixed while the comparison $zT_G(n)\ge A_G(n)$ or $zT_G(n)\ge n^2$ may switch with $n$.
2. [bcl_witness](../bsd-cancellation/BClWitness.lean#L22) supplies arbitrarily large $r$ where $K\sum_{d\le r}|G(d)|\ge r$ for one fixed positive $K$. [bmd_double](../bsd-depth-mass/BMdDouble.lean#L21) gives $a^2\le4K A_G(a)$ at $a=2r$. Both thresholds increase weakly. [byh_pulse](BYhPulse.lean#L35) therefore obtains one $Z=512Kz$ and arbitrarily large $a$ with $ZT_G(n)\ge128a^2$ for every $n\ge a$. Only a fixed multiple is available here.
3. The [divisor identity](../bsd-growth/BKTransfer.lean#L28) expresses $T_{DG}(N)$ as a sum over spacings $s=1,\ldots,N$. When $N=sq+r$ with $0\le r<s$, the [exact contribution](../bsd-growth/BKInterpolate.lean#L20) is $U_s=(s-r-1)T_G(q-1)+(r+1)T_G(q)$. Both endpoints are at least $a$ if $2as\le N$. The weights add to $s$.
4. [byh_accum](BYhAccum.lean#L25) proves by induction on $k$ that for any requested $b$, all sufficiently large $N$ admit a prefix of length $y$ with $by\le N$ and $Z\sum_{s\le y}U_s\ge kN^2$, still allowing the hit. For the next step take $a\ge b$ as in step 2. Request the previous prefix with $4ay\le N$, then choose $x$ with $4ax\le N\le8ax$. The [new spacings](BYhShift.lean#L24) $y+1,\ldots,y+x$ are disjoint from the prefix and $2a(y+x)\le N$. They [contribute](BYhAdd.lean#L44) at least $128a^2\sum_{t=1}^x t\ge64a^2x^2\ge N^2$. The enlarged prefix still fits.
5. [byh_push](BYhPush.lean#L54) bounds the possible loss on the remaining spacings by $CN^2$ with fixed $C$ and requests $k+C$ from the prefix. [byh_later](BYhLater.lean#L26) propagates this growth through further passes. [byh_unit](BYhUnit.lean#L24) removes the magnitude of the multiplier, retaining the sign.
6. [byh_window](BYhWindow.lean#L87) requests a hit at magnification $(L+1)m$ after both increment estimates hold at that magnification. Adding at most $L$ increments to the initial total gives the two bounds at magnification $m$ throughout the interval.

## Which freedom remains in this argument

The start $n$ is allowed to depend on $L$. [BOThin](../bsd-order/BOThin.lean#L20) needs a cutoff depending on $m$ that works at **every** later index. Even the construction in step 6 explains why one cannot simply hold its starts fixed.

The following explanation combines existing lemmas in ordinary notation. It has not been separately formalized in Lean. For any proposed upper bound $C$ on those starts choose a [retained prime](../bsd-cell-return/BCeCommon.lean#L19) $q>\max(C,i^2)$. By [bmd_square](../bsd-depth-mass/BMdPrime.lean#L21), either $G(q)$ or $G(q^2)$ is nonzero. The [running sum identity](../bsd-growth/BKSum.lean#L28) then makes $P_G(x)$ nonzero at some $x\in\{q-1,q,q^2-1,q^2\}$. For $L\ge q^4$, $(L+1)m|P_G(x)|>x^2$ with $x\ge C$. The increment cutoff used by step 6 must therefore exceed $C$. This limits that method even when a fixed-$m$ estimate on the totals might hold.

[bu_step](../bsd-general/BUClaim.lean#L37) isolates the two remaining obligations. At depth zero [the empty chain](../bsd-general/BUChain.lean#L34) exists for every equation. Proving the square estimate for the original double sum still requires cancellation. At each next depth we need equivalence of the square tail and an actual strict enlargement of the original family. [byg_fixed](../bsd-grid-gains/BYgFixed.lean#L22) shows why reading the local count at another depth cannot provide this alone. The shift of the second difference cancels the depth change. [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) characterizes the conjunction of the two outcomes. Its joint witness already has the required tail.

## Review of the earlier conjunctions

The [signature review](../verification/bsd-joint-window/review.txt#L4) found 44 declarations mentioning independence and fading with the same depth name on the original coefficient. The one literal direct equivalence is [BUClaim](../bsd-general/BUClaim.lean#L20), which defines the target. The six explicit occurrences of the square test at depth zero on the original coefficient have the following roles.

| Declarations | What the clause does |
| --- | --- |
| [BUStep](../bsd-general/BUClaim.lean#L32), [BKQuestion](../bsd-growth/BKGrowth.lean#L59), [BMoTest](../bsd-moments/BMoBridge.lean#L23), [BRvTest](../bsd-recovery/BRvBridge.lean#L21) | Include the bound as a required conjunct in a reformulation. Proving the reformulation equivalent to the original question leaves that conjunct to prove. |
| [BMagResult](../bsd-magnitude/BMagReturn.lean#L31) | Uses the bound as a hypothesis. The negative result just above it concerns the double sum of magnitudes. |
| [BMvResult](../bsd-moving-prime/BMvReturn.lean#L46) | Equates depth-zero fading with [BMvMeet](../bsd-moving-prime/BMvMeet.lean#L23). Even at zero, the witness must pass a square test at every sufficiently late endpoint. |

The [direct proof dependencies](../verification/bsd-joint-window/review.txt#L138) exclude independence, the free extension condition, fading and the full square tail. The [consequence for two rows](../verification/bsd-joint-window/review.txt#L155) uses fading explicitly. The absence of a literal supplier in this review leaves open the possibility of a different composition of the facts.

## Checks

From the parent directory the Lean commands use the shared single-process guard. The replay checks the cached objects against the compiler, flags, inherited patch, sources and imports, then runs a new kernel driver. It checks the actual binder domains of both entries against the locked datum. The replay checked 12,758 declarations and 10,119 theorem statements, including the closed instance. The general proof uses 9,506 declarations with 7,678 theorems and no dependency on Lean's natural numbers. The closed instance separately uses the existing concrete tower. The proof uses the project's inherited logical operations and local sources only.

~~~sh
python3 -B bsd-joint-window/check_joint_window.py --build
python3 -B bsd-joint-window/replay_checked.py
python3 -B bsd-joint-window/check_joint_window.py --inventory
python3 -B bsd-joint-window/review_joint_window.py
python3 -B bsd-joint-window/test_joint_window.py -v
python3 -B bsd-joint-window/readings.py
~~~

See the [datum audit](../verification/bsd-joint-window/audit.txt), [build](../verification/bsd-joint-window/build.txt), [replay](../verification/bsd-joint-window/replay.txt), [source inventory](../verification/bsd-joint-window/summary.json), [inventory check](../verification/bsd-joint-window/inventory.txt), [dependency review](../verification/bsd-joint-window/review.txt) and [tests](../verification/bsd-joint-window/tests.txt). The review checks literal statement patterns and proof dependencies separately. A search for repeated variable names can miss a composition or a renamed binder.

The [finite check](../verification/bsd-joint-window/readings.txt) uses the original coefficient calculation on $y^2=x^3-x+1$ at depths zero and one. At $m=300$, the magnitude test fails at $127$ while the square test passes. At $1000$ the outcomes reverse. All three tests hold from $234$ through $243$. These observations test the formulas on a finite range only.
