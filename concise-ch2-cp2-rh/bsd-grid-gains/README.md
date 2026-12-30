# What the prime grid forces about independence

[byg_rank](BYgChain.lean#L43) gives an exact test of the original independence predicate by counting recoverable signed pairs. [byg_plain](BYgFixed.lean#L43) shows why this use of the signed total stops short of [BUBSD](../bsd-general/BUClaim.lean#L26). On every eligible grid the final count bounds every list already. Removing that bound leaves the same comparison. At fixed chain length the test works identically at every divisor depth.

## What is fixed

[byg_direct](BYgDirect.lean#L61) takes the three clauses of [polar_select](../polarization/RHPolarSelection.lean#L46). The choice of short integral equations, the line rule and the signed growth question come from the existing problem. There is no claim that exact return singles out this question. All comparisons use the same selected origin, unit and two faces. Fix whole $A,B$, their nonzero [mask](../bsd-general/BUMask.lean#L18) $h$, and any existing divisor layer $G=D^iF$ of $F=\mathrm{BUCoeff}(A,B,h)$.

* At a retained prime $p$ take its [greatest fitting radius](../bsd-pole-growth/BHwMax.lean#L21) $r$ when one exists. The original grid with $p^2$ cells supplies the point test through [changes in its prefix counts](../bsd-grid-prefix/BYeWindow.lean#L26). This agrees with the equation on every signed pair in the box. Both signs count when distinct.
* The [same grid](BYgPack.lean#L50) has terminal count $c$ determined by three consecutive signed totals. In ordinary coordinates, $c+\Delta^2 T_G(p)=p+i$. [byg_count](BYgLimit.lean) recovers the actual count. [byg_fixed](BYgFixed.lean#L22) keeps $p,r,p^2,c$ unchanged at **every other layer**, even on an individual grid. [byg_supply](BYgGrid.lean) supplies these grids outside a finite prime exclusion for any requested lower bound on $r$.
* A [list of size $n$](BYgPack.lean#L23) consists of distinct signed pairs observed in the box. Each first coordinate is obtained by the existing bounded line rule from seeds $C$. Every such list occupies $n$ distinct hits, so $n\le c$. A [gain of $k$](BYgPack.lean#L29) from $C$ to $J$ means that **every** attainable $n\le c$ for $C$ gives an attainable $n+k$ for $J$. No largest list needs to be chosen.

[byg_plain](BYgFixed.lean#L43) proves that the comparison is equivalent to testing **all** attainable lengths under the original point and line rules at radius $r$. No admissible input lies above the ceiling. [byg_transfer](BYgFixed.lean) also transports **any fixed test** of $r,c$ and the observed pairs at arbitrarily large radii between layers. It keeps even the same prime for each requested radius. The proof uses occupied positions of the list to compare two counts. It makes no change to a hit, coefficient, mask or signed total.

## The intersection of the tests

Write $C+x$ for adjoining the row of $x$. [byg_needed](BYgForce.lean#L45) proves that a unit gain from $C$ to $C+x$ forces recovery of $x$ in the larger calculation and rules out recovery in the old one. If every use of the new seed could be reproduced below, each larger list could be [pulled back](BYgUse.lean). Starting with the empty list and repeating the increase through $c$ would produce $c+1$ hits. This also works for a lower family $C+z$ and an upper family $C+y$.

A single radius can miss an earlier recovery. Requiring gains at [arbitrarily large maximal radii](BYgOften.lean) rules out every bounded recovery, since each persists at larger radii. Conversely a live new seed supplies the unit gain by appending one point to any old list. Thus [byg_fresh](BYgOne.lean) characterizes one new position. Independence requires more.

The [step](BYgStep.lean#L23) uses these requirements together.

1. Adding $x$ to $C$ gives a unit gain at arbitrarily large radii.
2. Consider every $y$ recoverable from $C+x$ **on the same grids** where $C+y$ gives a unit gain over $C$, again at arbitrarily large radii.
3. For each such $y$ there is **one** $z$, fixed before asking for a larger radius. At arbitrarily large radii the same grid must recover $z$ from $C+y$ and give both unit gains $C\to C+z\to C+y$.

[byg_recover](BYgRecover.lean) recovers the two failures of reverse recovery from these simultaneous increases. The converse uses [two lists](BYgLists.lean) in a single free direction. For any $k$, the first list gives $k$ points outside the old family. Secants copy it into the second difference of families and give $k+1$ points there. [byg_add](BYgAdd.lean) adjoins the new points to arbitrary later input lists. [byg_scale](BYgScale.lean) proves that, given a passing step at $y$, the two unit gains at unbounded radii for this particular $z$ are equivalent to gains of $k,k+1$ for every $k$ outside a finite prime exclusion, simultaneously at every layer. The exclusion may depend on $k$ and the requested radius. **Two such gains can come from one independent direction.**

[byg_chain](BYgChain.lean) keeps the seeds and each intermediate step. [byg_rank](BYgChain.lean#L43) proves for any length $n$ that a chain exists exactly when the original independence test holds at $n$. All steps can be read on one fixed $G$. Different steps and challengers can require different grids. [BYgCore](BYgDirect.lean) transports the same final family between layers.

## Two checks on the quantifiers

* [byg_demo](BYgDemo.lean#L34) specializes the inherited [root example](../bsd-long/selection/BRootReturn.lean#L22) on $y^2=x^3+8$. The point with $x=-7/4$ and the root $(-2,0)$ both give a first unit increase from the empty family on the same sufficiently wide grids. One fixed intermediate seed works for every requested pair of increases $k,k+1$ on the first side. On the root side, [byg_stop](BYgStop.lean) excludes **every** intermediate seed even for two unit increases at a single eligible grid. The comparison is part of [byg_return](BYgReturn.lean#L29), and [byg_model](BYgModel.lean#L21) instantiates the aggregate in the closed model.
* In a separate [finite computation](../verification/bsd-grid-gains/readings.txt) on $y^2=x^3-18x+9$, the seeds $\{0,1/4\}$ admit four signed pairs at radius 23. Adding $-3$ raises that number to eight. At radius 24 both counts are ten. The larger box includes $(9,24)$, reached by the tangent at $(0,-3)$. A line through that point and $(1/4,17/8)$ recovers the missing abscissa. No Python result enters Lean.

## What remains open

At length $n=i$ the left side of [BUClaim](../bsd-general/BUClaim.lean#L20) is a test on the original grid. The right side [BOFades](../bsd-order/BOThin.lean#L27) asks, for each positive $m$, for $m|T_G(t)|\le t^2$ at **all** sufficiently late $t$. The depth cancels in the local comparison. This proves no such tail bound and supplies no chain from a tail bound. In particular the empty chain at depth zero still needs the signed estimate at depth zero. The [earlier signed comparisons](../bsd-doubling-tail/README.md) and the grid test are on the same coefficient. No implication between the two sides of the general equality has been assumed.

### Checking the earlier conjunctions

The [signature review](../verification/bsd-grid-gains/review.txt#L4) found 44 declarations mentioning both predicates with the same depth name on the original coefficient. The sole literal direct equivalence was [BUClaim](../bsd-general/BUClaim.lean#L20), the definition of the question. Checking the logical direction matters.

* [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) gives a single test equivalent to the **conjunction** of independence and fading under its stated conditions. Its forward direction needs a witness meeting the square bound at every sufficiently late endpoint. A witness to just the independence clause does not supply that bound.
* [bsm_advance](../bsd-smooth/BSmAdvance.lean#L22) equates an advance with a comparison of two scans using a marked family and its extension. It supplies an exact identity involving their difference. The required size estimate on the unmodified next row is a separate clause in [BUStep](../bsd-general/BUClaim.lean#L32).
* [BMagResult](../bsd-magnitude/BMagReturn.lean#L31) uses the depth-zero bound as an antecedent. The result just above it is a negative bound for the magnitudes. The [direct proof](../verification/bsd-grid-gains/review.txt#L126) here uses neither the deleted grid nor the choice of a marked family. It uses the existing line rules and counts occupied cells in the proof of the finite bound.

## Verification

From the parent directory, use the shared guard for the Lean build and kernel replay.

```sh
python3 -B bsd-grid-gains/check_grid_gains.py --build
python3 -B bsd-grid-gains/replay_checked.py
python3 -B bsd-grid-gains/check_grid_gains.py --inventory
python3 -B bsd-grid-gains/review_grid_gains.py
python3 -B bsd-grid-gains/test_grid_gains.py -v
python3 -B bsd-grid-gains/readings.py
```

The [review](../verification/bsd-grid-gains/review.txt) checks proof dependencies separately from literal occurrences of matching variable names. A literal search can miss a derived implication. See the [datum audit](../verification/bsd-grid-gains/audit.txt), [kernel replay](../verification/bsd-grid-gains/replay.txt), [inventory](../verification/bsd-grid-gains/inventory.txt) and [tests](../verification/bsd-grid-gains/tests.txt). The [source hashes](../verification/bsd-grid-gains/summary.json) include the preceding packages. The original datum stays locked to `4fe8bb34e`.
