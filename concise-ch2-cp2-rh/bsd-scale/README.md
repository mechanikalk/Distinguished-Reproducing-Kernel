# Does the choice of coordinates change the BSD test?

**[BUBSD](../bsd-general/BUClaim.lean#L26) is open.** A change of coordinates can change the signed totals on an arbitrarily long initial interval. Lean proves that it preserves both answers at every depth for the whole class of positive integral rescalings considered here.

[The direct theorem](BXzDirect.lean#L63) has the input of [polar_select](../polarization/RHPolarSelection.lean#L46). The [combined theorem](BXzReturn.lean) adds a free example on the selected solution. The statements use the original cubic error, line rule, prime grids, mask, divisor scans and square test. The public proof establishes the conclusions before applying the rule that records them.

## Four readings force one multiplier

[The two tables](../bsd-block/BBSection.lean#L24) already read the signed difference

$$
f_{A,B}(x,y)=x^3+Ax+B-y^2.
$$

The choice investigated here is a diagonal change of the two input coordinates and a common multiplier on that same signed difference. We do not claim that every possible change of presentation must be diagonal. For nonzero rational $a,b$ and proposed multiplier $d$, ask for

$$
f_{E,J}(ax,by)=d f_{A,B}(x,y).
$$

[bxz_forced](BXzForced.lean#L22) only needs this comparison at four positions. The two coefficients of $x$ and the multiplier must lie on the selected axis. In the notation below a product or equality denotes the corresponding relation on rows.

| Position | Consequence when read with the preceding positions |
| --- | --- |
| $(0,0)$ | $J=dB$ |
| $(0,1)$ | $b^2=d$ |
| $(1,0)$ | $a^3+Ea=d+dA$ |
| $(2,0)$ | $8a^3+2Ea=8d+2dA$ |

[Subtracting twice the third relation](BXzLinear.lean) gives $a^3=d$. Therefore $Ea=dA$. Recover $r=b/a$. The two powers agree, so $r^2=a$, $r^3=b$, $E=r^4A$, $J=r^6B$ and $d=r^6$. [The multiplier is unique](BXzForced.lean#L51) up to row agreement. Conversely [bxz_error](BXzBase.lean) propagates the four tests to all inputs of the discrepancy. This calculation has no dependence on a span, prime count, signed total or rank claim.

For a finite check, on $y^2=x^3+8$ try $a=1,b=2,d=4,E=3,J=32$. The first three positions pass. The last gives $46$ on the left and $64$ on the right. The doubled argument removes a real ambiguity.

## What survives on each side

Fix a positive integral $r$. [bxz_make and bxz_support](BXzSupport.lean) produce the transformed equation with its own mask. For $h=6(4A^3+27B^2)^2$ that mask is $g=r^{24}h$. Its prime support is exactly the union of the prime supports of $r$ and $h$.

* [Lines](BXzLine.lean) carry their slope to $r$ times the slope and their intercept to $r^3$ times the intercept. This also respects the sum of abscissas for a repeated input. [bxz_chain_map](BXzChain.lean) carries each old family and each strict drop forward. The inverse gives the reverse implication for all depths.
* [Every cell](BXzGridAt.lean) at a prime missing $r$ retains its hit status under the same multiplication followed by reduction. [bxz_grid](BXzGrid.lean) compares the two complete tallies by injections in both directions. These proofs use the signed difference before counting.
* [bxz_compare](BXzCompare.lean#L36) gives exact agreement of the new coefficient with the old coefficient read with mask $rh$. Thus their double totals agree at every endpoint after the same number of passes. The extra omissions are applied **before** the passes. The [finite omission proof](../bsd-omission/BEFinite.lean) then gives equivalence of fading for the two actual masks $h,g$.

In [BXzAgreement](BXzCompare.lean#L24) the two comparisons run from the original equation to its rescaling at the same depth. One transports independence. The other transports fading. Neither takes the other as a premise. In particular the truth of the entire curve claim is invariant. [bxz_restrict](BXzRestrict.lean#L23) shows that proving the universal claim on equations whose own masks cover any prescribed finite prefix would prove it on every equation.

## Why one common cutoff fails

Fix the original equation, then prescribe any length $N$. Choose $r$ divisible by every positive index through $N$. In the transformed equation every nonunit index through $N$ has a prime factor dividing its mask. The original product rules give coefficient one at the unit and zero at the other indices of this prefix.

Let $T_i(m)$ be the double total after $i$ divisor passes on this presentation. [The first divisor pass](BXzPrefix.lean) reads one throughout the prefix. [Every succeeding pass](BXzLower.lean) contains its own last entry and adds only nonnegative entries there. [bxz_delay](BXzDelay.lean#L34) gives, simultaneously for every $1\le m\le N$ and every $i\ge1$,

$$
2T_i(m)\ \ge\ 2T_1(m)=m^2+m>m^2 .
$$

The Lean statements give the exact identity at depth one and strict failure of the box at each positive depth. [bxz_example](BXzRestrict.lean#L49) starts from the [free point on $y^2=x^3+8$](../bsd-poles/BPoEight.lean). Every prescribed endpoint can fail at magnification two in a presentation that has an actual independent direction.

The [finite checks](../verification/bsd-scale/readings.txt) compare the original with $r=\operatorname{lcm}(1,\ldots,N)$. At $N=7$ the respective doubled first totals are 48 and 56 against 49. At $N=50$ they are 0 and 2550 against 2500.

Consequently a cutoff valid for all these presentations at once would be too strong. [BOThin](../bsd-order/BOThin.lean) fixes the equation and the magnification first. The presentation used in this example varies with $N$. It gives no violation arbitrarily far out on a single fixed presentation.

## What remains on the original datum

The [definition review](review_scale.py) starts at `BUIndependent` and at `BOFades` applied to `BUCoeff`, as in the fixed equation of `BUClaim`. It follows the dependencies of those definitions and keeps the shared ones that lie outside the dependencies of every other shared one. Exactly **`BUError` and `rc_count`** remain. The span side asks which rational positions give zero difference and what they recover by lines. The coefficient side counts hits of the discrepancy test on residue grids. This is a check on how the question is defined. It says nothing about whether the two tests imply each other by a theorem.

The chain and total for a fixed equation both derive from the same signed difference. A count loses the locations of the hits. For example, [the two marks on the same cubic](../bsd-long/selection/BRootReturn.lean#L22) give equal remaining counts while only one mark is free. That distinguishes the marks and leaves the existential question about the whole curve intact.

The [replayed statement review](../verification/bsd-scale/review.txt#L13) also checks where `BUAdvance` and `BOThin` first occur together, following the definitions in theorem statements and excluding their proof bodies. It finds five places. The direction of each implication matters.

| Statement | What it gives on the same candidate |
| --- | --- |
| [BUStep](../bsd-general/BUClaim.lean#L32) | Specifies the requirements. The following theorem proves equivalence with the curve claim. |
| [bcn_marks](../bsd-center/BCnMark.lean#L34) | The prime, cell count and value at that prime determine a branch. [The active slice](../bsd-slices/BSlActive.lean#L21) transports a growth test. |
| [bcn_sample](../bsd-center/BCnSample.lean#L43) | Given independence or an advance, the growth test is equivalent to a test on a set of sampled indices. Success on those indices is still needed. |
| [bop_slice](../bsd-opposite/BOpSlice.lean#L32) | Gives small entries on the chosen slice. Its descent clause takes a later fade and a further bound as premises. |
| [bsp_span](../bsd-spacing/BSpSame.lean#L91) | Supplies marks in a span. The additional common prime conclusion in [BSpMarked](../bsd-spacing/BSpSame.lean#L62) uses fading as a hypothesis. |

At depth zero the empty chain exists. The corresponding implication still requires $m|T_0(n)|\le n^2$ for each positive $m$ on the whole tail of each fixed equation. At a successor, [bu_step](../bsd-general/BUClaim.lean#L37) requires the next total to pass exactly when an actual preceding chain admits a free extension. The comparison here excludes coordinate rescaling as a source of differing answers and rules out imposing a uniform cutoff across those presentations.

## Verification

[Guarded build](../verification/bsd-scale/build.txt) · [Kernel replay](../verification/bsd-scale/replay.txt) · [Inventory](../verification/bsd-scale/summary.json) · [Conjunction review](../verification/bsd-scale/review.txt) · [Tests](../verification/bsd-scale/tests.txt) · [Datum checks](../verification/bsd-scale/audit.txt)

The [build](../verification/bsd-scale/build.txt) discarded an interrupted object write for the closed example and successfully repeated it under the guard. The empty-kernel replay checked 12,433 declarations, including 9,865 theorem statements, and rejected a corrupted return proof. The general proof contains 7,424 theorems and uses no field model or `Nat`.

The proof modules use local imports. The closed example in [BXzModel](BXzModel.lean) uses the inherited tower with `Nat`. The finite Python examples supply no proof inputs. The check scripts use the shared compilation cache and single-worker guard. From the compact-dual directory run

```sh
python3 -B bsd-scale/check_scale.py --build
python3 -B bsd-scale/replay_checked.py
python3 -B bsd-scale/review_scale.py
python3 -B bsd-scale/test_scale.py -v
python3 -B bsd-scale/readings.py
```
