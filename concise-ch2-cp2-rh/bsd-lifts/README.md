# Which choices affect the BSD comparison?

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** The earlier [interval test](../bsd-simultaneous/BSimTest.lean) used a new free point both to permit a longer chain and to supply cells for testing the growth of the signed totals. The second job can already be done inside any nonempty earlier chain. The same observation can therefore come from a point that fails the next independence test.

[blf_return](BLfReturn.lean#L105) constructs [BLfResult](BLfReturn.lean#L23) from exactly the input of [polar_select](../polarization/RHPolarSelection.lean#L46). It then records the result with the existing membership rule. It retains the [previous conclusion](../bsd-simultaneous/BSimReturn.lean), compares the same cells at both signs and bounds the parts of the signed reading lost by trimming both ends. [blf_model](BLfModel.lean#L21) supplies a closed instance of the result. It does not assert existence of a free step for every equation.

## Review of the simultaneous constraints

Both readings start at the [same difference](../bsd-general/BUGrid.lean#L18) $x^3+Ax+B-y^2$. Keep one equation $A,B$, its nonzero mask $h$, a single selection of length $i$ with closed family $C$ and signed list $F$, and $G=D^i F_0$ with $F_0$ the original [BUCoeff](../bsd-general/BULocal.lean#L26) and $D$ the original divisor scan. We use equality of rows throughout. The choice to compare closure under lines with growth of the totals belongs to the statement of the question. No uniqueness of that question among possible observations is assumed.

| Constraint on this candidate | What Lean forces | What is still required |
| --- | --- | --- |
| Mask, unit and prime equations | [bu_mask](../bsd-general/BUMask.lean#L25) fixes the mask. [bu_start](../bsd-general/BUProduct.lean#L30) supplies the normalization required by [bb_unique](../bsd-block/BBUnique.lean#L26). [biv_joint](../bsd-inversion/BIvJoint.lean#L47) gives agreement on positive inputs and identifies depth at a prime. | Uniqueness of a signed row leaves the size of its double sums to be proved. |
| Two matching cells in the specified coefficient range and a matching jump | [BGdSame](../bsd-grids/BGdSame.lean#L25) transports the chain test and exact totals at the same depth. | Transporting each test to another presentation does not identify the two tests with each other. |
| Fixed rational point or fixed list across primes | [bu_detect](../bsd-general/BUDetect.lean#L21) detects that point. [bv_sight](../bsd-removal/BVSight.lean#L84) recovers fixed lists from agreement of marks outside finitely many primes. | The witnesses must remain fixed while the prime varies. |
| Joint signed observations and independence | [bam_joint](../bsd-amplification/BAmJoint.lean#L25) retains a free step and an equivalence between fading and a bound. [BSimRun](../bsd-simultaneous/BSimRun.lean#L24) requires freedom over the updated family at every step. | A proof of the equivalence with a bound still needs a proof of that bound. A supply of cells alone cannot serve as the free step. |

The [review script](review_lifts.py) follows definitions and theorem types separately from proof bodies. In the checked family all ten theorem types that mention `BUBSD` directly put it on the left of an equivalence. For example [bsz_bridge](../bsd-saturation/BSzLaw.lean#L62) replaces the growth test by a test on the remaining row. Its reverse implication takes the corresponding equality as input. The [index](../verification/bsd-lifts/review.txt) also lists statements where the two readings occur under other names. The only theorem types that directly name both `BUIndependent` and either `BOFades` or `BOThin` are `bam_joint` and `bsz_bridge`. An occurrence search guides the review. It cannot establish independence or impossibility.

## One old point, two signs, all the same primes

1. **Recover the previous step.** For $i>0$, [blf_last](BLfInside.lean#L21) recovers a preceding closed family and its free generator from the existing chain. [blf_inside](BLfInside.lean#L36) applies [bsim_supply](../bsd-simultaneous/BSimSupply.lean#L25) to that step with the **full** $i$ deletions and $G$. For each sufficiently late interval and prime threshold, one $x$ already in $C$ supplies the [paired retained cells](../bsd-simultaneous/BSimRange.lean#L24) throughout the interval. In particular $x$ fails the very first condition of [BUFree](../bsd-general/BUSpan.lean) over $C$.
2. **Compare any free continuation.** Fix an old point and a finite prime bound $s$. Given $u$ free over $C$, [blf_lift](BLfLift.lean#L23) finds a position in $C[u]$ free over $C$ whose span fails to recover $u$. Use the strict drop in the definition of freedom and [simultaneous poles](../bsd-simultaneous/BSimMeet.lean#L47) at the primes through $s$. A chord through this pole and the old point has a forced third position. Where the old point is clear, [blf_slope](BLfSlope.lean#L31) makes the slope $m$ a pole. For old $(x,y)$ and third $(r,t)$ the two products $m(r-x)=t-y$ and $m(t+y)=x^2+xr+r^2+A$ are clear. [blf_chord](BLfChord.lean#L22) gives $r=x$ and $t=-y$ modulo the prime. [blf_cells](BLfCell.lean#L51) checks both implications and both signs, including the case where a cell is absent. [blf_read](BLfRead.lean#L34) gives identical counts and index sums at every prefix after either insertion into any earlier list.
3. **Keep the quantifiers in order.** [blf_joint](BLfJoint.lean#L25) chooses the old point and the bound covering its whole interval before any continuation. The lift may depend on the bound. Agreement through $s$ transfers the displayed cells and all their prefix readings. It gives no exclusion of additional prime factors for the lift beyond $s$.
4. **Hold any finite list fixed.** For a nonempty interval starting at a positive count, [blf_escape](BLfEscape.lean#L31) finds arbitrarily large unmasked primes where both old signs survive deletion of $F$ and neither cell is marked by the fixed list of outside positions. Both comparisons use the same prime. The proof combines the actual two losses, [bv_miss](../bsd-removal/BVSight.lean), separation, visibility and the existing prime supply. The finite agreement in step 2 cannot be made into one fixed list working at all cutoffs.

## What controls the signed total?

Write $P(r)$ and $T(r)$ for the first and double sums of any actual layer $H=D^j F_0$. For $n=pq+a$, $0\le a<p$, put $s=p-a-1$. At spacing $p$ the old reading is

$$
A_p(n)=\sum_{d=1}^{q}(n+1-pd)H(d).
$$

The contribution through $r$ is $p[T(r)+(q-r)P(r)]-sP(r)$. This is [BLfPart](BLfHead.lean#L22). [BLfMiddle](BLfMiddle.lean#L21) subtracts that prefix through $l$ from the prefix through $q-l$. These are the only new observations. [blf_same](BLfMiddle.lean#L50) proves uniqueness at fixed cuts and remainder.

[blf_edges](BLfEdges.lean#L23) proves that when $l$ is sufficiently large and $l^2\le q$, the first and last $l$ terms each have absolute contribution at most $n^2/(kp)$ for each fixed positive $k$. The threshold is uniform in the spacing and remainder. The proof uses [bwn_shift](../bsd-windows/BWnShift.lean#L53) and [bwn_chord](../bsd-windows/BWnChord.lean#L30) at zero for the [first block](BLfHeadWindow.lean#L19) and at $q-l$ for the [last block](BLfTailWindow.lean#L19). The latter estimates both $P(q)-P(q-l)$ and $T(q)-T(q-l)-lP(q-l)$. [blf_tail_scale](BLfTailScale.lean#L19) uses the same $s$ in the conversion to the original square bound.

Take $l=\lfloor\sqrt q\rfloor$. For $q$ sufficiently large the middle is $M=\sum_{l<d\le q-l}(n+1-pd)H(d)$. [blf_cut](BLfCut.lean#L33) gives

$$
k\,|p A_p(n)-p M|\le n^2
$$

for every fixed $k>0$ beyond one threshold on $q$, for all spacings $p>0$. This includes $p=1$ and layer zero without a chain or a fading premise. [blf_test](BLfTest.lean#L21) tests fading at any layer $j$ on the old cells from the positive depth $i$, via [bor_criterion](../bsd-ordinates/BOrCriterion.lean#L24). [blf_trim](BLfTrim.lean#L22) then proves that testing just $k p |M|\le n^2$ on those cells is equivalent to fading at $j$. Each implication uses the bound at twice the requested multiplier, so the threshold still precedes the interval, point and prime.

**Remaining obligations.** [bu_step](../bsd-general/BUClaim.lean#L37) requires the original bound at depth zero. The empty selection exists, but the estimate above controls only the discarded terms. At every successor depth the eventual bound must be proved equivalent to existence of a free enlargement over a chain of the preceding depth. The middle sum can be tested on old cells even when the existence of a next step is unknown. Its size remains unresolved. No extra premise about that size has been added to the public input.

## Finite cross-check

On $y^2=x^3-210^2x+1$, join $(0,1)$ to $(1/210^2,1/210^3)$ and reflect the third point. The two signs of the reflected point give the same indices as the old signs through prime 7. At 7 both pairs give $(8,43)$. At 11 the old pair gives $(12,111)$ and the reflected pair gives $(121,22)$. At the old negative cell with $p=11$, $n=110$ and depth zero the three pieces are $100,-136,0$ and the total is $-36$. [readings.py](readings.py) also checks 4,320 weighted splits on three equations at four depths across every remainder of five spacings. [These checks](../verification/bsd-lifts/readings.txt) illustrate finite identities. They provide no independence result or eventual estimate.

## Verification

Run from the compact-dual directory with its prepared compiler and base proof archive.

```sh
python3 -B bsd-lifts/check_lifts.py --build
python3 -B bsd-lifts/check_lifts.py --replay
python3 -B bsd-lifts/check_lifts.py --inventory
python3 -B bsd-lifts/test_lifts.py -v
python3 -B bsd-lifts/review_lifts.py
python3 -B bsd-lifts/readings.py
```

The [checker](check_lifts.py) imports the preceding checker and pins its source and kernel inventories. It uses the [shared driver](../bsd-points/check_points.py) and the inherited cycle patch only in the temporary build stage. The only Lean imports from outside this package go to `BSimReturn`. No numerical file is a Lean input. The model goes through `polar_closed` and `polar_recover` and uses a tower indexed by Lean natural numbers. The general theorem retains Lean propositions, quantification, elimination rules and the project primitives of the selection baseline.

The [fresh replay](../verification/bsd-lifts/replay.txt#L6565) compared all three binder domains with `polar_select`, checked 10,552 declarations including 8,314 theorems in an empty kernel and rejected a deliberately corrupted proof of `blf_return`. The guard discarded six interrupted outputs after object writes and repeated the affected compilations. The [inventory](../verification/bsd-lifts/summary.json) counts 7,300 declarations and 5,873 theorems in the general proof, which uses neither Lean `Nat` nor the field model. Its 82 host declarations, 14 project primitives and 13 extra generated recursors are inherited. The 21 new Lean files contribute 33 theorems and three definitions including the result. All 36 have empty axiom reports.

The directions, views and selection files matched commit `4fe8bb34e` byte for byte. The datum lock and thermodynamics inventory checks passed with their 7 and 134 tests respectively. The saved inventory matched the replay, and all 14 [package tests](../verification/bsd-lifts/tests.txt) passed. These include changing the input, removing proof suppliers, inserting forbidden dependencies and checking that both signs and both cuts use the required witnesses.
