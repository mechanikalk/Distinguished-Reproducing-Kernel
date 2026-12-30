# Which growth conditions actually require a free direction?

**Every nonsingular equation passes the first-sum square test at every depth.** The proof is [bcv_first](BCvFirst.lean#L69). It never chooses a rational point. The rank question [BUBSD](../bsd-general/BUClaim.lean#L26) remains open. It tests the second sum.

[BCvResult](BCvReturn.lean#L24) keeps the previous conclusions and states what now holds without any independence premise. [bcv_return](BCvReturn.lean#L68) starts at the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). [bcv_model](BCvModel.lean#L21) instantiates it in the existing closed model. No prime table, slope, sign choice, size estimate or point is added to that input.

## What is fixed?

The two tables of the selected solution supply the operations. The equation, the definition of closure under lines, and the square comparison specify the question asked of those operations. [The earlier identification](../bsd-inversion/BIvJoint.lean) fixes the readings of the coefficient row. [The original mask](../bsd-general/BUMask.lean#L18) and the updates at prime powers remain unchanged.

In ordinary notation for those readings, let $F$ be [BUCoeff](../bsd-general/BULocal.lean), $G_0=F$, and $G_{i+1}(n)=\sum_{d\mid n} G_i(d)$. Write

$$
P_i(N)=\sum_{n=1}^N G_i(n),\qquad
T_i(N)=\sum_{v=1}^N P_i(v).
$$

Both sums are [existing scans](../bsd-order/BOScan.lean). For each positive count $m$, the [first test](../bsd-crossing/BCrSmall.lean#L20) asks for a cutoff after which $m|P_i(N)|\le N^2$ at every endpoint. [BOThin](../bsd-order/BOThin.lean#L20) requires the same bound on $T_i(N)$. [BOFades](../bsd-order/BOThin.lean#L27) uses the latter test at the specified depth.

| Condition on the same equation | What the proofs give |
| --- | --- |
| $m\lvert P_i(N)\rvert\le N^2$ eventually for every $m$ | [All depths](BCvFirst.lean#L69) |
| $\lvert G_i(n)\rvert\le K_i n$ for every positive $n$ | [All depths](BCvPowers.lean#L45), with one constant for each row |
| A live spacing $d$ avoiding a prescribed finite prime support, with the requested saving at every $dq$ for $q$ coprime to $d$ | [All depths](BCvSlice.lean#L46), including depth zero |
| Simultaneous nearly linear stretches of $T_i$ at every start in a refinement of any prescribed residue class | [Every finite range of positive depths](BCvReturn.lean#L38), with no free direction assumed |
| $m\lvert T_i(N)\rvert\le N^2$ eventually for every $m$ | [Equivalent to bounded gaps](BCvGaps.lean#L71) between successful endpoints at every scale. Its comparison with [successive independent adjunctions](../bsd-general/BUChain.lean#L19) remains open. |

The earlier [BOpResult](../bsd-opposite/BOpReturn.lean#L24) used an independent direction to obtain simultaneous stretches. The new proof supplies the same conclusion for every equation under the original nonsingularity condition. Requiring the first four properties together still imposes no further restriction on depth.

## Two readings of one prime grid

For an unmasked prime $p$, let $C$ be the affine count and $f(x)=x^3+Ax+B$. [bcv_trace](BCvPrime.lean) takes the actual grid used to define the prime coefficient and obtains $C+F(p)=p$. The infinity terms cancel. For each label $t$ below $p$, write $S_t$ for the number of $x$ with $f(x)=t$ modulo $p$ and $R_t$ for the number of $y$ with $y^2=t$ modulo $p$. Both single counts sum to $p$. [bcv_rectangle](BCvRectangle.lean) gives $S_t R_t$ for a single label. [bcv_tally](BCvTally.lean) combines those products in [bcv_total](BCvTotal.lean#L27), giving $C=\sum_t S_t R_t$. The two arguments below bound both signs of $p-C$.

### When the linear term survives

For each $t$ count the ordered pairs with $f(x)=t$ and $x^2+xz+z^2+A=0$ modulo $p$. Denote this count by $D_t$. The second test is the other factor of $f(x)-f(z)$. [bcv_charge](BCvCharge.lean#L22) proves $3S_t\le D_t+3$. Two distinct representatives give both orders of the pair. [The third representative](BCvThird.lean#L48) either supplies the remaining pairs or coincides with one of the first two, forcing a diagonal hit. Dropping the diagonal would lose the estimate when $S_t=2$.

Both $R_t$ and $2-R_t$ lie between zero and two. Multiply the same inequality by each of them. [Adding the results over labels](BCvTotal.lean#L27) and [taking both signs](BCvSigns.lean#L31) gives

$$
3|p-C|\le 2\sum_t D_t.
$$

For $p$ dividing neither $3$ nor $A$, [bcv_conic](BCvConic.lean#L59) gives $\sum_t D_t\le p+2$. If there is a hit, use it as origin. There are at most two hits in the vertical column. Each remaining hit has a slope, and a second distinct hit with that slope would force all three coefficients of the restricted quadratic to vanish. The assumptions exclude that case. The [prime bound](BCvPrime.lean#L43) is $3|F(p)|\le 2(p+2)$.

### When the constant term survives

Here the same columns have a second constraint, $f(x)+f(-x)=2B$. [The permutation proof](BCvReflectCount.lean#L42) pairs them without dropping zero. Set $R'_t=R_{2B-t}$. The two affine readings $\sum_t S_tR_t$ and $\sum_t S_tR'_t$ both equal $C$. The overlap $J=\sum_t R_tR'_t$ counts pairs satisfying $y^2+z^2=2B$ modulo $p$.

For each label, $S_t\le3$. For $k=S_t$ and also for $k=3-S_t$, [bcv_mirror](BCvMirror.lean#L130) gives

$$
2k(R_t+R'_t)\le 4k + 3 R_t R'_t.
$$

Indeed $(2-R_t)(2-R'_t)\ge0$, and $k\le3$. [The common tally](BCvShared.lean#L38) sums both inequalities. They give $4|p-C|\le3J$. At an odd prime with $2B$ nonzero modulo $p$, [the circle count](BCvCircle.lean#L60) gives $J\le p+2$. The [second bound](BCvPrime.lean#L63) is $4|F(p)|\le3(p+2)$.

The nonzero mask [forces at least one of $A,B$ to be nonzero](BCvFirst.lean#L22). In either case a fixed nonzero whole number remains nonzero away from a finite set of primes. Only that set, the mask and a fixed size threshold have to be excluded.

### Why both restrictions matter

| Equation $(A,B)$ | $p$ | $C$ | $\sum D_t$ | $J$ | $F(p)$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $(0,8)$ | 7 | 11 | 13 | 8 | −4 |
| $(-1,0)$ | 13 | 7 | 12 | 25 | 6 |

In the first example the difference factor has more than $p+2$ hits. The reflected pair count works. In the second example the reflected pair count exceeds $p+2$ and the difference factor works. All numbers use the same grid in each row.

## Why the saving accumulates

1. [The prime-power rule](BCvGainStep.lean) gives $|F(pm)|\le (|F(p)|+1)m$ using the earlier bound $|F(n)|\le n$. The correction is included even when $p$ divides $m$. [bcv_gain](BCvGain.lean#L21) therefore gives $6|F(n)|\le5n$ at multiples of a retained prime satisfying the first bound with $p\ge14$, or $8|F(n)|\le7n$ using the second with $p\ge20$.
2. [bcv_saving](BCvFirst.lean#L38) fixes a positive $d$ with $(d+1)|F(n)|\le dn$ for every multiple of every prime outside one finite support. [bcv_sparse](BCvSparse.lean#L23) supplies another finite set of primes disjoint from all previously selected primes. The inputs missing the new set can occupy as small a fraction of every sufficiently long scan as requested.
3. For an input meeting the new set, [bcv_lift](BCvLift.lean#L22) removes one whole prime power. The cofactor still contains every earlier required prime. The exact product rule and $d(j+1)\le(d+1)j$ for $j\ge d$ improve $j|F(n)|\le dn$ to $(j+1)|F(n)|\le dn$ on the new intersection. The initial value is $j=d$.
4. [bcv_iterate](BCvIterate.lean#L25) counts the misses in the same scan. [bcv_rare_add](BCvRare.lean#L40) makes a zero count require all the hits together. The exceptional counts can be paid for at twice the requested scale at each step. [bcv_often](BCvOften.lean#L22) and [bcv_small](BCvSmall.lean#L70) give the first-sum test. [bcr_same](../bsd-crossing/BCrUp.lean) carries it through every divisor pass.

The same saving also leaves room for the prescribed number of passes at a prime, even with no previously chosen points. [bcv_powers](BCvPowers.lean#L23) supplies the prime-power bound previously obtained using free marks. This replaces the independence input to the linear bound and to the construction of simultaneous intervals. The [spacing assertion](../bsd-opposite/BOpSlice.lean#L22) still contains a conditional conclusion about later successful passes.

## What remains to prove

[BCvGaps](BCvGaps.lean#L21) says that for each magnification $m$ there are a gap bound $L$ and a cutoff such that every later $N$ has a successful positive endpoint $i$ with $0\le N-i\le L$. Success means $m|T_j(i)|\le i^2$ at the depth $j$ being tested. The bound may depend on $m$. The [proof](BCvGaps.lean#L71) asks for gaps at $2m$ and uses the first-sum test to pay for those last at most $L$ increments. One [residue class per scale](BCvGaps.lean#L128) is sufficient as well.

The interval conclusion controls the deviation from $T_j(z)+kP_j(z)$ on a prescribed finite block. It leaves the actual start $T_j(z)$ unrestricted. For example, the existing scan on $(A,B)=(-1,0)$ at $N=1000$ reads

| Depth | $P_i(1000)$ | $T_i(1000)$ |
| ---: | ---: | ---: |
| 0 | 9 | 2,432 |
| 1 | 912 | 441,832 |
| 2 | 6,447 | 2,939,628 |
| 3 | 26,830 | 11,685,510 |

At depth two the first sum fits inside the square at scale one and the second exceeds it. One endpoint cannot decide an eventual bound. At depth zero [bu_begin](../bsd-general/BUChain.lean#L34) already supplies the empty chain. The second-sum bound is still needed there. At positive depth both directions of the general comparison remain open. Does [an updated chain](../bsd-general/BUChain.lean#L19) of length $j$ exist exactly when the successful double totals for the same row have bounded gaps at every scale at depth $j$?

## Checking the proof

From `concise-ch2-cp2-rh`, the guarded commands are

```sh
python3 -B bsd-collisions/check_collisions.py --build
python3 -B bsd-collisions/check_collisions.py --replay
python3 -B bsd-collisions/check_collisions.py --inventory
python3 -B bsd-collisions/test_collisions.py -v
python3 -B bsd-collisions/readings.py -v
```

The build may reuse matching objects. Replay compiles the sources afresh and checks the proofs in an empty kernel. The inventory compares saved evidence. The [checker](check_collisions.py) checks the original input binders, records which proofs must be used directly, and excludes independence and the second-sum test from the first-sum proof. [Finite readings](readings.py) are separate checks with no role in Lean.

### Recorded verification

[The fresh replay](../verification/bsd-collisions/replay.txt) rebuilt 1,388 sources. On 19 intermediate guard stops the runner discarded the output and repeated the source under the same limit. The empty kernel accepted 10,140 declarations and rejected a deliberately corrupted copy of `bcv_return`. The general proof used 6,888 declarations including 5,510 theorems without `Nat` or the concrete field model. The [inventory](../verification/bsd-collisions/summary.json) includes 7,951 theorem statements with the model.

The dependency checks apply to the individual proofs. The wrapper also retains the earlier conditional results, so its dependency graph contains the earlier rank statements. The 1,081 declarations reachable from `bcv_first` include none of `BUIndependent`, `BUAdvance`, `BKMarks`, `BOThin` or `BOFades`. The spacing result `bcv_slice` still mentions growth inside the conditional part of `BOpSlice`.
