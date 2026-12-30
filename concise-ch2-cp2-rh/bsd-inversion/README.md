# What can vary when we fix the equation?

**The two tests can be run on exactly the same row.** Lean proves this for every nonsingular short integral equation and every depth, including zero. It also proves that changing the presentation of that row preserves both tests. [The rank equality](../bsd-general/BUClaim.lean#L26) remains open.

Start at [BIvJoint](BIvJoint.lean#L24). For the shortest route through the proof, read [biv_project](BIvMatch.lean#L22), [biv_prime](BIvMatch.lean#L43) and [biv_joint](BIvJoint.lean#L47). The estimate below is a separate consequence.

## What the conjunction fixes

[The return theorem](BIvReturn.lean#L53) has the input of [polar_select](../polarization/RHPolarSelection.lean#L46). From the selected tables, it obtains **one frame before varying the equation**. The [projection](../bsd-block/BBProjection.lean#L22) reads both the rational zero test and the prime grids in that frame.

Fix $A,B$ and take $h=6(4A^3+27B^2)^2\ne 0$. Let $F$ be the original [coefficient](../bsd-general/BUReading.lean#L19). A divisor pass sends $F$ to $DF(n)=\sum_{d\mid n} F(d)$. Put $G=D^iF$.

The choice to ask about short integral equations, [line closure](../bsd-general/BULine.lean) and [the square bound](../bsd-order/BOThin.lean#L20) belongs to the formulation of the question. The uniqueness proof applies once these tests are specified. It makes no claim that the return equalities uniquely single out these tests among all possible observations.

1. **An actual candidate exists.** The proof supplies `BUReading`, `BBProjection` and $F(1)=1$. In particular $F$ has the required data, satisfies all [prime edges](../bsd-block/BBUnique.lean#L17) and has a reading at every count depth. Taking this very $F$ twice and the same pass on both sides instantiates the comparison.
2. **The mask and input cannot be tuned separately.** Evaluate the mask again and present the input by any normalized signed row satisfying all the edges. [Mask uniqueness](../bsd-general/BUMask.lean#L25) preserves each divisibility test. The edges then give the same values at every positive index, up to row agreement.
3. **Any single prime detects the depth within this class.** For the second presentation take $j$ passes and call the resulting row $H$. At every prime $p$, [the unit contributes once per pass](../bsd-order/BOPrime.lean#L55), so $G(p)=F(p)+i$ and $H(p)=F(p)+j$. Consequently $G(p)=H(p)$ exactly when $i=j$. This includes omitted primes. At two the original coefficient is zero and [the double total](../bsd-order/BOIndex.lean#L39) is $2+i$. These identities read how many passes we took. They give no decision as to how many pass the growth test.
4. **At that depth, keep the witnesses.** [The two scans](BIvSame.lean#L35) can use the very same output at every endpoint, for the original totals and for the totals with a fixed clearing wherever defined. In particular the same magnification and cutoff work. A [fitted list](../bsd-signal/BSgResidue.lean#L27) still fits and a rejected insertion stays rejected. [The ordered proof](BIvOrdered.lean) preserves each actual change of span and the terminal signed list. Different point choices may exist. No reordering or replacement is needed to transport a given choice.

## Which conclusion is missing?

At each depth the last clauses of [BIvJoint](BIvJoint.lean#L38) hold **together** for the same $H$.

| Original question | Equivalent observation on $H$ |
|---|---|
| `BUIndependent` at $i$ | `BSgRealize` at a reachable power-of-two threshold. There is an ordered selection passing the extension test over each successive span and the final list fits $H$. |
| `BOFades` at $i$ | `BOThin`. For every positive count $m$, a single cutoff works for $m\lvert M_H(n)\rvert\le n^2$ at all later $n$, where $M_H(n)=\sum_{u=1}^n(n+1-u)H(u)$. |

[The fit theorem](../bsd-signal/BSgFit.lean#L92) detects the length of a distinct signed list. [The ordered rule](../bsd-signal/BSgRank.lean#L22) separately tests each point over the actual old span. The growth test concerns the size of the **uncorrected** totals. We still need to prove that an ordered realization forces this size bound and that the bound produces some such realization.

The changing span is a restrictive condition. [A previous conjunction](../bsd-excursion/BExChecks.lean#L40) of tests on the prime cube at **every positive depth** is equivalent to having the first independent direction. In [the construction behind it](../bsd-excursion/BExControl.lean#L42) every corner passes over the original family. Choosing the outer mark first puts all the other corners in the enlarged family. The ordered test checks them there.

At depth zero the [empty selection](../bsd-signal/BSgRank.lean#L60) works on every equation. Even here the general bound on $M_F$ is a separate obligation. [bu_step](../bsd-general/BUClaim.lean#L37) isolates that base case and the equivalence at each next step.

The [paper's common rank argument](../../papers/bsd-compact-dual/tex/main.tex#L324) starts from a common span with a condition on its radical. [Its application](../../papers/bsd-compact-dual/tex/main.tex#L614) invokes agreement at the prime nodes. A common coefficient row establishes a shared input. Identifying both tests as measurements of the same dimension would require an additional proof. No such identification is assumed here.

## Where a bound loses the signs

For $y^2=x^3+8$ through index 8 the original nonzero entries are $F(1)=1$ and $F(7)=-4$. Hence $M_F(8)=8-2\cdot4=0$. A divisor pass gives the row $1,1,1,1,1,1,-3,1$.

For a spacing $d$ place each entry at $d$ times its index, leaving zeros elsewhere. Call the result $S_d$. At this same endpoint the eight totals of $S_d(DF)$ are

| $d$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $M_{S_d(DF)}(8)$ | 28 | 16 | 9 | 6 | 4 | 3 | 2 | 1 |

Remove the spacings divisible by 2, then by 3, 5 and 7. The intersection at 6 has been removed twice and must be restored once. The repeated factors at 4 and 8 introduce no extra subtraction. The exact result is
$$
28-16-9+3-4-2=0.
$$
The bound using all eight absolute values is 69. At endpoint 9 the original total is $-3$. [These finite checks](test_examples.py) illustrate where an estimate discards cancellation.

## What can be proved uniformly?

For a row $G$ write $V_t G$ for the same divisor pass retaining spacings coprime to $t$. This restricts the **spacings in the pass**. The original coefficient mask stays fixed. For a fresh prime $p$, [the signed identity](BIvStride.lean#L21) used in [biv_remove](BIvInverse.lean#L24) is

$$
 M_{S_d(V_{pt}G)}(n)+M_{S_{dp}(V_tG)}(n)=M_{S_d(V_tG)}(n).
$$

If $p$ already divides $t$, the reading is unchanged. For the bound, the two branches split the eligible spacings $d\mid r\mid dtp$ according to whether $dp\mid r$. Each is charged at most once. Taking $d=1$ and $t$ divisible by every count through $n$ [recovers the original total](BIvEnd.lean#L21). In ordinary notation [the finite estimate](BIvInverse.lean#L88) gives

$$
 |M_G(n)|\le\sum_{r=1}^n |M_{S_r(DG)}(n)|.
$$

Put $H_N=\sum_{r=1}^N 1/r$. Lean works with a positive clearing $L$ and the count $h=L H_N$. [The proof supplies them](BIvHarmonic.lean#L28), and [cross multiplication](BIvClear.lean#L22) shows that changing the clearing leaves the ratio fixed.

Suppose $G=D^iF$ and depth $i+j$ passes for some $j>0$. For every positive $m$, [biv_earlier](BIvEarlier.lean#L44) gives a cutoff for $N$ after which

$$
 m\,|M_{S_d(V_t G)}(n)|\le n^2 H_N^j
 \quad (1\le n\le N,\quad d,t\ge 1).
$$

One cutoff works for all the displayed choices, even when the primes and the spacing vary with $N$. [biv_original](BIvRate.lean#L43) includes the original $M_G(n)$. To see the cost of one pass, suppose that at each $1\le q\le n$ either $m|M_{DG}(q)|\le r q^2$ or $m|M_{DG}(q)|\le c$. [Interpolation](BIvPrice.lean#L21) bounds the contribution at spacing $d\le n$ by $rn^2/d+cn$. [Summing](BIvBudget.lean#L57) gives $(rH_n+c)n^2$. [The first step](BIvRate.lean#L57) doubles $m$ to absorb the finite exceptions once $H_N$ is large. [Subsequent steps](BIvEarlier.lean#L21) use the full prefix and need no new exception.

The factor $H_N^j$ grows. Thus this result controls every endpoint at a weaker scale. The earlier [crossing result](../bsd-crossing/README.md) controls the required scale on arbitrarily late intervals with no uniform bound on their starts. The two bounds together still leave the eventual square test open.

## Verification

The [empty-kernel replay](../verification/bsd-inversion/replay.txt#L5392) checked 9,948 declarations and rejected a corrupted copy of `biv_return`. The [general proof](../verification/bsd-inversion/summary.json) uses 6,696 declarations, including 5,347 theorems, without Lean natural numbers or the concrete field model. [biv_model](BIvModel.lean#L21) supplies a closed instance. All 42 new declarations reported no axiom dependencies. The guard discarded and rebuilt nine inherited outputs, with ten retries in total.

The inherited checker applies the existing [direct cycle patch](../audit/direct-cycle.patch) to temporary copies of two shear proofs. The three locked datum files match `4fe8bb34e` byte for byte. The [inventory](../verification/bsd-inversion/summary.json) records the patch and source hashes.

From the parent directory, use the shared guard for the incremental build and the full empty-kernel replay. The inventory command compares saved evidence. The two test files exercise the audit and finite examples.

~~~sh
python3 -B bsd-inversion/check_inversion.py --build
python3 -B bsd-inversion/check_inversion.py --replay
python3 -B bsd-inversion/check_inversion.py --inventory
python3 -B bsd-inversion/test_inversion.py
python3 -B bsd-inversion/test_examples.py
~~~
