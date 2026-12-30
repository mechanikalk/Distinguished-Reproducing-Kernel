# What the signed differences determine

**[BUBSD](../bsd-general/BUClaim.lean#L26) is still open.** The second signed difference determines the requested depth. All sufficiently late differences decide the growth test. The remaining implication in each direction concerns the existence of a chain of that length.

Read [the two conclusions](BObReturn.lean#L38) and [the exact remaining assertion](BObClaim.lean#L33) first. [The earlier review](../bsd-long/REVIEW.md) explains why requiring the test to identify each proposed point separately would be too strong.

## What was chosen

The [locked input](../polarization/RHPolarSelection.lean#L46) is unchanged. Fix a short equation, its mask $h$, the coefficient $F$ and an actual divisor layer $G=D^i F$. Here $(DG)(n)=\sum_{d\mid n}G(d)$. The double sum is $T_G(n)=\sum_{d\le n}(n+1-d)G(d)$.

We chose to inspect two adjacent cuts of the existing sum. The cuts are a proof device. The input supplies no new row, weight, denominator, set of primes or limiting assumption. [BObRead and BObEdge](BObBase.lean) use the original order operations. In integer notation, let $r\ge1$, $N=r(r+1)$, $c_r=r(r+1)(r+2)$ and set

$$
Z_r=T_{DG}(N-1)-\sum_{k\le r}\sum_{kd<N}(N-kd)G(d),
\qquad
\Delta_r=r^2Z_{r+1}-(r+2)^2 Z_r.
$$

[Existence and uniqueness](BObRead.lean) apply at every positive cut, up to agreement of rows. In particular the two readings of $Z_{r+1}$ in consecutive differences cannot be chosen independently.

## Two short checks

* At $r=1$ the sum beyond the first spacing is empty. Thus $Z_1=0$.
* At $r=2$, $Z_2=6G(1)$ and $Z_3=36G(1)+6G(2)$. Consequently $\Delta_2=24(2G(1)+G(2))$. The mask is divisible by two. The original input has $F(1)=1$, $F(2)=0$, so $G(1)=1$ and $G(2)=i$ by the repeated divisor rule. [bob_head](BObHead.lean#L22) proves $\Delta_2=24(2+i)$ using only rows. Its factor is the product $2\cdot3\cdot4$.

For example the second differences at depths zero, one and two are 48, 72 and 96 on **every** nonsingular equation. This calculation alone contains no information about which of those chain lengths occur on the particular curve.

## Why no coefficient can move

[Transposition](BObTranspose.lean) gives $Z_r=\sum_{d<r}W_r(d)G(d)$, where $W_r(d)=\sum_{k>r,\,kd<N}(N-kd)$. The term at $d=r$ vanishes because the first possible product equals $N$. For $d=r$ in the **next** cut, the [weight is nonzero](BObPivot.lean).

Starting at $Z_1=0$, the first $n$ differences fix the cuts through $Z_{n+1}$ by [positive cancellation](BObIntegrate.lean#L37). After the preceding $d-1$ rows agree, [bob_recover](BObRecover.lean) cancels their common contribution to $Z_{d+1}$ and then cancels the nonzero weight of $G(d)$. Conversely the two cuts needed at $d$ only read rows through $d$. Thus [bob_exact](BObExact.lean#L32) proves for every endpoint, including zero,

$$
(\forall r\le n,\ \Delta_r(G)=\Delta_r(H))
\ \longleftrightarrow\
(\forall d\le n,\ G(d)=H(d)).
$$

Indices in this display are positive and equality denotes row agreement. [bob_depth](BObExact.lean#L65) applies this at any prime, including an omitted prime, to layers of the same normalized coefficient.

## Growth on this same reading

For $1\le d\le r$ use $u=N\bmod d$. The two interpolation weights in [bob_weight_exact](BObWeight.lean) give

$$
2d W_r(d) = N(r-d)(r+1-d)+u(d-u).
$$

The error is between $0$ and $d^2$ and vanishes for $d\mid N$. [The exact main terms](BObCancel.lean) in the adjacent cuts cancel down to $2dc_r(r+1-d)$. Each scaled remainder is at most $2dc_r$ since $d\le r$ and $r+2\le 2(r+1)$. [bob_step](BObStep.lean#L22) cancels $2d$. [bob_cell](BObCell.lean) applies the same signed coefficient to both cuts. Taking the magnitude only on the error and adding gives [bob_balance](BObBalance.lean#L51),

$$
\big|\Delta_r-c_rT_G(r)\big|
\le 2c_r \sum_{d\le r}|G(d)|.
$$

For every actual layer [the first absolute sum](../bsd-magnitude/BMagShift.lean) is $o(r^2)$. [bob_fades](BObClaim.lean#L20) therefore shows that the original depth-$i$ growth test is equivalent to $\Delta_r=o(c_r r^2)$. Lean uses the quantified integer inequalities in [BObSmall](BObBase.lean). This step needs neither growth of the successor nor an extra vanishing reciprocal mean. The bound controls the **difference** of two signed quantities. It does not establish smallness of either quantity on its own.

## Where the conjunction stops

[bob_rank](BObHead.lean#L47) tests the length of an actual [BUChain](../bsd-general/BUChain.lean) against $\Delta_2$. [bob_claim](BObClaim.lean#L33) leaves exactly the question whether a chain of the length selected by $\Delta_2$ exists if and only if $\Delta_r=o(c_r r^2)$. A candidate has to meet the line-closure and freedom conditions at every insertion. Recovering $i$ from the signed row does not supply those points. The reverse direction also requires cancellation at all large endpoints from the existence of such a chain.

The proof of [bob_return](BObReturn.lean#L77) calls the original selection rule on its three domains. It records the conclusions only after their construction. The concrete model is confined to [bob_model](BObModel.lean).

## Check of the conjunctions

The [statement index](../verification/bsd-oblong/review.txt#L190) finds ten theorem types that mention `BUBSD` directly. All ten give equivalences. In [bsz_bridge](../bsd-saturation/BSzLaw.lean#L62) the independence comparison is on the right of that equivalence. To prove the left side one must still supply the right side. In [bam_joint](../bsd-amplification/BAmJoint.lean#L57) the free point comes with an equivalence between fading and a bound on a progression. Extracting that conjunct still leaves the bound.

The [proof dependencies](../verification/bsd-oblong/review.txt#L251) give a second check. The finite estimate and the reconstruction do not use either target predicate. The depth calculation uses neither a chain nor thinness. The proof of `bob_rank` uses the chain and no growth test. The proof of `bob_fades` uses no chain or freedom test. [bob_claim](BObClaim.lean#L33) puts them together at the same coefficient and depth, preserving the open implication. This is a review of the available proofs. It makes no claim that another derivation is impossible.

## Reproduce

Run these from the parent directory.

~~~sh
python3 -B bsd-oblong/check_oblong.py --build
python3 -B bsd-oblong/replay_checked.py
python3 -B bsd-oblong/check_oblong.py --inventory
python3 -B bsd-oblong/test_oblong.py -v
python3 -B bsd-oblong/readings.py
python3 -B bsd-oblong/review_oblong.py
~~~

The shared build and replay run serially under the project guard. The replay checks the cached compiler configuration, patched source, direct import signatures and object hash of every module before starting a new kernel driver. For a fresh source compilation and replay together use `python3 -B bsd-oblong/check_oblong.py --replay`. [The separate integer check](readings.py) computes the successor sum directly, subtracts the first spacings, and reconstructs 30 coefficients from 30 differences on each of four curves at eight depths. It supplies no data to Lean.

[The guarded build](../verification/bsd-oblong/build.txt) and [kernel replay](../verification/bsd-oblong/replay.txt) checked 1,756 compiled modules, including 25 here. The driver compared the three input domains to `polar_select` and rejected a corrupted proof. The general proof used 7,452 declarations including 6,007 theorems without Lean natural numbers or the field model. With the closed model the empty kernel checked 10,704 declarations and 8,448 theorem statements. See the [inventory](../verification/bsd-oblong/summary.json), [tests](../verification/bsd-oblong/tests.txt), [datum checks](../verification/bsd-oblong/audit.txt) and [integer checks](../verification/bsd-oblong/readings.txt).
