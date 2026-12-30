# What remains when every prime entry is removed?

The [general internal equality](../bsd-general/BUClaim.lean#L26) remains open. The [recovery theorem](BPgRecover.lean#L59) answers a narrower question about freedom. **The full sequence of complementary totals determines both the original coefficient and the depth.** This holds even when comparing different short equations and even at depth zero. Once these totals are fixed there is no independent choice of prime values.

Read [BPgResult](BPgReturn.lean#L24) for the combined statement, [bpg_result](BPgReturn.lean#L58) for its proof and [bpg_return](BPgReturn.lean#L86) for the three original hypotheses of [polar_select](../polarization/RHPolarSelection.lean#L46). The proof retains [the earlier result on marked cells](../bsd-shallow/BHqReturn.lean) for the same origin, unit and solution. Membership is recorded after the proof. [bpg_model](BPgModel.lean#L21) supplies the closed model.

## A single layer

Let $F$ be the [original coefficient](../bsd-general/BULocal.lean) for the equation, $G_i=D^i F$, and write the [existing scans](../bsd-order/BOScan.lean) as

$$
DG(n)=\sum_{d\mid n}G(d),\qquad
T_G(N)=\sum_{n=1}^N(N+1-n)G(n).
$$

Take $t=1$ to remove all prime entries from $G_i$. More generally we can remove just the primes $p\nmid t$ for any fixed positive $t$. This allows the same calculation after any finite set of exceptions in a grid comparison. The coefficient's mask stays fixed. Write $P_tG$ for the entries at those primes, zero elsewhere. [BPgRest](BPgBalance.lean#L21) reads

$$
R_t(G;N)=T_{D(G-P_tG)}(N).
$$

The split occurs **before** the next divisor pass. In particular, $R_t$ contains the effects of the unit, every composite and each excluded prime divisor of $t$. Removing prime indices from the output sequence itself would give a different expression.

## Recovering the missing values

1. [bpg_rest](BPgRest.lean#L21) reverses the two running sums and the divisor pass. If two $R_t$ agree at all positive endpoints then the two layers agree at every index outside the removed primes. In particular they agree at every composite.
2. Fix a missing prime $p$. [bpg_witness](BPgWitness.lean#L37) finds a composite $k$ coprime to $p$ with $G_i(k)\ne 0$. The [existing first nonzero reading](../bsd-slices/BSlFirst.lean) supplies a prime or its square outside a prescribed support. Use it twice, first avoiding $p$, then avoiding $p$ and the first factor. The [product rule](../bsd-slices/BSlProduct.lean) makes the product nonzero.
3. Both $k$ and $pk$ survive. The two layers agree there. The same rule gives $G_i(pk)=G_i(p)G_i(k)$, so cancellation recovers agreement at $p$. [bpg_agree](BPgRecover.lean#L22) proves the equivalence with agreement of the entire layers.
4. The original coefficient is one at one and zero at two. Each pass adds one at two. [bo_recover](../bsd-order/BOIndex.lean#L55) reads the depth back and undoes the passes. Therefore for a nonsingular first equation and another masked equation

$$
R_t(D^i F)=R_t(D^j F')\quad\Longleftrightarrow\quad i=j\ \land\ F=F'.
$$

Here equality means agreement on positive counts up to row equality. It does not identify the equations or their rational point sets. The proof needs the whole sequence. An eventual growth bound need not supply even one of those exact entries.

For example, on $y^2=x^3+8$ remove every prime. In the [finite calculation](../verification/bsd-prime-growth/readings.txt), undo the three scans. At depth zero the entries at $25$ and $275$ are $-5$ and $0$, so the entry at $11$ is $0$. At depth one the entries at $4$ and $44$ are both $1$, so the entry at $11$ is $1$. Lean uses cancellation throughout.

## Where the multiplicity goes

The unit at one forces $G_{i+j}(p)=G_i(p)+j$ at every prime. For two lists of distinct live positions of lengths $i$ and $i+j$, [bpg_marks](BPgMarks.lean#L23) finds a single exclusion outside which the remaining grid count drops by $j$ and the second difference of the original total rises by $j$. Every independent selection supplies such a list by [bv_forget](../bsd-removal/BVPick.lean#L32). The counting result also works for lists that only have distinct live positions. The [existing free and dependent pair](../bsd-cancellation/BClPair.lean) shows why the line-span comparisons matter.

At the next divisor pass a prime contributes once for each multiple, including all intersections with other primes. Define

$$
\omega_t(n)=\#\{p\mid n:\ p\text{ prime},\ p\nmid t\},\qquad U_t=T_{\omega_t}.
$$

In Lean this is one divisor scan on [BPgUnit](BPgPrime.lean#L24) followed by the two ordinary running sums. Thus $\omega_1(30)=3$ while $\omega_6(30)=1$. [bpg_change](BPgChange.lean#L49) and [bpg_balance](BPgBalance.lean#L40) give the following exact identity at **every** endpoint, before any size assumption.

$$
T_{G_{i+j+1}}-T_{G_{i+1}}
=j U_t+R_t(G_{i+j})-R_t(G_i).
$$

For $t=1$, $i=0$, $j=1$, $N=1000$ the [example calculation](../verification/bsd-prime-growth/readings.txt) gives these signed changes.

| Equation | Prime contribution | Remaining terms | Whole |
|---|---:|---:|---:|
| $y^2=x^3+8$ | 1,023,166 | −52,402 | 970,764 |
| $y^2=x^3-7x+10$ | 1,023,166 | −1,002,384 | 20,782 |
| $y^2=x^3-x$ | 1,023,166 | 1,474,630 | 2,497,796 |
| $y^2=x^3-x+1$ | 1,023,166 | −238,038 | 785,128 |

## Growth at all sufficiently large endpoints

[bpg_growth](BPgGrowth.lean#L23) proves that for every fixed $t>0$ and every nonnegative count $K$ there is a cutoff after which $U_t(N)\ge K N^2$ at **all** endpoints. The cutoff is independent of the equation and depth.

* [bpg_sparse](BPgSparse.lean#L58) picks finitely many new primes avoiding $t$ so that eventually at most half the prefix avoids them all. The estimate uses the existing periodic count.
* [bpg_hit](BPgBlock.lean#L46) proves that each index outside that exceptional part contributes at least one new prime divisor. [bpg_cover](BPgCover.lean#L54) sums the inequality. [bpg_prefix](BPgPrefix.lean#L25) repeats the argument after excluding the new primes too. The prime sets are disjoint. Their multiples can overlap, and the divisor scan adds the multiplicities. The first running sum eventually dominates every fixed linear multiple.
* [bpg_lift](BPgLift.lean#L68) uses the exact increase of the square to pass to the second running sum. Doubling the cutoff absorbs the initial part.

If $j>0$ and **both** depths $i+1$ and $i+j+1$ fade, [bpg_forced](BPgForced.lean#L24) proves that for every $K$ eventually

$$
R_t(G_{i+j};N)+K N^2\le R_t(G_i;N).
$$

The proof reserves two extra squares for the two signed totals. It does not assume either remainder has a prescribed sign. The two fading hypotheses are explicit in [the combined statement](BPgReturn.lean#L24). This necessary consequence does not prove fading at either depth.

## What the conjunction still needs

| Fixed in the comparison | What the proof forces |
|---|---|
| The same unit, equation, normalized prime rules and depth | [BIvJoint](../bsd-inversion/BIvJoint.lean#L24) already fixes the coefficient and every endpoint of the double total. |
| Only the complementary totals at all endpoints, with a common $t$ | [bpg_recover](BPgRecover.lean#L59) fixes the depth and original coefficient even across masks and equations. |
| Two marked lists at the matching depths | Their grid counts see the length difference. Span comparisons are still needed to recognize independence. |
| Fading of both whole totals at two distinct positive depths | The complementary contribution decreases by more than any fixed square multiple eventually. |

The [point test](../bsd-shallow/README.md) uses actual positions and comparisons of nested spans. The [growth test](../bsd-order/BOThin.lean#L20) requires that for every positive $m$, eventually $m|T_{G_i}(N)|\le N^2$ at all endpoints. Recovery rules out tuning the prime part while preserving the exact remaining sequence. It supplies no rate for the cancellation in that sequence. A proof still needs the depth-zero estimate and the two directions of [the step equivalence](../bsd-general/BUClaim.lean#L32). In particular the zero-length chain alone supplies no estimate, and a point count alone does not produce a fixed free point.

### Review of the joint claims

The [kernel statement review](../verification/bsd-prime-growth/review.txt#L28) traces references through definitions as well as direct mentions. The following distinctions matter when trying to close the proof.

* [bam_joint](../bsd-amplification/BAmJoint.lean#L25) supplies a free insertion together with an equivalence between fading and a bound on selected cuts. Obtaining that equivalence still leaves the bound to prove. The same distinction applies to [BCnSample](../bsd-center/BCnSample.lean#L37).
* [bmd_rank](../bsd-depth-mass/BMdRank.lean#L40) and [bws_rank](../bsd-depth-signs/BWsRank.lean#L47) take fading as an argument. Each gives a test for the chain under that assumption. Applying the reverse implication requires an actual successful run of the test.
* [broot_each](../bsd-long/selection/BRootMark.lean#L70) rules out a proposed rule for **every individual point** in the presence of a free point and a root. It does not decide the existential rank question.

The [proof dependencies](../verification/bsd-prime-growth/review.txt#L413) show that the growth and recovery proofs use neither fading nor independence. The decrease proof uses smallness at both depths. The [ten direct references to BUBSD](../verification/bsd-prime-growth/review.txt#L208) in theorem statements are equivalences. This review did not find a supplier for the missing implications. A dependency search cannot exclude a new proof.

## Verification

From the parent directory the following commands use the shared guard for Lean.

~~~sh
python3 -B bsd-prime-growth/check_prime_growth.py --build
python3 -B bsd-prime-growth/replay_checked.py
python3 -B bsd-prime-growth/check_prime_growth.py --inventory
python3 -B bsd-prime-growth/test_prime_growth.py -v
python3 -B bsd-prime-growth/readings.py
python3 -B bsd-prime-growth/review_prime_growth.py
~~~

Replay needs the pinned local sources, preparation patch, compiler, flags and checked build cache. The optional finite calculations supply no premise to Lean. The only concrete tower indexed by Lean natural numbers is used in the closed model.

[The guarded build transcript](../verification/bsd-prime-growth/build.txt) covers four incremental runs. All 44 declarations in the 19 final modules have empty axiom reports. The second run also lists an earlier version of BPgRest and an exploratory BPgTwice. The third run rebuilt BPgRest. The final proof uses the composite witness at all depths and omits BPgTwice.

An initial replay stopped when the guard's process query timed out. The [successful fresh replay](../verification/bsd-prime-growth/replay.txt) used the same 9,536 MiB guard. It verified 1,904 compiled modules, checked the three input domains against polar_select, replayed 10,997 declarations in an empty kernel, checked 8,704 theorem statements and rejected a corrupted bpg_return. The general proof contains 6,263 theorems without Nat. The [inventory](../verification/bsd-prime-growth/summary.json), [14 package tests](../verification/bsd-prime-growth/tests.txt) and [datum and thermal checks](../verification/bsd-prime-growth/audit.txt) passed. The [finite diagnostics](../verification/bsd-prime-growth/readings.txt) verified 336,336 endpoint identities and 4,404 recoveries where both composite indices lay within the sample.
