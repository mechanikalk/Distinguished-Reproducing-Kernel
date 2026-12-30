# What survives a prime intersection?

[The general internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open. The new result is that **one fixed restriction of the coefficients retains the eventual growth test at every depth**. Even the two cubes on either side of an actual independent insertion give the same restriction. The [finite estimates](BJtBand.lean#L21) below apply whether or not such an insertion exists.

## Where the choices enter

The [locked input](../polarization/RHPolarSelection.lean#L46) does not mention a cubic or a rank. The existing [question](../bsd-general/BUClaim.lean#L20) chooses short cubics, line closure, and a size test on double sums. The proofs here do not assert that these are the only questions one can ask. Fix one equation. [bu_mask](../bsd-general/BUMask.lean#L25) determines its mask up to row agreement. [bu_reading](../bsd-general/BUReading.lean#L35) determines the prime counts and the signed totals at each depth. No adjustable prime weight occurs.

[The last insertion](BJtPair.lean#L34) starts with independence at depth $i+1$. It obtains an actual point $(x,y)$ passing [BUFree](../bsd-general/BUSpan.lean#L41) over the preceding family $C$. The following requirements apply together.

* The marked list changes from $F$ to $F$ with $(x,y)$ inserted. The family changes to the span of $C$ and $x$.
* The new cube is the [direct doubling](../bsd-cube/BCuDouble.lean#L23) of the old cube centered at $(x,-y)$. Both cubes are fixed before any depth-$i$ representative $G$ is supplied.
* For **every** such $G$, the next row is $D G$, where $D$ is the original divisor sum. The same point passes [the tests on all positive powers of two](../bsd-signal/BSgMeet.lean#L22) on that row.
* Outside one common finite exclusion, [the prime jump](../bsd-paired-powers/BPyStep.lean#L22) in the second difference of the total increases by one. At each of those very primes the remaining affine count drops by $2^i$. The number of corners rises by $2^i$. [Compensation](../bsd-prime-intersection/BIcBalance.lean#L22) gives the identical signed prime reading $a_p=p+1-N_p$ before and after the insertion.

These statements require a genuine last insertion. Prime counts alone give no witness to the nested universal test in [BUFree](../bsd-general/BUSpan.lean#L41).

### A check on the information lost by a count

A [separate existing theorem](../bsd-remainders/marks/BMkReturn.lean#L21) compares two marks on every curve $y^2=x^3+k(4k+1)x$ for positive $k$. The first mark fails the freedom test. The second passes it. At **every** prime retained by the equation, deleting either mark leaves the same count and fits the same first divisor pass. The [position sums differ](../bsd-remainders/marks/BMkCompare.lean#L21).

For $k=1$ the equation is $y^2=x^3+5x$. At $p=7$ the [cell index](../bsd-local/BQCell.lean) is $1+x+7y$ on residue representatives. There are seven affine cells.

| Mark | Residue | Cell index | Count left | Sum of indices left | Free over the empty family |
| --- | --- | ---: | ---: | ---: | --- |
| $(0,0)$ | $(0,0)$ | 1 | 6 | 127 | No |
| $(1/4,9/8)$ | $(2,2)$ | 17 | 6 | 111 | Yes |

This distinguishes the two proposed witnesses on **one equation**. The equation has a free point. The example rules out deciding whether a particular mark is free from those counts alone. It gives no counterexample to the existential rank equality.

## One divisor for all depths

In this section $F$ denotes the original coefficient sequence and $u$ for a [product of distinct primes](../bsd-prime-intersection/BIcPrime.lean#L18) outside the exclusion. To retain a reversible growth test use

$$
v=u\prod_{\substack{p\mid u\\ |F(p)|=1}}p,\qquad
H_v=D^i(\mathbf 1_{v\mid\cdot}F).
$$

The predicate on the index is applied **before** taking divisor sums. All multiples remain, including higher powers and mixed multiples. The decision to use the second power at signed units is a proof choice. [BJtMeet](BJtMeet.lean#L26) takes the least multiple satisfying those divisibilities. It is [unique up to row agreement](BJtMeet.lean#L30) and $u\mid v\mid u^2$. The old and new cube traces give the same $v$ as the original coefficient. The theorem allows every eligible $u$ and every representative of $v$. It does not claim that this rule is the only way to preserve growth.

[The fixed-divisor theorem](BJtFixed.lean#L21) proves for every depth $i$

$$
\operatorname{BOFades}(\mathbf 1_{v\mid\cdot}F,i)
\quad\Longleftrightarrow\quad
\operatorname{BOFades}(F,i).
$$

For example, $y^2=x^3-3x-4$ gives $a_5=-1$ and $a_7=2$. The rule takes $u=35$ to $v=175$ in either order. At depth one and endpoint 1,000 the double totals are $-30{,}065$ and $-16{,}772$ for the original and restricted inputs respectively. The theorem compares eventual smallness. Exact totals can differ.

### Why the restriction works

Let $S_p$ put the entries of a row at multiples of $p$, filling the other places with zero. Write $R$ for the original coefficients restricted so far. For a fresh prime, the [existing column](BJtColumn.lean#L21) and the [second reading](BJtSquare.lean#L23) give

$$
\begin{aligned}
R_{\rm new}&=S_p(a_pR-p S_pR) &&(|a_p|\ne 1),\\
R_{\rm new}&=a_p S_{p^2}\big(a_p(1-p)R-p S_pR\big) &&(|a_p|=1).
\end{aligned}
$$

The [column identity survives every divisor pass](BJtPass.lean). At zero trace the first line is a nonzero multiple of a spaced copy. For $|a_p|\ge2$ the [reverse argument](BJtReverse.lean#L59) bounds the earlier endpoints by descent, then decreases the bound one unit at a time. The signed-unit case has multiplier of magnitude $p-1\ge2$, since $2$ is already omitted. [bjt_test](BJtTest.lean#L54) supplies both implications. [bjt_induct](BJtInduct.lean#L58) proves the equivalence and the simultaneous prefix estimate for all finite products.

## What the bound says

Fix $d>0$, $s=d+1$ and the exclusion from the [existing gap estimate](../bsd-moving-prime/BMvBase.lean#L50). Write $T_G(n)$ for the double sum of $G=D^iF$ through $n$. If $u$ has $j$ prime factors, [the simultaneous estimate](BJtInduct.lean#L23) is

$$
\big(\forall b\le m,\ k|T_G(b)|\le r b^2\big)
\ \Longrightarrow\
\big(\forall n\le vm,\ s^j k|T_{H_v}(n)|\le d^j r n^2\big).
$$

For each $i,k$ with $k>0$, [bjt_band](BJtBand.lean#L21) supplies a threshold for $m$. Beyond it, whenever $m d^j\le s^j$, one has $k|T_{H_v}(n)|\le n^2$ throughout $n\le vm$. Products of sufficient length exist for each $m$. The same assertion holds for every qualifying product.

The order of the quantifiers matters. Increasing $m$ can require increasing $j$, which changes the restricted input. [BOThin](../bsd-order/BOThin.lean#L20) requires one fixed input and a bound for **every sufficiently late endpoint** at each precision. The equivalence for a fixed $v$ transfers that eventual property in either direction. It supplies no such tail by itself. In particular, the estimate already holds independently of a selection, so it does not by itself identify a new direction.

[bu_step](../bsd-general/BUClaim.lean#L37) isolates the outstanding obligations. Prove the initial size test and prove that one further divisor pass has small totals precisely when a further independent insertion exists. At the successor step the arithmetic question concerns the total of $DG$ at *all* late indices. The fact that its second difference at a retained prime changes by one does not establish this.

## Review of existing conjunctions

[The statement review](../verification/bsd-prime-recovery/review.txt#L28) finds 167 statements or definitions that reach both independence and the size test, including 19 where the two first occur together. [The ten theorem types naming BUBSD directly](../verification/bsd-prime-recovery/review.txt#L232) all give equivalences. A path through definitions establishes shared terminology. Checking the hypotheses and quantifier order is necessary to determine what follows.

The original [cubic difference](../bsd-general/BUGrid.lean#L18) feeds both the rational point test and the finite grid counts. Sharing that input fixes what is measured. To check whether joint results already give the rank equality, it matters which conditions are required on the same witness.

| Existing result | What would still need to be supplied |
| --- | --- |
| [bmd_rank](../bsd-depth-mass/BMdRank.lean#L40) and [bws_rank](../bsd-depth-signs/BWsRank.lean#L47) | Both assume fading. Under that premise they characterize independence by a run of tests. One still needs the run. |
| [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) | The joint event is equivalent to independence **and** fading. [Its definition](../bsd-moving-prime/BMvMeet.lean#L23) requires one cutoff that works for every later endpoint, with a size bound on the prime-omitted reading. |
| [bsx_joint](../bsd-span-tests/BSxJoint.lean#L23) | This also characterizes the conjunction. The [interval condition](../bsd-span-tests/BSxGrowth.lean#L22) puts the cutoff before the arbitrary interval endpoint. [bsx_force](../bsd-span-tests/BSxGrowth.lean#L35) already recovers fading from that condition alone. |
| [bjt_pair](BJtPair.lean#L34) | Independence supplies the point and its doubled cube. The conclusion compares two growth tests at the same depth. It leaves their truth open. |

Thus the direct doubling removes a possible mismatch in the witnesses. It does not permit replacing the interval condition by the observation of the same point at arbitrarily many primes.

## Verification

[The public theorem](BJtReturn.lean#L99) takes the original input, proves [BJtResult](BJtReturn.lean#L23) on the selected solution and then records it. [The closed instance](BJtModel.lean#L21) uses the concrete model. Only the local [preceding package](../bsd-prime-intersection/README.md) and this package are imported directly. The verification scripts compare the previous kernel, the actual input domains and the direct suppliers. They check that the new divisibility rule is independent of both rank tests.

From the project root, run these commands serially.

~~~sh
python3 -B bsd-prime-recovery/check_prime_recovery.py --build
python3 -B bsd-prime-recovery/replay_checked.py
python3 -B bsd-prime-recovery/test_prime_recovery.py -v
python3 -B bsd-prime-recovery/review_prime_recovery.py
python3 -B bsd-prime-recovery/readings.py
python3 -B bsd-remainders/marks/check_marks.py --inventory
~~~

[The guarded build](../verification/bsd-prime-recovery/build.txt) uses the shared compilation cache. [The replay](../verification/bsd-prime-recovery/replay.txt) checks source and object hashes before an empty-kernel replay of the full dependency closure. [The inventory](../verification/bsd-prime-recovery/summary.json), [joint statement review](../verification/bsd-prime-recovery/review.txt), [mutation and statement tests](../verification/bsd-prime-recovery/tests.txt), [baseline checks](../verification/bsd-prime-recovery/audit.txt) and [finite examples](../verification/bsd-prime-recovery/readings.txt) are recorded separately. The Lean proof consumes no numerical experiment.

All 14 regression tests passed. The [separate marks inventory](../verification/bsd-prime-recovery/marks.txt) matched the saved 7,408 theorem statements. That comparison used the saved kernel for the marks branch. It is independent of the new proof and was outside its fresh replay.

All 19 new Lean files compiled under the 9,536 MiB single-worker guard. Lean reported no axioms for the 39 new theorems and six definitions. The replay verified 2,020 compiled modules, checked the three binder domains against the original theorem, and rejected a corrupted proof. The general proof reaches 7,961 declarations including 6,445 theorems without the concrete field model or Lean natural numbers. The closed instance brings the totals to 11,213 declarations and 8,886 theorems.

The [inventory](../verification/bsd-prime-recovery/summary.json) records the inherited 82 host declarations, 14 project primitives and 13 generated recursors used in the general proof. Lean still supplies binding, predicate quantification, reduction and kernel checking. The [baseline log](../verification/bsd-prime-recovery/audit.txt) covers the datum lock, the saved thermodynamics checks and the byte comparisons with commit `4fe8bb34e`. The fresh replay here was for the BSD proof closure.

[Finite checks](readings.py) call the existing coefficient reader for five equations, including zero and both signs of a unit trace. Each final restriction has a nonzero sample in the tested range. The checks use all prime orderings, depths zero through four and every endpoint through 1,000. They check the exact local identity and prefix inequalities. They cannot test a claim about every eventual endpoint.
