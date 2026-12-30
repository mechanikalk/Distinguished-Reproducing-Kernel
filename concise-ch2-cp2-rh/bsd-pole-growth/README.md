# What fixes the signed prime entries?

The [general internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open.
The new [joint statement](BHwReturn.lean#L24) compares two readings of one grid.
An actual layer has to satisfy the [coprime product rule](../bsd-spacing/BSpFactor.lean#L99).
That restriction alone detects the effect of removing all the marked cells below.

The [paper's rank comparison](../../papers/bsd-compact-dual/tex/main.tex#L324)
assumes a common span and distinguishes its radical. Here the test is
whether two proposed readings obey the very same product relations. No
common rank or nondegeneracy is imported from that argument.

Fix one nonsingular masked equation. Write $F$ for its original coefficient,
$G_i=D^iF$ for its layer at depth $i$, and $I_s$ for the existence of a
[chain of length $s$](../bsd-general/BUChain.lean#L20). The
[original scans](../bsd-order/BOScan.lean) have the following ordinary notation.

$$
DG(n)=\sum_{a\mid n}G(a),\qquad T_G(N)=\sum_{n=1}^N(N+1-n)G(n).
$$

## One restriction on the same three entries

At a retained prime $p$ use the [largest radius](BHwMax.lean#L21) covering
both coefficients and satisfying the existing [width test](../bsd-cell-return/BCeWide.lean#L22).
The [box](../bsd-cell-return/BCeBox.lean#L21) uses a common positive denominator
at most $r$ and both numerators of magnitude at most $r$. Mark all pairs
in this box with a [pole at two](../bsd-cell-return/BCeGate.lean#L24).
In ordinary coordinates this means the reduced denominator of $x$ is even.
Take $L(p)$ to be the [number of marked hits](BHwLoss.lean#L22).
The [earlier tally](../bsd-cell-return/BCeCommon.lean#L27) works for all
sufficiently wide retained primes for the same box and every layer.
The choice to inspect this particular subset is exploratory. Two is
obtained by adding the unit to itself. No point, adjustable weight,
cutoff or extra equation is supplied to the theorem.

Read the number $a$ of remaining affine hits with the
[original grid scan](../bsd-tail/BARead.lean#L20).
The [remaining reading](BHwCut.lean#L22) $H_i(p)$ satisfies $a+H_i(p)=p+i$.
Off the eligible retained primes take $H_i=G_i$ and $L=0$.
[Recovering the original jump](BHwCut.lean#L32) proves $H_i=G_i+L$.
For $p\nmid k$, [bhw_cross](BHwCross.lean#L22) gives

$$
H_i(p)G_i(k)=G_i(pk)+L(p)G_i(k).
$$

This identifies exactly where the sign comes from at an intersection.
For $y^2=x^3-x+1$ the two signed hits $(1/4,\pm 7/8)$ first enter at
radius eight. The [finite check](../verification/bsd-pole-growth/readings.txt)
gives $L(9221)=2$. At depth zero the product changes by $-2$ at cofactor
$25$, by $16$ at $35$ and by zero at $4$. These are the changes that replacing
the prime entry alone would require. The actual composite entries stay fixed.

* [bhw_product](BHwCross.lean#L41) proves $I_1$ exactly when a coprime product
  fails for the remaining reading with **both** entries at $k$ and $pk$
  unchanged. The [composite witness](../bsd-prime-growth/BPgWitness.lean#L37)
  ensures that some $G_i(k)$ is nonzero, even at depth zero.
* [bhw_factors](BHwFactors.lean#L22) proves that $H_i$ obeys the existing
  [factor rule](../bsd-block/BBFactor.lean#L19) exactly when $\neg I_1$.
  In that case $H_i$ already agrees with $G_i$.
* [bhw_rigid](BHwRigid.lean#L23) compares $H_i$ even with a layer from
  another masked short equation. Agreement forces $\neg I_1$, the same
  depth, agreement of the original coefficients and agreement of the
  original layers. The converse also holds. The proof uses the
  [uniqueness from complementary entries](../bsd-prime-growth/BPgRecover.lean#L59).
  It makes no claim that equal coefficient rows identify the two equations.

## The growth forced by one direction

Define $V=T_{DL}$ and let $U_h$ be the double total of the number of distinct
prime divisors outside the mask $h$. The [unit at retained primes](../bsd-prime-growth/BPgPrime.lean#L24)
already occurs in the [change of depth](../bsd-prime-growth/BPgChange.lean#L49).
The [exact split](BHwSplit.lean#L36) gives

$$
T_{DH_i}(N)=T_{DG_i}(N)+V(N),\qquad DL(n)=\sum_{p\mid n} L(p).
$$

Here the last sum is over distinct primes. Thus the marked hits enter the
original signed total with a minus sign. Each hit is counted once per multiple.
The same $V$ works for every $i$.

[bhw_rank](BHwGap.lean#L61) proves three conditions equivalent.

1. $I_1$ holds.
2. At any prescribed depth there exists one endpoint where the two totals differ.
3. For every count $m$ there exists one bound $b$ such that at **every**
   depth $i$ and every positive $N\ge b$,

$$
T_{DH_i}(N)>T_{DG_i}(N)+mU_h(N).
$$

One direction gives [arbitrarily many hits](BHwLoss.lean#L70) away from
finitely many primes. Extending the mask to a multiple $t$ costs at most
$t N^2$ in the [unit comparison](BHwUnit.lean#L48), while
[$U_t$ eventually dominates every fixed multiple of $N^2$](../bsd-prime-growth/BPgGrowth.lean#L23).
Hence $U_h\le 2U_t$ eventually. [bhw_growth](BHwGrowth.lean#L57) applies
the hit bound before choosing any depth. Conversely, a single difference
[produces a nonzero summand](BHwSplit.lean#L56) and the corresponding
[pole supplies a first direction](../bsd-poles/BPoFirst.lean#L18).

## Which conjunction remains?

The [earlier index](../bsd-prefix-descent/CONJUNCTIONS.md) covers 31
places where the two tests first meet in a statement. Three further
cases are [bzk_rank](../bsd-finite-span/BZkRank.lean#L57), bhw_high
and bhw_peaks. The [review](../verification/bsd-pole-growth/review.txt)
covers all 34 in the present proof. In particular,

* [BBLayer](../bsd-block/BBLayer.lean#L33) derives
  [growth of weights](../bsd-block/BBGrowth.lean#L20) from any positive
  independent length. Fading is equivalent to a
  [bound on the signed remainder](../bsd-block/BBMiddle.lean#L19).
  A lower bound on a weight does not give that bound.
* [bsr_match](../bsd-span-growth/BSrMatch.lean#L74) obtains the supported
  rate and the measure from independence at the matching depth. The rate
  on the complementary positions appears in the second equivalence with
  independence **and** fading. Its estimate still needs proof.

The quantities $T_{DH_i}$ and $V$ are both determined. To prove
[fading at $i+1$](../bsd-order/BOThin.lean#L27) one still needs their
**difference** to be $o(N^2)$ in the internal test, for every positive
multiplier on an entire tail. Uniqueness gives no such bound by itself.

[bhw_high](BHwHigh.lean#L58) starts with thinness of $DG_i$.
[bhw_peaks](BHwPeaks.lean#L23) uses fading at $i+1$ or later to obtain
arbitrarily late squares with $|T_{DG_i}(N)|\le N^2\le U_h(N)$.
Under that hypothesis $I_1$ is equivalent to finding such squares with
$T_{DH_i}(N)>mU_h(N)$ for every $m$. With fading at $i+1$ itself,
$I_1$ is equivalent to that last strict bound holding on an entire tail
for each $m$. Neither implication supplies its own fading premise.

[Every positive chain gives the first direction](BHwPeaks.lean#L60).
The same growth conclusion thus follows at all positive lengths already
from one direction. To distinguish the next length the
[freedom test](../bsd-general/BUSpan.lean#L41) has to hold over the entire
enlarged family. The [earlier bounded reading](../bsd-finite-span/BZkRank.lean#L57)
recovers this test, while its late version retains a separate fading
conjunct. The [original step theorem](../bsd-general/BUClaim.lean#L32)
still requires the initial bound on $T_F$ and both implications at
every successor for the same $F$.

## Verification

[bhw_return](BHwReturn.lean#L99) uses the same input as
[polar_select](../polarization/RHPolarSelection.lean#L46).
The [proof](BHwReturn.lean#L65) precedes membership recording and
[the closed instance](BHwModel.lean#L21) uses that same theorem.
The [guarded build](../verification/bsd-pole-growth/build.txt) reports
no axioms for all 37 theorems and eight definitions across 16 new modules.
The [empty-kernel replay](../verification/bsd-pole-growth/replay.txt)
checked 2,296 compiled modules, 11,780 declarations and
9,337 theorem statements. The general proof has
8,528 declarations and 6,896 theorems.
Lean natural numbers and the concrete field model occur only in
the closed witness part. The inherited logical primitives and the Lean
kernel remain in the verification boundary.

The [joint review](../verification/bsd-pole-growth/review.txt) follows
statement types and definition bodies separately from proof dependencies.
The [tests](test_pole_growth.py) check that the measurements use neither
the rank predicates nor fading and that the conditional clauses retain
their hypotheses. They also check the 13 definitions and ten theorem
statements directly mentioning BUBSD. Each still gives an equivalence.
[Finite checks](readings.py) are separate from the Lean proofs.

Run from the project root in this order.

~~~sh
python3 -B bsd-pole-growth/check_pole_growth.py --build
python3 -B bsd-pole-growth/replay_checked.py
python3 -B bsd-pole-growth/test_pole_growth.py -v
python3 -B bsd-pole-growth/review_pole_growth.py
~~~

The replay verifies all cached objects and creates a fresh kernel driver.
The checker's `--replay` option rebuilds the entire closure from source.
Both routes use the shared guard.
