# What does one more direction change?

The [internal rank equality](../bsd-general/BUClaim.lean#L20) is open. For a fixed equation, an actual free insertion gives $2^i$ new cells when the old cube has depth $i$. Each cell offers a way to make the **same one-step enlargement**. All those replacements work with one descent and the same signed readings. The growth estimate below bounds the error of recovering a total from two of those readings. The size of the total itself remains to be proved.

## Start with one difference

Read $x^3+Ax+B-y^2$ on the solution of [the original datum](../polarization/RHPolarSelection.lean#L46). [BUPoint](../bsd-general/BULine.lean#L19) asks for a rational pair with blank difference. [bu_detect](../bsd-general/BUDetect.lean#L21) already tests that **same pair** across retained primes. [BUClosed](../bsd-general/BULine.lean#L44) requires closure under row agreement and lines. [BUFree](../bsd-general/BUSpan.lean) tests for strict intermediate spans over the old family.

The other reading counts the passing cells and adds one for infinity. For this equation the [mask](../bsd-general/BUMask.lean#L18) is $h=6(4A^3+27B^2)^2$. [BUCoeff](../bsd-general/BULocal.lean) uses those counts in the existing prime update. The [coefficient](../bsd-general/BUData.lean#L45) is unique up to row agreement. [BUReading](../bsd-general/BUReading.lean#L20) supplies every depth and shows that the exact double totals recover the depth. At a retained prime the value after $i$ divisor passes is $1+p+i-N_p$, where $N_p$ includes infinity.

The definition of the question specifies which two readings to compare. The public proof uses no independently supplied lattice, growth law or selection of a prime for each direction. It does not establish that these definitions are the only possible readings of the input.

The [paper’s local agreement](../../papers/bsd-compact-dual/tex/main.tex#L585) attaches the two evaluations to the same curve at each prime. The [rank argument](../../papers/bsd-compact-dual/tex/main.tex#L324) concerns a common finite span and its evaluated forms. Applying it in [the final step](../../papers/bsd-compact-dual/tex/main.tex#L606) requires showing that both evaluations measure rank on that span. In Lean the two definitions meet at the same cubic difference. The new span equality below identifies the span of the replacement points with the span of the original points. It does not identify the order measured by repeated divisor sums with that span's rank. See the [coordinate interpretation](../bsd-general/IDENTIFICATION.md).

## Keep the positions

For $y^2=x^3-7x+10$ at $p=7$, the [finite check](readings.py) uses the index $1+a+pc$ of a cell with residues $(a,c)$.

| Removed cells | Number left | Sum of indices left |
| --- | ---: | ---: |
| 17, 19, 37 | 9 | 275 |
| 16, 19, 38 | 9 | 275 |

Even both aggregates together can lose the identities of the removed cells. This check uses two triples of points on one cubic. It makes no assertion of independence for either triple.

[The joint result](BQtPair.lean#L23) fixes the earlier family $C$, the earlier marks $F$ and the last point $(x,y)$. It constructs the two cubes $R,S$ **before** quantifying over representatives of the coefficient layer $G$. For all primes outside a finite exclusion, [BQtFace](BQtFace.lean#L23) gives the following facts together.

* The exact difference of the two sets of remaining cells has count $2^i$. Its position sum plus the new residual sum equals the old residual sum.
* At every one of those positions, each representative $(a,b)$ in $S$ is free over $C$ and recovers exactly the span of $C$ with $x$. [The proof](BQtExchange.lean) uses the chord that put the point in that cube.
* Inserting $(a,b)$ into the original $F$ deletes that cell and changes the [second difference of the signed total](../bsd-paired-powers/BPyStep.lean#L22) at $p$ by one. Both whole cubes recover the original prime coefficient. Adding up the $2^i$ alternatives as independent increases would count the same enlargement more than once.

[The interval statement](BQtRoom.lean#L24) fixes a lower cutoff. For every finite upper endpoint and prime threshold it supplies one strict descent. [BSimRange](../bsd-simultaneous/BSimRange.lean#L24) supplies its ordinate $v$, opposite $z$ and a clearing $Dv=U$. At every positive ordinate $c$ in the interval, **all** prime divisors of $Dc+U$ qualify. Each such prime determines the ordinate within this interval. At that prime every fresh replacement from $S$ retains the same two deletion indices and gap for the descent. The descent may depend on the interval and threshold.

## What the adjacent signed readings force

Let $H$ be any divisor layer of the original coefficient. Let $P(c)$ and $T(c)$ denote its first and second sums. For adjacent positive ordinates $c,c+1$, take the observed indices minus one, $n=pc+a$ and $m=q(c+1)+b$. The [two spacing scans](../bsd-growth/BKBase.lean) give values $U_1,U_2$. Put $s=p-a-1$ and $t=b+1$.

$$
U_1=pT(c)-sP(c),\qquad U_2=qT(c)+tP(c+1).
$$

The [observation](BQtMix.lean#L22) reads the two spacings and their indices. [Uniqueness](BQtSame.lean#L20) fixes all three of $K=tp+sq$, $d=st$ and $Z=tU_1+sU_2$ up to row agreement. [The exact identity](BQtMix.lean#L33) follows from $P(c+1)-P(c)=H(c+1)$.

$$
Z=K T(c)+d H(c+1),\qquad K>0,\quad 0\le d\le K.
$$

[The error proof](BQtError.lean#L21) uses the [existing linear bound](../bsd-collisions/BCvPowers.lean) $|H(j)|\le L j$. Hence $|Z-KT(c)|\le K L(c+1)$. [BQtAccuracy](BQtAccuracy.lean#L22) gives a single cutoff for each precision $m_0$, independent of the two spacings, columns, and descent. On that tail it proves $2m_0|Z-KT(c)|\le Kc^2$ and both comparisons

$$
\begin{aligned}
2m_0|T(c)|\le c^2 &\ \Longrightarrow\ m_0|Z|\le Kc^2,\\
2m_0|Z|\le Kc^2 &\ \Longrightarrow\ m_0|T(c)|\le c^2.
\end{aligned}
$$

For example, $(1/4,23/8)$ gives lower ordinates 6 and 7 at primes 71 and 79. At depth two the [calculation](../verification/bsd-prime-positions/readings.txt) gives $21(1823)+52(2754)=5599(33)+1092(-3)$. The finite script checks five depths. It supplies no input to Lean.

## Where the proof stops

[bu_step](../bsd-general/BUClaim.lean#L37) separates two obligations. Already at depth zero the [empty chain](../bsd-general/BUChain.lean#L34) exists on every equation. The original signed total must satisfy [BOThin](../bsd-order/BOThin.lean#L20) on **every** sufficiently large endpoint at each precision. At later depths one must show that the next layer satisfies this estimate exactly when a free enlargement exists. Controlling the recovery error leaves $KT(c)$ in the identity. Even perfect recovery would still require a bound on $Z$ or $T(c)$ and the reverse implication to a free enlargement.

Two existing results might look like they prove more if we skip their premises.

* [bsx_joint](../bsd-span-tests/BSxJoint.lean#L23) gives a single history equivalent to the conjunction of independence and fading. Its [BSxSmall](../bsd-span-tests/BSxGrowth.lean#L22) requires the signed bound in the last line. The forward proof uses fading to provide that bound.
* [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) uses a single prime and observation at each endpoint. Its [BMvMeet](../bsd-moving-prime/BMvMeet.lean#L23) already includes the bound on that observation. Its reverse construction also uses the conjunction.

The [first-sum estimate](../bsd-collisions/BCvFirst.lean) bounds $P(c)$ on the square scale. The target tests $T(c)$ on that same scale. As a check on what one can infer from the estimate alone, the constant sequence 1 has $P(c)=c$ and $T(c)=c(c+1)/2$. This is an arithmetic illustration only. It is no counterexample for an equation.

The [public theorem](BQtReturn.lean#L51) preserves the binders of the original input and records [the proved result](BQtReturn.lean#L21). The accuracy theorem works for every layer without any independence hypothesis. The cube conclusions apply to every actual last insertion, with existence proved from independence at that depth. [The closed instance](BQtModel.lean#L21) uses the concrete model. No new hypothesis is added to the internal rank question.

## Short route through the proofs

| Question | Prior result used | New proof to inspect |
| --- | --- | --- |
| Which cells disappeared? | [Cube counts](../bsd-cube/BCuCount.lean#L47) and [agreement of traces](../bsd-prime-intersection/BIcBalance.lean#L22) | [Partition the original scan](BQtCells.lean#L20) |
| What can replace the last point? | [Chord exchange](../bsd-cube/BCuSpan.lean#L47) | [Same span](BQtExchange.lean#L30) and [same unit increment](BQtJump.lean#L23) |
| Can all replacements share one descent? | [Supply over an interval](../bsd-simultaneous/BSimSupply.lean#L25) | [Fix the whole cube](BQtColumns.lean#L36), [transport both deletions](BQtMove.lean#L21), [use every divisor](BQtRoom.lean#L36) |
| Which signed value is recovered? | [One spacing](../bsd-ordinates/BOrBalance.lean#L21) | [Next quotient](BQtNext.lean#L21), [eliminate the first sum](BQtResolve.lean#L21), [compare both bounds](BQtCompare.lean#L21) |

The replay counts 1,344 declarations for [bqt_pair](BQtPair.lean#L37), including 1,075 for [bqt_accuracy](BQtAccuracy.lean#L37). The public result also preserves the [earlier package](../bsd-prime-recovery/README.md). Neither of these two proofs uses its auxiliary restriction to multiples, the least divisor construction, or either side of the rank equality as an assumed theorem. The proof of the cube statement starts with a specific free insertion. The proof about the totals does not need that insertion.

## Verification

Run serially from the project root.

~~~sh
python3 -B bsd-prime-positions/check_prime_positions.py --build
python3 -B bsd-prime-positions/replay_checked.py
python3 -B bsd-prime-positions/test_prime_positions.py -v
python3 -B bsd-prime-positions/review_prime_positions.py
python3 -B bsd-prime-positions/readings.py
~~~

The only Lean imports are the local [predecessor](../bsd-prime-recovery/README.md) and modules of this package. [The checker](check_prime_positions.py) pins that predecessor and compares its declarations and proof records. The earlier public wrapper and closed instance are replaced by the current ones. The general proof uses no concrete field model. Lean still provides predicate quantification, binding, reduction, and kernel checking.

[Build](../verification/bsd-prime-positions/build.txt) · [Kernel replay](../verification/bsd-prime-positions/replay.txt) · [Inventory](../verification/bsd-prime-positions/summary.json) · [Statement review](../verification/bsd-prime-positions/review.txt) · [Regression tests](../verification/bsd-prime-positions/tests.txt) · [Baseline checks](../verification/bsd-prime-positions/audit.txt)

All 20 modules compiled under the shared 9,536 MiB guard. The 23 new theorems and seven definitions have empty axiom reports. The fresh replay verified 2,040 compiled modules and checked 11,242 declarations with 8,907 theorem statements, including the closed model. The general proof has 7,990 declarations and 6,466 theorems without Lean natural numbers. It inherits 82 host declarations, 14 project primitives and 13 generated recursors. The replay checked the three binder domains against `polar_select` and rejected a corrupted proof. The separate baseline checks reused the saved thermodynamics inventory and confirmed that the three input files match commit `4fe8bb34e` byte for byte.

All 15 regression tests passed, including checks of the common span, the order of the interval and prime quantifiers, the fixed coefficient layer, and the independence of the new proofs from earlier coefficient filters. The [joint review](../verification/bsd-prime-positions/review.txt#L20) finds 169 definitions or statements that involve both independence and smallness through their definitions. The [ten direct occurrences](../verification/bsd-prime-positions/review.txt#L232) of `BUBSD` in checked theorem types are all equivalences. This inventory is evidence about the checked proof closure. It gives no impossibility or independence result.
