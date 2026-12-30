# What can one arithmetic sum see of a free choice?

The [general internal BSD equality](../bsd-general/BUClaim.lean) remains open. One test on the same arithmetic row now has two readings. **At a prime endpoint it detects which new slice of the prime cube to use. Across all endpoints its signed average must vanish whenever two consecutive layers pass.** A positive independent depth supplies the prime reading. Getting the required cancellation from the independent choices is still open.

The [public theorem](BCnReturn.lean) keeps the original input of [polar_select](../polarization/RHPolarSelection.lean#L46) and includes the [earlier results](../bsd-bounds/README.md). The question about extending the prime cube suggested checking what is still visible when one accumulates the original entries. We use the reciprocal prefixes already present in [the spacing calculation](../bsd-spacing/BSpMix.lean). We keep the same [projected cubic](../bsd-block/BBImage.lean), mask and coefficient $F$. Write $G=D^i F$ where $(DG)(n)=\sum_{d\mid n}G(d)$.

## Two readings of one row

Use $M_G(n)=\sum_{d=1}^n(n+1-d)G(d)$ for the original double total. The [test](../bsd-order/BOThin.lean) is $M_G(n)=o(n^2)$. Put

$$
P_j=\sum_{d=1}^j\frac{G(d)}d,\qquad
A_n=\sum_{j=1}^n P_j,\qquad
S_n=\sum_{d=1}^n\frac{M_G(d)}{d(d+1)(d+2)}.
$$

These formulas describe whole rows in ordinary notation. For $A_n$ choose a positive count $l$ divisible by each $d\le n$. Read the original double total of the entries $(l/d)G(d)$. For $S_n$ [choose a count](BCnMass.lean) divisible by each product of three consecutive factors. Cubing a common multiple through $n+2$ suffices. [Existence of the first reading](BCnDecide.lean) uses just the two scans. Each entry, quotient and total is determined up to row agreement for fixed inputs. Clearing counts need not be unique. The estimates hold for every allowed reading. [Enlarging a clearing count](BCnEnlarge.lean) scales the first reading by the same factor.

* [BCnAverage](BCnAverage.lean) asks for $A_n/n\to0$. At each positive magnification $k$, eventually $k|l A_n|\le ln$ for every permitted $l$.
* [BCnZero](BCnZero.lean) asks for $S_n\to0$, with $k|l S_n|\le l$ eventually.

### The endpoint at a prime

At $n=p$ prime we can [choose](BCnResidue.lean) $l=pm$ with $p\nmid m$. All contributions at earlier indices are multiples of $p$, since $d<p$ and $d(l/d)=pm$. The last entry has weight one. Thus

$$l A_p\equiv mG(p)\pmod p.$$

For $i>0$ an [independent chain](BCnMark.lean) supplies a last free enlargement and $i$ marked points. Away from finitely many primes, let $c$ count the remaining affine cells. The [marked grid](../bsd-spacing/BSpMarked.lean) gives $c+G(p)=p$. The earlier [bound on a prime column](../bsd-bounds/BGrInitial.lean) gives $G(p)=F(p)+i\ge -p+i$. The free enlargement supplies [one extra mark](../bsd-growth/BKMarks.lean) for the upper bound $G(p)+1\le p$. Combining [both strict bounds](BCnSmall.lean) and [cancelling](BCnDecide.lean) the factor prime to $p$ gives

$$
p\mid l A_p\quad\Longleftrightarrow\quad G(p)=0\quad\Longleftrightarrow\quad c=p .
$$

If the test succeeds, the [first nonzero power](../bsd-slices/BSlFirst.lean) is $p^2$ with negative coefficient. Otherwise it is $p$. In both cases the chosen factor [extends every compatible pattern](../bsd-slices/BSlFork.lean) into two disjoint slices which retain all subsequent growth tests.

The dependence on the rational choices is precise. The same calculation works at **every positive depth** for a list of distinct marks if there is any one free enlargement. The marks can even come from that single enlargement by [bk_marks](../bsd-growth/BKMarks.lean). This local branch rule therefore cannot by itself count free choices. The proof uses no smallness assumption on either row.

### The same sum over growing endpoints

For any signed whole row with entries defined and single valued on positive counts we prove

$$
\begin{aligned}
 A_n=o(n)&\ \Longrightarrow\ M_G(n)=o(n^2),\\
 M_G(n)=o(n^2),\quad M_{DG}(n)=o(n^2)
 &\ \Longrightarrow\ S_n\to0,\quad A_n=o(n).
\end{aligned}
$$

Consequently, **if the next layer passes**, [the previous layer passes exactly when its signed reciprocal mean tends to zero](BCnDescent.lean). [The same equivalence](BCnLayer.lean) holds if the mean is computed on *any one* fixed nonzero slice of the prime cube. The reason is that [both tests on the slice](../bsd-slices/BSlActive.lean) agree with the corresponding original tests. Each cutoff may depend on the fixed slice. This does not give a cutoff uniform over expanding sets of primes.

There is also a direct [sampling result](BCnSample.lean) with no assumption that the next layer passes. At an independent depth, or at any depth once there is a free enlargement, the earlier bound $|G(n)|\le Kn$ survives every selection of exponents with the *same* $K$. [Recover the full test](../bsd-bounds/BGrRecover.lean) on that slice by reading its totals only at multiples of $q^k$ between $q^{2k}$ and $Cq^{2k}$ for every fixed band $C$. The base $q>1$ and fixed exponents are independent choices. The nonzero entry of the slice then returns the original test.

## Where the cancellation comes from

The first implication follows from [the exact inverse identity](BCnBackwardRun.lean)

$$
 M_G(n)=n A_n-2\sum_{j<n} A_j.
$$

For any fixed $k$, use the bound at $3k$ on the late terms. The finite initial part is [absorbed](BCnBackwardBound.lean) by taking $n$ sufficiently large. [Cancelling](BCnBackward.lean) the common multiple gives $k|M_G(n)|\le n^2$.

For the other direction consider the contribution of one spacing. Write

$$
 T_d(n)=\sum_{1\le j\le n/d}(n+1-jd),\quad
 L_d(n)=\sum_{r=1}^n T_d(r),\quad
 C(n)=L_1(n).
$$

For $b=d+1$, $c=d+2$ put $J_d=L_d-2L_b+L_c$. [Reordering](BCnAbelFold.lean) and [summing by parts twice](BCnAbel.lean) gives an exact identity including the final endpoint

$$
 \sum_{r\le n}M_{DG}(r)=\sum_{d\le n}G(d)L_d(n)=\sum_{d\le n}M_G(d)J_d(n).
$$

The important estimate is [uniform in the spacing](BCnKernel.lean)

$$
 |dbc\,J_d(n)-2C(n)|\le4c n^2.
$$

* Before $d$ the difference is zero and at $d$ it is one. At $n\ge b$ the [increment from $n-b$](BCnShift.lean) equals $V_d(n)=T_d(n)-T_c(n+1)$.
* [Stepping by $d$](BCnVRise.lean) gives $V_d(r+d)-V_d(r)=\lfloor(r+1)/c\rfloor+1+\lfloor r/c\rfloor$. Descent gives [the estimate](BCnV.lean) $|dc V_d(n)-2T_1(n)|\le 2cn$.
* The [difference](BCnTriangle.lean) $C(n)-C(n-b)$ is within $cbn$ of $b T_1(n)$. Thus [one step](BCnStep.lean) costs at most $4cbn$. Descent by $b$ suffices because $bn\le n^2-(n-b)^2$.

Multiply the estimate by $|M_G(d)|/(dbc)$. For large $d$, the earlier test bounds $4k|M_G(d)|$ by $d^2$, giving a cost at most $n^2$ per term after magnification by $k$. The finitely many earlier indices contribute a fixed multiple of $n^2$. Thus [the accumulated discrepancy](BCnMix.lean) between $\sum_{r\le n}M_{DG}(r)$ and $2C(n)S_n$ is $o(n^3)$. If the next test succeeds, [the first sum](BCnSum.lean) is itself $o(n^3)$. Since [$6C(n)\ge n^3$](BCnVolume.lean), [cancellation](BCnAdjacent.lean) gives $S_n\to0$.

Finally [the exact endpoint relation](BCnMean.lean)

$$
 (n+2) A_n=2(n+2)(n+1)S_n+M_G(n)
$$

uses both estimates. [It yields](BCnForward.lean) $A_n=o(n)$ without assuming that $P_j$ converges or has a fixed sign.

## What remains open

[bu_step](../bsd-general/BUClaim.lean) requires the original test at depth zero and the equivalence of the next successful pass with a free enlargement at each depth. The empty chain alone has yet to supply the first estimate. A proof of $A_n=o(n)$ would suffice at zero, but also forces extra cancellation that has only been derived with a successful next pass. It cannot be assumed for all equations at depth zero. A fixed positive magnification with arbitrarily late violations of the original test at zero would refute the target. At positive depth a mismatch between an available enlargement and the next test, in either direction, would also refute it. No such mismatch has been shown.

## Finite checks

The [integer checks](readings.py) exercise 30 rows from six equations and 9,506 spacing and endpoint pairs. For $y^2=x^3-x$ at depth two the two marked abscissas $0,1$ [fail the independence requirement](../bsd-slices/BSlControl.lean). Both branches of the local calculation still occur.

| Prime $p$ | Unmarked cells $c$ | $l$ | $l A_p$ | Selected factor | Coefficient |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 5 | 60 | 750 | 25 | −2 |
| 7 | 5 | 420 | 8800 | 7 | 2 |

Three synthetic rows test the distinctions. A unit impulse has $M_G(n)=n$ and $A_n=n$. Alternating reciprocal prefixes can have a bounded running sum while each has magnitude one. Prescribed alternating totals with quadratic size give $S_n=(-1)^{n+1}/(n+2)$ from $n=2$ onward, so discarding the endpoint term would lose the growth obstruction. These finite checks do not certify any eventual bound.

## Verification

Run from the parent directory.

~~~sh
python3 -B bsd-center/check_center.py --build
python3 -B bsd-center/check_center.py --replay
python3 -B bsd-center/check_center.py --inventory
python3 -B bsd-center/test_center.py -v
~~~

The [fresh replay](../verification/bsd-center/replay.txt#L4651) rebuilt 1,076 modules, including the 45 here. The single-process guard discarded and retried 31 object writes. Lean reported no axioms for all 80 new theorems and 20 definitions. The checker compared the three binder domains of [bcn_return](BCnReturn.lean#L53) to those of the locked theorem and rejected a corrupted proof. The direction, view and selection files matched `4fe8bb34e` byte for byte.

The [inventory](../verification/bsd-center/summary.json) records 6,113 declarations and 4,882 theorems in the general proof, without Lean natural numbers or the field model. The only direct import from outside this package is [BGrReturn](../bsd-bounds/BGrReturn.lean). It brings the earlier curve, count, row and scan proofs and their prepared base archive. The inherited foundation includes 82 host declarations, 14 project primitives and 13 generated recursors. Lean still supplies types, propositions, binding, predicate quantification, reduction and kernel checking. Elimination of these dependencies remains open.

The [closed instance](BCnModel.lean) starts from the concrete tower in `polar_closed`, recovers the input via `polar_recover` and applies the general theorem. The recording rule is used only after the mathematical result is proved. With the instance, the empty kernel checked 9,365 declarations including 7,323 theorems. This witnesses the datum. The conditional clauses in [BCnResult](BCnReturn.lean#L21) retain their hypotheses.

All [eight tests](test_center.py) and 569 inherited regression tests passed. The finite checks include 340 prime readings. The evidence tests reject an extra premise, dependent measurements, deleted conclusions, missing proof steps and a changed predecessor. The [audit](check_center.py) keeps the reciprocal scans independent of the rank and growth predicates. The prime divisibility comparison [bcn_decide](BCnDecide.lean#L45) uses neither predicate. Its application to an independent pick uses the strict bounds and returns the earlier slice theorem with all its original conditions.
