# What the same prime cells determine

The general [rank equality](../bsd-general/BUClaim.lean#L26) is open. At the first direction the difference between two actual readings detects an independent point, without proposing a point or a span. That difference has the **same value at every divisor depth**. It cannot by itself locate the last depth at which the totals are small.

[Start at bce_return](BCeReturn.lean#L85). Its input is exactly the input of [polar_select](../polarization/RHPolarSelection.lean#L46). The proof first constructs [the joint result](BCeReturn.lean#L21) and then records it. [bce_model](BCeModel.lean#L21) gives a closed instance. Neither the choice of the short equation as the question to ask nor the choice of the growth test as a definition of order is a uniqueness theorem about the datum.

## Fix the candidates before the prime

On the same rows as the original equation, [use a bound](BCeBox.lean#L21) $r$ for $|A|,|B|$ and take all pairs

$$
(x,y)=(a/d,b/d),\qquad 1\le d\le r,\qquad |a|,|b|\le r.
$$

A pair can have several descriptions. Count the pair once up to row agreement. A different pair may use a different denominator. Every finite list of genuine points [fits in some such box](BCeCover.lean#L20).

Choose any prime $p$ [larger than](BCeWide.lean#L22) $r$, $2r^2$ and $2(r^3+r^4)$. For the coefficient reading also require $p\nmid h$, where $h$ is the original mask. [Such primes exist](BCeCommon.lean#L19) for every box when $h$ is nonzero. One prime works simultaneously for **all** pairs in that box, including pairs chosen after seeing the prime.

* Every pair has [a cell](BCeWide.lean#L47). Two descriptions meeting in one cell have equal coordinates by [cross multiplication](BCeCells.lean#L23). Each difference of cross products has magnitude at most $2r^2$.
* [Clearing the same difference](BCeScale.lean#L22) gives $d^3(x^3+Ax+B-y^2)=a^3+Aad^2+Bd^3-b^2d$, of magnitude at most $2r^3+2r^4$. [The cell passes precisely for a genuine point](BCeCells.lean#L40). This argument is uniform over the box. Passing tests at one fixed prime for pairs of unrestricted size would be a different assertion.

## Read the signed total

Write $G_j$ for the result of $j$ original divisor passes on the one coefficient $F=\mathrm{BUCoeff}(A,B,h)$, and $T_j$ for its double running total. Write $c_p$ for the total number of affine hits in the grid. For the prime just chosen, the [original prime rule](../bsd-general/BUReading.lean#L19) and [the second difference](BCeBalance.lean#L40) give

$$
v=T_j(p)-2T_j(p-1)+T_j(p-2)=G_j(p)=p+j-c_p.
$$

Mark the cells of $k$ distinct bounded pairs. Let $a$ be the number of hits left in the grid when the marked cells are omitted. Let $b$ be the number of marked cells that fail. Then

$$
\boxed{(a+v)+k=(p+j)+b.}
$$

[The two scans exist](BCeFit.lean#L20). [One equality](BCeFit.lean#L40), $a+v+k=p+j$, now tests every point in the list at once. It uses the **unmarked part of the grid** as well as three entries of the signed total. The scalar $T_j$ alone does not supply the identities of the marked cells.

## A test without proposing a point

[Mark all bounded pairs](BCeGate.lean#L24) whose reduced abscissa denominator is divisible by a fixed prime $n$. This rule uses neither the equation nor a chain. [bce_gate](BCeGate.lean#L45) decides the marks by a bounded search. The size of this larger collection of marks need never be supplied.

[The same count](BCeCommon.lean#L33) $\ell_r=p+j-a-v$ works for every retained prime beyond the bound, every depth $j$ and every reading of that depth. It counts the marked hits. [Transfer](BCeTransfer.lean#L22) sends a hit to its actual rational pair and then to the other grid. Applying this in both directions fixes the count, and [enlarging the box](BCeCommon.lean#L56) can only increase it.

For $n=2$, [bce_first](BCeFirst.lean#L56) proves that one independent direction exists exactly when $\ell_r$ is positive for some box. The test [BCePositive](BCeFirst.lean#L51) contains no point, span, freedom, or independence requirement. The reverse proof extracts a point and uses [the existing denominator argument](../bsd-poles/BPoFirst.lean#L18). Conversely [bce_many](BCeFirst.lean#L21) shows that for every $k$ there is a box beyond which every common count is at least $k$. The witnesses for $k$ may all come from one span.

For $y^2=x^3-x+1$, $r=8$ gives 614 distinct marked pairs at $n=2$. Exactly $(1/4,\pm 7/8)$ pass. The pair $(1/4,6/8)$ fails. The two hits have the same abscissa.

| $p$ | $c_p$ | $a$ | $v$ | $p+j-a-v$ |
| --- | ---: | ---: | ---: | ---: |
| 9221 | 9309 | 9307 | $-88+j$ | 2 |
| 9227 | 9375 | 9373 | $-148+j$ | 2 |

[The finite check](readings.py) computes the actual double sums through each prime for depths 0 through 4. [Results](../verification/bsd-cell-return/readings.txt) include smaller boxes and a second equation. No numerical example enters the Lean proof.

## The restrictive conjunction at higher rank

The list test above is independent of the order in which pairs are written. A chain of length $i$ has an additional requirement at each insertion. For the old span $C$, adjoining $x$ must satisfy [BUFree](../bsd-general/BUSpan.lean#L41). Every new $y$ in the enlarged span must admit another new $z$ whose span with $C$ cannot recover $y$.

[BCeTrial](BCeTrial.lean#L21) keeps exactly these successive span and freedom checks and omits the point checks on the recorded pairs. Three consequences distinguish their roles.

1. [bce_freedom](BCeFreedom.lean#L23) derives $\neg\neg\mathrm{BUIndependent}(i)$ from this trial alone. At every earlier step the next insertion excludes some position from the span. At the last step, strict descent supplies a smaller span excluding the last seed. If the new seed of such a span were not live, every position would belong to that span by the definition of [BUSpan](../bsd-general/BUSpan.lean#L19). This gives a contradiction to a denial of independence. It supplies neither a constructive witness of independence nor a proof that the recorded ordinates are correct. The only earlier mathematical lemmas in this short proof are [bu_begin and bu_more](../bsd-general/BUChain.lean#L34) and [bu_seed, bu_nested and bu_replace](../bsd-general/BUSpan.lean#L22).
2. [bce_pick](BCeTrial.lean#L57) recovers the actual ordered selection with precisely the same span and pairs from the trial, the box, and $a+v+i=p+j$. [bce_uniform](BCeRank.lean#L22) fixes a successful trial and bound before the prime and before the observed depth.
3. [bce_rank](BCeRank.lean#L37) gives the equivalence for arbitrary chain length $i$ at arbitrary observed depth $j$. The ability to vary $j$ follows from the exact cancellation of $j$ in the count. It gives no preference for $j=i$.

There is an explicit check on dropping the span restriction. Start from any nonempty independent selection for which a free extension is supplied. [The existing comparison](../bsd-tail/BAJoint.lean#L21) produces a competing fresh point **inside** the old span. Both extended lists consist of actual points. Put both lists in one box by [taking a bound for each](BCeCover.lean#L20) and [enlarging](BCeBox.lean#L31) to the sum of the bounds. By [bce_fit](BCeFit.lean#L40), both pass the same scalar equality for the original coefficient at every allowed prime and depth. The second point fails the freedom test over that same old span. This comparison assumes the initial free extension. It is not a counterexample to the rank equality.

## Where the argument stops

The two readings use the same cubic difference, coefficient and divisor rule. The candidate marks were an added choice in earlier comparisons. For the first direction the fixed denominator test removes that choice. At higher ranks, treating the trial as freely available would assume a substantial part of what must be proved.

[BOThin](../bsd-order/BOThin.lean) asks that for every positive multiplier $m$, eventually $m|T_j(N)|\le N^2$ at **every** endpoint $N$. A second difference at primes and a scan of the remaining cells are exact finite information. No bound of this form is proved by recovering that information. [bu_step](../bsd-general/BUClaim.lean#L37) still requires the bound at depth zero and a proof that the next pass satisfies it exactly when the chain can grow. No identification with an external rank occurs in those obligations.

### What the earlier conjunctions force

The [review](../verification/bsd-cell-return/review.txt#L320) follows both readings through theorem statements and through definitions. Of 173 joint statements or definitions, 19 are the first on their respective dependency paths to contain both readings. The review includes the text of the definitions from the hash-checked sources since the type of a definition alone can hide its hypotheses. All ten [direct appearances of BUBSD in theorem types](../verification/bsd-cell-return/review.txt#L235) are equivalences. I found no unconditional supplier for the other side of those equivalences.

| Joint restriction | What still needs proof |
| --- | --- |
| [BLCompare](../bsd-affine/BLCompare.lean#L22) tests the same layer $G$ in both equivalences. | [BLRealize](../bsd-affine/BLMark.lean#L50) requires an ordered selection. [BLClose](../bsd-affine/BLClose.lean#L22) requires a uniform estimate. Neither equivalence supplies the other test. |
| [BIvJoint](../bsd-inversion/BIvJoint.lean#L24) forces a candidate with the same unit and prime relations to have the same coefficient and totals. | The independence test still uses [BSgRealize](../bsd-signal/BSgRank.lean#L29). The bound in BOThin remains a separate clause. |
| [BSpTest](../bsd-spacing/BSpTest.lean#L22) obtains marks from independence. | [BSpMarked](../bsd-spacing/BSpSame.lean#L62) assumes further fading in its implication about the chosen prime. For the other implication one would have to prove [BSpSmall](../bsd-spacing/BSpSmall.lean#L22). |
| [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) gives a common witness equivalent to the conjunction of independence and fading. | To infer either side from the other requires the witness starting with just one side. |

The [checks](check_cell_return.py) keep the inherited proofs fixed and separately test the dependencies of the new results before the aggregate conclusion is recorded.

## Reproduction

From the compact-dual source root, use the shared guard through the package scripts.

```sh
python3 -B bsd-cell-return/check_cell_return.py --build
python3 -B bsd-cell-return/replay_checked.py
python3 -B bsd-cell-return/test_cell_return.py -v
python3 -B bsd-cell-return/review_cell_return.py
python3 -B bsd-cell-return/readings.py
```

The clean build checked 61 declarations in 24 new modules. The guard discarded an interrupted output for BCeSeparate and retried it successfully. The replay checks transitive import signatures and compiled objects before replaying into an empty kernel. The [saved inventory](../verification/bsd-cell-return/summary.json) records the source hashes. The [build](../verification/bsd-cell-return/build.txt), [replay](../verification/bsd-cell-return/replay.txt), [tests](../verification/bsd-cell-return/tests.txt) and [datum checks](../verification/bsd-cell-return/audit.txt) have separate logs.
