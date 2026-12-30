# What the boxed point law gives us

The [December proof](SAMPLE.md) establishes closure for a specified reconstruction. The current question is whether the shorter principle forces that reconstruction. The distinction matters even for one step, finding a point that reproduces a reading.

## Recognition and existence

For a contact table $Q$, let $x\sim k$ mean equality of the entire rows. Let $A_k$ consist of the row of $k$ up to equality, together with the points having no common contact with $k$. A reading of $x$ at $k$ is the restriction of its row to $A_k$. Agreement $x\equiv_k y$ means equality of these restrictions. These are [equations (4) and (5)](Directions.lean).

The boxed law says

$$
x\sim k\quad\Longleftrightarrow\quad x\in A_k\ \land\ x\equiv_k k.
$$

It recognizes a copy of the reference. The previous condition asked for more. At every live reference $k$ and every input $x$, find $v\in A_k$ agreeing with $x$ there and satisfying $Q(k,x)\Rightarrow Q(v,k)$. A live reference has at least one contact.

**The new [equivalence](report/RHReportResolve.lean#L85)** shows that these two requirements agree under the following three conditions.

1. Contacts are symmetric.
2. For two disjoint live rows $k,y$, there is a point $a$ for which the [contact path](incidence/RHIncidencePath.lean#L17) with parameters $(a,k)$ takes $y$ to $a$ and [keeps shared contacts](shared/RHSharedTests.lean#L13). The latter explicitly requires an output on every input and preservation of a shared test with its directions.
3. Every reading supplies either a positive contact inside $A_k$ or a witness row with no contacts anywhere that agrees with the reading on $A_k$.

The third condition demands evidence even at a silent reading. Given it, the boxed law is [equivalent to applying point return twice with the same result as once](report/RHReportResolve.lean#L48). This equality compares the predicates at every pair. It concerns the [specified point operation](RHStepPoint.lean#L11).

On a positive reading, take a contact $s$ inside $A_k$. Symmetry makes $s$ live. Point return and the third test supply a contact of $s$ inside $A_s$. The [direction lemma](report/RHReportDirection.lean#L21) identifies $A_s$ with $A_k$. Sharing $s$ then gives agreement on this whole direction. On a silent reading, the supplied blank works. The [construction](report/RHReportResolve.lean#L33) needs no unit, marked frame, composition or solution. The [converse](report/RHReportDirection.lean#L62) uses only the old representative condition.

**Uniqueness costs less.** Symmetry, the path condition and the boxed law suffice for [uniqueness up to row equality](report/RHReportDirection.lean#L48) at a live reference. This proof needs no decision between a positive reading and a blank.

## What still has to be supplied

The [normalized criterion](report/RHReportCriterion.lean#L21) has nine visible clauses. The [previous seven](sample/RHSampleCriterion.lean#L21) gave an equivalent characterization. Three tests now occupy the place of one representative clause. Counting clauses gives no measure of logical independence.

| Clauses | Content |
|---|---|
| 1–2 | A self-contact at the mark $e$ and a live point missing its own diagonal |
| 3–6 | Symmetry, the boxed law, positive or blank readings, and the path condition above |
| 7 | If two paths exchange order and the first order ends at the unit, every outcome of the other order contacts the unit |
| 8 | Any two points agree at some live reference |
| 9 | The two specified orders of taking cross readings have the same outputs |

[The motion proof](report/RHReportInputs.lean#L50) derives a common reference $f$ with a unit displacement and a perpendicular output for every point. It also proves preservation of directional agreement in the precise form used for selection. The comparison is between $x$ and $a\in A_e$ at $k$ with $Q(k,e)$. The proof uses the normalized conditions above. The audit checks that it consumes no prior solution, frame or converse theorem. In particular, the total path in clause 6 and the unit displacement in the conclusion play different roles.

[The converse](report/RHReportInputs.lean#L73) recovers all nine conditions from a normalized solution. The [marked version](report/RHReportClosure.lean#L52) handles either face by normalizing the sign and requiring equal rows on the chosen axis to have a single name. It gives the two selected tables, arithmetic, the archived datum and [membership of the recovered conditions](report/RHReportClosure.lean#L21) on the partner's contacts. [An example exists](report/RHReportClosure.lean#L113) with no hypothesis on a supplied field. An example and the converse leave open why an arbitrary self-evaluation would obey the listed tests.

## Tests of the boundary

* In the Lean [four-point example](shared/RHSharedFour.lean#L22), the boxed law holds. Displacement is total and preserves the required agreement. Three points have perpendicular outputs, and the fourth has none for the displayed marks. The table has no solution at any mark. The [four-coordinate example](RHCancelBoundary.lean#L38) even has a four-cycle and fixed point return.
* With symmetry, the path condition, common readings and a live point missing its own diagonal, [a weaker equivalence](report/RHReportBoundary.lean#L52) holds. Pointwise double negation of representative existence is equivalent to the boxed law together with double negation of blank existence. The theorem does not extract either witness. With positive or blank readings, [an actual blank follows](report/RHReportBoundary.lean#L77) even without the path condition.
* The [finite checks](audit/test_report_examples.py) run outside Lean. In the 16-point plane over the field of four elements with $x_1y_1+x_2y_2=1$, the three nonzero diagonal vectors have no contact on their own direction. The boxed law fails at nine ordered pairs. Removing the blank also gives a 15-point test. In a nine-point table every reading has a representative, while 18 ordered pairs lack a common reading. Removing the blank from the [64-point table](AGREEMENT-EXAMPLE.md) leaves the boxed law intact and 936 missing representatives, all for silent readings. The other tests pass there, including 2,939,328 comparisons of the two orders.

## Consequences for the same selected pair

[The joint membership theorem](report/RHReportJoint.lean#L46) starts with exactly the marked point criterion. It connects three further claims in the compact-dual manuscript to the two tables.

* For a fixed sum of two internal counts, any **nonempty** subset closed under every [relabeling](report/RHReportBand.lean#L40) or every [permutation](report/RHReportBand.lean#L118) fills the fiber. The empty subset is always invariant. For any packet of count pairs, even an empty one, [completion](report/RHReportBand.lean#L146) is the least union of fibers containing it and preserves the attained sums.
* For rational $s+s^*$, clear a nonzero denominator $d$ and put $m=-d(s+s^*)$, $r=m+d$. At Gaussian norms $N$ of nonzero elements the [signed power identity](report/RHReportResidual.lean#L58) gives the [simultaneous test](report/RHReportResidual.lean#L120). Both $N^r=1$ for every such $N$ and $N^m=(N^{-1})^d$ for every such $N$ characterize $s+s^*=1$.
* An [existential version](report/RHReportLine.lean#L42) asks for a common clearing witness. The norm of $1+i$ alone detects the same set. This formulation has no rationality premise on $s$ and supplies no analytic power function at arbitrary complex exponents. [Every finite packet root](report/RHReportJoint.lean#L24) passes the test. A correspondence with nontrivial zeta zeros remains open.

## Verification

[Input dependencies](verification/report/criterion.tsv) include seven definitions in the normalized form and eleven in the marked form. All five new definitions concern bands and occur downstream. The [declaration list](verification/report/inventory.tsv) records 45 new theorems, five user definitions and five generated match helpers. Their axiom checks are empty. The [joint replay](verification/report/totals.json) checked 15,527 declarations including 12,353 theorem statements in an empty kernel and rejected a corrupted proof. Empty axiom lists leave hypotheses of implications visible.

The [manuscript inventory](verification/report/claims.tsv) now links 175 of 198 named assertions to internal results, including partial comparisons. The [three new links](verification/report/comparisons.tsv) record their limits. Exact equivalence with the historical statements has a separate status.

From the package root run

```sh
python3 -B audit/check_report.py --inventory
python3 -B audit/test_report.py
python3 -B audit/test_report_examples.py
```

Omit `--inventory` for a fresh single-worker Lean replay with a 9,536 MiB resident memory guard.
