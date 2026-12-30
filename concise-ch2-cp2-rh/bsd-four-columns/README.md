# What the same prime forces on the signed totals

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** For every short integral equation, [bza_quartic](BZaQuartic.lean#L33) proves $a_p^4\le 48p^3$ at every prime retained by the original mask. This gives a comparison of signed totals at all depths. It removes the restriction $A=0$ in the [previous comparison](../bsd-column-pairs/README.md).

There is also a way to remove the prime choice. At every sufficiently late endpoint $n$ use the **greatest prime through $n$**. The same prime works for both the intersection test and the growth test in [bza_locked](BZaEdge.lean#L105). Its conclusion characterizes the conjunction of independence and fading. The two implications between them still need proof.

## Testing the identification in the paper

The [packet-rank theorem](../../papers/bsd-compact-dual/tex/main.tex) compares evaluations of a single finite span. The paper's local node lemma identifies the curve used for each prime. The relevant question for the present Lean definitions is whether the two global tests detect the same increases of that span. In the calculation below the same prime gives a direct identification of the signed intersection contribution. The calculation also displays the entire term left over after that contribution cancels. No separate span, transfer determinant or height matrix is supplied to Lean.

## Starting from the datum

[bza_direct](BZaDirect.lean#L20) starts at [polar_select](../polarization/RHPolarSelection.lean#L46) and proves [BZaCore](BZaCore.lean#L30). The complete finite scans, the coefficient estimate and its eventual consequence use neither independence nor a bound on the signed totals. [bza_return](BZaReturn.lean#L24) proves the earlier conclusions and [BZaJoint](BZaJoint.lean#L31) for the same solution. Both entry points apply the membership rule after obtaining their conclusions. [bza_model](BZaModel.lean#L21) supplies a closed instance.

Fix $A,B$, the [mask](../bsd-general/BUMask.lean) $h=6(4A^3+27B^2)^2$ and the [coefficient](../bsd-general/BULocal.lean) $a$. The only prime coefficients tested are those of this equation. For a retained prime $p$, [byz_prime](../bsd-column-pairs/BYzTrace.lean#L52) identifies $a_p$ with the count of abscissae less the count of affine cells. The previous proof used a complete translation of the constant term. Scaling the cells can move the linear term too. To count these moves we need to know what four positions in the same scan force together.

## Cancellation before choosing the equation

For a residue $v$, write $s(v)=1-\#\{y:y^2=v\}$. Each ordinate has one square, so the complete sum of $s$ is zero by [bza_zero](BZaSign.lean#L76). For the four labels of a cubic $f(X)=aX^3+bX^2+cX+d$, put

$$
S(f)=\sum_{x<p}s(f(x)),\qquad W=\sum_{a,b,c,d<p} S(f)^4.
$$

[BZaTrace](BZaProduct.lean#L34), [BZaFold](BZaRows.lean#L37) and [BZaPower](BZaSpread.lean#L29) use the existing residue scan throughout. All four labels are exhausted, including zero leading terms and singular cubics. There is no supplied measure or choice of weights. These labels are internal summation indices. They never replace the equation in the rank or growth test.

1. [bza_spread](BZaSpread.lean#L55) expands the fourth power and exchanges the order of the finite scans. Each term uses **one** label tuple at all four positions.
2. Suppose $i$ occurs only once among $x,y,z,i$. Add $t(X-x)(X-y)(X-z)$ to $f$. The first three readings stay fixed even when some of the three positions coincide. As $t$ runs through the residues, $f(i)$ visits every residue once. Translation permutes the coefficient scan. [bza_singleton](BZaSingle.lean#L36) and [bza_unpaired](BZaUnpaired.lean#L22) make the sum for this tuple exactly zero.
3. The only remaining tuples have one of the three pairings in [BZaPair](BZaPairsBase.lean#L23). Each pairing allows at most $p^2$ tuples. Each product has magnitude at most one, and there are $p^4$ label tuples. [bza_upper](BZaUpper.lean#L59) therefore gives $W\le 3p^6$. Counting the same tuple under multiple pairings is harmless for this upper bound.

The cancellation is in the four labels at a fixed prime. An estimate over the endpoints of a fixed equation needs another argument.

## Recovering the original prime coefficient

Assume first that $A$ is nonzero modulo $p$. For every nonzero $q,t$ and every shift $r$, use the labels of

$$
q(X+r)^3+Aq^3t^4(X+r)+Bq^4t^6.
$$

Under $X+r=qt^2x$ and $Y=q^2t^3y$, [bza_orbit](BZaOrbit.lean#L27) proves the same signed count $a_p$ for every one of these $p(p-1)^2$ choices. The leading label recovers $q$. The quadratic label $3qr$ recovers $r$ because the mask excludes $3$. The linear label $3qr^2+Aq^3t^4$ then allows at most four scales by [bza_four](BZaFourth.lean#L51). Thus [bza_cost](BZaPay.lean#L60) and [bza_reduce](BZaReduce.lean#L35) give

$$
p(p-1)^2a_p^4\le4W\le12p^6,\qquad p\le2(p-1),\qquad a_p^4\le48p^3.
$$

If $A$ is zero modulo $p$, the multiplicity argument for the linear label is unavailable. [bza_axis](BZaAxis.lean#L57) checks retention for the zero linear term at this prime and identifies its reading with the original one. The earlier square bound $a_p^2\le12p$ suffices here. For example, $A=5,B=-2,p=5$ falls in this case.

For every count $R$, [bza_save](BZaSave.lean#L30) now gives $R(|a_p|+1)\le p$ at all sufficiently large retained primes. The cutoff constructed in [bza_small](BZaSmall.lean#L23) is $48(2R)^4+2R$.

## The order of the tests

Fix an actual depth-$k$ row $G$ of the same coefficient. Write $T(n)$ for its double running total, $H_p(n)$ for the total with $p$ additionally omitted **before** the $k$ passes, and $Y_p(n)$ for the stride total $\sum_{pj\le n}(n+1-pj)G(j)$ over positive $j$. At retained primes the existing comparison gives

$$
H_p(n)=T(n)-a_pY_p(n)+pY_{p^2}(n).
$$

The bound on $a_p$ controls the change using [byz_shift](../bsd-column-pairs/BYzShift.lean#L19). [bza_pick](BZaPick.lean#L25) first obtains a bound at finite precision from the omission test, then uses the freedom to exclude finitely many small primes. In the reverse direction [bza_uniform](BZaUniform.lean#L24) treats the finitely many small primes by the earlier quotient estimate. [bza_tests](BZaTests.lean#L36) proves that all three rows of the table are equivalent for a nonsingular equation.

| Test | Requirement at each precision $m>0$ |
| --- | --- |
| [BOFades](../bsd-order/BOThin.lean#L27) | Eventually $m\lvert T(n)\rvert\le n^2$ at all positive endpoints. |
| [BZaOne](BZaTests.lean#L23) | For every positive exclusion $t$, eventually at each endpoint there is a prime $p\le n$ avoiding $t$ with $m\lvert H_p(n)\rvert\le n^2$. One can include $h$ in $t$. |
| [BZaAll](BZaTests.lean#L29) | After a single cutoff, $m\lvert H_p(n)\rvert\le n^2$ for every retained prime and every representative of that omitted row. |

## Intersections at the forced prime

[BZaLast](BZaLast.lean#L22) compares only primes and the endpoint. Its greatest prime is [unique up to row agreement](BZaLast.lean) and [eventually avoids each fixed nonzero exclusion](BZaLast.lean). A prime dividing the mask cannot be skipped in favor of a different prime at the same endpoint. Instead the proof waits until the greatest prime is past the exclusion.

For signed lists $F,R$ of lengths $i,j$ with $i+j=k$, let $q$ be the length of their signed intersection. Write $M_S(n)$ for the original [marked reading](../bsd-moving-prime/BMvCells.lean) with marks $S$ at the chosen prime. Once that prime avoids the exclusion of [byy_spectrum](../bsd-cross-difference/BYySpectrum.lean#L23), the simultaneous identities are

$$
M_{F\cup R}(n)=H_p(n)+qY_p(n),\qquad
M_\varnothing(n)+M_{F\cup R}(n)-M_F(n)-M_R(n)=qY_p(n).
$$

At $p$ itself the stride is one. [BYyHit](../bsd-cross-difference/BYyHit.lean#L22) tests the equality $M_\varnothing(p)-M_{F\cup R}(p)=k$. It detects $q=0$ here. On a hit both the four-term difference and $M_{F\cup R}(n)-H_p(n)$ vanish at **every** endpoint for that prime. The remaining term is $H_p(n)$.

* [bza_meet](BZaMeet.lean#L53) gives the rank test on all allowed replacements together with [one cutoff](BZaMeet.lean) before the endpoint, split, lists and prime for the bound on successful readings.
* [bza_locked](BZaEdge.lean#L105) uses the greatest prime through each endpoint. For each replacement pair and precision there is a cutoff after which every representative of that prime passes the hit at $p$ and the square test on the same marked reading at $n$. The pair may affect the cutoff. The prime is determined by $n$ alone.
* The replacement tests include the original picks. The reverse proof therefore uses a real reading. Its argument for fading uses the square bound in [BZaEdge](BZaEdge.lean#L31). The hit alone supplies no estimate of $H_p(n)$ in this proof. In [byy_test](../bsd-cross-difference/BYyMatch.lean#L23) the square test on the *difference* is equivalent to a hit **or** fading. A hit already satisfies that disjunction. Conversely [BZaMarks](BZaMeet.lean#L22) takes the hit as a hypothesis and does not construct a [BVPick](../bsd-removal/BVPick.lean#L19).

### A finite example

For $y^2=x^3-x+1$ at depth two, use the two signs over $x=-1$. Put one in each list, then repeat the first sign on both sides. The greatest prime is fixed before the marks are read. The [finite check](test_four_grids.py) compares the independent computation of $H_p$ with both marked readings.

| $n$ | $p$ | $T(n)$ | Distinct signs, $q=0$ | Same sign, $q=1$ |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 5 | 25 | 27 | 28 |
| 11 | 11 | 116 | 114 | 115 |
| 36 | 31 | 1111 | 1129 | 1135 |
| 210 | 199 | 34659 | 34779 | 34791 |

At $n=5$ the disjoint pair has a hit and its value exceeds $n^2$. At $n=11$ the repeated sign misses the hit and its value is below $n^2$. Endpoints 23 through 28 all have greatest prime 23, which divides the mask. These are checks of the finite readings only. They make no assertion about independence of the positions, all replacements or eventual growth.

## Which conjunction is still needed

[BUClaim](../bsd-general/BUClaim.lean#L20) asks for $I_k\leftrightarrow F_k$, where $I_k$ is independence and $F_k$ is fading of the original coefficient. The two new comparisons have $I_k\land F_k$ on the left. They identify when both hold. They do not rule out the two cases in which they differ.

At zero [bu_begin](../bsd-general/BUChain.lean#L34) gives the empty chain. The intersection contribution is already zero, and the remaining obligation is [BOThin](../bsd-order/BOThin.lean#L20) for the original coefficient. At each successor, [bu_step](../bsd-general/BUClaim.lean#L37) requires that a free enlargement give the next bound and that the next bound supply a free enlargement. The finite fourth moment, the moving prime comparison and the forced-prime intersection identity leave those obligations open.

### Restrictive conjunctions in the earlier work

The [source search](../verification/bsd-four-columns/search.txt) covers 8,195 non-hidden Lean files, including sources outside this proof. The [review](../verification/bsd-four-columns/review.txt) checks literal statements, expands the definitions reached from the kernel types, and reports which inputs already contain a test. Of the 56 declarations using matching depth names on the original coefficient, the only literal direct equivalence is the definition of `BUClaim`. This search cannot exclude a proof via a differently worded statement.

The [kernel review](../verification/bsd-four-columns/review.txt) also inspects 220 theorem signatures and 184 definitions that combine rank with growth, mass or loss. It checks all 25 direct references to `BUBSD` in the recorded statements other than its definition. Each places it inside an equivalence. In particular, the full lists of input binders agree for `byy_rank`, `byy_together`, `bza_meet` and `bza_locked`. These four theorems put different tests on the conclusion side of the same hypotheses.

Seven declarations refer directly to the zero-depth test. In `BUStep`, `BKQuestion`, `BMoTest` and `BRvTest` it is part of the criterion. In `BMagResult` and `BYqJoint` it is a premise. In `BMvResult` it is equivalent to another test. In particular the following earlier results need different care.

| Earlier theorem | What to keep fixed when combining it |
| --- | --- |
| [bcv_first](../bsd-collisions/BCvFirst.lean#L69) | [BCrSmall](../bsd-crossing/BCrSmall.lean#L20) bounds the first running sum. The target bounds the second running sum at the same square scale. |
| [byc_alternative](../bsd-layer-growth/BYcAlternative.lean#L23) | Its first branch supplies one late endpoint compared with the total of magnitudes. Its other branch allows large excursions. Fading requires a bound by the endpoint square at every sufficiently late endpoint. |
| [bsm_advance](../bsd-smooth/BSmAdvance.lean#L22) | This identifies a free extension by matching two marked scans at each prefix. The [corresponding growth criterion](../bsd-smooth/BSmGrowth.lean) additionally needs estimates of both parts of the split total. |
| [byy_rank](../bsd-cross-difference/BYyRank.lean#L48) | Hits for every replacement give independence. The exact identity recovers the omitted total on a hit and leaves its magnitude to be bounded. |

The recording rule does not supply any one of these estimates. The new coefficient calculation quantifies over the entire grid and returns to the original equation by an explicit multiplicity bound. The greatest prime through an endpoint is a proved way of comparing the tests. No claim is made that the original datum specifies a unique possible question about its arithmetic.

## Verification

Only the local `BYzModel` module is imported from the preceding package. The [checker](check_four_columns.py) pins the preceding inventory and compares all inherited declarations except the three superseded wrappers. It checks direct dependencies, the two original input signatures, the absence of the goal in the new estimates and the reachability of every new helper. [replay_checked.py](replay_checked.py) verifies the source, import and object hashes under the shared 9,536 MiB guard, then runs a fresh kernel driver. The general proof excludes the concrete model used by `polar_closed`. Types, propositions, binding, reduction and kernel checking still rely on Lean. The [inventory](../verification/bsd-four-columns/summary.json) records inherited foundations.

The [guarded build](../verification/bsd-four-columns/build.txt) covered 3,270 modules, including 63 new Lean files. The [axiom reports](../verification/bsd-four-columns/axioms.txt) cover all 31 new definitions and 138 new theorems. An early check found two unused binders in `BZaPermScan`. The corrected source passed the guard. [Upstream checks](../verification/bsd-four-columns/upstream.txt) cover the datum lock, thermodynamics inventory, their tests and the preceding package.

The [fresh replay](../verification/bsd-four-columns/replay.txt) checked the binder domains against `polar_select`, rejected a corrupted proof of `bza_return` and replayed 13,770 declarations. The general proof uses 10,518 declarations including 8,441 theorems, with no `Nat` or field model. The model brings the theorem count to 10,882. The new use of [count_primes_unbounded](../number-theory/CountInfinitude.lean#L43) comes from an existing number theory module.

The [independent comparison](../verification/bsd-four-columns/inventory.txt) reproduced the inventory. All [44 tests](../verification/bsd-four-columns/tests.txt) passed, including the checks for altered prime quantifiers, mismatched endpoints, extra assumptions, missing dependencies and the finite examples above.

Run these commands from the repository root. The last command includes finite checks of the four-label sum, the scale multiplicities, the original coefficients, and the greatest prime at each sample endpoint.

```sh
python3 -B bsd-four-columns/check_four_columns.py --build
python3 -B bsd-four-columns/replay_checked.py
python3 -B bsd-four-columns/check_four_columns.py --inventory
python3 -B bsd-four-columns/review_four_columns.py > verification/bsd-four-columns/review.txt
python3 -B bsd-four-columns/test_four_columns.py -v
```
