# What one prime measures

**The observed loss at the prime itself gives an exact test for disjoint signed lists.** On actual independent selections, testing all replacements of at most one signed pair per side detects intersection of the full line closures. The proof of [byy_rank](BYyRank.lean#L48) stays on the original coefficient. [byy_together](BYyTogether.lean#L40) puts the rank and growth tests on the very same observation. The general [BUBSD](../bsd-general/BUClaim.lean#L26) equality remains open.

## Why the position matters

The existing [BYjStart](../bsd-grid-split/BYjStart.lean#L23) supplies a free and a dependent position on $y^2=x^3+8$. The free abscissa satisfies $4(x+2)=1$. The other is $-2$. In the existing [BMvPair](../bsd-moving-prime/BMvPair.lean#L23) comparison one can avoid any prescribed finite set of primes and still find the same two signed readings at **every positive endpoint**, despite unequal position sums.

Here is a finite example at $p=5$ with the positive ordinate at $x=-7/4$. The cell number is $1+x+5y$ after reduction. The affine cells are $4,8,12,17,23$. Each column for a depth uses the corresponding divisor row of the original coefficient.

| Marks | Remaining count | Sum of remaining positions | Reading at 5, depth 1 | Reading at 5, depth 2 |
| --- | ---: | ---: | ---: | ---: |
| None | 5 | 64 | 16 | 29 |
| $(-7/4,13/8)$ | 4 | 56 | 15 | 28 |
| $(-2,0)$ | 4 | 60 | 15 | 28 |
| Both | 3 | 52 | 14 | 27 |

Thus the two marks together attain a loss of two, although the second point fails the very first freedom test. This is a statement about a particular pair. It makes no assertion about the maximum rank of the equation. [BYdFlat](../bsd-probe-return/BYdFlat.lean#L24) strengthens the warning. Even requiring each point separately to be free allows arbitrarily many marks inside a single span, with their full multiplicity in [BYdRecover](../bsd-probe-return/BYdRecover.lean#L24) visible on every divisor layer.

## Direct argument from the scans

Fix a short integral equation, its nonsingular mask $h$, and any actual layer $G=D^k\mathrm{BUCoeff}(A,B,h)$. For a list $S$ of signed points write $M_S(n)$ for the original [BMvRead](../bsd-moving-prime/BMvCells.lean#L22) at prime $p$, and $c_S$ for its remaining affine count there.

1. [byy_local](BYyLocal.lean#L23) derives the common additive term of all readings at $n=p$. The stride contributes one there. For every completed scan,
   $$M_\varnothing(p)-M_S(p)=k\quad\Longleftrightarrow\quad c_\varnothing-c_S=k.$$
   This is [BYyHit](BYyHit.lean#L22). The two readings use exactly the same $G,p,k$. The test has no extra row, adjustable coefficient, or eventual bound.
2. For two signed lists [BCuList](../bsd-cube/BCuLoss.lean#L21) of lengths $i,j$ with $i+j=k$, [byy_grid](BYyGrid.lean#L35) constructs their union and intersection by insertion. If the intersection has length $q$, the union has length $k-q$. At **every** prime [byy_short](BYyShort.lean#L47) bounds the actual loss by this length. Distinct points might occupy one cell, or fail to reduce at the prime. Neither event can increase the loss.
3. Consequently a single successful retained prime for the union forces the signed lists to be disjoint. Conversely disjoint lists attain the loss outside a finite exclusion. [byy_match](BYyMatch.lean#L55) proves this equivalence. A failed test at one prime alone is inconclusive.
4. A pick [BVPick](../bsd-removal/BVPick.lean#L19) retains its line closure and signed marks. [BYySub](BYyPick.lean#L22) allows another pick of the same length inside this closure, using at most one signed pair beyond the original marks. The unchanged pick qualifies. [byy_apart](BYyPick.lean#L69) proves that disjointness for **every** such pair of picks is equivalent to disjointness of the two original closures. If the closures meet, the same signed point can be exposed on both sides.
5. [byx_split](../bsd-exchange/BYxSplit.lean#L23) and [byx_add](../bsd-exchange/BYxAdd.lean#L24) now give the exact rank criterion. For each split $i+j=k$, independence at $k$ is equivalent to finding separate picks of lengths $i,j$ for which **every** allowed replacement pair has **some** successful retained prime. The prime may depend on the replacement pair. Only an interior split reduces both lengths. At zero the empty picks work, and at one a free initial pick is still required.

## Signed totals away from the prime endpoint

Let $T_H$ be the total at the same depth with $p$ additionally omitted before taking divisor passes. This comparison is forced by $g=ph$ and the original local recurrence. It only enters the growth argument. Write $U_p(n)$ for the stride total of $G$ and $\Delta_S(n)=M_S(n)-T_H(n)$. [byy_actual](BYyOmit.lean#L22) and [byy_extra](BYyPair.lean#L39) give, for the union $S$ at any retained prime,
$$
\Delta_S(n)=m U_p(n),\qquad m=k-(c_\varnothing-c_S)\ge q,\qquad m=\Delta_S(p).
$$

Outside a single finite exclusion for lists $F,R$, [byy_spectrum](BYySpectrum.lean#L23) gives the four multipliers for $\varnothing,F,R,F\cup R$ as $k,j,i,q$. They apply at the same endpoint with the same prime and path. In particular [byy_four](BYyFour.lean#L32) implies
$$
 M_\varnothing(n)+M_{F\cup R}(n)-M_F(n)-M_R(n)=q U_p(n).
$$

The sign of the ordinate is part of a marked cell. The sign of the stride is a separate matter. The identity includes endpoints at which $U_p(n)$ is zero or negative.

## The restrictive conjunction

[byy_test](BYyMatch.lean#L23) keeps one arbitrary retained prime throughout. Here “small” means the square test [BOThin](../bsd-order/BOThin.lean#L20), which bounds each fixed positive multiple of the absolute value eventually by $n^2$.

| Observed requirement | What Lean proves |
| --- | --- |
| The difference $\Delta_S$ stays bounded on a tail | Equivalent to success at $p$. In that case the difference vanishes everywhere. |
| The difference $\Delta_S$ is small | Equivalent to success at $p$ **or** fading at $k$. |
| The marked value $M_S$ is small at a successful prime | Equivalent to fading of the original coefficient at $k$, by [byy_value](BYyTogether.lean#L22). |
| The marked value stays bounded on a tail | Impossible for any completed scan, by [byy_peak](BYyPeak.lean#L33). |

[byy_separate](BYySeparate.lean#L24) gives a direct comparison for disjoint lists $F,R$ of equal positive length. Compare $F\cup R$ and $F\cup F$ at the same depth, twice this length. Outside a finite exclusion the first succeeds and the second fails. Both readings are unbounded and have **the same** square-test verdict. The proof uses [byd_both](../bsd-probe-return/BYdBoth.lean#L22), which makes its exclusion before choosing the marks. This rules out identifying a single pair's success with smallness of its reading. It does not refute the full equality, which quantifies over picks and replacements.

[byy_together](BYyTogether.lean#L40) characterizes **independence and fading together** by requiring each replacement pair to have a retained prime where both the loss is $k$ and its very same marked reading is small. The reverse direction takes the unchanged picks, so the universal test cannot succeed vacuously. The earlier [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) also tests a conjunction, with a prime allowed to depend on a late endpoint. The two cutoff orders in [BYxJoint](../bsd-exchange/BYxJoint.lean#L22) have different hypotheses about whether the two spans meet. The present successful-prime comparison has no common-point premise.

**What remains.** Success cancels the discrepancy exactly. The surviving value is the entire omitted total. To obtain the forward implication one must bound that value at the square scale from the rank condition. For the reverse implication one must produce the picks with their replacement tests from fading. Already at zero the rank condition is automatic and gives no estimate of the remaining value. Equivalently, [bu_step](../bsd-general/BUClaim.lean#L37) leaves the initial bound and the equivalence between the next bound and a free extension on every actual layer.

## Where the initial estimate occurs

The [source and kernel review](../verification/bsd-cross-difference/review.txt#L4) finds seven literal occurrences by declaration of the zero-depth test on the original coefficient. Inspecting the logical position of each occurrence matters.

| Declarations | Role of the estimate |
| --- | --- |
| [BUStep](../bsd-general/BUClaim.lean#L32), [BKQuestion](../bsd-growth/BKGrowth.lean#L59), [BMoTest](../bsd-moments/BMoBridge.lean#L23), [BRvTest](../bsd-recovery/BRvBridge.lean#L21) | The estimate is the first conjunct of a proposed criterion. The equivalences transfer that obligation. |
| [BMagResult](../bsd-magnitude/BMagReturn.lean#L23), [BYqJoint](../bsd-square-mass/BYqJoint.lean#L23) | The signed estimate appears as the premise of an implication. The negative estimate for the magnitude row in the former concerns another input. |
| [BMvResult](../bsd-moving-prime/BMvReturn.lean#L22) | It is equivalent to the moving-prime test at zero. That test itself requires a small output at every sufficiently late endpoint. |

The [actual input comparison](../verification/bsd-cross-difference/review.txt#L99) finds identical binder records for the rank and joint criteria. The former uses only four new definitions, BYyHit, BYyFit, BYySub and BYyChecks. The latter also uses BYyChange, BYyCopies, BYyBounded and BYySmall. The [25 references to BUBSD](../verification/bsd-cross-difference/review.txt#L321) in the checked definition bodies and theorem types are equivalences. Among the literal same-coefficient, same-depth comparisons the direct equivalence appears in the definition [BUClaim](../bsd-general/BUClaim.lean#L20). These checks distinguish a stated target from its suppliers. They cannot exclude a new proof combining existing results.

## Verification

[byy_direct](BYyDirect.lean#L20) proves [BYyCore](BYyCore.lean#L22) with the binders of [polar_select](../polarization/RHPolarSelection.lean#L46). [byy_return](BYyReturn.lean#L24) retains that result, [BYyJoint](BYyJoint.lean#L21) and the older conclusions on the same tables. Both record membership only after proving the consequence. [byy_model](BYyModel.lean#L21) supplies a closed instance. All additions are in this package. The original rank, coefficient, growth and datum definitions are unchanged.

The [checker](check_cross_difference.py) compares inherited declarations with the preceding ledger, checks direct proof suppliers and excludes growth and omission filters from the direct rank proof. The [review](review_cross_difference.py) expands definitions in theorem statements, checks quantifier order and compares source hits to kernel references. The [checkout search](../verification/bsd-cross-difference/search.txt) also covers files outside this replay. A search does not establish that no further composition is possible.

The [finite tests](test_cross_difference_examples.py) check the table above and recompute omitted totals from the original coefficients through endpoint 600. On $y^2=x^3-x+1$ they cover depths zero through four, overlap, opposite signs, a collision modulo five, loss of a denominator modulo seven, and zero and negative strides. These calculations supply no Lean proof data.

The [guarded build](../verification/bsd-cross-difference/build.txt) checked 3,155 modules, including 27 additions. The ledger also pins 45 supporting Lean sources and the inherited build patch. All [53 new declarations](../verification/bsd-cross-difference/axioms.txt) reported no axioms. Two intermediate guarded checks discarded an object after writing it and passed on retry. The [fresh replay](../verification/bsd-cross-difference/replay.txt) checked the binder domains, rejected a corrupted proof and replayed 13,480 declarations in an empty kernel. The direct result reaches 3,748 declarations, compared with 3,266 for the input theorem. The combined general result reaches 10,228 declarations including 8,208 theorems, without Nat or the concrete field model. The closed model brings the inventory to 10,649 theorems. The [independent inventory check](../verification/bsd-cross-difference/inventory.txt) reproduced the saved ledger. The [21 tests](../verification/bsd-cross-difference/tests.txt) include five arithmetic checks. The [upstream checks](../verification/bsd-cross-difference/upstream.txt) cover the datum lock, thermodynamics and the preceding exchange package.

Run from the compact-dual project root with the existing shared guard. The replay script checks the source, flags and object hash of every cached module before starting the kernel driver.

```sh
python3 -B bsd-cross-difference/check_cross_difference.py --build
python3 -B bsd-cross-difference/replay_checked.py
python3 -B bsd-cross-difference/check_cross_difference.py --inventory
python3 -B bsd-cross-difference/review_cross_difference.py > verification/bsd-cross-difference/review.txt
python3 -B bsd-cross-difference/test_cross_difference.py -v
```
