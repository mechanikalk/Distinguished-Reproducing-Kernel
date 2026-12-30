# Independence, intersection and one signed reading

**The order of free insertions can be exchanged.** More generally, a chain of length $s+t$ can be split into two disjoint chains of lengths $s$ and $t$, and any two such chains combine. The full line closures matter. Distinct starting positions alone can give intersecting closures.

Start with [byx_free](BYxFree.lean#L68), [byx_pair](BYxExchange.lean#L49) and [BYxJoint](BYxJoint.lean#L22). The [universal equality](../bsd-general/BUClaim.lean#L26) remains open. Its statement, mask, coefficient, strict test and growth test are unchanged.

## What a single new direction forces

Let $C$ be any [closed family](../bsd-general/BULine.lean) of live positions for a nonsingular short integral equation. Write $C[r]$ for [BUSpan](../bsd-general/BUSpan.lean#L19) and $R$ for the span of the live position $r$ from the empty family. Then

$$
\mathrm{BUFree}(C,r)\quad\Longleftrightarrow\quad
\mathrm{BUFree}(\varnothing,r)\ \land\ R\cap C=\varnothing .
$$

Only the second test on the right depends on the old family. Both tests retain their full force. The first excludes a direction that eventually has no strict drop even when started by itself. In the second, a single common position anywhere in the full spans prevents the extension.

* [byx_disjoint](BYxOrbit.lean#L76) starts with the genuine tangent and keeps the predecessor of the current endpoint. The [two possible line outputs](BYxOrbit1.lean#L57) either return to that predecessor or reach a new endpoint outside the covered family. If the latter endpoint were already covered, the family would contain the free span, contradicting its [smallness](../bsd-tangent-drop/BYsSmall.lean). The existing [action lemma](../bsd-tangent-drop/BYsAction.lean#L43) covers all of $R$. The [tangent drop](../bsd-tangent-drop/BYsDirect.lean#L51) restricts the strict test to $R$.
* [byx_translate](BYxTranslate.lean#L23) uses the line rules alone. Every $y$ in $C[r]$ either lies in $C$, agrees with some $x$ in $R$, or lies on a line with such an $x$ and an old position. Under disjointness the [representative](BYxCoordinate.lean#L23) of a new $y$ is unique up to row agreement. Two different representatives would force their common old endpoint into $R$.
* For any closed $H$ containing $r$, [byx_intersect](BYxIntersect.lean#L31) gives $C[r]\cap H=(C\cap H)[r]$. A line joining two positions in $H$ has its old endpoint in $H$. Applying this fact inside $R$ [lifts each strict drop](BYxFree.lean#L45) of a representative. A reverse recovery over $C$ would restrict to a forbidden reverse recovery over the empty family.

These arguments use the original [line predicate](../bsd-general/BULine.lean) on abscissae. They introduce no point group, ordering of a basis, or choice of a lattice.

## Testing both insertions over the same old family

Two live positions $x,r$ pass the consecutive tests exactly when **both** are free over $C$ and

$$ C[x]\cap C[r]=C. $$

This is [byx_pair](BYxExchange.lean#L49). [byx_exchange](BYxExchange.lean#L67) proves the reverse order passes, and [byx_commute](BYxExchange.lean#L79) proves equality of memberships in the final spans. Equality here is pointwise. No equality of Lean predicates is assumed.

[byx_add](BYxAdd.lean#L24) keeps the intersection with the second chain's final family equal to its current prefix throughout the construction. [byx_split](BYxSplit.lean#L23) peels the last insertion back to the second piece using [byx_restrict](BYxExchange.lean#L22). Both directions give the least closed family containing both pieces. This applies to arbitrary splits, including a zero length.

## What the signed total sees

Fix $F=\mathrm{BUCoeff}(A,B,h)$ and any actual divisor layer $G=D^iF$. Put
$$
 T_i(a)=\sum_{d=1}^a(a+1-d)G(d),\qquad N=p(a+1)-1.
$$
Use the original [empty grid list and insertion test](../bsd-grid-response/BYpRead.lean#L26) throughout. For two sets of seeds $C,H$ and a common box of radius $r$, let $P_r(C)$ denote the positions recovered using the actual [bounded line rules](../bsd-finite-span/BZkRead.lean). Let $M$ mean that those rules applied to pairs detected by insertion recover some common position from $C$ and $H$. Both use the same prime, endpoint, base output and threshold.

[BYxExact](BYxSignal.lean#L35) and [byx_wide](BYxSignal.lean#L45) prove
$$
 M\quad\Longleftrightarrow\quad
 p\,|T_i(a)|>a^2\ \land\ P_r(C)\cap P_r(H)\ne\varnothing .
$$

The finite prime exclusion for this identity is chosen using the box **before** the depth, input row, endpoint and both seed families. A detected seed forces the strict inequality. Once it holds, every bounded point and every bounded line calculation is recovered on the same reading. In particular a second direction does not multiply the change from a single insertion. The location of the response carries the information about intersections.

### When does the common response disappear?

[BYxClear](BYxSignal.lean#L26) asks for no such common position at any eligible reading with $a\ge b$. Keep $G$ fixed.

| Order of the tests | Exact consequence |
| --- | --- |
| For each box choose one $b$ that works outside a finite prime exclusion. | [byx_uniform](BYxUniform.lean#L61) proves this is equivalent to disjointness of the two full recoveries. For disjoint recoveries $b=0$ works. |
| Fix a box with a common recovery. Outside a finite exclusion, choose $b$ separately for each prime. | [byx_tail](BYxTail.lean#L23) proves this is equivalent to the original fading test at $i$. |

For the second row, [byx_recur](BYxUniform.lean#L29) also proves there is an $L$ fixed before the families and box such that every $[n,Ln]$, $n>0$, contains an $a$ giving a common response outside a finite prime exclusion. This time $a$ precedes the prime. It rules out a common cutoff in that box even if fading holds.

[byx_rank](BYxRank.lean#L24) uses two shorter selections, both recovered through the same $G$. For every $k=s+t$, independence at $k$ is equivalent to obtaining the two selections at $s$ and $t$ with the first order of the test. This comparison works at **every** layer $i$, including $i=k$.

The pair exhibiting independence has no common recovery in any box. The fading comparison requires a common recovery in its chosen box. Applying the second equivalence directly to the pair obtained from the first would lose that hypothesis. This distinction follows from the original rules even after the freedom to order the directions has been removed.

## A finite example

On $y^2=x^3-x+1$, take radius one and the two singleton seeds $1$ and $-1$. The line $y=x$ contains $(1,1)$ and $(-1,-1)$, and $1+1-1=1^2$ gives the repeated intersection. The two seed sets are disjoint but their bounded recoveries share $-1$. At $p=11$ the same two sets give the following readings.

| $a$ | $i$ | $pT_i(a)$ | $a^2$ | Common response |
| ---: | ---: | ---: | ---: | --- |
| 6 | 0 | 22 | 36 | No |
| 6 | 1 | 187 | 36 | Yes |
| 30 | 0 | −1716 | 900 | Yes |
| 30 | 1 | 462 | 900 | No |

The [example checks](test_exchange_examples.py) enumerate all 64 ordered pairs of seed subsets at radius one on three primes and five layers. They use the masks and coefficients from the existing finite reader. They supply no Lean proof data and decide no asymptotic test.

## Review of the general goal

The [local manuscript](../../papers/bsd-compact-dual/tex/main.tex#L324) compares ranks on a common realized span. Its [elliptic argument](../../papers/bsd-compact-dual/tex/main.tex#L614) invokes agreement at each local node. The tests above already use the same equation, local cells and signed row. The [earlier inversion](../bsd-inversion/README.md) fixes the candidate and its depth. The [mass and loss comparisons](../bsd-layer-mass/README.md) are carried into the combined result. The new intersection condition forces exactly when two chains combine. It still leaves the size of the signed residual to be proved at the matching layer.

Several restrictive conjunctions deserve separate checks.

* [bu_general](../bsd-general/BUGeneral.lean#L37) supplies the mask, readings, independence at zero and an equivalence to the step criterion. The initial signed bound is inside that criterion.
* [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) gives a joint observation equivalent to independence **and** fading. Its forward implication uses the successful observations at every sufficiently late endpoint.
* [bsm_advance](../bsd-smooth/BSmAdvance.lean#L22) gives simultaneous scan equalities for an old family and its extension. Their inputs retain the two paths. The equalities give no eventual bound on the whole next total.
* [byx_joint](BYxJoint.lean#L48) supplies the growth interval and comparisons for every actual divisor layer. The common-position hypothesis enters inside the conclusion. It is incompatible with disjointness for the same seeds.

The precise remaining obligations are those of [BUStep](../bsd-general/BUClaim.lean#L32). The original row must pass the eventual square bound at depth zero. For every actual layer, the square bound after one more divisor pass must be equivalent to the existence of a free extension. Neither a common local input nor an interchange of the two cutoff orders establishes these obligations.

## Verification

[byx_direct](BYxDirect.lean#L20) proves [BYxCore](BYxCore.lean#L22) from the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). [byx_return](BYxReturn.lean#L24) includes the signed test and the previous results on the same tables. Each records membership after proving the result. [byx_model](BYxModel.lean#L21) supplies a closed instance.

The [checker](check_exchange.py) uses the source hashes of the preceding branch and compares the inherited declarations during replay. The [review](review_exchange.py) expands the definitions behind theorem statements and checks the actual dependencies separately. A [search of the checkout](../verification/bsd-exchange/search.txt) also includes comments, reports and files outside the replay. Such searches can miss derivations by composition and do not establish non-derivability.

Run from the compact-dual root. The first two commands use the shared guard in sequence.

~~~sh
python3 -B bsd-exchange/check_exchange.py --build
python3 -B bsd-exchange/replay_checked.py
python3 -B bsd-exchange/check_exchange.py --inventory
python3 -B bsd-exchange/review_exchange.py > verification/bsd-exchange/review.txt
python3 -B bsd-exchange/test_exchange.py -v
~~~

### Checks on this version

The [guarded build](../verification/bsd-exchange/build.txt) covered 3,128 modules. The guard discarded one output after a stop at the end of the model compilation and successfully retried that module. The [axiom reports](../verification/bsd-exchange/axioms.txt) cover all 38 new theorems and nine definitions.

The [fresh replay](../verification/bsd-exchange/replay.txt) compared the binder domains with the locked input and rejected a corrupted copy of the combined proof. The [inventory](../verification/bsd-exchange/summary.json) covers 3,174 source and patch fingerprints.

| Kernel scope | Declarations | Theorems |
| --- | ---: | ---: |
| Original selection | 3,266 | 2,712 |
| Selection and exchange | 3,449 | 2,863 |
| Combined general proof | 10,177 | 8,170 |
| Including the closed model | 13,429 | 10,611 |

The general proof retains 82 inherited host declarations and 14 project primitives. It uses no Lean natural numbers. The closed instance reaches 134 declarations in the Nat namespace. The kernel and execution environment remain trusted. The [upstream checks](../verification/bsd-exchange/upstream.txt) include the datum lock, seven lock tests, 134 thermal tests and 26 tests from the preceding branch.

The [joint review](../verification/bsd-exchange/review.txt#L101) covers 213 theorem statements and 178 definitions after expansion. It includes 380 declarations mentioning selection and fading, plus 11 more mentioning selection and mass or loss. The [25 direct references to the universal proposition](../verification/bsd-exchange/review.txt#L315) in the audited definitions and theorem types are equivalences. The [new comparison hypotheses](../verification/bsd-exchange/review.txt#L565) and [direct proof dependencies](../verification/bsd-exchange/review.txt#L589) show separately where disjointness is proved and where overlap is required.

The [independent inventory check](../verification/bsd-exchange/inventory.txt) matched the saved ledger. All [19 tests](../verification/bsd-exchange/tests.txt) passed, including changes to the binders, dependency checks, cutoff order and shared witnesses, and the four [finite tests](../verification/bsd-exchange/examples.txt).
