# Which of the signed tests distinguish depths?

The [internal BSD equality](../bsd-general/BUClaim.lean#L26) is still open. [BYwJoint](BYwJoint.lean#L53) identifies a limitation of one proposed test. For a fixed equation and any fixed finite prime exclusion, the existence of a quadratic lower bound on cancellation has **the same truth value at every depth**. Even a single prime can witness cancellation on every layer. Its exponent can change.

[BYwCore](BYwCore.lean#L24) gives the estimates and equivalences. [byw_direct](BYwDirect.lean#L20) takes the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). [byw_return](BYwReturn.lean#L24) combines the estimates, the cube calculation and the [previous results](../bsd-square-descent/README.md) on the same selected tables. Both prove the result before using the membership rule. [byw_model](BYwModel.lean#L21) instantiates the statement with the existing closed realization.

## What is fixed

Keep the same $A,B,h$ and put $F=\mathrm{BUCoeff}(A,B,h)$. Write $G_i$ for any reading at depth $i$ in [BORepeat](../bsd-order/BORepeat.lean). The mask is unique up to row agreement by [bu_mask](../bsd-general/BUMask.lean). [bu_reading](../bsd-general/BUReading.lean) fixes the readings up to row agreement and [bo_replace](../bsd-order/BOThin.lean) transports the fading test. In particular, one cannot change the signed total by choosing a different witness for the same depth.

Here is notation for the existing scans. Write $G$ for $G_i$ or the row obtained by retaining only indices coprime to a fixed positive $t$. Put

$$
T(n)=\sum_{d=1}^n(n+1-d)G(d),\qquad
A(n)=\sum_{d=1}^n(n+1-d)|G(d)|,\qquad C(n)=A(n)-|T(n)|.
$$

[The loss](../bsd-cancellation/BClLate.lean#L21) $C$ equals twice the smaller of the positive and negative totals. The point and line rules and the particular signed double scan specify the question. This work does not establish that the two return laws uniquely choose that question.

| Test | Result |
| --- | --- |
| [BYqTail](../bsd-square-mass/BYqAll.lean#L22) | For some fixed positive $k,g$ and every sufficiently large $n$, $n\le k\sum_{d\le n}|G(d)|$ and $n^2\le gA(n)$. [byw_tail](BYwTail.lean#L26) supplies this for every layer, with or without the exclusion. |
| [BYqBoth](../bsd-square-mass/BYqDirect.lean#L22) | Some fixed positive $k$ satisfies $n^2\le k C(n)$ for all sufficiently large $n$ exactly when $G$ has a negative entry. [byw_support](BYwSupport.lean#L25) identifies this after exclusion with a negative value at a power of some $p\nmid t$. |
| [BYwAll](BYwSupport.lean#L64) | Requiring the preceding loss estimate for each $t$ is equivalent to [BXqSupply](../bsd-column-test/BXqSpan.lean#L23) on the original $F$, by [byw_all](BYwSupport.lean#L69). The multiplier and starting point can depend on the layer and exclusion. |
| [BOThin](../bsd-order/BOThin.lean#L20) | For **every** positive $m$, $m|T(n)|\le n^2$ at every sufficiently late $n$. The existence of a lower bound on $C$ leaves this comparison with the residual $|T|$ open. |

If a further iterate of $G_i$ fades, [byw_cross](BYwCross.lean#L34) obtains arbitrarily late intervals of any prescribed finite length on which $km|T(n)|\le n^2\le k C(n)$ and $m|T(n)|\le C(n)$. The same holds after each fixed exclusion. If the chosen depth itself fades, [byq_pay](../bsd-square-mass/BYqPay.lean) applies at all sufficiently late endpoints. These statements use the indicated fading hypotheses.

## One prime, all depths

[byw_fixed](BYwFixed.lean#L34) equates three tests for any prime $p$ and any layer $G_i$.

1. Some positive power of $p$ has a negative $F$ entry.
2. Some positive power has a negative $G_i$ entry.
3. For every count $c$, some exponent $j$ gives $G_i(p^j)<-c\,2^j$.

The original negative entry rules out an omitted prime by [byw_keep](BYwFixed.lean#L21). The mask then gives $p>4$. For $f_j=F(p^j)$, the determinant identity and [byw_large](BYwLarge1.lean) force $|f_n|$ outside any prescribed multiple of $2^n$. Let $k$ be the first negative exponent. The [shift identity](BYwShift.lean#L43) yields

$$
f_{n+k}+p f_{k-1}f_{n-1}= f_k f_n.
$$

Because $f_{k-1}\ge0$, a sufficiently large positive $f_n$ forces a sufficiently negative value at $n-1$ or $n+k$. [byw_base](BYwBase.lean#L41) also treats $n=0$ and large negative $f_n$. [byw_lift](BYwLift.lean) uses the consecutive readings of the next divisor pass and the omitted column at two. It propagates the negative bound through the actual passes. [bsp_earlier](../bsd-spacing/BSpEarlier.lean) gives the reverse implication.

For example, take $y^2=x^3+2x-1$ and $p=7$. The pair $(G_i(7),G_i(49))$ is $(-2,0)$ at depth one, $(0,-1)$ at depth three, and $(1,0)$ at depth four. The [finite tests](test_layer_examples.py) check these rows independently. A fixed prime does not entail a fixed negative exponent.

The same example separates the two comparisons at one endpoint. Here $n=1000$ and there is no exclusion.

| Depth $i$ | $G_i(7)$ | $G_i(49)$ | $A(n)$ | $C(n)$ | $T(n)$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | −3 | 2 | 2,418,816 | 2,321,064 | 97,752 |
| 1 | −2 | 0 | 4,349,517 | 3,891,154 | 458,363 |
| 2 | −1 | −1 | 9,174,828 | 6,227,374 | 2,947,454 |
| 3 | 0 | −1 | 19,176,039 | 7,292,888 | 11,883,151 |
| 4 | 1 | 0 | 45,271,197 | 8,822,018 | 36,449,179 |

Here $C(n)>n^2$ in all five rows. Only the first two pass $|T(n)|\le n^2$ at this endpoint. This calculation uses the project's [finite readings](../bsd-general/readings.py) and makes no claim about the eventual behavior or the rank.

## Why the absolute lower bound holds

For a retained prime write $r=\lfloor\sqrt p\rfloor$ and $k=i^2+i+1$. The [prime and square calculation](BYwPrime.lean#L63) gives

$$
p\le r |G_i(p)|+|G_i(p^2)|+k r .
$$

[byw_join](BYwJoin.lean#L40) sends disjoint parts of the same scan through the two strides. [byw_blocks](BYwBlocks.lean#L25) removes successive primes of a source $m$. With common clearing $E$, a large root costs $kE/r$ when $p$ divides $m$, and a repeated factor costs an additional $E$. A positive remaining balance therefore excludes repeated prime factors. The [fee](BYwLoss.lean#L28) scans every divisor candidate, including composites, so it can overestimate what the prime induction needs.

Fix the [spacing](BYwStride.lean#L23) before the endpoint. Among the $X$ sources $m=sj+1$ with $0\le j<X$, [byw_progression](BYwProgression.lean#L77) bounds hits for each divisor. [byw_average](BYwAverage.lean#L24) sums the same fees in the opposite order. The [lengths](BYwLengths.lean#L23) give total cost at most $EX/4$. A source costing at most $E/2$ contributes at least $X$ at the common cutoff $(sX)^2$. [byw_pack](BYwPack.lean#L22) proves disjointness and gives at least $X^2/2$ in the first magnitude scan. [byw_stretch](BYwStretch.lean#L70) fills the intervals between these cutoffs. The spacing, cutoff and clearing organize the proof. All disappear from the stated bounds.

## What the conjunction buys

[BYwFace](BYwFace.lean#L24) fixes the actual cubes at $i$ and $i+1$. After a finite exclusion, **one prime** works for the whole new face and every divisor depth. Every further exclusion avoiding that prime retains quadratic loss, with constants allowed to depend on the exclusion and depth.

For the same $G_i$ the [joint statement](BYwJoint.lean#L53) proves

$$
\mathrm{BYwFace}\quad\longleftrightarrow\quad
\mathrm{BUIndependent}(i+1)\ \land\ \mathrm{BYwAll}(G_i).
$$

[byw_face](BYwFace.lean#L35) uses an actual independent extension to construct the cubes. [byw_extract](BYwFace.lean#L65) obtains independence from an occupied cell by [byu_extract](../bsd-signed-window/BYuMeet.lean#L32). The [face rule](../bsd-prime-positions/BQtFace.lean#L23) already requires each representative to give a free extension and the same extended span. Counting those representatives as additional independent directions would count one extension more than once.

On either axis $A=0$ or $B=0$, the loss condition holds at every depth unconditionally. One eventual quadratic upper bound on any layer also implies the loss condition at all depths. Even retaining a particular $t$ produces a depth-independent **truth value**. Neither the loss itself nor the signed residual has been proved equal across depths.

The remaining [BUStep](../bsd-general/BUClaim.lean#L32) obligations are the initial signed bound and the equivalence between a free enlargement at each layer and thinness of its successor. Recovering one selection from the face uses its point clause. No implication from the scalar sign test alone to the existence of that selection is established here. A proof must force those obligations from the original input. A counterexample would require the actual equation, mask and depth with one test proved and the other refuted.

## Verification

The [checker](check_layer_mass.py) compares the preceding source and kernel ledgers, audits the actual suppliers, and separates observation definitions from proof dependencies. The [review](review_layer_mass.py) checks shared variables and quantifier order and traces the point and fading clauses through definitions and theorem arguments. A search of this kind cannot establish non-derivability.

Run from the compact-dual root, taking the shared guard in sequence for the first two commands.

```sh
python3 -B bsd-layer-mass/check_layer_mass.py --build
python3 -B bsd-layer-mass/replay_checked.py
python3 -B bsd-layer-mass/check_layer_mass.py --inventory
python3 -B bsd-layer-mass/review_layer_mass.py > verification/bsd-layer-mass/review.txt
python3 -B bsd-layer-mass/test_layer_mass.py -v
```

The general proof uses the existing local imports, logical connectives, induction and reduction. The closed instance additionally uses the concrete tower. The kernel and the software running it remain trusted. No external proof data or correspondence with a classical analytic formulation is used in the new argument.

## Scope of the checks

The [workspace search](../verification/bsd-layer-mass/search.txt) records literal references, including comments and axiom reports. In the kernel-backed [review of 212 theorem statements and 176 definitions](../verification/bsd-layer-mass/review.txt#L97), 377 declarations mention point selection and fading after definition expansion. Another 11 involve point selection and magnitude or loss without a fading mention. All [25 uses of BUBSD](../verification/bsd-layer-mass/review.txt#L310) in the audited statements and definitions are comparisons. The [named inputs](../verification/bsd-layer-mass/review.txt#L303) and [proof suppliers](../verification/bsd-layer-mass/review.txt#L537) show where the face supplies independence. The only shared definition in the RH namespace found by expanding the two original observations is [BUError](../verification/bsd-layer-mass/review.txt#L11). They also share the underlying datum and arithmetic.

The [guarded build](../verification/bsd-layer-mass/build.txt) covered 3,109 modules. All 125 local declarations, comprising 107 theorems and 18 definitions, reported [no axioms](../verification/bsd-layer-mass/axioms.txt). The [empty-kernel replay](../verification/bsd-layer-mass/replay.txt#L3) checked the binder domains, rejected a corrupted proof of byw_return, and checked the following closures.

| Entry | Declarations | Theorems |
| --- | ---: | ---: |
| Direct estimate and signs | 4,034 | 3,354 |
| Combined result | 10,133 | 8,135 |
| With closed model | 13,385 | 10,576 |

The [ledger](../verification/bsd-layer-mass/summary.json) tracks 3,155 source and patch fingerprints. The general proof retains 82 inherited host declarations and 14 project primitives and uses no Nat. The closed model reaches 134 Nat declarations. The [upstream checks](../verification/bsd-layer-mass/upstream.txt) covered seven datum tests, 134 thermal tests and 18 square-descent tests. The [independent inventory check](../verification/bsd-layer-mass/inventory.txt) matched the replay. All [26 tests](../verification/bsd-layer-mass/tests.txt) passed, including [11 finite examples](../verification/bsd-layer-mass/examples.txt). The finite calculations serve as checks only. They are absent from the proof dependencies.
