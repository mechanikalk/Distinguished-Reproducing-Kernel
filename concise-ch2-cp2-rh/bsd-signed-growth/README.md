# What the signed totals force on one equation

**[BUBSD](../bsd-general/BUClaim.lean#L26) is open.** This branch starts from the [input of polar_select](../polarization/RHPolarSelection.lean#L46) and keeps the original mask, coefficient, divisor passes, chains and fading test. The growth argument applies to every nonsingular short integral equation. No direction, square bound, sign choice or supply of special primes is an input to [the main alternative](BYbAlternative.lean#L25).

Let $F$ be the actual coefficient [BUCoeff](../bsd-general/BULocal.lean#L26) of the fixed equation. For any of its rows $G$ write

$$
S_G(n)=\sum_{j=1}^n G(j),\qquad
T_G(n)=\sum_{j=1}^n (n+1-j)G(j),\qquad
A_G(n)=\sum_{j=1}^n(n+1-j)|G(j)|.
$$

These are the existing first scan, double scan and double scan of the magnitudes. All three are determined by $G$.

## Which choices remain

For fixed $A,B$, [bu_mask](../bsd-general/BUMask.lean#L25) fixes $h$ up to row agreement. [bu_reading](../bsd-general/BUReading.lean#L35) gives all of the following for that one equation.

* The coefficient, every actual divisor pass and its double total are single-valued up to row agreement.
* For every retained prime $p$, the depth-$i$ entry obeys $N_p+G_i(p)=1+p+i$, with $N_p$ the count from the same grid. No separate multiplicity can be assigned at a prime.
* Two full total rows for this coefficient agree exactly when their depths agree. [bo_recover](../bsd-order/BOIndex.lean#L55) is the stronger result also recovering a starting row.

On the point side [bu_detect](../bsd-general/BUDetect.lean#L21) identifies a rational pair using all the retained prime probes on **that pair**. [bu_fixed](../bsd-general/BUChain.lean#L72) allows arbitrarily many proper descents within a single enlargement while its chain depth increases only once. Counting those descents as additional directions would change the independence test. Likewise recovering $i$ from the full row gives no criterion yet for which $i$ pass the tail inequality.

## Main comparison

For every $m>0$, $K\ge0$ and starting point $b$, [byb_alternative](BYbAlternative.lean#L25) supplies at least one of the following witnesses.

* A positive $n\ge b$ with $m|T_F(n)|\le A_F(n)$.
* A positive $n\ge b$ with $|T_F(n)|>Kn^2$.

If there is even one eventual square bound $|T_F(n)|\le Kn^2$, [byb_bound](BYbBound.lean#L22) yields the first witness for every $m$ and every $b$. The [direct statement](BYbDirect.lean#L23) separates the unconditional alternative from this conditional consequence. It also gives a sign constraint at every divisor depth.

The first witness concerns the same signed total as the target. The comparison and the quantifiers still differ.

| Statement | Required endpoints | Required inequality |
| --- | --- | --- |
| [BYbSmall](BYbSignStep.lean#L22) at $m,b$ | Some positive $n\ge b$ | $m\lvert T_G(n)\rvert\le A_G(n)$ |
| [BOThin](../bsd-order/BOThin.lean) at $m$ | Every positive $n$ beyond a common cutoff for $m$ | $m\lvert T_G(n)\rvert\le n^2$ |

For $y^2=x^3+8$ the [existing free direction](../bsd-cancellation/README.md) and the [finite readings](../verification/bsd-signed-growth/readings.txt) give a useful check of the proposed identification. At depth zero, $n=505$ and $m=30$ give $T_F(n)=-8619$ and

$$
255025=n^2 < 258570=m|T_F(n)| \le A_F(n)=258689.
$$

At depth one, $n=110$ and $m=20$ give $12100 < 14080 \le 14172$. These finite calculations separate the tests at a single endpoint. They say nothing about whether there is a later cutoff for every multiplier. The Lean proof reads no numerical samples.

## How the same coefficient enforces the comparison

1. **Control a sign change.** The increment of $T_G$ is $S_G$. The coefficient bound [bcv_linear](../bsd-collisions/BCvPowers.lean#L45) and the existing magnitude cover give [byb_sign_jump](BYbSignSlope.lean#L68). For every fixed $m$, eventually $m|S_G(n)|\le A_G(n)$ at every endpoint. The proof uses the finite estimate [bcl_witness](../bsd-cancellation/BClWitness.lean#L23). [byb_sign](BYbSign.lean#L23) takes the sign from the first eligible total. Each later comparison gives either $zT_G(n)>A_G(n)$ for this same $z=\pm m$ or an actual small witness. The sign cannot be selected afresh at each endpoint.
2. **Split the prime columns.** [byb_choose](BYbChoose.lean#L19) applies the prime split to that row. For $F$, either the nonzero entries supply a sufficiently large peak of $A_F$ or there is a period $t$ of zero primes avoiding the mask with $(8m)^2\varphi(t)\le t$. Here $\varphi(t)$ is the existing scan counting survivors through $t$. At a peak above $mKn^2$, [byb_mass](BYbMass.lean#L20) applies the signed comparison at that exact peak.
3. **Use the zero primes in the signed sum itself.** Write $R_t$ for $F$ with entries sharing a factor with $t$ set to zero. For a new retained prime $p$ with $F(p)=0$ the original recurrence gives [an exact identity](BYbAlign.lean#L23) whenever $n+1=p^2(i+1)$ and $i>0$.

   $$
   T_{R_{pt}}(n)=T_{R_t}(n)+p^3T_{R_t}(i).
   $$

   The $p^2$ comes from two endpoint identities for the scans. The remaining $p$ is the original recurrence coefficient. At a repeated prime the restriction stays the same.
4. **Accumulate the forced gain.** For $Z$ a fixed positive multiple of $z$, suppose the earlier cuts satisfy $ZT_F(i)\ge k(i+1)^2$. At aligned cuts $r=n+1$ divisible by $t^2$, [byb_period](BYbPeriod.lean#L23) gives $tZT_{R_t}(n)\ge akr^2$ where $t^3\le\varphi(t)a^2$. The multiplier $a/t$ gains $(p+1)/p$ at each fresh prime. The local inequality is $(p-1)(p+1)^2\ge p^3$. Repetitions multiply $a$ and $t$ equally. Consequently $a\ge8mt$.
5. **Return to the original total.** For a new cutoff $n$ choose an aligned $r\le n$ with $n+1\le2r$. The signed restriction at $r-1$ is bounded in magnitude by $A_F(n)$. The factor four from squaring the rounding estimate leaves a factor $2m$. The original sign comparison [doubles the lower estimate](BYbDouble.lean#L31) at $n$. Every use of the earlier estimate is strictly before $n$.
6. **Close the finite induction.** If the sign comparison starts at $\beta$, take $H=(t^2(\beta+1))^2$ and $Z=Hz$. The strict signed comparison gives at least one unit. [byb_floor](BYbFloor.lean#L43) therefore covers the first finite segment and propagates the estimate by descent. [byb_grow](BYbGrow.lean#L22) increases the multiplier one step at a time. At $HmK+1$, [byb_spike](BYbSpike.lean#L22) produces the advertised violation. Each step also allows returning the original small witness immediately.

## Which conjunctions actually share a witness

[BYbJoint](BYbJoint.lean#L23) starts with each given chain. It fixes the marked family $F'$ and the depth-$i$ row $G$ before taking any further exclusion. One exclusion $s$ then serves every requested precision, bound, cutoff and charge level. Every surviving prime meets [the insertion tests](../bsd-paired-powers/BPySteps.lean), the grid and the column comparison for that same family and equation.

[BYbMeet](BYbMeet.lean#L22) either exhibits a violation of the proposed square bound on $F$ or gives a **single** $n$ with all three properties below.

* $m|T_F(n)|\le A_F(n)$.
* $m|S_G(n)|\le A_G(n)$.
* At this $n$ the negative prime-power weight of $F$ outside $s$ reaches the requested level for every permitted clearing.

The last condition is obtained by taking the threshold from [bxy_level](../bsd-column-weight/BXyDirect.lean#L23) before choosing $n$. The prime test and the charge use the same exclusion. The first two tests use the original row and its designated divisor pass, respectively. The joint statement takes a chain as input. Neither the sign argument nor the growth alternative assumes one.

The remaining obligations follow from [bu_step](../bsd-general/BUClaim.lean#L37). At zero the empty chain is available and the signed total must pass the square test on an entire tail for each multiplier. At a successor, that tail test for the next divisor pass must coincide with a free enlargement of the very same span. The finite observations above leave both implications open. The dependency search does not establish impossibility.

## Review of the successor conjunction

The [statement index](../verification/bsd-signed-growth/review.txt#L11) identifies 35 innermost occurrences of independence together with fading, and five of advancement together with the square test. The latter five delimit a specific possible shortcut.

| Declaration | What the conjunction supplies |
| --- | --- |
| [BUStep](../bsd-general/BUClaim.lean#L31) | The base case and the required successor equivalence are the two goals. |
| [bcn_marks](../bsd-center/BCnMark.lean#L34) | Given advancement, the marked prime has the exact count and parity tests. Its [active slice](../bsd-slices/BSlActive.lean#L21) transports fading between corresponding indices. |
| [bcn_sample](../bsd-center/BCnSample.lean#L43) | Given independence or an advancement, fading is equivalent to a bound on a mesh of the slice. The mesh bound is still required. |
| [bop_slice](../bsd-opposite/BOpSlice.lean#L32) | The observed entries on a slice obey a bound. The later conclusion about fading takes the next fading statement as input. |
| [bsp_span](../bsd-spacing/BSpSame.lean#L91) | One enlargement supplies arbitrarily many marked points. The clause selecting a prime jointly negative at earlier levels takes fading of a later row as input. |

In particular the advancement in several of these results can occur at a different depth from the row under study. Imposing equality of those depths leaves the indicated hypotheses in place. A statement occurrence is a search aid. The logical role of each clause must be read from the source.

## Verification

[Clean guarded build](../verification/bsd-signed-growth/build.txt) · [Empty-kernel replay](../verification/bsd-signed-growth/replay.txt) · [Source and statement inventory](../verification/bsd-signed-growth/summary.json) · [Datum and predecessor checks](../verification/bsd-signed-growth/audit.txt) · [Package tests](../verification/bsd-signed-growth/tests.txt)

All 47 declarations across 26 new Lean modules passed with no axioms. The guard discarded and retried interrupted compilations of BYbSign, BYbAlternative and BYbReturn. The replay verified all 2,661 compiled modules, compared the three input domains with the locked datum and rejected a corrupted return proof. It checked 12,507 declarations including 9,926 theorem statements. Of those, 7,485 theorems are in the general proof without Nat or the field model. [The closed witness](BYbModel.lean#L21) uses the existing model.

[byb_direct](BYbDirect.lean#L44) has no dependency on BUIndependent, BOThin or BOFades. [byb_return](BYbReturn.lean#L25) adds the chain conjunction and earlier results on the same selected tables. The [checker](check_signed_growth.py) pins the predecessor inventory, tests direct uses of the earlier theorems and checks independence of the unconditional alternative from BEAfter. [The finite diagnostic](readings.py) separately checks 604 instances of the signed prime identity on four equations.
