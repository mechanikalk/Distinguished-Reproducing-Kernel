# Which choices affect internal BSD?

[The general equality](../bsd-general/BUClaim.lean#L26) remains open. This package examines the restrictions on both readings in the original datum. [The public theorem](BHsReturn.lean#L83) keeps the input of [polar_select](../polarization/RHPolarSelection.lean#L46). [Its conclusion](BHsReturn.lean#L22) preserves the preceding result, supplies the readings and states precisely which bounds depend on fading.

## What a fixed set of positions forces

[BCeTrial](../bsd-cell-return/BCeTrial.lean#L21) records successive pairs $(x,y)$. It checks [BUFree](../bsd-general/BUSpan.lean) each time it adds an $x$. This is a strong restriction. Every new position in the enlarged span must in turn admit a strictly smaller recovery span above the old family. The trial places no equation test on the recorded $y$.

* [bhs_span](BHsSpan.lean#L21) identifies the final family with what every closed family containing all the marked abscissae must contain. If no such closed family exists, the final family contains every row.
* [bhs_forced_depth](BHsSpan.lean#L141) compares two admissible trials with exactly the same marked abscissae. They have equal depth up to row agreement and the same final family, pointwise. This holds even for failed trials. The proof removes a common position from the two counts. The position can occur at different stages in each trial. The proof does not assume every permutation is admissible.
* [bhs_proper](BHsProper.lean#L23) settles the rational case constructively. Either there are actual points at all these abscissae giving the same span and depth, or the span contains every row. In the second case there is a marked position with no rational ordinate, and every other marked position has one. An earlier failure would already make the previous span universal, so the next step could never satisfy the exclusion clause of `BUFree`.
* [bhs_off](BHsDetect.lean#L20) supplies a row outside the scalar axis directly from the frame. Fix any such row $z$ once for all equations and depths. For a trial with rational abscissae, [bhs_detect](BHsDetect.lean#L33) proves that excluding $z$ is equivalent to an actual chain with that exact depth and family. [bhs_rank](BHsDetect.lean#L51) gives the resulting rank test. No prime, mask or total occurs in its proof.

The point test uses only the original cubic. For a rational $x$ write $x^3+Ax+B=a/d$ with $d>0$. [bhs_root](BHsRoot.lean#L22) decides if $da$ is a whole square. If a rational $y$ works, then $(dy)^2=da$ and [denominator descent](BHsWhole.lean) forces $dy$ to be whole. Conversely divide a whole root by $d$. There is no need to select a preferred fraction or sign.

[bhs_fit](BHsFit.lean#L21) returns to the signed totals. For a fixed rational trial, excluding $z$ is equivalent to choosing ordinates at those same positions and a single box before varying the good prime or observation depth. The same marked points pass every sufficiently wide prime test at every depth. The supplied ordinates may differ from the original trial labels. The fit uses the complement of the marked cells together with a jump of the actual totals. The earlier [bce_freedom](../bsd-cell-return/BCeFreedom.lean) already derives double-negated independence from a trial. Existence of a trial is a substantive part of the question.

## What growth forces at the same endpoints

Write $F$ for the original [BUCoeff](../bsd-general/BUReading.lean), $D$ for the divisor pass and $G=D^iF$. For reading the formulas below, use

$$
T_G(n)=\sum_{d=1}^n(n+1-d)G(d), \qquad H_N=\sum_{d=1}^N 1/d ,
$$

$$
S_G(n)=\sum_{d=1}^n\frac{T_G(d)}{d(d+1)(d+2)}, \qquad
A_G(n)=\sum_{d=1}^n(n+1-d)\frac{G(d)}d .
$$

These are existing scans. Lean clears denominators on the original rows. [bhs_read](BHsLayer.lean#L21) supplies a common clearing for the signed and absolute readings at every endpoint, independently of fading.

**Finite comparison.** If throughout $1\le d\le n$ we have $48m|T_G(d)|\le a d^2$ and $12m|T_{DG}(d)|\le a d^2$, [bhs_mass](BHsMass.lean#L24) gives $m|S_G(n)|\le a$. It uses the signed sum before taking its magnitude. The existing center identity gives

$$
(n+2)A_G(n)=2(n+2)(n+1)S_G(n)+T_G(n).
$$

**One cutoff.** Assume the original row fades at depth $k$. For each positive $m$, [bhs_band](BHsBand.lean#L40) gives a single cutoff. For every $N$ beyond it, every split $k=i+j$ with $j>0$, and every $1\le n\le N$, simultaneously

$$
m|T_G(n)|\le n^2 H_N^j,\qquad m|S_G(n)|\le H_N^j,\qquad m|A_G(n)|\le n H_N^j.
$$

Summing unsigned bounds on the individual terms of $S_G$ would cost another harmonic factor. At $k=0$ there is no earlier layer. This statement supplies no initial fading.

**Relative cancellation.** If $k=i+1$, [bhs_layer](BHsLayer.lean#L33) gives a sharper interpretation. For every positive $m$ and all sufficiently large $n$,

$$
m|A_G(n)|\le A_{|G|}(n).
$$

The same holds after keeping only indices coprime to any fixed positive $t$. The threshold can depend on $t$ and $m$. The signed and absolute totals use the same row, endpoint and clearing. If the positive and negative masses are $P$ and $M$, the bound says $m|P-M|\le P+M$. The proof [brackets](BHsBracket.lean) the given endpoint between $2(sx)^2$ and $8(sx)^2$, using the scale $s$ from the existing magnitude bound, and [cancels](BHsRatio.lean) the enlarged common denominator. It needs no assumption that $G$ itself is thin. The reciprocal weights are an auxiliary comparison selected to use the center identity. They do not replace the original fading test.

## What is still missing

[The joint comparison](../bsd-inversion/BIvJoint.lean#L24) fixes the coefficient and depth under its stated normalizations. [The common history](../bsd-span-tests/BSxJoint.lean#L20) retains both independence and fading as conjuncts. An identity of the local data ensures that the same coefficients are measured. It gives neither the missing initial estimate nor either implication of the successor test in [BUStep](../bsd-general/BUClaim.lean#L32).

In particular, a fit constrains exact differences at primes with a specified set of positions. Fading requires a bound on all sufficiently late signed double totals. The argument above neither constructs a proper free trial from fading nor proves that such a trial forces fading. The original short equations, independence rule, divisor iteration and thinness criterion are the specified internal question. No selection of that question by the bare datum or identification with an external analytic rank is claimed.

## Checking the conjunctions

The [statement review](review_harmonic_sign.py) expands the definitions containing the alternative tests. It follows the types of theorems separately from the dependencies used to prove them. A theorem can mention the target because it proves a reduction. A definition can mention it because two independent clauses occur side by side.

| Earlier statement | What the enclosing clause establishes |
| --- | --- |
| [BCrResult](../bsd-crossing/BCrReturn.lean#L35) | Fading at depth $i$ is equivalent to the fixed test at that depth. Equating independence to that test occurs inside the equivalence beginning with `BUBSD`. |
| [BSzResult](../bsd-saturation/BSzReturn.lean#L25) | The rank test against the remainder is inside the same kind of equivalence. [bsz_thin](../bsd-saturation/BSzRest.lean#L64) transfers thinness between the remainder and the original row. |
| [BObResult](../bsd-oblong/BObReturn.lean#L40) | The edge fixes the depth. The chain at that depth and smallness at that depth remain two distinct propositions. |
| [bsx_joint](../bsd-span-tests/BSxJoint.lean#L23) | The witness is equivalent to independence **and** fading. The forward proof takes both hypotheses. |
| [BGdResult](../bsd-grids/BGdReturn.lean#L44) | Rank on the totals is a marked grid test. [BViRead](../bsd-views/BViRead.lean) quantifies over all large scales. Their equivalence is placed inside the reduction of `BUBSD`. |
| [bhs_fit](BHsFit.lean#L21) | The proper trial uses `BUFree` and determines a fit at every observation depth. Varying the observation depth does not change the length of that trial. |

Fix a retained prime $p$, a candidate of length $i$ and observation depth $j$. Let $a$ count the [unmarked hits](../bsd-tail/BARead.lean#L20), $N_p$ the number of points including infinity and $v$ the [second difference](../bsd-grids/BGdJump.lean#L21) of the totals at $p$. [BUReading](../bsd-general/BUReading.lean#L30) gives $N_p+v=1+p+j$. The [fit equation](../bsd-cell-return/BCeBalance.lean#L36) therefore gives

$
a+v+i=p+j \quad\Longleftrightarrow\quad a+i=N_p-1.
$

The observation depth cancels. This counts the marked affine hits at the fixed prime. Even using the same marks at all such primes and observation depths, this calculation supplies no estimate for the size of the double totals on the tail.

## Reproduction

All new Lean imports outside this package go to [BCeReturn](../bsd-cell-return/BCeReturn.lean). The proof of [bhs_result](BHsReturn.lean#L63) constructs the consequences before recording them. [bhs_model](BHsModel.lean) instantiates the result on the existing closed model. The [checker](check_harmonic_sign.py) compares the inherited kernel, the public binders, the proof suppliers and the full dependency sets. In particular it excludes rank premises from the bound on the preceding row and excludes coefficient and fading dependencies from the proper trial argument.

Run these commands from the compact-dual source root, with the prepared compiler and base archive. Both Lean commands use the shared guard.

```sh
python3 -B bsd-harmonic-sign/check_harmonic_sign.py --build
python3 -B bsd-harmonic-sign/replay_checked.py
python3 -B bsd-harmonic-sign/test_harmonic_sign.py -v
python3 -B bsd-harmonic-sign/review_harmonic_sign.py
python3 -B bsd-harmonic-sign/readings.py
```

The [finite checks](readings.py) use six existing examples. They evaluate 6,120 square tests and 15,360 prefixes across five depths, including deletion of primes dividing 30. For each sample the signed and absolute sums are also computed with two common clearings at selected endpoints. The calculations use exact fractions. Only the displayed ratios are rounded. They supply no proof inputs and make no inference about an infinite tail.

The [clean guarded build](../verification/bsd-harmonic-sign/build.txt) checked 46 declarations in 25 new modules. The [empty-kernel replay](../verification/bsd-harmonic-sign/replay.txt) checked the three binder domains and 11,384 declarations. Its general proof contains 8,132 declarations including 6,581 theorems without `Nat` or the field model. The closed model uses the inherited concrete tower. The [inventory](../verification/bsd-harmonic-sign/summary.json) records the inherited logical primitives and source hashes.

The [review](../verification/bsd-harmonic-sign/review.txt#L298) lists the direct occurrences of the proposed equality and its named alternatives, with their enclosing statements. Among 175 definitions or theorem statements mentioning both independence and thinness through their dependencies, 19 are the first to bring them together on their respective paths. The [dependency comparison](../verification/bsd-harmonic-sign/review.txt#L1201) checks the new results separately. The original two definitions share `BUError` in the RH namespace. That observation concerns syntax and does not decide the mathematical equivalence.

All 15 [tests](../verification/bsd-harmonic-sign/tests.txt) passed. They include mutations of the public inputs, proof dependencies, stated comparisons and inherited evidence.
