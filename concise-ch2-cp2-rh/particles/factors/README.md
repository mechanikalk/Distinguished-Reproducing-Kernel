# Which readings survive a motion and its displacement?

The [public theorem](ParticleFactorReturn.lean#L33) starts from the [locked datum](../../polarization/RHPolarSelection.lean#L46) and considers every member of the compact column span, at every admitted unit. The [closed model](ParticleFactorModel.lean#L30) realizes the statement. Here is the result in terms of a single nonconstant reading $H$.

**Ask for a motion $R$ that preserves $H$ exactly, with $x\mapsto x-Rx$ also a motion.** If such a motion exists, there are exactly two, inverse to one another. They have exact period six away from zero. The test recovers the two primitive directions of the centered reading even though it gives the checker neither direction, an order, nor a product.

## What we compare

The [previous diagonal result](../diagonal/README.md) recovered the entire geometry from two compact readings. The [prior paper](../../../papers/particles-compact-dual/tex/main.tex#L191) asks how actions on components behave on a reconstructed state. This suggested asking what the combined product remembers. The earlier result allowed a common motion between any two complete ordered pairs. We now ask what happens if the product stays unchanged and the displacement itself is compared with the same geometry. Both operations, table preservation and addition, are already available in the solution.

[SplitMotion](ParticleFactorTest.lean) is the one new definition. A candidate $R$ acts on the compact table, $H(Rx)=H(x)$, and some other table action $S$ satisfies $Rx+Sx=x$ for every input. These are relations on point names. The sum holds for every pair of outputs over a common input. The earlier shared symmetry theorem gives the same group on the other table. No condition on $H(Sx)$ or on a phase is in the test. All table entries and values of $H$ retain the original unit. Asking for a displacement motion is an observation made on the solution. The datum does not require all readings to pass it. Scalar equality means row agreement. Two motions are equivalent when their graphs agree.

A scalar line consists of proportional readings. A live section has some nonzero value. Two readings $F,G$ form a complete pair when
$$
F(x)F(y)^*+G(x)G(y)^*=\langle x,y\rangle
$$
at every pair of inputs. Each can also be tested for completion individually, using a possibly different partner.

## What a single reading determines

[Subtract the observed value at zero](ParticleFactorVariable.lean), giving $J=H-H(0)$. The same motions preserve $H$ and $J$. For any witnessed variation of $H$ from its origin value, $J$ is live. The following tests are equivalent.

* $H$ admits a motion with the stated displacement property.
* $J$ keeps its scalar line under **every** partner reversal returning the unit on both tables.
* $J$ has order two and vanishes along two perpendicular unit directions.
* $J$ lies in the shared motion class of the [middle thermal projection](../products/ParticleProductThermal.lean) of order two. Its index $n$ satisfies $n+n=2$.
* A nonzero scalar multiple of $J$ is the product of a complete pair.

The [agreement proof](ParticleFactorAgreement.lean) compares independent tests of the same centered section. No factor or orientation is needed to state the first test. A constant reading admits the test as well. It cannot distinguish the motions, so the claim of exactly two requires a witnessed variation. The proof treats constancy and witnessed variation separately, without asking Lean to decide an arbitrary proposition.

## Why the product is forced

1. [Complementary motions undo each other](ParticleFactorInverse.lean). Expansion of the pairing with $R+S=I$ gives $\langle Rx,y\rangle=\langle x,Sy\rangle$. Isometry and separation give $S=R^{-1}$. Thus $x+R^2x=Rx$. [Three steps negate the input](ParticleFactorPeriod.lean) and six return it. The shorter returns are excluded on nonzero inputs using cancellation and the recovered nonvanishing of three.
2. [The centered reading is even](ParticleFactorCentered.lean). On a compact ray its constant term is zero. Equality at opposite inputs cancels the linear and cubic terms together. [Only the quadratic remains](ParticleFactorEven.lean).
3. [Every live quadratic factors up to one overall scalar](ParticleFactorAll.lean). A unit zero exists by the earlier [quadratic root calculation](../products/ParticleProductZero.lean). Move it to the second axis. The coefficient of the square of that coordinate vanishes, so [the other coordinate divides the section](ParticleFactorDivide.lean). Move both labels back and [normalize the remaining label](ParticleFactorNormalize.lean). Both factors admit individual completion. Joint completion is still to be proved.
4. The [product identity](ParticleFactorExact.lean) holds even for repeated and oblique factors. For individually completable readings, $FG=AB$ exactly when $(A,B)$ is $(aF,bG)$ or $(bG,aF)$ with $ab=1$ and $b=a^*$. At a unit zero of $F$ one new factor must vanish. [The vanishing fixes its line](ParticleFactorAxis.lean). Cancel $F$ on live inputs. At a zero, [translate by the unit label and subtract](ParticleFactorCancel.lean). No division by a blank reading occurs.
5. Apply that statement to the transformed product. The [exchange case](ParticleFactorExchange.lean) would square to the identity on the first factor, contradicting the return sum. In the ordered case the two multipliers satisfy $a+b=1$. Distinct gains under one shared motion [force perpendicular labels](ParticleFactorSelect.lean), hence a complete pair.
6. Conversely, for a complete pair [both assignments are realized](ParticleFactorComplete.lean). The earlier diagonal theorem allows independent unit phases. Exact multiplication and the displacement condition together restrict them to the displayed pair and its interchange. The outputs determine the whole motion graph. This proves existence and exhaustiveness without selecting a coordinate system.

## Critical and thermal readings of the phases

The simultaneous equations are
$$
ab=1,\qquad a+b=1,\qquad b=a^* .
$$
The [two phases](ParticleFactorSix.lean) are distinct and unique up to interchange. Fix a complete ordered pair and its exact product. For **any** unit multiplier of the first primitive reading, its occurrence in a motion passing the test is [equivalent to the internal critical comparison](ParticleFactorCritical.lean) $a+a^*=1$ and to the existing null graph observation at $2a-1$. The proof constructs the null witness and uses the reverse implication. There is no assertion about external zeros.

For $d=a-b$, the [same diagonal identity](ParticleFactorGap.lean) gives $dd^*=3$. This is the single projection count on the order-two shell, whose ordered count is nine. At the point $d$ the spread $s$ and quadrance $q$ satisfy $4s=1$, $4q=3$. Both faces give the same diagonal entry at the corresponding points. The gap alone would also allow the opposite trace.

## Distinctions and limits

The [three examples](ParticleFactorExamples.lean) hold the first reading fixed.

| Product | Has a definite response at some reference | Admits the displacement test |
| --- | --- | --- |
| Repeated factor $F^2$ | Yes | No |
| Complete pair $FG$ | Yes | Yes |
| Individually completable oblique factors $FU$ | No | No |

The oblique section exists within the solution. Its exclusion from the passing class follows from the exact test. No state is discarded. Even a complete product has a remaining reciprocal phase freedom and admits exchange of its factors. The unordered pair of motions is determined. A particular orientation is not.

This is a classification of the stated symmetry property. The datum has not been shown to require every physical excitation to satisfy it. Neither the six-step return nor the two gains supply particle names, mass, spin, or electric charge. A next question is how the two determined motions act together on *all* compact readings, including the oblique example. The exact tests suggest separating its two quadratic pieces by adding the values at the inverse motions. A proof would need to derive the responses and their degeneracies without choosing a preferred factor or phase.

## Rechecking

After the [diagonal package](../diagonal/README.md#verification), run from this copy

~~~sh
python3 -B particles/factors/check_factors.py
python3 -B particles/factors/test_factors.py
~~~

[The checker](check_factors.py) compares recorded statements, input binders, source fingerprints and proof dependencies. Add `--prepared` to rebuild the factor modules against source-matched local dependencies and replay the proof closures in independent kernels. Use `--replay` to rebuild upstream particle modules too. Both modes require the [prepared compiler and base proof data](../README.md#verification-of-the-scaling-and-shell-results). [Exact examples and mutations](test_factors.py) are independent checks and provide no Lean proof data.

The mathematical imports at the boundary are the local diagonal result and the thermal phase supplier. The general argument uses the recovered operations. The closed example uses the earlier field model and host natural numbers through `polar_closed`. Quantification over predicates, inherited logic and the Lean kernel remain on the [foundational elimination list](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

### Verification record

The [independent replay](../../verification/particle-factors/replay.txt) rebuilt the 29 new modules against 486 source-matched upstream modules. All 46 new theorems and the one definition reported empty axiom lists. The three binder domains matched `polar_select`, the model has no open binders, and the kernel rejected a deliberately corrupted proof. The [saved inventory](../../verification/particle-factors/summary.json) covers the following closures.

| Scope | Declarations | Theorems |
| --- | ---: | ---: |
| Selection on an arbitrary compact reading | 1,530 | 1,249 |
| Public result | 3,806 | 3,173 |
| Closed example | 7,060 | 5,616 |
| Combined general proofs without host natural numbers or the field model | 4,198 | 3,515 |
| Empty-kernel replay including closed examples | 7,469 | 5,975 |

All ten factor tests passed. The datum lock, seven lock tests, the diagonal inventory and nine tests, and the thermal inventory and 134 tests passed as well. The [earlier thermal replay](../../verification/particle-products/thermal-replay.txt) is separate. All 3,278 tracked files of the thermal checkpoint and the four checked critical-line sources matched their baselines.

One process ran at a time under the shared 9,536 MiB guard. The largest observed RSS in the independent replay was 997,968 KiB. Three samples were unavailable. The guard stopped one attempt and the same proof then passed on retry.
