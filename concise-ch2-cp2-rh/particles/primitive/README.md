# How many scalar readings recover the whole pairing?

One reading fails. **Two suffice, and every successful pair consists of the evaluations against two perpendicular unit labels.** Their roles can be exchanged by one simultaneous symmetry of both kernel faces. Fixing the first label determines the direction of the second. The phase of the second remains free.

The [public Lean theorem](ParticlePrimitiveReturn.lean) starts with the positive entry and the two local equalities of [the locked datum](../../polarization/RHPolarSelection.lean). Its conclusion holds at every admitted unit. The [closed example](ParticlePrimitiveModel.lean) realizes the entire result. All equalities of labels and scalars below are agreements of rows. All statements about functions stand for tests on their complete evaluation graphs.

## The question and its scope

The [earlier paper’s discussion of the frame action](../../../papers/particles-compact-dual/tex/main.tex) suggests looking for a two-component structure before assigning physical spin. The previous [sector](../sectors/README.md) and [product](../operators/README.md) results single out a primitive variable family. Individual states in that family were still undetermined. Can we recover the family and its distinguished members by asking which scalar readings together reproduce the pairing?

The comparison we test is already present in the datum's recovered frame expansion. It adds a scalar product from each reading using the recovered adjoint. Minimality below concerns that comparison. Arbitrary encodings and claims about how many physical particles exist are outside the theorem.

### Recover the labels without assuming a linear space of outputs

[OutputRows and PairResolution](ParticlePrimitiveSum.lean) allow arbitrary tables $F,G$ that have a reading everywhere and respect equivalent output names. There is no prescribed value at a point, linearity, uniqueness of values or membership in a section space. For all $x,y$ and **all** readings of these tables, ask whether

$$
\langle x,y\rangle=F(x)F(y)^*+G(x)G(y)^* .
$$

[The proof](ParticlePrimitiveResolution.lean) assembles the two readings in a temporary frame. Preservation of the pairing makes this a symmetry of the compact table. Its preimages of the two frame directions give labels $u,v$. Therefore

$$
F(x)=\langle x,u\rangle,\qquad G(x)=\langle x,v\rangle,\qquad
\langle u,u\rangle=\langle v,v\rangle=1,\qquad \langle u,v\rangle=0.
$$

Conversely expansion in that frame recovers the pairing at every pair of points. The recovered frame at the unit realizes a successful pair. If a single table could give the complete pairing as $F(x)F(y)^*$, appending a blank table would produce a successful pair whose second member vanishes at its own unit label. This contradicts the unit reading.

[An independent test](ParticlePrimitiveRead.lean) matches two output tables against the coordinates of a point in any unit frame. The resulting correspondence must cover every input and preserve the comparison table. Either kernel face gives the same successful pairs, for every target frame. The proof uses the [whole-table action](../../RHFrameAction.lean) and the existing reconstruction of the pairing from the tables. Equality of a single cubic value would be insufficient.

### What distinguishes the two readings?

[Each primitive section](ParticlePrimitiveLabel.lean) is evaluation against a unique label up to row equality, including the blank section. Conversely every such evaluation belongs to that family. The [exchange and thermal calculation](../contrast/README.md) identifies precisely this family by gain $H$, where $H+H=1$. The [gain proof](ParticlePrimitiveGain.lean) refers to the very operator selected by order agreement together with vanishing projection trace.

For every successful pair we get the following exact observations.

| Input | First reading | Second reading |
| --- | ---: | ---: |
| $u$ | $1$ | $0$ |
| $v$ | $0$ | $1$ |

The [perpendicular line](ParticlePrimitivePerp.lean) gives all zeros of either reading as exactly the scalar multiples of the other label. Neither reading is a multiple of the other. The [interchange proof](ParticlePrimitiveSwap.lean) supplies one common symmetry exchanging both labels and the full readings. This distinguishes two directions relative to each other without preferring either one absolutely.

A primitive section with label $u$ has a partner exactly when any of the following equivalent tests succeeds.

* The self-pairing of $u$ is one.
* A common symmetry sends $u$ to the chosen unit.
* Its measured spread $s$ is critical, $s+s^*=1$.
* The [normalized column reading](../contrast/ParticleContrastShell.lean) of the selected operator at $u$ is $H^2$.
* The four [degree readings](../response/ParticleCalibration.lean) at $u$ agree with their reversal.
* At the displacement $d$ determined by $q+d=s$, the same two tables admit an indexed null witness in the sense of [the internal critical-line theorem](../../incidence-line/README.md). Both implications use the measured displacement. This statement concerns the internal graph.

There is an actual shell and operator observation at every point. The [completion theorem](ParticlePrimitiveComplete.lean) connects the tests on that same label. The section gain $H$ and the column reading $H^2$ are different measurements.

The [single and paired projection counts](../../thermodynamics/ThermalProjectionCensus.lean) at order one are two and four respectively. The rectangle formed by two copies of that order also gives four. These count distinct reports. The argument excluding one output and constructing a pair does not rely on these counts.

## How one partner choice extends to the whole state

[ReverseReading](ParticlePrimitiveReverse.lean) asks for a total correspondence $J$ reproducing both tables with the arguments exchanged. Test each step $x\mapsto Jx$ against the unit cell on **both** faces. The existing real-pairing comparison makes this equivalent to $\langle x,Jx\rangle=0$.

For every reversing correspondence, exact comparison entails additivity and the adjoint on scalars. It also implies $J(ix)=-iJ(x)$ for every recovered quarter turn. The [sign theorem](ParticlePrimitiveSquare.lean) proves the equivalence

$$
(\forall x,\ K(x,Jx)=L(x,Jx)=1)\quad\Longleftrightarrow\quad
(\forall x,\ J^2x=-x).
$$

For the forward implication, test $x+y$. The two diagonal terms vanish, leaving
$\langle x,Jy\rangle+\langle y,Jx\rangle=0$. Take one input to be $Jx$. Reversal makes the sum of $J^2x$ and $x$ perpendicular to every point, including itself. Anisotropy forces that sum to vanish. Conversely, reversal and $J^2x=-x$ make the mixed reading equal to its negative. The recovered double is cancellable. Every nonblank point returns after four applications and differs from its second image.

The existence proof uses the previously derived perpendicular motion. **Every** admissible ordered unit pair occurs as $u,Ju$ for some such global $J$. [Fixing that one image](ParticlePrimitivePin.lean) fixes all the others up to equal rows. For two possible global correspondences $J$ and $J'$ there is a unique scalar row $a$ of unit norm such that $J'x=aJx$ for every $x$. [Every unit phase occurs](ParticlePrimitivePhase.lean). This leaves one global phase, with no independent phase at each point. The ordinary symmetry that interchanges the two readings and the reversing correspondence with square $-1$ have different comparison laws.

## Boundary of the particle claim

These results force the least number of outputs for exact additive recovery of the pairing, classify each successful output and derive what the two kernel tests imply for a global partner map. The unit-cell test is an explicit comparison. Existence of a correspondence satisfying it is proved. It is not asserted that every reversal passes it.

The next physical question is which distinctions among these internal states survive measurements beyond a change of frame. An interchange preserving both faces rules out distinguishing the members by their common diagonal or gain alone. A physical particle assignment would need further derived observables that distinguish the proposed species, together with a proof of which states they exhaust. No spacetime rotation, spin-statistics law, electric charge, mass or species list is supplied here.

## Dependency and verification record

| Dependency | Use and remaining work |
| --- | --- |
| Local proof imports | The new Lean files import one another and `ParticleContrastReturn` only. [The checker](check_primitive.py) audits the transitive proof dependencies, including independent tests for hidden classification or a sign law. |
| Common datum | Each public binder is checked against `polar_select`. The earlier recovery proof supplies the reverse implication to the input. Recording uses `hs_member_rule` only after proving the result. |
| Host logic | Propositions, quantification over graphs, proof terms, elimination and Lean type checking remain. Empty axiom lists do not eliminate these. The [contributor guide](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md) records the longer-term replacement goal. |
| Nonvacuity | Only the separate closed model depends on the earlier field construction and its host natural numbers. The general proofs have a separate replay without those suppliers. |
| External proof data | [The base verification instructions](../README.md#verification-of-the-scaling-and-shell-results) describe the prepared compiler, dependency sources and proof data. The examples in [the tests](test_primitive.py) are independent checks and supply no proof terms. |

From the separate compact-dual copy run

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B particles/sectors/check_sectors.py
python3 -B particles/sectors/test_sectors.py
python3 -B particles/operators/check_operators.py
python3 -B particles/operators/test_operators.py
python3 -B particles/grading/check_grading.py
python3 -B particles/grading/test_grading.py
python3 -B particles/contrast/check_contrast.py
python3 -B particles/contrast/test_contrast.py
python3 -B particles/primitive/check_primitive.py
python3 -B particles/primitive/test_primitive.py
```

Use `python3 -B particles/primitive/check_primitive.py --prepared` to rebuild the new modules with matching prepared dependencies and replay the proof closures. The `--replay` option also rebuilds earlier particle modules. Both use one Lean job at a time through the shared guard.

### Results of the replay

The [replay log](../../verification/particle-primitive/replay.txt) records all 15 new modules rebuilt with 336 prepared upstream modules. Each of the 36 new theorems and four definitions reported an empty axiom list. The three input domains matched `polar_select` and the closed example has no open binders. The replay rejected a corrupted existence proof. All eight package tests passed, including independent arithmetic examples and mutations that introduced a hidden conclusion, removed the skew calculation or removed the direct critical-line connection.

| Scope | Declarations | Theorems |
| --- | ---: | ---: |
| Public primitive result | 3,776 | 3,131 |
| Combined general replay without Nat or the field model | 3,911 | 3,248 |
| Full replay with closed examples | 7,174 | 5,700 |

The first inventory check identified a missing link between the measured critical spread and the graph witness. The final statement includes the graph equivalence at the same observed label and the transfer calibration at the unit. The successful replay includes both directions of the internal critical-line proof.

One guard sample was unavailable. The highest recorded RSS was 1,007,152 KiB with one Lean worker and a 9,536 MiB limit. The saved datum, thermal, sector, operator, grading and contrast checks passed. Prepared dependencies were reused for replay. The underlying 3,278 files matched thermodynamics checkpoint `64f7a1f6`. The direction, view, polarization and incidence-line sources matched critical-line checkpoint `4fe8bb34`.
