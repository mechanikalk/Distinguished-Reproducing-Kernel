# Which exchange responses respect multiplication of sections?

[The previous result](../operators/README.md) distinguished one minimal family by its role in forming products. It left four free multipliers for an arbitrary linear operator commuting with the shared kernel symmetries. Here we compare **the same operator** against the products, measured exchange and the quarter-turn action.

The question was inspired by the radial channels and the parity discussion in [the earlier particle paper](../../../papers/particles-compact-dual/tex/main.tex). The proof uses no proposed particle assignments. [The public statement](ParticleGradingReturn.lean) starts with the positive entry and the two return equalities of [the locked datum](../../polarization/RHPolarSelection.lean). It constructs the witnesses at every admissible unit. The identities below use ordinary scalar notation for relations on the recovered rows.

## Result

There are exactly two actions on the compact span that pass both the product and exchange comparisons. One fixes every section. **Exactly one changes a section.** The changing action has exchange label $3$. For a section of order $j$ its multiplier $b$ is determined by

$$
2b+j=2.
$$

The four eigenspaces are exactly the four minimal families under simultaneous motions of the two kernel faces. A single quarter turn detects those same spaces. The label of the operator and its multipliers on sections describe different measurements.

| Order $j$ | Independent coefficients | Multiplier of the changing action | Gain under $x\mapsto ix$ | Adjoint of phase |
| ---: | ---: | ---: | ---: | --- |
| 0 | 1 | $1$ | $1$ | Same |
| 1 | 2 | $1/2$ | $i$ | Opposite |
| 2 | 3 | $0$ | $-1$ | Same |
| 3 | 4 | $-1/2$ | $-i$ | Opposite |

The two half readings occur on the families whose quarter-turn values are skew-adjoint. The order-two family is the kernel of the changing action. All four spaces have live sections. A blank section belongs to all four. The [coefficient counts](../rank/README.md) give the number of free positions, with arbitrary recovered scalar rows allowed there. They do not count individual states. Choosing the opposite quarter turn reverses the two non-real phase values while preserving the families and the multipliers.

## Derivation

### 1. Products fix normalization and leave one free step

[ProductRule](ParticleProductRule.lean) compares $T(FG)+FG$ with $(TF)G+F(TG)$ point by point. Equivalently, the difference between $T$ and the identity satisfies the product rule. The factors range over members of any two minimal families. The test applies whenever their pointwise product is represented by a section in the compact span. There is no assumption that arbitrary products remain in that span.

The [classification of shared operators](../operators/ParticleOperatorClass.lean) supplies four multipliers $I,J,N,W$. The earlier [unit column construction](../operators/ParticleOperatorPowers.lean) supplies $F,F^2,F^3$, all reading one at the unit. Three products give exact comparisons.

| Product | Equality at the unit |
| --- | --- |
| Constant origin column squared | $I+1=I+I$ |
| $F\cdot F$ | $N+1=J+J$ |
| $F\cdot F^2$ | $W+1=J+N$ |

Thus $I=1$ and the three successive differences agree. [The converse](ParticleProductGrade.lean) uses the addition of orders on products to prove the test for all allowed inputs. [Blank readings](ParticleGradeValue.lean) are handled without cancelling zero or postulating a live section of higher order. Every step is still possible before exchange is tested.

### 2. Exchange leaves the identity and one changing action

[ExchangeReading](ParticleGradeSelection.lean) tests the measured, normalized column diagonals against a live exchange profile. Its initial coefficient is free. The normalization by the original diagonal is part of how the observation is taken. It does not set that coefficient to one. [Diagonal recovery](../operators/ParticleOperatorProbe.lean) forces the coefficients in this response and the multipliers acting on sections to agree. The product test now fixes the profile scale.

The [critical comparison](../exchange/ParticleTransferTest.lean) fixes the transfer factors. The [thermal report counts](../exchange/ParticleRates.lean) supply the rates. In the radial polynomial with unit constant term, equal successive differences of the measured coefficients are equivalent to vanishing quadratic and cubic terms. The [first two flux equations](ParticleAffineFlux.lean) then force either the zero label or the label three. The reverse implication follows by propagation of the vanishing terms. This short calculation uses no enumeration of candidate labels.

[Both outcomes exist](ParticleGradeBranches.lean). A nonzero reading of the difference from the identity selects the second. [The first flux equation](ParticleAffineMode.lean) forces the increment of the changing action to be minus one half. [The comparison through the thermal census](ParticleGradeBranches.lean) identifies the very same action as the one associated with the unique variable family containing no live product of members of two variable families. Equality of operators means agreement of the graph on every input and output.

### 3. Two independent tests give the same decomposition

[OperatorGain](ParticleGradeSpace.lean) tests for an actual output proportional to the entire input. Its fixed-gain space is invariant. Testing the minimal families contained in this space and applying [the inclusion theorem](../sectors/ParticleSectorInclusion.lean) shows that each eigenspace is the whole family of the corresponding order. [Exhaustion](ParticleHalfGrade.lean) uses a live homogeneous component to recover the order of every live eigenspace. The adjoint comparison is also checked on arbitrary pairs of columns. For the selected operator, [the proof](ParticleGradeAdjoint.lean) gives

$$
(TK_y)(x)^*=(TK_x)(y).
$$

Independently, [the quarter-turn proof](ParticlePhaseGrade.lean) starts with a section responding by a single gain under displacement by $i$. The corresponding space is invariant, and the four attainable powers of $i$ are distinct. The finite range matters because a fourth order would repeat the order-zero phase. The [adjoint calculation](ParticleGradeParity.lean) and [the full comparison](ParticleGradePhase.lean) give the table for either orientation. Each test recovers the same scaling law even when the input is presented as a sum of sections.

## What this leaves open

The product rule is a question about the existing products. The proof exhibits both solutions to that question. It does not establish that every physical comparison must satisfy this rule. The changing witness removes the identity from this particular comparison. The datum still realizes the identity. Neither a preferred orientation nor a physical interpretation of the signs was assumed.

The first open physical step is to identify a recovered state operation for which this product test is necessary. The other normalized exchange profiles already show that symmetry and the exchange equations alone do not imply it. Another comparison to investigate is whether the [critical spread of the unit shell](../README.md) singles out the same positive half on the actual sections without putting the product test into the observation. Interpreting opposite halves as spin or charge, identifying the zero reading with a massless particle, or counting species would require further results. The recovered data do not yet specify those identifications.

## Proof boundary and verification

The [closed example](ParticleGradingModel.lean) obtains the relation and unit from the earlier `polar_closed` construction and applies the same theorem to its recovered input. The general proof constructs the unit, both faces, arithmetic and a quarter turn. It uses the recovered inverse of three, the additive inverse of one and the product of two and three, all obtained inside the public proof. Membership is recorded only after the conclusion is proved.

| Dependency | Use and remaining work |
| --- | --- |
| [Operator return](../operators/ParticleOperatorReturn.lean) | The only direct upstream Lean import. Supplies span, product witnesses, group actions, exchange equations and the critical and thermal comparisons. Its proof closure is checked against the previous inventory. |
| [Datum lock](../../audit/datum_lock.py) | Checks the unchanged input, actual binder domains and transitive foundations. The operator question, phase question and exchange test are audited separately in [the package checker](check_grading.py). |
| Lean rules and compiler | The transitive proofs still use host propositions, quantification, proof terms and elimination. The [contributor guide](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md) describes the independent certificate work still required. No independent replacement checker is claimed. |
| Closed example | Host natural numbers and the earlier field construction remain in the example. A separate general replay excludes those suppliers. |
| Base proof archive | The [parent instructions](../README.md#verification-of-the-scaling-and-shell-results) specify the prepared compiler, proof data and local source requirements. No external particle data enter the proofs. |

From the separate compact-dual copy the saved checks are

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
```

Use `python3 -B particles/grading/check_grading.py --prepared` to rebuild the 15 new modules with 309 matching prepared upstream modules and replay the proof closures. Use `--replay` for a rebuild including the earlier particle modules. Both use the shared guard. [The tests](test_grading.py) include corrupted dependency graphs, an extra input, and external exact arithmetic checks. The examples provide no proof data.

### Recorded checks

The [replay log](../../verification/particle-grading/replay.txt) records 38 theorems and four definitions with empty axiom reports. The three public binder domains matched `polar_select`. The empty kernel rejected the deliberately corrupted proof. The new Lean modules import only one another and `ParticleOperatorReturn`. No Mathlib imports or Lean axioms were added. The highest sampled resident memory during replay was 1,000,592 KiB under the 9,536 MiB cap.

| Closure | Declarations | Theorems |
| --- | ---: | ---: |
| Public grading theorem | 3,756 | 3,112 |
| Combined general replay without natural numbers or the field model | 3,836 | 3,183 |
| Full replay with closed examples | 7,098 | 5,634 |

The datum lock, the saved thermal, sector and operator checks, and the seven grading tests passed. The new replay used matching prepared upstream modules. It did not rebuild every thermal source file. The original three datum files and the incidence-line source were compared directly to commit `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. The full 3,278-file thermodynamics checkpoint was unchanged.
