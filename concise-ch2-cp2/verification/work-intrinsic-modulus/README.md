# Recovering the paired operators

[repeat_pair](ModEntry.lean#L51) constructs a common skew-adjoint operator from the existing script reproduction law on the compact cubic model. It takes no operator, complex unit, square-root hypothesis or classification of geometries as input. The [two examples](ModCases.lean) make the distinction concrete.

## Which sign belongs to which geometry?

Use the positive Hermitian form \(H_+\) on homogeneous coordinates \((t,w)\) and the form \(H_-\) obtained by changing the sign of the spatial block. Write \(h\) for the spatial product, linear in its first slot. The earlier [form calculations](../work-intrinsic-product-cycle/CycleForms.lean#L23) determine the generators.

| Generator | Formula | Adjoint for \(H_+\) | Adjoint for \(H_-\) |
| --- | --- | --- | --- |
| Hyperbolic \(B_v\) | \((h(w,v),tv)\) | \(B_v\) | \(-B_v\) |
| Compact \(C_v\) | \((-h(w,v),tv)\) | \(-C_v\) | \(C_v\) |

Each generator is skew-adjoint for the form its motion preserves. Both signs appear on the real model too. A finite compact rotation preserves \(H_+\). Its [skew part](../work-intrinsic-phase-growth/GrowthCompact.lean#L34) is a compact generator.

The extra information is in how the two families compose. For the recovered \(i\), set \(Jx=ix\). Then
\[
 J^2=-I,\qquad J^*=-J,\qquad C_{iv}=J B_v,\qquad
 C_{iv} B_w = B_v C_{iw}.
\]
The same \(i\) works in every direction. Four compact factors with rotated directions recover the ordered product of the four boosts. The two-factor mixed identity is part of [Compatible](../work-intrinsic-product-cycle/CycleReturn.lean#L45), which also requires preservation of every comparison label.

## How little of the operator needs to be tested?

[FiniteTest](ModFinite.lean#L14) starts with an arbitrary map \(J\) on homogeneous vectors. Write \(E=(1,0)\) and \(\pi(t,w)=t\). Test skewness against this one axis, \(\pi(Jx)=-H_+(x,JE)\). For each spatial direction \(v\), there must be a self-adjoint map \(M\) for \(H_+\) preserving \(H_-\) with spatial component of \(ME\) equal to \(v\), such that
\[
 \pi(JMx)=\pi(MJx)\quad\text{for all }x.
\]
This equation requires only the time component. It ranges over every input.

1. [finite_axis](ModFinite.lean#L36) tests the direction given by the spatial part of \(JE\). Its squared norm vanishes, so anisotropy forces that part to be zero.
2. [finite_scalar](ModFinite.lean#L58) reads the two other components against the reached directions. This forces \(Jx=cx\) with \(\bar c=-c\). No linearity of \(J\) is assumed.
3. [finite_normalize](ModNormalize.lean#L13) uses the boosts to obtain a self-adjoint \(r\) with \(r^2=c\bar c\). For nonzero \(J\), \(r\ne0\) and \(i=c/r\) satisfies \(i^2=-1\). This normalizes the same map, \(J=r\,\mathrm{act}(i)\).
4. [finite_selection](ModCentral.lean#L50) proves that existence of a nonzero solution is equivalent to algebraic complexification over the fixed field in this model class. [repeat_pair](ModEntry.lean#L51) derives such a normalized solution under the existing reproduction law.

The [constructed real plane](ModCases.lean#L32) has finite boosts and both generator signs, yet every map satisfying the test is zero. The [countable complex model](ModCases.lean#L49) has a nonzero normalized solution and the mixed product law. It fails the script reproduction law. Thus the operator criterion alone cannot supply the full law.

## The product on the original relation

[scripted_pair](ModReturnPair.lean#L50) works directly with the comparison relation \(K(x,y,z)\) under [Repeat.Law](../work-intrinsic-reproduced-motion/RepeatLaw.lean#L53). It recovers a self-adjoint exchange \(H\), a scalar quarter-turn \(J\) and the skew-adjoint \(A=JH\). These are relations on points, with all representatives allowed. The conclusions include

\[
       AH=HA=J,\qquad A^2=-I,\qquad A^4=I.
\]

Here \(-I\) denotes additive opposite and \(I\) in the fourth power means equality of incidence rows. Both \(H\) and \(A\) preserve every label. [slide](ModMixed.lean#L24) moves \(H\) across a scalar action, so the proof works whichever representatives occur between factors.

[return_pair](ModReturnPair.lean#L21) needs only return at the marks and reporting. Among all scalar multiples of \(H\), exactly two scalar labels give a total skew-adjoint action preserving all comparisons. They are the same two labels recovered from either quadrance or spread. This is an algebraic result on the table. Identifying these particular exchanges with the homogeneous generators on two analytic manifolds would require a further argument.

## Further results on the relation

* [adjoint_pair](ModAnti.lean#L28) constructs a self-adjoint exchange and a skew-adjoint plane turn on a returning table. They preserve all comparisons. Reversing their order gives a half-turn relative to the original result. Both are nonscalar, so this does not give a scalar \(i\).
* [selection](ModNative.lean#L61) and [scalar_pair](ModOrient.lean#L21) use closure and whole comparison together. Exactly two opposite labels act by total, skew-adjoint, comparison-preserving scalar motions. Both [quadrance and spread](../work-native-total-comparison/NativeTotalValues.lean#L34) recover the same pair, arithmetic, and the original table. The represented norms are exactly the squares of self-adjoint scalars on either graph.
* [complete_roots](ModComplete.lean#L39) decomposes a represented norm as two fixed squares. The ratio test gives a reachable quotient in one of the two orders. [square_step](../work-native-intrinsic-limits/NativeFlowNorm.lean#L109) supplies a **fixed** root at the unit increment, and scaling recovers the original norm. The older reached-step conclusion discarded the fixedness proof.
* [original](ModNative.lean#L35) recovers the [symmetric return test and an asymmetric cell](../work-intrinsic-phase-growth/README.md) together on a functional table. [readback](ModNative.lean#L42) gives an equivalence under ordinary return. [joint](ModDatum.lean#L20) uses the earlier simultaneous orbit, return, twin and restoration predicates at common marks.
* In the model, [spin_selection](ModSpin.lean#L85) and [spin_conjugacy](ModSpin.lean#L47) give equivalent descriptions by symmetries of the comparison function. Every surjective input symmetry preserving all values and fixing all output labels has a square root of the same kind. Equivalently, all [global reversals](ModSpinAction.lean#L24) are conjugate by such symmetries.

## Assumptions and limits

| Scope | Inputs already present in the project | What follows here |
| --- | --- | --- |
| A relation on points | [ReturnsAt](../work-native-total-comparison/NativeTotalCompare.lean#L38) | Nonscalar exchange, plane turn and their anticommutation |
| The same relation | ReturnsAt and [reports](../work-intrinsic-reproduced-motion/RepeatInput.lean#L56) | The two orientations for the skew exchange and its two- and four-step products |
| The same relation | [Flow.ClosedTable](../work-native-intrinsic-limits/NativeFlowDual.lean#L23) and [WholeComparison](../work-native-total-comparison/NativeTotalCompare.lean#L46) | A common frame for scalar phases, arithmetic, reconstruction and fixed roots of all represented norms |
| Cubic model plane | [Fld](../work-field-witness/ClaudeField.lean#L10) and the original script reproduction law at the model marks | Algebraic complexification, both operators, the normalized product identities, directed symmetry roots, and positive reproduction |
| Concrete examples | Constructed types in the existing development | The two unconditional tests in [ModCases](ModCases.lean) |

The model already uses ordered pairs, one homogeneous coordinate and a cubic comparison. Its field interface includes commutative field laws, an involution, an equality disjunction, anisotropy and closure of norms under sums of two norms. [model_repeat_iff](ModLive.lean#L86) proves equivalence with the earlier [datum test](../work-intrinsic-common-motion/CommonInput.lean#L60) at the model marks by evaluating the printed expressions. It needs no choice of representatives for arbitrary predicates. This equivalence has not been established on arbitrary carriers.

The script law includes reports, local edges, the orbit equation, and existence of a script on the first returned table. Deriving all those demands from bare invariance with growth remains open. The real and countable complex examples do not give an instance of the full script law. The results concern algebraic complexification over a fixed field. They leave analytic completion, selection of the standard CH²/CP² pair, and an absolute physical unit open.

## Verification

The [declaration list](Declarations.md) separates the explicit theorems and definitions. The [proposition inventory](Propositions.md) reconciles this extension with the previous reports. The new terminology consists of FixedRoots, PhaseRoots, Directed, Reversing, spin, reflect, SpinRoots, ConjugateReversals, FiniteTest and TurnExchange. No earlier input predicate was altered.

The [checker](ModReplay.lean) rebuilds the declarations used by all 23 modules from an empty Lean 4.29.1 kernel environment with trust level zero. The [replay log](replay.log) reports 13,874 checked declarations including 9,987 proofs. All 75 named theorems and 10 explicit definitions have empty axiom lists. The proof closures exclude Mathlib, the historical family-selection modules, quotient primitives, partial or unsafe declarations and any named axioms. The two relational checks exclude the model field namespaces as well. The 5,243 terms used by `scripted_pair` and 11,265 used by `scalar_pair` include transitive dependencies. The checker also confirms rejection of a corrupted proof.

The membership checks apply the existing [verified-bit](../work-intrinsic-return-energy/ReleaseReturn.lean#L81) and [early membership](../work-intrinsic-comparison-range/RangeReturn.lean#L40) rules to each of the 9,987 proof statements on the constructed table, the countable complex model, and universally under whole comparison. Early membership includes the same label at the first stage and in every nonempty radially closed fixed state. These rules take an already established proof. For a conditional theorem the recorded proposition is the entire implication. Recording does not establish its premise or justify Lean's underlying type theory.

The [original axiom list by namespace](Axioms.md) covers the 3,772 statements in the original concise audit. Of those, 2,718 have recorded dependencies on standard Lean axioms. Those exact statements remain outside this replay. The 7,257 indexed theorem names across 41 reports and the 9,987 replayed proof declarations count different sets. The [coverage table](Propositions.md) gives their intersection.

Run from this directory with the existing sibling builds present.

```sh
python3 -B check.py
python3 -B inventory.py
python3 -B inventory.py scripted_pair
python3 -B inventory.py --axioms Concise.QuadranceSpread
```

The [clean build](verify.log) uses the preceding project's hash-checked GrowthCells object for elaboration, compiles all local modules in an isolated temporary directory and repeats the kernel check in memory. The check compares its audit and membership output with the saved copies. The [compressed closure](modulus-closure.json.gz) holds names and owners. There is no separate binary proof archive for this extension. The [source package](Modulus.zip) contains the new sources, local checker, reports and documentation. It depends on the sibling development for rebuilding.
