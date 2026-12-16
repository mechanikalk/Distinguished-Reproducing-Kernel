# Three historical statements entail ten others

[Joint proof](Joint.lean#L61) · [Checker completeness](Joint.lean#L16) · [Quotient readback](Joint.lean#L40) · [Audit](legacy-audit.json)

The archive has 153 unresolved generated proposition equalities, two constructive search goals and eight arithmetic statements whose types already pass the dependency check after the prior proof repairs. [The new equivalence](Joint.lean#L61) proves that three of the 153, at the universe instances below, suffice for all ten search and arithmetic results. Every retained premise is itself an open historical statement. This accounts for dependencies and gives **zero new unconditional proofs of the historical statements**.

## Which three?

| Name in the proof | Historical name under `Concise` | Universe instance | Meaning |
|---|---|---|---|
| `constantRule` | `CompatibleLogic.coordinateSubspace_empty._simp_1_2` | 1 | Quantifying a constant proposition over a nonempty sort gives that same proposition. |
| `divisionRule` | `QuadranceSpread.pointLineSpread_zero_iff._simp_1_1` | 0 | A zero quotient test equals the disjunction of the two zero tests. |
| `functionRule` | `CrossPole.crossPole_eq_zero_iff._simp_1_1` | 1, 1 | Equality of dependent functions equals the proposition that all their values agree. |

Each rule requires literal equality of propositions. The checker compares the polymorphic definitions with the original binders and universe lists. The proof specializes each definition only as shown.

## The six consequences of the first two rules

[Positive extraction](Joint.lean#L11) works for any proposition \(P\). Write \(L(P)\) for the type of lifted proofs of \(P\). Every element of \(L(P)\) carries a proof of \(P\), so \(\forall p:L(P),P\) always holds. Whenever \(P\) holds the constant rule identifies this proposition with \(P\) itself. If \(\neg\neg P\), that identity holds under double negation. The earlier division argument removes double negation from an equality in an ordinary type, applied here to two elements of `Prop`. Transport therefore produces \(P\). Applying this result to the constructive checker’s existing double-negated conclusions yields both historical search statements.

[Readback](Joint.lean#L40) uses \(D(P)=(\forall p:L(P),\mathrm{False})\). The first two rules give both \(D(D(P))\leftrightarrow P\) and literal equality \(D(D(P))=D(D(Q))\) for equivalent inputs. For any equivalence relation on an ordinary type, this makes \(z\mapsto D(D(x\sim z))\) a well-defined quotient test. Equality of the classes of \(x,y\) therefore gives \(x\sim y\). Only the readback direction is proved. The rule sending related representatives to equal classes remains open.

For the historical Cauchy quotient the constant sequences one and zero fail this relation. Hence the corresponding complex numbers are distinct, which supplies the four [nonvanishing results](Joint.lean#L51). Neither the numeral rule nor the function rule occurs in this part of the proof.

## The other four consequences

[Function equality alone](Joint.lean#L55) implies that replacing a coordinate by its existing value leaves the environment unchanged. This gives all three parameter statements and the affine tail identity through the earlier function lemmas.

| Historical targets under `Concise` | Number |
|---|---:|
| `ConstructiveScope.derivation`, `ConstructiveScope.complete` | 2 |
| `ProjectiveArithmetic.numberPoint_ne_zero`, `ProjectiveInterpretation.ofComplex._proof_1`, `AffineStabilizerMoment.affineLift_nonzero`, `SignedMetricReadout.affineLift_nonzero` | 4 |
| `NativeFiniteSumSemantics.allParameters_self`, `NativeFrameKernelMeaning.allParameters_self`, `NativeKernelReturnProblemMeaning.allParameters_self`, `TrianglePhase.affineTail_lift` | 4 |

## Checks

The [submitted source](legacy-input.txt) combines pinned arithmetic support, the old constructive proof search through double negation and [the new fragment](Joint.lean). All 13 historical statements are checked against the original type expressions. For the affine tail identity this comparison expands a generated proof constant. None of the 13 old proofs is imported into the replay. The [dependency lists](legacy-audit.json) record the scopes of the five main results. The search proof has no quotient primitives among its 919 dependencies. The joint proof uses 2,198 declarations, including 698 Mathlib and 170 Drk declarations.

Two replays gave identical evidence. The fresh kernel checked 7,080 declarations with zero imports and zero trust, including 4,452 theorems with the recording checks. All 15 new roots have empty axiom lists. [Ten corrupted proof controls](legacy-replay.log) failed as expected. No `Classical.choice`, `Quot.sound` or `propext` occurs. The historical comparison uses Lean's quotient primitives, two opaque Real helper definitions and selected historical Mathlib, Batteries and Drk definitions. This experiment is separate from the intrinsic geometry proof.

The offline evidence check uses the parent archive `../ReturnBasis.zip`. The second command also needs Lean 4.29.1 and the original compiled libraries.

```sh
python3 -B check_legacy.py
ulimit -s 65520
python3 -B replay_legacy.py
```
