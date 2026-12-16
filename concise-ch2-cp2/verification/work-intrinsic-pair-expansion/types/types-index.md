# Exact historical type recovery

The [graph report](types-blockers.json) lists every affected constant directly mentioned in each historical statement, one shortest path per original axiom, and the remaining dependencies. The [kernel report](types-audit.json) gives the proof closure of each checked root and all 42 historical signatures.

## Original names with new proofs

| Historical name | Proof or statement | Original type dependencies |
|---|---|---|
| `Concise.CompatibleCertificate.atomCertificate_infers` | [atom](Repair.lean#L197) | propext |
| `Concise.CompatibleCertificate.witness_infers` | [certificate](Repair.lean#L176) | propext |
| `Concise.ConstructiveTreeChecker.accepted_exactly` | [accepted](Repair.lean#L101) | propext |
| `Concise.ConstructiveTreeChecker.checkClosedNe_eq` | [negLeaf](Repair.lean#L48) | propext |
| `Concise.ConstructiveTreeChecker.checkClosed_eq` | [leaf](Repair.lean#L43) | propext |
| `Concise.ConstructiveTreeChecker.inferAProof_eq` | [arithmetic](Repair.lean#L53) | propext |
| `Concise.ConstructiveTreeChecker.inferNProof_eq` | [number](Repair.lean#L79) | propext |
| `Concise.CubicBridge.first_degree` | [first](Repair.lean#L156) | propext |
| `Concise.CubicBridge.second_degree` | [second](Repair.lean#L159) | propext |
| `Concise.CubicCertificate.coefficientCalculations_checked` | [coefficients](Repair.lean#L119) | propext |
| `Concise.CubicCheckerBridge.closed_check` | [bridge](Repair.lean#L133) | propext |

## Original names whose old proof now checks

| Historical name | Proof or statement | Original type dependencies |
|---|---|---|
| `Concise.CompatibleCertificate.certificate_indices` | Original proof | propext |
| `Concise.CompatibleCertificate.equalityFormula_indices` | Original proof | propext |
| `Concise.CubicCertificate.wrong_mixed_coefficient_rejected` | Original proof | propext |
| `Concise.FrameCompletion.completion._sparseCasesOn_1.else_eq` | Original proof | propext |

## Checked statements awaiting proofs

| Historical name | Proof or statement | Original type dependencies |
|---|---|---|
| `Concise.CompatibleCertificate.certificate_infers` | [inspect10](Repair.lean#L288) | Classical.choice, Quot.sound, propext |
| `Concise.CompatibleCertificate.code_eq_legacy` | [inspect11](Repair.lean#L289) | Classical.choice, Quot.sound, propext |
| `Concise.CompatibleCertificate.corrupt_rejected` | [inspect12](Repair.lean#L290) | Classical.choice, Quot.sound, propext |
| `Concise.ConstructiveEncoders.encodeTraceChildren_eq` | [inspect13](Repair.lean#L291) | Classical.choice, Quot.sound, propext |
| `Concise.ConstructiveEncoders.encodeTraceProof_eq` | [inspect14](Repair.lean#L292) | Classical.choice, Quot.sound, propext |
| `Concise.ConstructiveTraceChecker.accepted_exactly` | [inspect15](Repair.lean#L293) | Classical.choice, Quot.sound, propext |
| `Concise.ConstructiveTraceChecker.check_eq` | [inspect16](Repair.lean#L294) | Classical.choice, Quot.sound, propext |
| `Concise.ConstructiveTraceChecker.children_eq` | [inspect17](Repair.lean#L295) | Classical.choice, Quot.sound, propext |
| `Concise.ConstructiveTraceChecker.infer_eq` | [inspect18](Repair.lean#L296) | Classical.choice, Quot.sound, propext |
| `Concise.ConstructiveWitness.accepted_encoded` | [inspect19](Repair.lean#L297) | Classical.choice, Quot.sound, propext |
| `Concise.CrossPole.crossPole_eq_zero_iff._simp_1_2` | [inspect1](Repair.lean#L279) | propext |
| `Concise.CubicCertificate.certificateCode_eq_legacy` | [inspect20](Repair.lean#L298) | Classical.choice, Quot.sound, propext |
| `Concise.CubicCertificate.certificate_accepted` | [inspect21](Repair.lean#L299) | Classical.choice, Quot.sound, propext |
| `Concise.CubicCertificate.certificate_infers` | [inspect22](Repair.lean#L300) | Classical.choice, Quot.sound, propext |
| `Concise.CubicCertificate.coefficientCertificates_infer` | [inspect23](Repair.lean#L301) | Classical.choice, Quot.sound, propext |
| `Concise.CubicCheckerBridge.certificate_accepted_from_core` | [inspect24](Repair.lean#L302) | Classical.choice, Quot.sound, propext |
| `Concise.CubicCheckerBridge.check_compatibility` | [inspect25](Repair.lean#L303) | Classical.choice, Quot.sound, propext |
| `Concise.CubicCheckerBridge.infer_compatibility` | [inspect26](Repair.lean#L304) | Classical.choice, Quot.sound, propext |
| `Concise.FrameCompletionExtension.auxiliaryFrame_general_position._simp_1_8` | [inspect2](Repair.lean#L280) | propext |
| `Concise.ProductSolution.code_eq_legacy` | [inspect27](Repair.lean#L305) | Classical.choice, Quot.sound, propext |
| `Concise.ProjectiveArithmetic.add_valid._simp_1_32` | [inspect3](Repair.lean#L281) | propext |
| `Concise.ProjectiveArithmetic.frame_domains._simp_1_5` | [inspect4](Repair.lean#L282) | propext |
| `Concise.ProjectiveArithmetic.mul_valid._simp_1_33` | [inspect5](Repair.lean#L283) | propext |
| `Concise.ProjectiveArithmetic.neg_valid._simp_1_31` | [inspect6](Repair.lean#L284) | propext |
| `Concise.ProjectiveArithmetic.sub_valid._simp_1_33` | [inspect7](Repair.lean#L285) | propext |
| `Concise.ProjectiveReciprocal.division_valid._simp_1_7` | [inspect8](Repair.lean#L286) | propext |
| `Concise.ProjectiveReciprocal.reciprocal_valid._simp_1_7` | [inspect9](Repair.lean#L287) | propext |

## Supporting theorem bodies replaced

| Historical name | Proof or statement | Original type dependencies |
|---|---|---|
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_1` | [encode1](Repair.lean#L229) | Support |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_2` | [encode2](Repair.lean#L232) | Support |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_3` | [encode3](Repair.lean#L235) | Support |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_4` | [encode4](Repair.lean#L238) | Support |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_5` | [encode5](Repair.lean#L241) | Support |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_6` | [encode6](Repair.lean#L244) | Support |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_7` | [encode7](Repair.lean#L247) | Support |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_8` | [encode8](Repair.lean#L250) | Support |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_1` | [infer1](Repair.lean#L253) | Support |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_2` | [infer2](Repair.lean#L256) | Support |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_3` | [infer3](Repair.lean#L259) | Support |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_4` | [infer4](Repair.lean#L262) | Support |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_5` | [infer5](Repair.lean#L265) | Support |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_6` | [infer6](Repair.lean#L268) | Support |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_7` | [infer7](Repair.lean#L271) | Support |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_8` | [infer8](Repair.lean#L274) | Support |
| `Nat.div_lt_self` | [division](Repair.lean#L23) | Support |
| `Nat.succ_ne_zero` | [successor](Repair.lean#L20) | Support |
| `SubtractionMonoid.toSubNegZeroMonoid._proof_1` | [negZero](Repair.lean#L37) | Support |

## Largest original direct dependencies

For each axiom, the table counts the original statements that directly mention the given constant with a dependency on that axiom. Columns overlap. The machine-readable report includes all names. This table gives the 20 most frequent starting points.

| Original constant | Classical.choice | Quot.sound | propext |
|---|---:|---:|---:|
| `Complex` | 1889 | 1889 | 1889 |
| `instCommCStarAlgebraComplex` | 768 | 768 | 768 |
| `Complex.instSemiring` | 759 | 759 | 759 |
| `NormedCommRing.toSeminormedCommRing` | 712 | 712 | 712 |
| `PseudoMetricSpace.toUniformSpace` | 711 | 711 | 711 |
| `UniformSpace.toTopologicalSpace` | 0 | 711 | 711 |
| `SeminormedCommRing.toSeminormedRing` | 710 | 710 | 710 |
| `SeminormedRing.toPseudoMetricSpace` | 709 | 709 | 709 |
| `Complex.instNormedAddCommGroup` | 697 | 697 | 697 |
| `CommCStarAlgebra.toNormedCommRing` | 693 | 693 | 693 |
| `ENormedAddCommMonoid.toESeminormedAddCommMonoid` | 692 | 692 | 692 |
| `ESeminormedAddCommMonoid.toAddCommMonoid` | 692 | 692 | 692 |
| `NormedAddCommGroup.toENormedAddCommMonoid` | 692 | 692 | 692 |
| `Concise.HermitianCycles.Homogeneous` | 638 | 638 | 638 |
| `Complex.instModuleSelf` | 623 | 623 | 623 |
| `Complex.instZero` | 588 | 588 | 588 |
| `Pi.Function.module` | 0 | 529 | 0 |
| `Pi.addCommMonoid` | 0 | 389 | 0 |
| `Real` | 370 | 370 | 370 |
| `Complex.instCommSemiring` | 335 | 335 | 335 |

## Decoder proofs for further investigation

These 32 historical proof bodies sit on every surviving axiom path for the 39 statements listed below. This is a graph calculation only. The proofs still need replacements.

- `Drk.Logicality.NativeArithmetic.decodeAProof._proof_1`
- `Drk.Logicality.NativeArithmetic.decodeAProof._proof_2`
- `Drk.Logicality.NativeArithmetic.decodeAProof._proof_3`
- `Drk.Logicality.NativeArithmetic.decodeAProof._proof_4`
- `Drk.Logicality.NativeArithmetic.decodeAProof._proof_5`
- `Drk.Logicality.NativeArithmetic.decodeAProof._proof_6`
- `Drk.Logicality.NativeArithmetic.decodeAProof._proof_7`
- `Drk.Logicality.NativeArithmetic.decodeAProof._proof_8`
- `Drk.Logicality.NativeArithmetic.decodeATerm._proof_1`
- `Drk.Logicality.NativeArithmetic.decodeATerm._proof_2`
- `Drk.Logicality.NativeArithmetic.decodeATerm._proof_3`
- `Drk.Logicality.NativeArithmetic.decodeATerm._proof_4`
- `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_1`
- `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_2`
- `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_3`
- `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_4`
- `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_5`
- `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_6`
- `Drk.Logicality.NativeArithmetic.decodeNProof._proof_1`
- `Drk.Logicality.NativeArithmetic.decodeNProof._proof_2`
- `Drk.Logicality.NativeArithmetic.decodeNProof._proof_3`
- `Drk.Logicality.NativeArithmetic.decodeNProof._proof_4`
- `Drk.Logicality.NativeArithmetic.decodeNProof._proof_5`
- `Drk.Logicality.NativeArithmetic.decodeNProof._proof_6`
- `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_1`
- `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_2`
- `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_3`
- `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_4`
- `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_5`
- `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_6`
- `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_7`
- `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_8`

### Statements affected

- `Concise.CompatibleCertificate.distributivity_accepted`
- `Concise.CompatibleCertificate.dual_distributivity_accepted`
- `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound`
- `Concise.ConstructiveCodecs.accepted_exactly`
- `Concise.ConstructiveCodecs.checkTraceProofCode_eq`
- `Concise.ConstructiveCodecs.decodeAProofFuel_eq`
- `Concise.ConstructiveCodecs.decodeAProof_eq`
- `Concise.ConstructiveCodecs.decodeATermFuel_eq`
- `Concise.ConstructiveCodecs.decodeATerm_eq`
- `Concise.ConstructiveCodecs.decodeEquation_eq`
- `Concise.ConstructiveCodecs.decodeNFormulaFuel_eq`
- `Concise.ConstructiveCodecs.decodeNFormula_eq`
- `Concise.ConstructiveCodecs.decodeNProofFuel_eq`
- `Concise.ConstructiveCodecs.decodeNProof_eq`
- `Concise.ConstructiveCodecs.decodeTraceChildrenFuel_eq`
- `Concise.ConstructiveCodecs.decodeTraceChildren_eq`
- `Concise.ConstructiveCodecs.decodeTraceProofFuel_eq`
- `Concise.ConstructiveCodecs.decodeTraceProof_eq`
- `Concise.ConstructiveWitness.legacy_accepts_encoded`
- `Concise.CubicCertificate.certificateCode_accepted`
- `Concise.CubicCheckerBridge.certificateCode_accepted_from_core`
- `Concise.CubicSolution.identity_of_accepted`
- `Concise.CubicSolution.permutation_of_accepted`
- `Concise.FieldIncidenceSolution.jointCode_accepted`
- `Concise.FieldIncidenceSolution.joint_formulas_of_accepted`
- `Concise.IncidenceSolution.jointCode_accepted`
- `Concise.IncidenceSolution.joint_formulas_of_accepted`
- `Concise.PowerCertificateSemantics.code_accepted`
- `Concise.PowerCertificateSemantics.formula_of_accepted`
- `Concise.ProductSolution.code_accepted`
- `Concise.ProductSolution.jointCode_accepted`
- `Concise.ProductSolution.joint_formulas_of_accepted`
- `Concise.ProductSolution.product_of_accepted`
- `Concise.ProjectionSolution.code_accepted`
- `Concise.ProjectionSolution.formula_of_accepted`
- `Concise.ProjectorCertificateSemantics.code_accepted`
- `Concise.ProjectorCertificateSemantics.formula_of_accepted`
- `Concise.SignedIncidenceSolution.jointCode_accepted`
- `Concise.SignedIncidenceSolution.joint_formulas_of_accepted`
