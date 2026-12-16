# Checked decoder statements

Each historical name is paired with its source in [Decoder.lean](Decoder.lean). The [kernel report](decoder-audit.json) includes each exact historical signature and the dependency set for every checked root. Probe rows carry statements only.

## Strict decreases under the 32 original names

| Historical name | Source | Dependency count |
|---|---|---:|
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_1` | [decode01](Decoder.lean#L149) | 331 |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_2` | [decode02](Decoder.lean#L152) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_3` | [decode03](Decoder.lean#L155) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_4` | [decode04](Decoder.lean#L158) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_5` | [decode05](Decoder.lean#L161) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_6` | [decode06](Decoder.lean#L164) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_7` | [decode07](Decoder.lean#L167) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_8` | [decode08](Decoder.lean#L170) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeATerm._proof_1` | [decode09](Decoder.lean#L173) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeATerm._proof_2` | [decode10](Decoder.lean#L176) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeATerm._proof_3` | [decode11](Decoder.lean#L179) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeATerm._proof_4` | [decode12](Decoder.lean#L182) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_1` | [decode13](Decoder.lean#L185) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_2` | [decode14](Decoder.lean#L188) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_3` | [decode15](Decoder.lean#L191) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_4` | [decode16](Decoder.lean#L194) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_5` | [decode17](Decoder.lean#L197) | 331 |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_6` | [decode18](Decoder.lean#L200) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_1` | [decode19](Decoder.lean#L203) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_2` | [decode20](Decoder.lean#L206) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_3` | [decode21](Decoder.lean#L209) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_4` | [decode22](Decoder.lean#L212) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_5` | [decode23](Decoder.lean#L215) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_6` | [decode24](Decoder.lean#L218) | 381 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_1` | [decode25](Decoder.lean#L221) | 386 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_2` | [decode26](Decoder.lean#L224) | 386 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_3` | [decode27](Decoder.lean#L227) | 386 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_4` | [decode28](Decoder.lean#L230) | 386 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_5` | [decode29](Decoder.lean#L233) | 386 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_6` | [decode30](Decoder.lean#L236) | 386 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_7` | [decode31](Decoder.lean#L239) | 373 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_8` | [decode32](Decoder.lean#L242) | 373 |

## Historical statements with new proofs

| Historical name | Source | Dependency count |
|---|---|---:|
| `Concise.ConstructiveCodecs.decodeAProofFuel_eq` | [fuelAProof](Decoder.lean#L434) | 482 |
| `Concise.ConstructiveCodecs.decodeAProof_eq` | [AProofAll](Decoder.lean#L439) | 484 |
| `Concise.ConstructiveCodecs.decodeATermFuel_eq` | [fuelTerm](Decoder.lean#L291) | 443 |
| `Concise.ConstructiveCodecs.decodeATerm_eq` | [termAll](Decoder.lean#L296) | 445 |
| `Concise.ConstructiveCodecs.decodeEquation_eq` | [equationAll](Decoder.lean#L299) | 450 |
| `Concise.ConstructiveCodecs.decodeNFormulaFuel_eq` | [fuelFormula](Decoder.lean#L357) | 475 |
| `Concise.ConstructiveCodecs.decodeNFormula_eq` | [FormulaAll](Decoder.lean#L362) | 477 |
| `Concise.ConstructiveCodecs.decodeNProofFuel_eq` | [fuelNProof](Decoder.lean#L504) | 538 |
| `Concise.ConstructiveCodecs.decodeNProof_eq` | [NProofAll](Decoder.lean#L509) | 540 |
| `Concise.CubicSolution.identity_of_accepted` | [identity](Decoder.lean#L521) | 871 |
| `Concise.CubicSolution.permutation_of_accepted` | [permutation](Decoder.lean#L516) | 830 |
| `Concise.FieldIncidenceSolution.joint_formulas_of_accepted` | [jointFieldIncidence](Decoder.lean#L539) | 990 |
| `Concise.IncidenceSolution.joint_formulas_of_accepted` | [jointIncidence](Decoder.lean#L530) | 957 |
| `Concise.PowerCertificateSemantics.formula_of_accepted` | [powers](Decoder.lean#L542) | 956 |
| `Concise.ProductSolution.joint_formulas_of_accepted` | [jointProduct](Decoder.lean#L527) | 900 |
| `Concise.ProjectionSolution.formula_of_accepted` | [projection](Decoder.lean#L545) | 894 |
| `Concise.ProjectorCertificateSemantics.formula_of_accepted` | [projector](Decoder.lean#L548) | 896 |
| `Concise.SignedIncidenceSolution.joint_formulas_of_accepted` | [jointSignedIncidence](Decoder.lean#L533) | 970 |

## Statement probes awaiting proofs

| Historical name | Source | Dependency count |
|---|---|---:|
| `Concise.CompatibleCertificate.distributivity_accepted` | [inspect1](Decoder.lean#L553) | 812 |
| `Concise.CompatibleCertificate.dual_distributivity_accepted` | [inspect2](Decoder.lean#L554) | 812 |
| `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound` | [inspect3](Decoder.lean#L555) | 779 |
| `Concise.ConstructiveCodecs.accepted_exactly` | [inspect4](Decoder.lean#L556) | 808 |
| `Concise.ConstructiveCodecs.checkTraceProofCode_eq` | [inspect5](Decoder.lean#L557) | 806 |
| `Concise.ConstructiveCodecs.decodeTraceChildrenFuel_eq` | [inspect15](Decoder.lean#L558) | 555 |
| `Concise.ConstructiveCodecs.decodeTraceChildren_eq` | [inspect16](Decoder.lean#L559) | 556 |
| `Concise.ConstructiveCodecs.decodeTraceProofFuel_eq` | [inspect17](Decoder.lean#L560) | 555 |
| `Concise.ConstructiveCodecs.decodeTraceProof_eq` | [inspect18](Decoder.lean#L561) | 556 |
| `Concise.ConstructiveWitness.legacy_accepts_encoded` | [inspect19](Decoder.lean#L562) | 785 |
| `Concise.CubicCertificate.certificateCode_accepted` | [inspect20](Decoder.lean#L563) | 824 |
| `Concise.CubicCheckerBridge.certificateCode_accepted_from_core` | [inspect21](Decoder.lean#L564) | 824 |
| `Concise.FieldIncidenceSolution.jointCode_accepted` | [inspect22](Decoder.lean#L565) | 947 |
| `Concise.IncidenceSolution.jointCode_accepted` | [inspect23](Decoder.lean#L566) | 919 |
| `Concise.PowerCertificateSemantics.code_accepted` | [inspect24](Decoder.lean#L567) | 917 |
| `Concise.ProductSolution.code_accepted` | [inspect25](Decoder.lean#L568) | 852 |
| `Concise.ProductSolution.jointCode_accepted` | [inspect26](Decoder.lean#L569) | 841 |
| `Concise.ProductSolution.product_of_accepted` | [inspect27](Decoder.lean#L570) | 815 |
| `Concise.ProjectionSolution.code_accepted` | [inspect28](Decoder.lean#L571) | 862 |
| `Concise.ProjectorCertificateSemantics.code_accepted` | [inspect29](Decoder.lean#L572) | 838 |
| `Concise.SignedIncidenceSolution.jointCode_accepted` | [inspect30](Decoder.lean#L573) | 930 |

## Reused support from the prior type audit

| Historical name | Source | Dependency count |
|---|---|---:|
| `Nat.div_lt_self` | [division](Decoder.lean#L23) | 306 |
| `Nat.succ_ne_zero` | [successor](Decoder.lean#L20) | 20 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_1` | [infer1](Decoder.lean#L85) | 193 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_2` | [infer2](Decoder.lean#L88) | 193 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_3` | [infer3](Decoder.lean#L91) | 193 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_4` | [infer4](Decoder.lean#L94) | 193 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_5` | [infer5](Decoder.lean#L97) | 193 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_6` | [infer6](Decoder.lean#L100) | 196 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_7` | [infer7](Decoder.lean#L103) | 193 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_8` | [infer8](Decoder.lean#L106) | 193 |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_1` | [encode1](Decoder.lean#L61) | 189 |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_2` | [encode2](Decoder.lean#L64) | 189 |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_3` | [encode3](Decoder.lean#L67) | 189 |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_4` | [encode4](Decoder.lean#L70) | 189 |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_5` | [encode5](Decoder.lean#L73) | 189 |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_6` | [encode6](Decoder.lean#L76) | 192 |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_7` | [encode7](Decoder.lean#L79) | 189 |
| `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_8` | [encode8](Decoder.lean#L82) | 189 |

