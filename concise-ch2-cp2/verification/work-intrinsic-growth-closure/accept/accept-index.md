# Historical acceptance proofs

The previous decoder audit stored each of these 21 types without a proof. All are now theorems checked under their original qualified names. The [kernel report](accept-audit.json) records their exact printed signatures in `reproduced` and lists the historical names in `newly_proved`. Counts include each theorem itself.

| Historical theorem | New proof | Dependencies |
|---|---|---:|
| `Concise.CompatibleCertificate.distributivity_accepted` | [distribute](Accept.lean#L240) | 1039 |
| `Concise.CompatibleCertificate.dual_distributivity_accepted` | [dual](Accept.lean#L247) | 1039 |
| `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound` | [legacySound](Accept.lean#L145) | 1001 |
| `Concise.ConstructiveCodecs.accepted_exactly` | [accepted](Accept.lean#L141) | 859 |
| `Concise.ConstructiveCodecs.checkTraceProofCode_eq` | [checkAll](Accept.lean#L134) | 854 |
| `Concise.ConstructiveCodecs.decodeTraceChildrenFuel_eq` | [listFuel](Accept.lean#L125) | 587 |
| `Concise.ConstructiveCodecs.decodeTraceChildren_eq` | [listAll](Accept.lean#L131) | 589 |
| `Concise.ConstructiveCodecs.decodeTraceProofFuel_eq` | [proofFuel](Accept.lean#L116) | 587 |
| `Concise.ConstructiveCodecs.decodeTraceProof_eq` | [proofAll](Accept.lean#L122) | 589 |
| `Concise.ConstructiveWitness.legacy_accepts_encoded` | [legacyWitness](Accept.lean#L149) | 996 |
| `Concise.CubicCertificate.certificateCode_accepted` | [cubicCode](Accept.lean#L197) | 1147 |
| `Concise.CubicCheckerBridge.certificateCode_accepted_from_core` | [cubicFromCore](Accept.lean#L203) | 1148 |
| `Concise.FieldIncidenceSolution.jointCode_accepted` | [codeFieldIncidence](Accept.lean#L221) | 1211 |
| `Concise.IncidenceSolution.jointCode_accepted` | [codeIncidence](Accept.lean#L215) | 1178 |
| `Concise.PowerCertificateSemantics.code_accepted` | [powerCode](Accept.lean#L206) | 1177 |
| `Concise.ProductSolution.code_accepted` | [coreCode](Accept.lean#L183) | 1068 |
| `Concise.ProductSolution.jointCode_accepted` | [codeProduct](Accept.lean#L224) | 1121 |
| `Concise.ProductSolution.product_of_accepted` | [productRead](Accept.lean#L191) | 1094 |
| `Concise.ProjectionSolution.code_accepted` | [projectionCode](Accept.lean#L209) | 1117 |
| `Concise.ProjectorCertificateSemantics.code_accepted` | [projectorCode](Accept.lean#L212) | 1116 |
| `Concise.SignedIncidenceSolution.jointCode_accepted` | [codeSignedIncidence](Accept.lean#L218) | 1191 |

## Earlier supporting proofs

These 42 proof replacements were already checked by earlier work. Each appears again in the [combined Lean input](accept-input.txt).

| Historical name | Reused proof | Dependencies |
|---|---|---:|
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_1` | `Concise.DecoderRepair.decode01` | 331 |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_2` | `Concise.DecoderRepair.decode02` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_3` | `Concise.DecoderRepair.decode03` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_4` | `Concise.DecoderRepair.decode04` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_5` | `Concise.DecoderRepair.decode05` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_6` | `Concise.DecoderRepair.decode06` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_7` | `Concise.DecoderRepair.decode07` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_8` | `Concise.DecoderRepair.decode08` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeATerm._proof_1` | `Concise.DecoderRepair.decode09` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeATerm._proof_2` | `Concise.DecoderRepair.decode10` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeATerm._proof_3` | `Concise.DecoderRepair.decode11` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeATerm._proof_4` | `Concise.DecoderRepair.decode12` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_1` | `Concise.DecoderRepair.decode13` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_2` | `Concise.DecoderRepair.decode14` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_3` | `Concise.DecoderRepair.decode15` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_4` | `Concise.DecoderRepair.decode16` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_5` | `Concise.DecoderRepair.decode17` | 331 |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_6` | `Concise.DecoderRepair.decode18` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_1` | `Concise.DecoderRepair.decode19` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_2` | `Concise.DecoderRepair.decode20` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_3` | `Concise.DecoderRepair.decode21` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_4` | `Concise.DecoderRepair.decode22` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_5` | `Concise.DecoderRepair.decode23` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_6` | `Concise.DecoderRepair.decode24` | 381 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_1` | `Concise.DecoderRepair.decode25` | 386 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_2` | `Concise.DecoderRepair.decode26` | 386 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_3` | `Concise.DecoderRepair.decode27` | 386 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_4` | `Concise.DecoderRepair.decode28` | 386 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_5` | `Concise.DecoderRepair.decode29` | 386 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_6` | `Concise.DecoderRepair.decode30` | 386 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_7` | `Concise.DecoderRepair.decode31` | 373 |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_8` | `Concise.DecoderRepair.decode32` | 373 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_1` | `Concise.TypeRepair.infer1` | 193 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_2` | `Concise.TypeRepair.infer2` | 193 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_3` | `Concise.TypeRepair.infer3` | 193 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_4` | `Concise.TypeRepair.infer4` | 193 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_5` | `Concise.TypeRepair.infer5` | 193 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_6` | `Concise.TypeRepair.infer6` | 196 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_7` | `Concise.TypeRepair.infer7` | 193 |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_8` | `Concise.TypeRepair.infer8` | 193 |
| `Nat.div_lt_self` | `Concise.TypeRepair.division` | 306 |
| `Nat.succ_ne_zero` | `Concise.TypeRepair.successor` | 20 |
