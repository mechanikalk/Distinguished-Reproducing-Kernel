# Proofs for 18 historical trace statements

All 18 statements numbered `inspect10` through `inspect27` in the archived type audit now have proofs under their exact historical names in the replay environment. The [kernel report](trace-audit.json) lists those names in `newly_proved`. The nine other statement probes from that audit concern equalities of propositions and remain outside this result.

## How the recursion is justified

The original mutual encoders and inference routines compile to `WellFounded.Nat.fix`. The usual unfolding lemma compares whole recursive functions. [fuel](Trace.lean#L14) instead proves an equality at each input by induction on the recursion budget. Each constructor uses only the results at its own smaller arguments.

[encoder_agrees](Trace.lean#L37) treats a proof and a list of proofs as the two possible inputs to one recursive computation. It preserves the numerical code for every tree. [tree_agrees](Trace.lean#L84) also carries the row, register and starting numeral on child-list inputs. It proves agreement of inferred conclusions, including rejection. Both proofs preserve the original definitions. Their closure contains neither function extensionality nor the general `Nat.fix_eq` theorem.

The cubic certificate has two acceptance proofs. [proof21](Trace.lean#L196) assembles the checked coefficients. [proof24](Trace.lean#L246) transfers acceptance from the finite core through the proved agreement of inference and checking. The compatible-expression test also covers the corrupted certificate.

## Exact historical replacements

Each dependency count includes the historical name, its new proof and every declaration required by them.

| Historical theorem | Proof | Dependencies |
|---|---|---:|
| `Concise.CompatibleCertificate.certificate_infers` | [proof10](Trace.lean#L157) | 721 |
| `Concise.CompatibleCertificate.code_eq_legacy` | [proof11](Trace.lean#L166) | 360 |
| `Concise.CompatibleCertificate.corrupt_rejected` | [proof12](Trace.lean#L169) | 712 |
| `Concise.ConstructiveEncoders.encodeTraceChildren_eq` | [proof13](Trace.lean#L71) | 323 |
| `Concise.ConstructiveEncoders.encodeTraceProof_eq` | [proof14](Trace.lean#L74) | 323 |
| `Concise.ConstructiveTraceChecker.accepted_exactly` | [proof15](Trace.lean#L134) | 690 |
| `Concise.ConstructiveTraceChecker.check_eq` | [proof16](Trace.lean#L131) | 679 |
| `Concise.ConstructiveTraceChecker.children_eq` | [proof17](Trace.lean#L125) | 676 |
| `Concise.ConstructiveTraceChecker.infer_eq` | [proof18](Trace.lean#L128) | 676 |
| `Concise.ConstructiveWitness.accepted_encoded` | [proof19](Trace.lean#L139) | 884 |
| `Concise.CubicCertificate.certificateCode_eq_legacy` | [proof20](Trace.lean#L173) | 376 |
| `Concise.CubicCertificate.certificate_accepted` | [proof21](Trace.lean#L196) | 753 |
| `Concise.CubicCertificate.certificate_infers` | [proof22](Trace.lean#L193) | 745 |
| `Concise.CubicCertificate.coefficientCertificates_infer` | [proof23](Trace.lean#L176) | 721 |
| `Concise.CubicCheckerBridge.certificate_accepted_from_core` | [proof24](Trace.lean#L246) | 848 |
| `Concise.CubicCheckerBridge.check_compatibility` | [proof25](Trace.lean#L229) | 775 |
| `Concise.CubicCheckerBridge.infer_compatibility` | [proof26](Trace.lean#L205) | 718 |
| `Concise.ProductSolution.code_eq_legacy` | [proof27](Trace.lean#L199) | 346 |

## Verification and remaining dependencies

The [Lean source](Trace.lean) is appended to the support portion of the archived `types/Repair.lean` by [replay_trace.py](replay_trace.py). The [combined Lean input](trace-input.txt) contains the complete elaboration context. The replacement collector keeps the historical type expressions and universe parameters, substitutes proof bodies and checks the full dependency closure from an empty kernel environment. Each replacement is independent of all 18 displaced proofs. The offline checker compares every historical signature to the pinned archive and checks the individual dependency sets.

The 35 exact proof replacements consist of these 18 and 17 prior supporting repairs. The earlier ones cover `Nat.div_lt_self` and the eight decrease arguments for each of the two recursive families. The 61 replay roots also include the 26 named declarations of this supplement. All 61 have empty axiom lists after replay.

The direct closure has 1,141 declarations, including 244 from Drk, four from Batteries and two from Mathlib, `Nat.pair` and `Nat.unpair`. The historical imports remain isolated from the native entrypoint. With the recording rules included, the [replay log](trace-replay.log) shows 5,843 submitted declarations, 3,940 theorem proofs and 110 additional kernel-generated recursors. Lean checked 5,953 declarations at trust zero with no imports in the replay environment. A corrupted proof was rejected. The three membership passes cover every theorem in this closure with its actual hypotheses.

From this directory run `python3 -B check_trace.py` after extraction with `../PairExpansion.zip` in place. This command verifies saved evidence offline. Run `python3 -B replay_trace.py` in the original workspace with the installed Lean 4.29.1 toolchain and compiled libraries to repeat elaboration and kernel replay. The replay checks historical input pins and compares the resulting evidence byte for byte.
