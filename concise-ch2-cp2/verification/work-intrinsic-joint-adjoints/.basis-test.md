# Which earlier propositions are in this replay?

The [index](joint-basis.json) joins the 42 archived reports checked by the script-limits project to the [primary replay](joint-closure.json) and [supplement](fold/audit.json). It checks that the supplement adds exactly 18 proofs and one definition to the primary dependency set. Matching requires the full Lean name and the same printed type after trimming outer whitespace. This is an inventory of these inputs. It includes generated theorems, upstream lemmas and Lean support. It cannot measure how much of the mathematical programme is complete.

| Scope | Distinct theorem names | With reported axioms |
| --- | ---: | ---: |
| Earlier reports only | 4,982 | 2,718 |
| In both | 2,361 | 0 |
| Current replay only | 9,436 | 0 |
| **Union** | **16,779** | **2,718** |

An empty axiom list permits hypotheses. Every theorem in the replay passed the fresh kernel check. The older proofs outside the replay retain their archived dependency reports. An equivalent statement in a new language does not remove dependencies from an earlier proof.

## Search offline

Run these commands in the extracted folder to see the statements and their provenance.

```sh
python3 -B joint_basis.py --query joint_orthogonal
python3 -B joint_basis.py --query fold_source
python3 -B joint_basis.py --query joint_entry
python3 -B joint_basis.py --query joint_threshold
python3 -B joint_basis.py --query Concise.QuadranceSpread --axioms
```

A query matches a substring of the full name. In the verification tree, `python3 -B joint_basis.py` rechecks the source and audit hashes and compares both saved files. Report paths are relative to the parent verification directory. Indices start at zero.

## Earlier dependencies

| Exact set in the earlier reports | Theorems |
| --- | ---: |
| None | 4,625 |
| propext | 227 |
| Quot.sound, propext | 75 |
| Classical.choice, Quot.sound, propext | 2,416 |

## Coverage by report

| Index | Report | Earlier | With axioms | Replayed |
| ---: | --- | ---: | ---: | ---: |
| 0 | `concise-audit.json` | 3,772 | 2,718 | 0 |
| 1 | `work-field-witness/field-audit.json` | 527 | 0 | 487 |
| 2 | `work-intrinsic-contact-recovery/thermal/growth-audit.json` | 49 | 0 | 11 |
| 3 | `work-intrinsic-action-frame/action-audit.json` | 59 | 0 | 32 |
| 4 | `work-intrinsic-alignment/alignment-audit.json` | 77 | 0 | 14 |
| 5 | `work-intrinsic-binary-motion/binary-audit.json` | 30 | 0 | 22 |
| 6 | `work-intrinsic-centre/centre-audit.json` | 46 | 0 | 19 |
| 7 | `work-intrinsic-common-motion/common-audit.json` | 62 | 0 | 45 |
| 8 | `work-intrinsic-comparison-range/range-audit.json` | 99 | 0 | 78 |
| 9 | `work-intrinsic-completion/completion-audit.json` | 70 | 0 | 24 |
| 10 | `work-intrinsic-contact-recovery/contact-audit.json` | 49 | 0 | 35 |
| 11 | `work-intrinsic-contacts/contacts-audit.json` | 131 | 0 | 104 |
| 12 | `work-intrinsic-crossing/crossing-audit.json` | 75 | 0 | 0 |
| 13 | `work-intrinsic-decision/decision-audit.json` | 80 | 0 | 10 |
| 14 | `work-intrinsic-design/design-audit.json` | 98 | 0 | 89 |
| 15 | `work-intrinsic-driven-paths/path-audit.json` | 49 | 0 | 18 |
| 16 | `work-intrinsic-edge-exchange/edge-audit.json` | 56 | 0 | 41 |
| 17 | `work-intrinsic-escape/escape-audit.json` | 127 | 0 | 28 |
| 18 | `work-intrinsic-extensions/extend-audit.json` | 74 | 0 | 30 |
| 19 | `work-intrinsic-fibres/fibres-audit.json` | 57 | 0 | 28 |
| 20 | `work-intrinsic-finite-centres/finite-audit.json` | 19 | 0 | 7 |
| 21 | `work-intrinsic-marks/marks-audit.json` | 21 | 0 | 8 |
| 22 | `work-intrinsic-motion/motion-audit.json` | 66 | 0 | 32 |
| 23 | `work-intrinsic-orbits/orbit-audit.json` | 88 | 0 | 43 |
| 24 | `work-intrinsic-ordered-tower/order-audit.json` | 200 | 0 | 188 |
| 25 | `work-intrinsic-probes/probes-audit.json` | 139 | 0 | 113 |
| 26 | `work-intrinsic-product-cycle/cycle-audit.json` | 119 | 0 | 89 |
| 27 | `work-intrinsic-rank/rank-audit.json` | 73 | 0 | 50 |
| 28 | `work-intrinsic-readings/readings-audit.json` | 107 | 0 | 57 |
| 29 | `work-intrinsic-real-axis/axis-audit.json` | 44 | 0 | 29 |
| 30 | `work-intrinsic-reflection/reflection-audit.json` | 81 | 0 | 16 |
| 31 | `work-intrinsic-reproduced-motion/repeat-audit.json` | 77 | 0 | 51 |
| 32 | `work-intrinsic-retained-state/history-audit.json` | 60 | 0 | 42 |
| 33 | `work-intrinsic-return-energy/release-audit.json` | 70 | 0 | 34 |
| 34 | `work-intrinsic-six-phase/six-audit.json` | 61 | 0 | 47 |
| 35 | `work-intrinsic-survival/survival-audit.json` | 17 | 0 | 12 |
| 36 | `work-intrinsic-symmetries/symmetry-audit.json` | 65 | 0 | 53 |
| 37 | `work-intrinsic-symmetry-return/return-audit.json` | 69 | 0 | 24 |
| 38 | `work-intrinsic-temperature-return/temperature-audit.json` | 82 | 0 | 69 |
| 39 | `work-intrinsic-phase-growth/growth-audit.json` | 137 | 0 | 121 |
| 40 | `work-intrinsic-modulus/modulus-audit.json` | 75 | 0 | 75 |
| 41 | `work-intrinsic-script-limits/script-audit.json` | 86 | 0 | 86 |

## Prefixes with outstanding dependencies

Each row uses the first two components of a name. An affected theorem can occur in several dependency columns.

| Prefix | With axioms | propext | Quot.sound | Classical.choice |
| --- | ---: | ---: | ---: | ---: |
| `Concise.ArbitraryHermitianGeometry` | 126 | 126 | 112 | 112 |
| `Concise.ExteriorGeometry` | 113 | 113 | 109 | 109 |
| `Concise.ProjectiveArithmetic` | 113 | 113 | 109 | 104 |
| `Concise.QuadranceSpread` | 85 | 85 | 55 | 55 |
| `Concise.CompatibleLogic` | 77 | 77 | 71 | 70 |
| `Concise.TrianglePhase` | 73 | 73 | 56 | 56 |
| `Concise.CarriedInterpretation` | 72 | 72 | 71 | 71 |
| `Concise.RadialMoment` | 63 | 63 | 55 | 55 |
| `Concise.ProjectorCovariance` | 61 | 61 | 60 | 60 |
| `Concise.ProjectiveInterpretation` | 59 | 59 | 59 | 59 |
| `Concise.CarriedArithmetic` | 54 | 54 | 53 | 53 |
| `Concise.AffineStabilizerMoment` | 53 | 53 | 50 | 50 |
| `Concise.NativeGeometrySemantics` | 52 | 52 | 44 | 44 |
| `Concise.ConstructiveScope` | 46 | 46 | 24 | 14 |
| `Concise.ProjectiveReciprocal` | 41 | 41 | 35 | 33 |
| `Concise.FrameCompletionExtension` | 39 | 39 | 31 | 31 |
| `Concise.GenericTraceProjectors` | 38 | 38 | 31 | 31 |
| `Concise.CompactAngularDistance` | 37 | 37 | 31 | 31 |
| `Concise.CompactProjectionOptimality` | 37 | 37 | 36 | 36 |
| `Concise.ConstructiveCodecs` | 36 | 36 | 36 | 15 |
| `Concise.HermitianCycles` | 36 | 36 | 32 | 32 |
| `Concise.HyperbolicTopology` | 35 | 35 | 33 | 33 |
| `Concise.CrossPole` | 34 | 34 | 32 | 31 |
| `Concise.TraceProjectors` | 34 | 34 | 26 | 26 |
| `Concise.CompatibleCertificate` | 33 | 33 | 24 | 24 |
| `Concise.LogicTransport` | 31 | 31 | 31 | 31 |
| `Concise.HyperbolicMetric` | 29 | 29 | 27 | 27 |
| `Concise.HyperbolicPositiveCone` | 29 | 29 | 27 | 27 |
| `Concise.CarriedTransport` | 27 | 27 | 27 | 27 |
| `Concise.NativeFrameKernelMeaning` | 27 | 27 | 26 | 26 |
| `Concise.CommutatorSpread` | 26 | 26 | 19 | 19 |
| `Concise.CubicCertificate` | 26 | 26 | 23 | 11 |
| `Concise.FieldIncidenceSolution` | 26 | 26 | 25 | 25 |
| `Concise.NativeGeometryInterpretation` | 25 | 25 | 25 | 25 |
| `Concise.HamiltonianNormalization` | 24 | 24 | 24 | 24 |
| `Concise.GeometricNormalization` | 22 | 22 | 22 | 22 |
| `Concise.HyperbolicTriangle` | 22 | 22 | 21 | 21 |
| `Concise.ProjectiveFrameCalibration` | 22 | 22 | 21 | 21 |
| `Concise.RadialLogReadouts` | 22 | 22 | 22 | 22 |
| `Concise.BisectorReadouts` | 21 | 21 | 21 | 21 |
| `Concise.ChartAdmission` | 21 | 21 | 21 | 21 |
| `Concise.FourFamilySelection` | 21 | 21 | 21 | 13 |
| `Concise.Geometry` | 21 | 21 | 21 | 21 |
| `Concise.IncidenceCoordinates` | 20 | 20 | 20 | 20 |
| `Concise.LogarithmDomain` | 20 | 20 | 20 | 20 |
| `Concise.PowerCertificateSemantics` | 19 | 19 | 19 | 19 |
| `Concise.ClosedProjectorCycles` | 18 | 18 | 18 | 17 |
| `Concise.NativeGeometryPacket` | 18 | 18 | 18 | 18 |
| `Concise.ProductSolution` | 18 | 18 | 18 | 18 |
| `Concise.SignedIncidenceSolution` | 18 | 18 | 18 | 18 |
| `Concise.PhasePairingMember` | 17 | 17 | 16 | 16 |
| `Concise.PhaseRecovery` | 17 | 17 | 16 | 16 |
| `Concise.ProjectorCertificateSemantics` | 17 | 17 | 17 | 17 |
| `Concise.ClosedCycles` | 16 | 16 | 16 | 16 |
| `Concise.KernelFromCore` | 16 | 16 | 16 | 16 |
| `Concise.NativeFiniteSumSemantics` | 16 | 16 | 16 | 14 |
| `Concise.NativeKernelReturnMeaning` | 16 | 16 | 15 | 15 |
| `Concise.NativeQuadranceMeaning` | 16 | 16 | 15 | 15 |
| `Concise.NativeUniquePairInterpretation` | 16 | 16 | 16 | 16 |
| `Concise.PowerCertificateSolution` | 16 | 16 | 16 | 16 |
| `Concise.ProjectionCoefficientSemantics` | 16 | 16 | 10 | 10 |
| `Concise.SolutionMembership` | 16 | 16 | 16 | 16 |
| `Concise.BisectorDescent` | 15 | 15 | 14 | 13 |
| `Concise.CubicCheckerBridge` | 15 | 15 | 8 | 6 |
| `Concise.FrameCompletion` | 15 | 15 | 14 | 14 |
| `Concise.GeometricNegation` | 15 | 15 | 15 | 15 |
| `Concise.IncidenceValidity` | 15 | 15 | 15 | 15 |
| `Concise.NativeFiniteSumInterpretation` | 15 | 15 | 15 | 15 |
| `Concise.SignedMetricReadout` | 15 | 15 | 14 | 14 |
| `Concise.CarriedCertificate` | 14 | 14 | 14 | 14 |
| `Concise.IncidenceReciprocalCoordinates` | 14 | 14 | 14 | 14 |
| `Concise.IncidenceSolution` | 14 | 14 | 14 | 14 |
| `Concise.CompactAngularTopology` | 13 | 13 | 13 | 13 |
| `Concise.DiagonalPackets` | 13 | 13 | 11 | 11 |
| `Concise.ProjectionSolution` | 13 | 13 | 13 | 13 |
| `Concise.GramTriangle` | 12 | 12 | 11 | 11 |
| `Concise.NativeEqualityProblemMembership` | 12 | 12 | 12 | 12 |
| `Concise.NativeFiniteSumMembership` | 12 | 12 | 12 | 12 |
| `Concise.NativeUniquePairMembership` | 12 | 12 | 12 | 12 |
| `Concise.ProjectorCertificateSolution` | 12 | 12 | 12 | 12 |
| `Concise.CompactDistance` | 11 | 11 | 11 | 11 |
| `Concise.NativeCompanionMeaning` | 11 | 11 | 10 | 10 |
| `Concise.NativeExpansionMeaning` | 11 | 11 | 10 | 10 |
| `Concise.NativeGeometryMembership` | 11 | 11 | 11 | 11 |
| `Concise.NativeKernelReturnProblemMeaning` | 11 | 11 | 11 | 11 |
| `Concise.NativeUniquePairSemantics` | 10 | 10 | 8 | 8 |
| `Concise.NoncompactPairing` | 10 | 10 | 9 | 9 |
| `Concise.CubicBridge` | 9 | 9 | 8 | 8 |
| `Concise.PairingRecovery` | 9 | 9 | 9 | 9 |
| `Concise.StoredFactorTransport` | 9 | 9 | 9 | 9 |
| `Concise.ConstructiveCompleteness` | 8 | 8 | 8 | 3 |
| `Concise.NativeCompanionMembership` | 8 | 8 | 8 | 8 |
| `Concise.NativeFrameKernelMembership` | 8 | 8 | 8 | 8 |
| `Concise.NativeGeometryCarried` | 8 | 8 | 8 | 8 |
| `Concise.CubicSolution` | 7 | 7 | 7 | 6 |
| `Concise.HyperbolicBallEstimate` | 7 | 7 | 7 | 7 |
| `Concise.MemberGeometry` | 7 | 7 | 7 | 7 |
| `Concise.NativeEqualitySemantics` | 7 | 7 | 7 | 7 |
| `Concise.NativeIdealSemantics` | 7 | 7 | 7 | 7 |
| `Concise.IncidenceNegSubCoordinates` | 6 | 6 | 6 | 6 |
| `Concise.KernelModulus` | 6 | 6 | 6 | 6 |
| `Concise.NativeExpansionMembership` | 6 | 6 | 6 | 6 |
| `Concise.NativeKernelReturnMembership` | 6 | 6 | 6 | 6 |
| `Concise.NativeSpecificationAssembly` | 6 | 6 | 6 | 6 |
| `Concise.ConstructiveStoredFormula` | 5 | 5 | 5 | 5 |
| `Concise.ConstructiveTreeChecker` | 5 | 5 | 3 | 0 |
| `Concise.PairingMember` | 5 | 5 | 4 | 4 |
| `Concise.ConstructiveTraceChecker` | 4 | 4 | 4 | 4 |
| `Concise.FoundationBoundary` | 4 | 4 | 4 | 4 |
| `Concise.NativeAdjointKernelMeaning` | 4 | 4 | 4 | 4 |
| `Concise.NativeQuadranceMembership` | 4 | 4 | 4 | 4 |
| `Concise.NoncompactPairingMember` | 4 | 4 | 3 | 3 |
| `Concise.Selection` | 4 | 4 | 4 | 4 |
| `Concise.NativeEqualityProblemInterpretation` | 3 | 3 | 3 | 3 |
| `Concise.NativeEqualityProblemSemantics` | 3 | 3 | 3 | 3 |
| `Concise.ScopeCompletenessLegacy` | 3 | 3 | 3 | 3 |
| `Concise.ConstructiveEncoders` | 2 | 2 | 2 | 2 |
| `Concise.ConstructiveWitness` | 2 | 2 | 2 | 2 |
| `Concise.NativeGeometryCore` | 2 | 2 | 0 | 0 |
| `Concise.NativeUniquePairCore` | 2 | 2 | 0 | 0 |
| `Concise.ConstructiveCertifiedSoundness` | 1 | 1 | 1 | 1 |
| `Concise.HyperbolicArcosh` | 1 | 1 | 1 | 1 |
