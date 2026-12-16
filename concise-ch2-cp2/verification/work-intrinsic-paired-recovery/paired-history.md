# Coverage of the earlier reports

The 42 pinned reports list 7,343 distinct theorem names. The primary replay covers 4,269 of them. The energy supplement adds 36 and the isolated historical replay adds 320. These 4,625 names cover every entry with an empty historical axiom list. The counts classify each name once. A theorem can have hypotheses and generated equations count as theorems. Shared dependencies are counted in each kernel log.

The [primary types](paired-closure.json), [historical statements](candidates.json), [energy types](energy/energy-history.json) and [legacy types](legacy/legacy-history.json) give the individual entries. Earlier means the name was present in the signed replay. New means a historical theorem added to the primary replay in this step. Energy counts only additional historical roots. Legacy covers the separate replay that permits Mathlib and Drk terms. Axioms counts results with an earlier nonempty axiom list, outside all three replays.

| Report | File in verification | Earlier | New | Energy | Legacy | Axioms | Total |
|---:|---|---:|---:|---:|---:|---:|---:|
| 0 | `concise-audit.json` | 0 | 734 | 0 | 320 | 2718 | 3772 |
| 1 | `work-field-witness/field-audit.json` | 487 | 40 | 0 | 0 | 0 | 527 |
| 2 | `work-intrinsic-contact-recovery/thermal/growth-audit.json` | 11 | 24 | 14 | 0 | 0 | 49 |
| 3 | `work-intrinsic-action-frame/action-audit.json` | 32 | 27 | 0 | 0 | 0 | 59 |
| 4 | `work-intrinsic-alignment/alignment-audit.json` | 14 | 63 | 0 | 0 | 0 | 77 |
| 5 | `work-intrinsic-binary-motion/binary-audit.json` | 22 | 8 | 0 | 0 | 0 | 30 |
| 6 | `work-intrinsic-centre/centre-audit.json` | 19 | 27 | 0 | 0 | 0 | 46 |
| 7 | `work-intrinsic-common-motion/common-audit.json` | 45 | 17 | 0 | 0 | 0 | 62 |
| 8 | `work-intrinsic-comparison-range/range-audit.json` | 81 | 18 | 0 | 0 | 0 | 99 |
| 9 | `work-intrinsic-completion/completion-audit.json` | 24 | 46 | 0 | 0 | 0 | 70 |
| 10 | `work-intrinsic-contact-recovery/contact-audit.json` | 35 | 14 | 0 | 0 | 0 | 49 |
| 11 | `work-intrinsic-contacts/contacts-audit.json` | 104 | 27 | 0 | 0 | 0 | 131 |
| 12 | `work-intrinsic-crossing/crossing-audit.json` | 0 | 75 | 0 | 0 | 0 | 75 |
| 13 | `work-intrinsic-decision/decision-audit.json` | 10 | 70 | 0 | 0 | 0 | 80 |
| 14 | `work-intrinsic-design/design-audit.json` | 89 | 9 | 0 | 0 | 0 | 98 |
| 15 | `work-intrinsic-driven-paths/path-audit.json` | 18 | 31 | 0 | 0 | 0 | 49 |
| 16 | `work-intrinsic-edge-exchange/edge-audit.json` | 41 | 15 | 0 | 0 | 0 | 56 |
| 17 | `work-intrinsic-escape/escape-audit.json` | 28 | 99 | 0 | 0 | 0 | 127 |
| 18 | `work-intrinsic-extensions/extend-audit.json` | 30 | 44 | 0 | 0 | 0 | 74 |
| 19 | `work-intrinsic-fibres/fibres-audit.json` | 28 | 29 | 0 | 0 | 0 | 57 |
| 20 | `work-intrinsic-finite-centres/finite-audit.json` | 7 | 12 | 0 | 0 | 0 | 19 |
| 21 | `work-intrinsic-marks/marks-audit.json` | 8 | 13 | 0 | 0 | 0 | 21 |
| 22 | `work-intrinsic-motion/motion-audit.json` | 32 | 34 | 0 | 0 | 0 | 66 |
| 23 | `work-intrinsic-orbits/orbit-audit.json` | 43 | 45 | 0 | 0 | 0 | 88 |
| 24 | `work-intrinsic-ordered-tower/order-audit.json` | 188 | 12 | 0 | 0 | 0 | 200 |
| 25 | `work-intrinsic-probes/probes-audit.json` | 113 | 26 | 0 | 0 | 0 | 139 |
| 26 | `work-intrinsic-product-cycle/cycle-audit.json` | 89 | 30 | 0 | 0 | 0 | 119 |
| 27 | `work-intrinsic-rank/rank-audit.json` | 50 | 23 | 0 | 0 | 0 | 73 |
| 28 | `work-intrinsic-readings/readings-audit.json` | 57 | 50 | 0 | 0 | 0 | 107 |
| 29 | `work-intrinsic-real-axis/axis-audit.json` | 29 | 15 | 0 | 0 | 0 | 44 |
| 30 | `work-intrinsic-reflection/reflection-audit.json` | 16 | 65 | 0 | 0 | 0 | 81 |
| 31 | `work-intrinsic-reproduced-motion/repeat-audit.json` | 51 | 26 | 0 | 0 | 0 | 77 |
| 32 | `work-intrinsic-retained-state/history-audit.json` | 42 | 18 | 0 | 0 | 0 | 60 |
| 33 | `work-intrinsic-return-energy/release-audit.json` | 34 | 14 | 22 | 0 | 0 | 70 |
| 34 | `work-intrinsic-six-phase/six-audit.json` | 47 | 14 | 0 | 0 | 0 | 61 |
| 35 | `work-intrinsic-survival/survival-audit.json` | 12 | 5 | 0 | 0 | 0 | 17 |
| 36 | `work-intrinsic-symmetries/symmetry-audit.json` | 53 | 12 | 0 | 0 | 0 | 65 |
| 37 | `work-intrinsic-symmetry-return/return-audit.json` | 24 | 45 | 0 | 0 | 0 | 69 |
| 38 | `work-intrinsic-temperature-return/temperature-audit.json` | 69 | 13 | 0 | 0 | 0 | 82 |
| 39 | `work-intrinsic-phase-growth/growth-audit.json` | 121 | 16 | 0 | 0 | 0 | 137 |
| 40 | `work-intrinsic-modulus/modulus-audit.json` | 75 | 0 | 0 | 0 | 0 | 75 |
| 41 | `work-intrinsic-script-limits/script-audit.json` | 86 | 0 | 0 | 0 | 0 | 86 |
| | **Total** | 2364 | 1905 | 36 | 320 | 2718 | 7343 |

## Historical axiom sets outside all three replays

These dependencies were reported by the older checks. Their occurrence in a particular proof does not establish necessity.

| Axiom names | Theorems |
|---|---:|
| `Classical.choice`, `Quot.sound`, `propext` | 2416 |
| `propext` | 227 |
| `Quot.sound`, `propext` | 75 |

## Isolated legacy replay

These 320 names all come from report 0. Their proof terms use 50 Mathlib declarations and 206 Drk declarations. See the [external inventory](legacy/legacy-external.md).

| Namespace after `Concise` | Theorems |
|---|---:|
| `ConstructiveRoundtrip` | 58 |
| `ConstructiveScope` | 40 |
| `ProjectiveArithmetic` | 35 |
| `CompatibleCertificate` | 34 |
| `ConstructiveCodecs` | 20 |
| `ConstructiveTreeChecker` | 20 |
| `ConstructiveSoundness` | 19 |
| `CubicCheckerBridge` | 12 |
| `CubicCertificate` | 11 |
| `ConstructiveTraceChecker` | 10 |
| `ConstructiveWitness` | 10 |
| `ConstructiveEncoders` | 9 |
| `IncidenceCoordinates` | 8 |
| `ProjectiveReciprocal` | 7 |
| `PowerCertificateSemantics` | 4 |
| `ConstructiveCompleteness` | 2 |
| `IncidenceNegSubCoordinates` | 2 |
| `IncidenceReciprocalCoordinates` | 2 |
| `ProjectorCovariance` | 2 |
| `ConstructiveCertifiedSoundness` | 1 |
| `CubicSolution` | 1 |
| `FieldIncidenceSolution` | 1 |
| `IncidenceSolution` | 1 |
| `KernelFromCore` | 1 |
| `NativeCompanionMembership` | 1 |
| `NativeEqualitySemantics` | 1 |
| `NativeExpansionMembership` | 1 |
| `NativeFrameKernelMembership` | 1 |
| `NativeGeometrySemantics` | 1 |
| `NativeKernelReturnMembership` | 1 |
| `NativeQuadranceMembership` | 1 |
| `NoncompactPairing` | 1 |
| `ProductSolution` | 1 |
| `SignedIncidenceSolution` | 1 |
