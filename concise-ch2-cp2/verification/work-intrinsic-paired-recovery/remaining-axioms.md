# Which older statements can keep their current definitions?

The [separate audit](remaining-axioms.json) starts from the 2,718 old theorem names with nonempty axiom lists. It loads the earlier library, including Mathlib and Drk, and follows the definitions used in each theorem type. It then checks the combined type and proof dependencies against the earlier report for each name.

For **302 theorems**, the type has no declared axiom dependency. These are candidates for new proofs of the original statements. For **2,416**, at least one dependency already enters through the statement as currently encoded. A different proof alone would retain that dependency. These counts describe the current encoding and say nothing about logical necessity.

| Dependencies of the type | Dependencies including the proof | Count |
|---|---|---:|
| None | `propext` | 219 |
| None | `Classical.choice`, `Quot.sound`, `propext` | 23 |
| None | `Quot.sound`, `propext` | 60 |
| `propext` | `propext` | 8 |
| `propext` | `Classical.choice`, `Quot.sound`, `propext` | 4 |
| `propext` | `Quot.sound`, `propext` | 12 |
| `Classical.choice`, `Quot.sound`, `propext` | `Classical.choice`, `Quot.sound`, `propext` | 2389 |
| `Quot.sound`, `propext` | `Quot.sound`, `propext` | 3 |

## Proof names to inspect first

The 302 names include 158 `_simp_` and 94 `_proof_` helpers. All 36 entries in `QuadranceSpread` in this group are simplifier helpers. Some such statements assert equality of propositions. A direct proof of an equivalent geometric fact could avoid needing such an equality. An empty type axiom list alone does not guarantee a new proof.

Filtering parts of names beginning with `_simp_`, `_proof_`, `eq_`, `injEq`, `_unary` or `induct_unfolding` leaves 37 names. This naming filter only prioritizes the list. It leaves all audit counts unchanged.

- `Concise.CompatibleCertificate.atomEquality_meaning`
- `Concise.CompatibleCertificate.polarity_meaning`
- `Concise.ConstructiveScope.check_of_supported`
- `Concise.ConstructiveScope.closedValue_of_registers_nil`
- `Concise.ConstructiveScope.complete`
- `Concise.ConstructiveScope.derivation`
- `Concise.ConstructiveScope.formulaNodes_substitute`
- `Concise.ConstructiveScope.formulaRegisters_substitute`
- `Concise.ConstructiveScope.remove_absent`
- `Concise.ConstructiveScope.remove_append`
- `Concise.ConstructiveScope.remove_commute`
- `Concise.ConstructiveScope.remove_idempotent`
- `Concise.ConstructiveScope.substituteA_of_not_mem`
- `Concise.ConstructiveScope.supported_of_check`
- `Concise.ConstructiveScope.supported_substitute`
- `Concise.ConstructiveScope.termRegisters_substitute`
- `Concise.CubicCertificate.certified_coefficients`
- `Concise.CubicCertificate.coefficientFormulas_meaning`
- `Concise.CubicCertificate.countTerm_closedValue`
- `Concise.CubicCertificate.countTerm_meaning`
- `Concise.CubicCertificate.expanded_support`
- `Concise.CubicCertificate.formula_meaning`
- `Concise.CubicCertificate.formula_meaning_all`
- `Concise.CubicCertificate.outside_candidates`
- `Concise.CubicCertificate.table_support`
- `Concise.CubicCheckerBridge.certificate_translation`
- `Concise.CubicCheckerBridge.coefficientCertificates_translation`
- `Concise.CubicCheckerBridge.coefficientFormulas_translation`
- `Concise.CubicCheckerBridge.countTerm_translation`
- `Concise.CubicCheckerBridge.formula_translation`
- `Concise.CubicCheckerBridge.sentence_meaning`
- `Concise.CubicCheckerBridge.term_closedValue`
- `Concise.CubicCheckerBridge.term_value`
- `Concise.CubicSolution.multiplicity_eq_count`
- `Concise.NativeFiniteSumSemantics.scope_independent`
- `Concise.NativeUniquePairSemantics.equationTerms_mem`
- `Concise.NativeUniquePairSemantics.independent_not_occurs`

## All 302 names by namespace, including helpers

| Namespace after `Concise` | Count |
|---|---:|
| `QuadranceSpread` | 36 |
| `ConstructiveScope` | 32 |
| `ConstructiveCodecs` | 21 |
| `TrianglePhase` | 18 |
| `ArbitraryHermitianGeometry` | 17 |
| `CubicCertificate` | 14 |
| `NativeGeometrySemantics` | 9 |
| `RadialMoment` | 9 |
| `TraceProjectors` | 9 |
| `CommutatorSpread` | 8 |
| `CubicCheckerBridge` | 8 |
| `FourFamilySelection` | 8 |
| `FrameCompletionExtension` | 8 |
| `GenericTraceProjectors` | 8 |
| `CompactAngularDistance` | 7 |
| `CompatibleCertificate` | 7 |
| `ProjectionCoefficientSemantics` | 7 |
| `ProjectiveReciprocal` | 7 |
| `CompatibleLogic` | 6 |
| `ConstructiveCompleteness` | 5 |
| `ExteriorGeometry` | 5 |
| `HermitianCycles` | 4 |
| `ProjectiveArithmetic` | 4 |
| `AffineStabilizerMoment` | 3 |
| `BisectorDescent` | 2 |
| `CrossPole` | 2 |
| `DiagonalPackets` | 2 |
| `HyperbolicMetric` | 2 |
| `HyperbolicPositiveCone` | 2 |
| `HyperbolicTopology` | 2 |
| `NativeFiniteSumSemantics` | 2 |
| `NativeGeometryCore` | 2 |
| `NativeUniquePairCore` | 2 |
| `NativeUniquePairSemantics` | 2 |
| `CarriedArithmetic` | 1 |
| `CarriedInterpretation` | 1 |
| `ClosedProjectorCycles` | 1 |
| `CompactProjectionOptimality` | 1 |
| `CubicBridge` | 1 |
| `CubicSolution` | 1 |
| `FieldIncidenceSolution` | 1 |
| `GramTriangle` | 1 |
| `HyperbolicTriangle` | 1 |
| `NativeCompanionMeaning` | 1 |
| `NativeExpansionMeaning` | 1 |
| `NativeFrameKernelMeaning` | 1 |
| `NativeKernelReturnMeaning` | 1 |
| `NativeQuadranceMeaning` | 1 |
| `NoncompactPairing` | 1 |
| `NoncompactPairingMember` | 1 |
| `PairingMember` | 1 |
| `PhasePairingMember` | 1 |
| `PhaseRecovery` | 1 |
| `ProjectiveFrameCalibration` | 1 |
| `ProjectorCovariance` | 1 |
| `SignedMetricReadout` | 1 |

This is a diagnostic query using the earlier dependency graph routines. The [primary kernel replay](paired-replay.log) and the historical supplements do not submit any of these 2,718 proofs.
