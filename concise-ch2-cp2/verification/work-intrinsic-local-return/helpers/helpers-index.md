# Proof replacements on the original syntax

Each substitution in this table passed an exact Lean expression and universe comparison and a second submission under its original qualified name. The old axiom lists describe the displaced proofs. All new entries and helpers have empty axiom lists. Each dependency count includes the named theorem itself.

The [statement comparison](helpers-history.json) preserves every original printed type. The [replay inventory](helpers-audit.json) includes all 116 root types, the full dependency sets and the separate substitutions. See the [external constants](helpers-external.md) for the terms used from Mathlib, Batteries and Drk.

| Original theorem | Replacement | Old axioms | Dependencies | Mathlib | Drk | Batteries |
|---|---|---|---:|---:|---:|---:|
| `Concise.AffineStabilizerMoment.feature._proof_1` | [`helper001`](Helpers.lean#L125) | `propext` | 113 | 2 | 0 | 0 |
| `Concise.AffineStabilizerMoment.includeTail._proof_1` | [`helper009`](Helpers.lean#L149) | `propext` | 44 | 0 | 0 | 0 |
| `Concise.AffineStabilizerMoment.tail._proof_1` | [`helper025`](Helpers.lean#L197) | `propext` | 44 | 0 | 0 | 0 |
| `Concise.ArbitraryHermitianGeometry.exteriorCoordinates._proof_2` | [`helper041`](Helpers.lean#L245) | `Classical.choice`, `Quot.sound`, `propext` | 334 | 8 | 0 | 0 |
| `Concise.ArbitraryHermitianGeometry.represented_plane_eq_polar._simp_1_1` | [`helper043`](Helpers.lean#L251) | `propext` | 19 | 6 | 0 | 0 |
| `Concise.ArbitraryHermitianGeometry.represented_plane_eq_polar._simp_1_2` | [`helper046`](Helpers.lean#L260) | `propext` | 16 | 6 | 0 | 0 |
| `Concise.CarriedArithmetic.stateFrame._proof_1` | [`helper026`](Helpers.lean#L200) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.CarriedInterpretation.Representative._proof_1` | [`helper027`](Helpers.lean#L203) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.ClosedProjectorCycles.closed_cycle_projector_trace._proof_1_1` | [`helper049`](Helpers.lean#L269) | `Quot.sound`, `propext` | 35 | 0 | 0 | 0 |
| `Concise.CommutatorSpread.commutatorSpread._proof_1` | [`helper002`](Helpers.lean#L128) | `propext` | 114 | 2 | 0 | 0 |
| `Concise.CompactProjectionOptimality.feature._proof_1` | [`helper003`](Helpers.lean#L131) | `propext` | 114 | 2 | 0 | 0 |
| `Concise.CompatibleLogic.atom_complement_iff._simp_1_2` | [`helper050`](Helpers.lean#L272) | `propext` | 17 | 8 | 0 | 0 |
| `Concise.CompatibleLogic.atom_disjunction_iff._simp_1_2` | [`helper052`](Helpers.lean#L278) | `propext` | 19 | 6 | 0 | 0 |
| `Concise.CompatibleLogic.coordinateSubspace_empty._simp_1_1` | [`helper053`](Helpers.lean#L281) | `propext` | 15 | 4 | 0 | 0 |
| `Concise.CompatibleLogic.finite_context._simp_1_2` | [`helper054`](Helpers.lean#L284) | `propext` | 14 | 5 | 0 | 0 |
| `Concise.CompatibleLogic.frame_vectors_orthogonal._simp_1_1` | [`helper051`](Helpers.lean#L275) | `propext` | 18 | 8 | 0 | 0 |
| `Concise.ConstructiveCodecs.decodeAProofFuel_eq._proof_1_1` | [`helper055`](Helpers.lean#L287) | `Quot.sound`, `propext` | 35 | 0 | 0 | 0 |
| `Concise.ConstructiveCodecs.decodeAProofFuel_eq._proof_1_5` | [`helper059`](Helpers.lean#L299) | `Quot.sound`, `propext` | 318 | 0 | 0 | 0 |
| `Concise.ConstructiveCodecs.decodeAProofFuel_eq._proof_1_6` | [`helper060`](Helpers.lean#L302) | `Quot.sound`, `propext` | 165 | 0 | 0 | 0 |
| `Concise.ConstructiveCodecs.decodeAProofFuel_eq._proof_1_7` | [`helper061`](Helpers.lean#L305) | `Quot.sound`, `propext` | 205 | 1 | 0 | 3 |
| `Concise.ConstructiveCodecs.decodeAProofFuel_eq._proof_1_8` | [`helper062`](Helpers.lean#L308) | `Quot.sound`, `propext` | 205 | 1 | 0 | 3 |
| `Concise.ConstructiveCodecs.decodeAProofFuel_eq._proof_1_9` | [`helper063`](Helpers.lean#L311) | `Quot.sound`, `propext` | 205 | 1 | 0 | 3 |
| `Concise.ConstructiveCodecs.decodeATermFuel_eq._proof_1_1` | [`helper056`](Helpers.lean#L290) | `Quot.sound`, `propext` | 36 | 0 | 0 | 0 |
| `Concise.ConstructiveCodecs.decodeATermFuel_eq._proof_1_5` | [`helper064`](Helpers.lean#L314) | `Quot.sound`, `propext` | 318 | 0 | 0 | 0 |
| `Concise.ConstructiveCodecs.decodeATermFuel_eq._proof_1_6` | [`helper065`](Helpers.lean#L317) | `Quot.sound`, `propext` | 205 | 1 | 0 | 3 |
| `Concise.ConstructiveCodecs.decodeATermFuel_eq._proof_1_7` | [`helper066`](Helpers.lean#L320) | `Quot.sound`, `propext` | 205 | 1 | 0 | 3 |
| `Concise.ConstructiveCodecs.decodeNFormulaFuel_eq._proof_1_1` | [`helper057`](Helpers.lean#L293) | `Quot.sound`, `propext` | 36 | 0 | 0 | 0 |
| `Concise.ConstructiveCodecs.decodeNFormulaFuel_eq._proof_1_5` | [`helper067`](Helpers.lean#L323) | `Quot.sound`, `propext` | 318 | 0 | 0 | 0 |
| `Concise.ConstructiveCodecs.decodeNFormulaFuel_eq._proof_1_6` | [`helper068`](Helpers.lean#L326) | `Quot.sound`, `propext` | 165 | 0 | 0 | 0 |
| `Concise.ConstructiveCodecs.decodeNFormulaFuel_eq._proof_1_7` | [`helper069`](Helpers.lean#L329) | `Quot.sound`, `propext` | 205 | 1 | 0 | 3 |
| `Concise.ConstructiveCodecs.decodeNFormulaFuel_eq._proof_1_8` | [`helper070`](Helpers.lean#L332) | `Quot.sound`, `propext` | 205 | 1 | 0 | 3 |
| `Concise.ConstructiveCodecs.decodeNProofFuel_eq._proof_1_1` | [`helper058`](Helpers.lean#L296) | `Quot.sound`, `propext` | 36 | 0 | 0 | 0 |
| `Concise.ConstructiveCodecs.decodeNProofFuel_eq._proof_1_5` | [`helper071`](Helpers.lean#L335) | `Quot.sound`, `propext` | 318 | 0 | 0 | 0 |
| `Concise.ConstructiveCodecs.decodeNProofFuel_eq._proof_1_6` | [`helper072`](Helpers.lean#L338) | `Quot.sound`, `propext` | 205 | 1 | 0 | 3 |
| `Concise.ConstructiveCodecs.decodeNProofFuel_eq._proof_1_7` | [`helper073`](Helpers.lean#L341) | `Quot.sound`, `propext` | 205 | 1 | 0 | 3 |
| `Concise.ConstructiveCodecs.decodeNProofFuel_eq._proof_1_8` | [`helper074`](Helpers.lean#L344) | `Quot.sound`, `propext` | 205 | 1 | 0 | 3 |
| `Concise.ConstructiveCodecs.decodeNProofFuel_eq._proof_1_9` | [`helper075`](Helpers.lean#L347) | `Quot.sound`, `propext` | 205 | 1 | 0 | 3 |
| `Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_2` | [`helper076`](Helpers.lean#L350) | `Quot.sound`, `propext` | 123 | 0 | 12 | 0 |
| `Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_3` | [`helper078`](Helpers.lean#L356) | `Quot.sound`, `propext` | 87 | 0 | 18 | 0 |
| `Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_4` | [`helper079`](Helpers.lean#L359) | `Quot.sound`, `propext` | 97 | 0 | 18 | 0 |
| `Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_5` | [`helper080`](Helpers.lean#L362) | `Quot.sound`, `propext` | 67 | 0 | 18 | 0 |
| `Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_6` | [`helper081`](Helpers.lean#L365) | `Quot.sound`, `propext` | 101 | 0 | 18 | 0 |
| `Concise.ConstructiveScope.derivation._proof_1_10` | [`helper082`](Helpers.lean#L368) | `Quot.sound`, `propext` | 97 | 0 | 16 | 0 |
| `Concise.ConstructiveScope.derivation._proof_1_11` | [`helper083`](Helpers.lean#L371) | `Quot.sound`, `propext` | 67 | 0 | 16 | 0 |
| `Concise.ConstructiveScope.derivation._proof_1_12` | [`helper084`](Helpers.lean#L374) | `Quot.sound`, `propext` | 101 | 0 | 16 | 0 |
| `Concise.ConstructiveScope.derivation._proof_1_2` | [`helper077`](Helpers.lean#L353) | `Quot.sound`, `propext` | 124 | 0 | 12 | 0 |
| `Concise.ConstructiveScope.derivation._proof_1_9` | [`helper085`](Helpers.lean#L377) | `Quot.sound`, `propext` | 87 | 0 | 16 | 0 |
| `Concise.ConstructiveScope.supported_of_check._unary` | [`helper086`](Helpers.lean#L380) | `Quot.sound`, `propext` | 210 | 0 | 23 | 0 |
| `Concise.ConstructiveScope.traceSupported.eq_def` | [`helper087`](Helpers.lean#L383) | `propext` | 121 | 0 | 21 | 0 |
| `Concise.ConstructiveScope.traceSupported.induct_unfolding` | [`helper088`](Helpers.lean#L425) | `propext` | 126 | 0 | 21 | 0 |
| `Concise.CrossPole.alternatingProduct._proof_1` | [`helper028`](Helpers.lean#L206) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.CubicBridge.monomial._proof_1` | [`helper010`](Helpers.lean#L152) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.ExteriorGeometry.crossAlternating._proof_2` | [`helper011`](Helpers.lean#L155) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.ExteriorGeometry.fromCross._proof_2` | [`helper029`](Helpers.lean#L209) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.ExteriorGeometry.representedPlane_eq_polarKernel._simp_1_1` | [`helper044`](Helpers.lean#L254) | `propext` | 20 | 6 | 0 | 0 |
| `Concise.ExteriorGeometry.representedPlane_eq_polarKernel._simp_1_2` | [`helper047`](Helpers.lean#L263) | `propext` | 17 | 6 | 0 | 0 |
| `Concise.ExteriorGeometry.standardVolume._proof_1` | [`helper042`](Helpers.lean#L248) | `Classical.choice`, `Quot.sound`, `propext` | 335 | 8 | 0 | 0 |
| `Concise.FieldIncidenceSolution.StateFinite._proof_1` | [`helper030`](Helpers.lean#L212) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.FourFamilySelection.chart_return_iff_global_return._proof_1_1` | [`helper089`](Helpers.lean#L488) | `Quot.sound`, `propext` | 35 | 0 | 0 | 0 |
| `Concise.FourFamilySelection.quaternionicProposal._proof_1` | [`helper091`](Helpers.lean#L494) | `Quot.sound`, `propext` | 120 | 0 | 0 | 0 |
| `Concise.FourFamilySelection.quaternionicProposal._proof_2` | [`helper093`](Helpers.lean#L500) | `Quot.sound`, `propext` | 124 | 0 | 0 | 0 |
| `Concise.FourFamilySelection.quaternionic_no_reproduction._proof_1_1` | [`helper092`](Helpers.lean#L497) | `Quot.sound`, `propext` | 121 | 0 | 0 | 0 |
| `Concise.FourFamilySelection.quaternionic_no_reproduction._proof_1_2` | [`helper094`](Helpers.lean#L503) | `Quot.sound`, `propext` | 22 | 0 | 0 | 0 |
| `Concise.FourFamilySelection.real_no_reproduction._proof_1_1` | [`helper095`](Helpers.lean#L506) | `Quot.sound`, `propext` | 64 | 0 | 0 | 0 |
| `Concise.FourFamilySelection.real_no_reproduction._proof_1_2` | [`helper096`](Helpers.lean#L509) | `Quot.sound`, `propext` | 59 | 0 | 0 | 0 |
| `Concise.FourFamilySelection.unitary_of_chart_return._proof_1_1` | [`helper090`](Helpers.lean#L491) | `Quot.sound`, `propext` | 36 | 0 | 0 | 0 |
| `Concise.FrameCompletionExtension.replace._proof_1` | [`helper031`](Helpers.lean#L215) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.GenericTraceProjectors.centered._proof_1` | [`helper097`](Helpers.lean#L512) | `propext` | 113 | 2 | 0 | 0 |
| `Concise.GramTriangle.normalizedGramDeterminant._proof_1` | [`helper032`](Helpers.lean#L218) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.HermitianCycles.affineLift._proof_1` | [`helper012`](Helpers.lean#L158) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.HermitianCycles.signedHermitian._proof_1` | [`helper033`](Helpers.lean#L221) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.HermitianCycles.triangle_phase_orbit_range._simp_1_1` | [`helper045`](Helpers.lean#L257) | `propext` | 20 | 6 | 0 | 0 |
| `Concise.HermitianCycles.triangle_phase_orbit_range._simp_1_2` | [`helper048`](Helpers.lean#L266) | `propext` | 17 | 6 | 0 | 0 |
| `Concise.HyperbolicMetric.affinePoint._proof_1` | [`helper013`](Helpers.lean#L161) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.HyperbolicMetric.distance._proof_1` | [`helper004`](Helpers.lean#L134) | `propext` | 114 | 2 | 0 | 0 |
| `Concise.HyperbolicPositiveCone.tailFeature._proof_1` | [`helper005`](Helpers.lean#L137) | `propext` | 114 | 2 | 0 | 0 |
| `Concise.HyperbolicPositiveCone.tailFeature._proof_2` | [`helper034`](Helpers.lean#L224) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.HyperbolicTopology.Ball._proof_1` | [`helper014`](Helpers.lean#L164) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.HyperbolicTopology.chartRaw._proof_1` | [`helper035`](Helpers.lean#L227) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.HyperbolicTriangle.vectorDistance._proof_1` | [`helper006`](Helpers.lean#L140) | `propext` | 114 | 2 | 0 | 0 |
| `Concise.NativeCompanionMeaning.CompanionRelation._proof_1` | [`helper015`](Helpers.lean#L167) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.NativeExpansionMeaning.row._proof_1` | [`helper016`](Helpers.lean#L170) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.NativeFrameKernelMeaning.valuation._proof_1` | [`helper017`](Helpers.lean#L173) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.NativeGeometryCore.nonzeroPremises.eq_3` | [`helper101`](Helpers.lean#L524) | `propext` | 102 | 0 | 0 | 0 |
| `Concise.NativeGeometryCore.nonzeroPremises.eq_def` | [`helper102`](Helpers.lean#L531) | `propext` | 99 | 0 | 0 | 0 |
| `Concise.NativeKernelReturnMeaning.valuation._proof_1` | [`helper018`](Helpers.lean#L176) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.NativeQuadranceMeaning.valuation._proof_1` | [`helper036`](Helpers.lean#L230) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.NativeUniquePairCore.checkExistence.eq_3` | [`helper103`](Helpers.lean#L534) | `propext` | 414 | 0 | 0 | 0 |
| `Concise.NativeUniquePairCore.checkExistence.eq_def` | [`helper104`](Helpers.lean#L541) | `propext` | 414 | 0 | 0 | 0 |
| `Concise.NoncompactPairing.tail._proof_1` | [`helper019`](Helpers.lean#L179) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.NoncompactPairingMember.TableCompatible._proof_1` | [`helper020`](Helpers.lean#L182) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.PairingMember.TableCompatible._proof_1` | [`helper021`](Helpers.lean#L185) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.PhasePairingMember.TableCompatible._proof_1` | [`helper022`](Helpers.lean#L188) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.ProjectiveArithmetic.Number._proof_1` | [`helper037`](Helpers.lean#L233) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.ProjectiveFrameCalibration.heightCoefficient._proof_1` | [`helper038`](Helpers.lean#L236) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.ProjectorCovariance.rayCentered._proof_2` | [`helper098`](Helpers.lean#L515) | `propext` | 114 | 2 | 0 | 0 |
| `Concise.RadialMoment.compactRadius._proof_1` | [`helper007`](Helpers.lean#L143) | `propext` | 114 | 2 | 0 | 0 |
| `Concise.RadialMoment.radialLift._proof_1` | [`helper023`](Helpers.lean#L191) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.SignedMetricReadout.Ball._proof_1` | [`helper024`](Helpers.lean#L194) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.TraceProjectors.centered._proof_1` | [`helper099`](Helpers.lean#L518) | `propext` | 114 | 2 | 0 | 0 |
| `Concise.TraceProjectors.dualRow._proof_1` | [`helper039`](Helpers.lean#L239) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.TrianglePhase.first._proof_1` | [`helper008`](Helpers.lean#L146) | `propext` | 114 | 2 | 0 | 0 |
| `Concise.TrianglePhase.firstGram._proof_1` | [`helper100`](Helpers.lean#L521) | `propext` | 114 | 2 | 0 | 0 |
| `Concise.TrianglePhase.pairPacket._proof_1` | [`helper040`](Helpers.lean#L242) | `propext` | 45 | 0 | 0 | 0 |
| `Concise.TrianglePhase.second._proof_1` | [`helper105`](Helpers.lean#L544) | `propext` | 113 | 2 | 0 | 0 |
| `Concise.TrianglePhase.second._proof_2` | [`helper106`](Helpers.lean#L547) | `propext` | 113 | 2 | 0 | 0 |
| `Concise.TrianglePhase.second._proof_3` | [`helper107`](Helpers.lean#L550) | `propext` | 113 | 2 | 0 | 0 |
| `Concise.TrianglePhase.second._proof_4` | [`helper108`](Helpers.lean#L553) | `propext` | 113 | 2 | 0 | 0 |
| `Concise.TrianglePhase.second._proof_5` | [`helper109`](Helpers.lean#L556) | `propext` | 113 | 2 | 0 | 0 |
| `Concise.TrianglePhase.second._proof_6` | [`helper110`](Helpers.lean#L559) | `propext` | 113 | 2 | 0 | 0 |
| `Concise.TrianglePhase.secondGram._proof_1` | [`helper111`](Helpers.lean#L562) | `propext` | 113 | 2 | 0 | 0 |
| `Concise.TrianglePhase.secondGram._proof_2` | [`helper112`](Helpers.lean#L565) | `propext` | 113 | 2 | 0 | 0 |

## Historical helpers outside this replay

In all 153 remaining types, Lean found an equality of propositions whose sides did not pass its definitional equality test. The linked statement comparison includes the original signatures and old axiom lists. No replacement for these names is claimed here.

- `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_1`
- `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_2`
- `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_3`
- `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_4`
- `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_5`
- `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_6`
- `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_7`
- `Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_3`
- `Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_4`
- `Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_5`
- `Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_6`
- `Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_7`
- `Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_8`
- `Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_9`
- `Concise.BisectorDescent.focusDomain_rescaling._simp_1_2`
- `Concise.BisectorDescent.focusDomain_rescaling._simp_1_3`
- `Concise.CommutatorSpread.commutator_square_trace._simp_1_2`
- `Concise.CommutatorSpread.commutator_square_trace._simp_1_3`
- `Concise.CommutatorSpread.commutator_square_trace._simp_1_4`
- `Concise.CommutatorSpread.commutator_square_trace._simp_1_5`
- `Concise.CommutatorSpread.commutator_square_trace._simp_1_6`
- `Concise.CommutatorSpread.commutator_square_trace._simp_1_7`
- `Concise.CommutatorSpread.commutator_square_trace._simp_1_8`
- `Concise.CompactAngularDistance.phase_mul._simp_1_2`
- `Concise.CompactAngularDistance.phase_mul._simp_1_3`
- `Concise.CompactAngularDistance.phase_mul._simp_1_4`
- `Concise.CompactAngularDistance.phase_mul._simp_1_5`
- `Concise.CompactAngularDistance.phase_mul._simp_1_6`
- `Concise.CompactAngularDistance.phase_mul._simp_1_7`
- `Concise.CompactAngularDistance.phase_mul._simp_1_8`
- `Concise.CompatibleCertificate.Expr.join.injEq`
- `Concise.CompatibleCertificate.Expr.meet.injEq`
- `Concise.CompatibleCertificate.Expr.select.injEq`
- `Concise.CompatibleCertificate.atomEquality_meaning._simp_1_2`
- `Concise.CompatibleCertificate.equalityFormula_meaning._simp_1_2`
- `Concise.CompatibleLogic.coordinateSubspace_empty._simp_1_2`
- `Concise.ConstructiveScope.closedValue_of_registers_nil._simp_1_1`
- `Concise.ConstructiveScope.derivation._simp_1_1`
- `Concise.ConstructiveScope.formula_mem_legacy._simp_1_10`
- `Concise.ConstructiveScope.formula_mem_legacy._simp_1_7`
- `Concise.ConstructiveScope.substituteA_of_not_mem._simp_1_1`
- `Concise.ConstructiveScope.substituteA_of_not_mem._simp_1_2`
- `Concise.ConstructiveScope.supported_of_check._simp_1_2`
- `Concise.ConstructiveScope.term_mem_legacy._simp_1_10`
- `Concise.ConstructiveScope.term_mem_legacy._simp_1_6`
- `Concise.ConstructiveScope.term_mem_legacy._simp_1_8`
- `Concise.CrossPole.crossPole_eq_zero_iff._simp_1_1`
- `Concise.CubicCertificate.coefficientCalculations_checked._simp_1_1`
- `Concise.CubicCertificate.coefficientFormulas_meaning._simp_1_5`
- `Concise.CubicCertificate.coefficientFormulas_meaning._simp_1_6`
- `Concise.CubicCertificate.expanded_support._simp_1_1`
- `Concise.CubicCertificate.table_support._simp_1_1`
- `Concise.DiagonalPackets.phaseDomain_iff_entries._simp_1_3`
- `Concise.DiagonalPackets.phaseDomain_iff_entries._simp_1_4`
- `Concise.FrameCompletionExtension.replace_height._simp_1_1`
- `Concise.FrameCompletionExtension.replace_height._simp_1_2`
- `Concise.FrameCompletionExtension.replace_height._simp_1_3`
- `Concise.FrameCompletionExtension.replace_height._simp_1_4`
- `Concise.FrameCompletionExtension.replace_height._simp_1_5`
- `Concise.FrameCompletionExtension.replace_height._simp_1_6`
- `Concise.FrameCompletionExtension.replace_height._simp_1_7`
- `Concise.GenericTraceProjectors.projector_scale._simp_1_1`
- `Concise.GenericTraceProjectors.projector_scale._simp_1_2`
- `Concise.GenericTraceProjectors.projector_scale._simp_1_3`
- `Concise.GenericTraceProjectors.projector_scale._simp_1_4`
- `Concise.GenericTraceProjectors.projector_scale._simp_1_5`
- `Concise.GenericTraceProjectors.projector_scale._simp_1_6`
- `Concise.GenericTraceProjectors.projector_scale._simp_1_7`
- `Concise.NativeFiniteSumSemantics.scope_independent._simp_1_2`
- `Concise.NativeGeometrySemantics.evalTerm_update_of_not_occurs._simp_1_10`
- `Concise.NativeGeometrySemantics.nonzeroPremises_sound._simp_1_1`
- `Concise.NativeGeometrySemantics.normalize_sound._simp_1_30`
- `Concise.NativeGeometrySemantics.normalize_sound._simp_1_31`
- `Concise.NativeGeometrySemantics.normalize_sound._simp_1_32`
- `Concise.NativeGeometrySemantics.normalize_sound._simp_1_33`
- `Concise.NativeGeometrySemantics.normalize_sound._simp_1_34`
- `Concise.NativeGeometrySemantics.normalize_sound._simp_1_35`
- `Concise.NativeGeometrySemantics.normalize_sound._simp_1_36`
- `Concise.PhaseRecovery.kernel_zero_iff._simp_1_1`
- `Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_1`
- `Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_2`
- `Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_3`
- `Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_4`
- `Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_5`
- `Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_6`
- `Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_7`
- `Concise.ProjectiveArithmetic.Construction.atom.injEq`
- `Concise.ProjectiveArithmetic.Construction.join.injEq`
- `Concise.ProjectiveArithmetic.Construction.meet.injEq`
- `Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_2`
- `Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_3`
- `Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_4`
- `Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_5`
- `Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_6`
- `Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_7`
- `Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_8`
- `Concise.QuadranceSpread.discarded_norm._simp_1_1`
- `Concise.QuadranceSpread.discarded_norm._simp_1_2`
- `Concise.QuadranceSpread.discarded_norm._simp_1_3`
- `Concise.QuadranceSpread.discarded_norm._simp_1_4`
- `Concise.QuadranceSpread.discarded_norm._simp_1_5`
- `Concise.QuadranceSpread.discarded_norm._simp_1_6`
- `Concise.QuadranceSpread.discarded_norm._simp_1_7`
- `Concise.QuadranceSpread.pairEta_projection._simp_1_2`
- `Concise.QuadranceSpread.pairEta_projection._simp_1_3`
- `Concise.QuadranceSpread.pairEta_projection._simp_1_4`
- `Concise.QuadranceSpread.pairEta_projection._simp_1_5`
- `Concise.QuadranceSpread.pairEta_projection._simp_1_6`
- `Concise.QuadranceSpread.pairEta_projection._simp_1_7`
- `Concise.QuadranceSpread.pairEta_projection._simp_1_8`
- `Concise.QuadranceSpread.pointLineSpread_zero_iff._simp_1_1`
- `Concise.QuadranceSpread.projection_and_residual_norm._simp_1_2`
- `Concise.QuadranceSpread.projection_and_residual_norm._simp_1_3`
- `Concise.QuadranceSpread.projection_and_residual_norm._simp_1_4`
- `Concise.QuadranceSpread.projection_and_residual_norm._simp_1_5`
- `Concise.QuadranceSpread.projection_and_residual_norm._simp_1_6`
- `Concise.QuadranceSpread.projection_and_residual_norm._simp_1_7`
- `Concise.QuadranceSpread.projection_and_residual_norm._simp_1_8`
- `Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_2`
- `Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_3`
- `Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_4`
- `Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_5`
- `Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_6`
- `Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_7`
- `Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_8`
- `Concise.QuadranceSpread.quadrance_gram_formula._simp_1_3`
- `Concise.QuadranceSpread.quadrance_gram_formula._simp_1_4`
- `Concise.QuadranceSpread.quadrance_gram_formula._simp_1_5`
- `Concise.QuadranceSpread.quadrance_gram_formula._simp_1_6`
- `Concise.QuadranceSpread.quadrance_gram_formula._simp_1_7`
- `Concise.QuadranceSpread.quadrance_gram_formula._simp_1_8`
- `Concise.QuadranceSpread.quadrance_gram_formula._simp_1_9`
- `Concise.RadialMoment.hyperbolicCurve_affine._simp_1_1`
- `Concise.RadialMoment.hyperbolicCurve_affine._simp_1_2`
- `Concise.RadialMoment.hyperbolicCurve_affine._simp_1_3`
- `Concise.RadialMoment.hyperbolicCurve_affine._simp_1_4`
- `Concise.RadialMoment.hyperbolicCurve_affine._simp_1_5`
- `Concise.RadialMoment.hyperbolicCurve_affine._simp_1_6`
- `Concise.RadialMoment.hyperbolicCurve_affine._simp_1_7`
- `Concise.TraceProjectors.projector_scale._simp_1_1`
- `Concise.TraceProjectors.projector_scale._simp_1_2`
- `Concise.TraceProjectors.projector_scale._simp_1_3`
- `Concise.TraceProjectors.projector_scale._simp_1_4`
- `Concise.TraceProjectors.projector_scale._simp_1_5`
- `Concise.TraceProjectors.projector_scale._simp_1_6`
- `Concise.TraceProjectors.projector_scale._simp_1_7`
- `Concise.TrianglePhase.omega_normSq._simp_1_3`
- `Concise.TrianglePhase.omega_normSq._simp_1_4`
- `Concise.TrianglePhase.omega_normSq._simp_1_5`
- `Concise.TrianglePhase.omega_normSq._simp_1_6`
- `Concise.TrianglePhase.omega_normSq._simp_1_7`
- `Concise.TrianglePhase.omega_normSq._simp_1_8`
- `Concise.TrianglePhase.omega_normSq._simp_1_9`
