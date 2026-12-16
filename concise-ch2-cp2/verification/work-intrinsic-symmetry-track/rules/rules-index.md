# Rule inventory

The two directions in [reduction](Telescope.lean#L202) cover the 162 original equality signatures including the listed universe instances. The historical side includes six auxiliary instantiations. The right side retains eight schemes, three concrete literal equalities, four families of simpler tests and two table principles. The README spells out the dependencies. All 162 original equalities remain open. The count in each row includes every original name with that signature.

| Signature | Step | Count | Representative |
|---|---|---:|---|
| raw01 | Retained | 17 | `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_1` |
| raw02 | Earlier reduction | 17 | `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_2` |
| raw03 | Earlier reduction | 17 | `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_3` |
| raw04 | Earlier reduction | 17 | `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_4` |
| raw05 | Earlier reduction | 17 | `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_5` |
| raw06 | Earlier reduction | 17 | `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_6` |
| raw07 | Earlier reduction | 17 | `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_7` |
| raw08 | Earlier reduction | 2 | `Concise.BisectorDescent.focusDomain_rescaling._simp_1_2` |
| raw09 | Earlier reduction | 1 | `Concise.BisectorDescent.focusDomain_rescaling._simp_1_3` |
| raw10 | Earlier reduction | 1 | `Concise.CompatibleCertificate.Expr.join.injEq` |
| raw11 | Earlier reduction | 1 | `Concise.CompatibleCertificate.Expr.meet.injEq` |
| raw12 | Earlier reduction | 1 | `Concise.CompatibleCertificate.Expr.select.injEq` |
| raw13 | [polarity_exact](Telescope.lean#L120) | 1 | `Concise.CompatibleCertificate.atomEquality_meaning._simp_1_2` |
| raw14 | Earlier reduction | 1 | `Concise.CompatibleCertificate.equalityFormula_meaning._simp_1_2` |
| raw15 | Retained | 1 | `Concise.CompatibleLogic.coordinateSubspace_empty._simp_1_2` |
| raw16 | Earlier reduction | 2 | `Concise.ConstructiveScope.closedValue_of_registers_nil._simp_1_1` |
| raw17 | Earlier reduction | 1 | `Concise.ConstructiveScope.formula_mem_legacy._simp_1_10` |
| raw18 | Retained | 3 | `Concise.ConstructiveScope.formula_mem_legacy._simp_1_7` |
| raw19 | [demorgan](Telescope.lean#L40) | 1 | `Concise.ConstructiveScope.substituteA_of_not_mem._simp_1_2` |
| raw20 | Earlier reduction | 1 | `Concise.ConstructiveScope.supported_of_check._simp_1_2` |
| raw21 | Retained | 1 | `Concise.ConstructiveScope.term_mem_legacy._simp_1_6` |
| raw22 | Retained | 2 | `Concise.ConstructiveScope.term_mem_legacy._simp_1_8` |
| raw23 | Retained | 1 | `Concise.CrossPole.crossPole_eq_zero_iff._simp_1_1` |
| raw24 | Retained | 1 | `Concise.CrossPole.crossPole_eq_zero_iff._simp_1_2` |
| raw25 | [list_exact](Telescope.lean#L93) | 4 | `Concise.CubicCertificate.coefficientCalculations_checked._simp_1_1` |
| raw26 | Earlier reduction | 1 | `Concise.CubicCertificate.coefficientFormulas_meaning._simp_1_5` |
| raw27 | Retained | 1 | `Concise.CubicCertificate.coefficientFormulas_meaning._simp_1_6` |
| raw28 | Earlier reduction | 1 | `Concise.DiagonalPackets.phaseDomain_iff_entries._simp_1_4` |
| raw29 | Earlier reduction | 1 | `Concise.FrameCompletionExtension.auxiliaryFrame_general_position._simp_1_8` |
| raw30 | Earlier reduction | 1 | `Concise.NativeGeometrySemantics.evalTerm_update_of_not_occurs._simp_1_10` |
| raw31 | [copy_exact](Telescope.lean#L66) | 1 | `Concise.PhaseRecovery.kernel_zero_iff._simp_1_1` |
| raw32 | Earlier reduction | 1 | `Concise.ProjectiveArithmetic.Construction.atom.injEq` |
| raw33 | Earlier reduction | 1 | `Concise.ProjectiveArithmetic.Construction.join.injEq` |
| raw34 | Earlier reduction | 1 | `Concise.ProjectiveArithmetic.Construction.meet.injEq` |
| raw35 | Earlier reduction | 7 | `Concise.ProjectiveArithmetic.add_valid._simp_1_32` |
| raw36 | [reduction](Telescope.lean#L202) | 1 | `Concise.QuadranceSpread.pointLineSpread_zero_iff._simp_1_1` |

## All historical names

| Original name | Signature | Biconditional |
|---|---|---|
| `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_1` | raw01 | Proved |
| `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_2` | raw02 | Proved |
| `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_3` | raw03 | Proved |
| `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_4` | raw04 | Proved |
| `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_5` | raw05 | Proved |
| `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_6` | raw06 | Proved |
| `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_7` | raw07 | Proved |
| `Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_3` | raw01 | Proved |
| `Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_4` | raw02 | Proved |
| `Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_5` | raw03 | Proved |
| `Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_6` | raw04 | Proved |
| `Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_7` | raw05 | Proved |
| `Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_8` | raw06 | Proved |
| `Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_9` | raw07 | Proved |
| `Concise.BisectorDescent.focusDomain_rescaling._simp_1_2` | raw08 | Proved |
| `Concise.BisectorDescent.focusDomain_rescaling._simp_1_3` | raw09 | Proved |
| `Concise.CommutatorSpread.commutator_square_trace._simp_1_2` | raw01 | Proved |
| `Concise.CommutatorSpread.commutator_square_trace._simp_1_3` | raw02 | Proved |
| `Concise.CommutatorSpread.commutator_square_trace._simp_1_4` | raw03 | Proved |
| `Concise.CommutatorSpread.commutator_square_trace._simp_1_5` | raw04 | Proved |
| `Concise.CommutatorSpread.commutator_square_trace._simp_1_6` | raw05 | Proved |
| `Concise.CommutatorSpread.commutator_square_trace._simp_1_7` | raw06 | Proved |
| `Concise.CommutatorSpread.commutator_square_trace._simp_1_8` | raw07 | Proved |
| `Concise.CompactAngularDistance.phase_mul._simp_1_2` | raw01 | Proved |
| `Concise.CompactAngularDistance.phase_mul._simp_1_3` | raw02 | Proved |
| `Concise.CompactAngularDistance.phase_mul._simp_1_4` | raw03 | Proved |
| `Concise.CompactAngularDistance.phase_mul._simp_1_5` | raw04 | Proved |
| `Concise.CompactAngularDistance.phase_mul._simp_1_6` | raw05 | Proved |
| `Concise.CompactAngularDistance.phase_mul._simp_1_7` | raw06 | Proved |
| `Concise.CompactAngularDistance.phase_mul._simp_1_8` | raw07 | Proved |
| `Concise.CompatibleCertificate.Expr.join.injEq` | raw10 | Proved |
| `Concise.CompatibleCertificate.Expr.meet.injEq` | raw11 | Proved |
| `Concise.CompatibleCertificate.Expr.select.injEq` | raw12 | Proved |
| `Concise.CompatibleCertificate.atomEquality_meaning._simp_1_2` | raw13 | Proved |
| `Concise.CompatibleCertificate.equalityFormula_meaning._simp_1_2` | raw14 | Proved |
| `Concise.CompatibleLogic.coordinateSubspace_empty._simp_1_2` | raw15 | Proved |
| `Concise.ConstructiveScope.closedValue_of_registers_nil._simp_1_1` | raw16 | Proved |
| `Concise.ConstructiveScope.derivation._simp_1_1` | raw16 | Proved |
| `Concise.ConstructiveScope.formula_mem_legacy._simp_1_10` | raw17 | Proved |
| `Concise.ConstructiveScope.formula_mem_legacy._simp_1_7` | raw18 | Proved |
| `Concise.ConstructiveScope.substituteA_of_not_mem._simp_1_1` | raw18 | Proved |
| `Concise.ConstructiveScope.substituteA_of_not_mem._simp_1_2` | raw19 | Proved |
| `Concise.ConstructiveScope.supported_of_check._simp_1_2` | raw20 | Proved |
| `Concise.ConstructiveScope.term_mem_legacy._simp_1_10` | raw18 | Proved |
| `Concise.ConstructiveScope.term_mem_legacy._simp_1_6` | raw21 | Proved |
| `Concise.ConstructiveScope.term_mem_legacy._simp_1_8` | raw22 | Proved |
| `Concise.CrossPole.crossPole_eq_zero_iff._simp_1_1` | raw23 | Pending |
| `Concise.CrossPole.crossPole_eq_zero_iff._simp_1_2` | raw24 | Proved |
| `Concise.CubicCertificate.coefficientCalculations_checked._simp_1_1` | raw25 | Proved |
| `Concise.CubicCertificate.coefficientFormulas_meaning._simp_1_5` | raw26 | Proved |
| `Concise.CubicCertificate.coefficientFormulas_meaning._simp_1_6` | raw27 | Proved |
| `Concise.CubicCertificate.expanded_support._simp_1_1` | raw25 | Proved |
| `Concise.CubicCertificate.table_support._simp_1_1` | raw25 | Proved |
| `Concise.DiagonalPackets.phaseDomain_iff_entries._simp_1_3` | raw08 | Proved |
| `Concise.DiagonalPackets.phaseDomain_iff_entries._simp_1_4` | raw28 | Proved |
| `Concise.FrameCompletionExtension.auxiliaryFrame_general_position._simp_1_8` | raw29 | Proved |
| `Concise.FrameCompletionExtension.replace_height._simp_1_1` | raw01 | Proved |
| `Concise.FrameCompletionExtension.replace_height._simp_1_2` | raw02 | Proved |
| `Concise.FrameCompletionExtension.replace_height._simp_1_3` | raw03 | Proved |
| `Concise.FrameCompletionExtension.replace_height._simp_1_4` | raw04 | Proved |
| `Concise.FrameCompletionExtension.replace_height._simp_1_5` | raw05 | Proved |
| `Concise.FrameCompletionExtension.replace_height._simp_1_6` | raw06 | Proved |
| `Concise.FrameCompletionExtension.replace_height._simp_1_7` | raw07 | Proved |
| `Concise.GenericTraceProjectors.projector_scale._simp_1_1` | raw01 | Proved |
| `Concise.GenericTraceProjectors.projector_scale._simp_1_2` | raw02 | Proved |
| `Concise.GenericTraceProjectors.projector_scale._simp_1_3` | raw03 | Proved |
| `Concise.GenericTraceProjectors.projector_scale._simp_1_4` | raw04 | Proved |
| `Concise.GenericTraceProjectors.projector_scale._simp_1_5` | raw05 | Proved |
| `Concise.GenericTraceProjectors.projector_scale._simp_1_6` | raw06 | Proved |
| `Concise.GenericTraceProjectors.projector_scale._simp_1_7` | raw07 | Proved |
| `Concise.NativeFiniteSumSemantics.scope_independent._simp_1_2` | raw25 | Proved |
| `Concise.NativeGeometrySemantics.evalTerm_update_of_not_occurs._simp_1_10` | raw30 | Proved |
| `Concise.NativeGeometrySemantics.nonzeroPremises_sound._simp_1_1` | raw22 | Proved |
| `Concise.NativeGeometrySemantics.normalize_sound._simp_1_30` | raw01 | Proved |
| `Concise.NativeGeometrySemantics.normalize_sound._simp_1_31` | raw02 | Proved |
| `Concise.NativeGeometrySemantics.normalize_sound._simp_1_32` | raw03 | Proved |
| `Concise.NativeGeometrySemantics.normalize_sound._simp_1_33` | raw04 | Proved |
| `Concise.NativeGeometrySemantics.normalize_sound._simp_1_34` | raw05 | Proved |
| `Concise.NativeGeometrySemantics.normalize_sound._simp_1_35` | raw06 | Proved |
| `Concise.NativeGeometrySemantics.normalize_sound._simp_1_36` | raw07 | Proved |
| `Concise.PhaseRecovery.kernel_zero_iff._simp_1_1` | raw31 | Proved |
| `Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_1` | raw01 | Proved |
| `Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_2` | raw02 | Proved |
| `Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_3` | raw03 | Proved |
| `Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_4` | raw04 | Proved |
| `Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_5` | raw05 | Proved |
| `Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_6` | raw06 | Proved |
| `Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_7` | raw07 | Proved |
| `Concise.ProjectiveArithmetic.Construction.atom.injEq` | raw32 | Proved |
| `Concise.ProjectiveArithmetic.Construction.join.injEq` | raw33 | Proved |
| `Concise.ProjectiveArithmetic.Construction.meet.injEq` | raw34 | Proved |
| `Concise.ProjectiveArithmetic.add_valid._simp_1_32` | raw35 | Pending |
| `Concise.ProjectiveArithmetic.frame_domains._simp_1_5` | raw35 | Pending |
| `Concise.ProjectiveArithmetic.mul_valid._simp_1_33` | raw35 | Pending |
| `Concise.ProjectiveArithmetic.neg_valid._simp_1_31` | raw35 | Pending |
| `Concise.ProjectiveArithmetic.sub_valid._simp_1_33` | raw35 | Pending |
| `Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_2` | raw01 | Proved |
| `Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_3` | raw02 | Proved |
| `Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_4` | raw03 | Proved |
| `Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_5` | raw04 | Proved |
| `Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_6` | raw05 | Proved |
| `Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_7` | raw06 | Proved |
| `Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_8` | raw07 | Proved |
| `Concise.ProjectiveReciprocal.division_valid._simp_1_7` | raw35 | Pending |
| `Concise.ProjectiveReciprocal.reciprocal_valid._simp_1_7` | raw35 | Pending |
| `Concise.QuadranceSpread.discarded_norm._simp_1_1` | raw01 | Proved |
| `Concise.QuadranceSpread.discarded_norm._simp_1_2` | raw02 | Proved |
| `Concise.QuadranceSpread.discarded_norm._simp_1_3` | raw03 | Proved |
| `Concise.QuadranceSpread.discarded_norm._simp_1_4` | raw04 | Proved |
| `Concise.QuadranceSpread.discarded_norm._simp_1_5` | raw05 | Proved |
| `Concise.QuadranceSpread.discarded_norm._simp_1_6` | raw06 | Proved |
| `Concise.QuadranceSpread.discarded_norm._simp_1_7` | raw07 | Proved |
| `Concise.QuadranceSpread.pairEta_projection._simp_1_2` | raw01 | Proved |
| `Concise.QuadranceSpread.pairEta_projection._simp_1_3` | raw02 | Proved |
| `Concise.QuadranceSpread.pairEta_projection._simp_1_4` | raw03 | Proved |
| `Concise.QuadranceSpread.pairEta_projection._simp_1_5` | raw04 | Proved |
| `Concise.QuadranceSpread.pairEta_projection._simp_1_6` | raw05 | Proved |
| `Concise.QuadranceSpread.pairEta_projection._simp_1_7` | raw06 | Proved |
| `Concise.QuadranceSpread.pairEta_projection._simp_1_8` | raw07 | Proved |
| `Concise.QuadranceSpread.pointLineSpread_zero_iff._simp_1_1` | raw36 | Pending |
| `Concise.QuadranceSpread.projection_and_residual_norm._simp_1_2` | raw01 | Proved |
| `Concise.QuadranceSpread.projection_and_residual_norm._simp_1_3` | raw02 | Proved |
| `Concise.QuadranceSpread.projection_and_residual_norm._simp_1_4` | raw03 | Proved |
| `Concise.QuadranceSpread.projection_and_residual_norm._simp_1_5` | raw04 | Proved |
| `Concise.QuadranceSpread.projection_and_residual_norm._simp_1_6` | raw05 | Proved |
| `Concise.QuadranceSpread.projection_and_residual_norm._simp_1_7` | raw06 | Proved |
| `Concise.QuadranceSpread.projection_and_residual_norm._simp_1_8` | raw07 | Proved |
| `Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_2` | raw01 | Proved |
| `Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_3` | raw02 | Proved |
| `Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_4` | raw03 | Proved |
| `Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_5` | raw04 | Proved |
| `Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_6` | raw05 | Proved |
| `Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_7` | raw06 | Proved |
| `Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_8` | raw07 | Proved |
| `Concise.QuadranceSpread.quadrance_gram_formula._simp_1_3` | raw01 | Proved |
| `Concise.QuadranceSpread.quadrance_gram_formula._simp_1_4` | raw02 | Proved |
| `Concise.QuadranceSpread.quadrance_gram_formula._simp_1_5` | raw03 | Proved |
| `Concise.QuadranceSpread.quadrance_gram_formula._simp_1_6` | raw04 | Proved |
| `Concise.QuadranceSpread.quadrance_gram_formula._simp_1_7` | raw05 | Proved |
| `Concise.QuadranceSpread.quadrance_gram_formula._simp_1_8` | raw06 | Proved |
| `Concise.QuadranceSpread.quadrance_gram_formula._simp_1_9` | raw07 | Proved |
| `Concise.RadialMoment.hyperbolicCurve_affine._simp_1_1` | raw01 | Proved |
| `Concise.RadialMoment.hyperbolicCurve_affine._simp_1_2` | raw02 | Proved |
| `Concise.RadialMoment.hyperbolicCurve_affine._simp_1_3` | raw03 | Proved |
| `Concise.RadialMoment.hyperbolicCurve_affine._simp_1_4` | raw04 | Proved |
| `Concise.RadialMoment.hyperbolicCurve_affine._simp_1_5` | raw05 | Proved |
| `Concise.RadialMoment.hyperbolicCurve_affine._simp_1_6` | raw06 | Proved |
| `Concise.RadialMoment.hyperbolicCurve_affine._simp_1_7` | raw07 | Proved |
| `Concise.TraceProjectors.projector_scale._simp_1_1` | raw01 | Proved |
| `Concise.TraceProjectors.projector_scale._simp_1_2` | raw02 | Proved |
| `Concise.TraceProjectors.projector_scale._simp_1_3` | raw03 | Proved |
| `Concise.TraceProjectors.projector_scale._simp_1_4` | raw04 | Proved |
| `Concise.TraceProjectors.projector_scale._simp_1_5` | raw05 | Proved |
| `Concise.TraceProjectors.projector_scale._simp_1_6` | raw06 | Proved |
| `Concise.TraceProjectors.projector_scale._simp_1_7` | raw07 | Proved |
| `Concise.TrianglePhase.omega_normSq._simp_1_3` | raw01 | Proved |
| `Concise.TrianglePhase.omega_normSq._simp_1_4` | raw02 | Proved |
| `Concise.TrianglePhase.omega_normSq._simp_1_5` | raw03 | Proved |
| `Concise.TrianglePhase.omega_normSq._simp_1_6` | raw04 | Proved |
| `Concise.TrianglePhase.omega_normSq._simp_1_7` | raw05 | Proved |
| `Concise.TrianglePhase.omega_normSq._simp_1_8` | raw06 | Proved |
| `Concise.TrianglePhase.omega_normSq._simp_1_9` | raw07 | Proved |

## New statements

| Proof or definition | Kind |
|---|---|
| [different](Distinction.lean#L9) | definition |
| [crossed](Distinction.lean#L12) | theorem |
| [flip](Distinction.lean#L20) | theorem |
| [different_exact](Distinction.lean#L24) | theorem |
| [silence](Distinction.lean#L38) | theorem |
| [depth](Distinction.lean#L47) | theorem |
| [observed_depth](Distinction.lean#L55) | theorem |
| [distinguishes](Distinction.lean#L65) | definition |
| [separatesMaps](Distinction.lean#L69) | definition |
| [distinguish_iff](Distinction.lean#L72) | theorem |
| [maps_exact](Distinction.lean#L84) | theorem |
| [negativeCoverage](Distinction.lean#L105) | definition |
| [negative_exact](Distinction.lean#L108) | theorem |
| [nine_table](Distinction.lean#L111) | theorem |
| [separates](Reflection.lean#L12) | definition |
| [separates_iff](Reflection.lean#L15) | theorem |
| [maps_relative](Reflection.lean#L33) | theorem |
| [complete_iff](Reflection.lean#L45) | theorem |
| [residual_exact](Reflection.lean#L57) | theorem |
| [observational_eq](Reflection.lean#L64) | theorem |
| [double_bit](Reflection.lean#L73) | theorem |
| [double_eq](Reflection.lean#L79) | theorem |
| [double_and](Reflection.lean#L93) | theorem |
| [double_or](Reflection.lean#L97) | theorem |
| [double_arrow](Reflection.lean#L107) | theorem |
| [laws](Reflection.lean#L111) | theorem |
| [disjunction_cost](Reflection.lean#L123) | theorem |
| [assigns](Literals.lean#L11) | definition |
| [forced](Literals.lean#L17) | theorem |
| [normalized](Literals.lean#L26) | theorem |
| [existence](Literals.lean#L49) | theorem |
| [same_bit](Literals.lean#L57) | theorem |
| [absorb](Telescope.lean#L11) | theorem |
| [empty_domain](Telescope.lean#L19) | theorem |
| [opposite_exact](Telescope.lean#L31) | theorem |
| [demorgan](Telescope.lean#L40) | theorem |
| [zeroCopy](Telescope.lean#L62) | definition |
| [copy_exact](Telescope.lean#L66) | theorem |
| [vacuous](Telescope.lean#L91) | definition |
| [list_exact](Telescope.lean#L93) | theorem |
| [literals](Telescope.lean#L118) | definition |
| [polarity_exact](Telescope.lean#L120) | theorem |
| [transport](Telescope.lean#L189) | definition |
| [localRules](Telescope.lean#L193) | definition |
| [retained](Telescope.lean#L195) | definition |
| [reduction](Telescope.lean#L202) | theorem |
