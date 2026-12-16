# Arithmetic support and remaining types

The [kernel report](exact-audit.json) records each root type, level-sensitive replacement checks, declarations and residual proof dependencies. The arithmetic lemmas and support repairs carry no credit toward the count of 63 recovered historical theorems.

## Directly convertible proofs

These comparisons use the historical environment. The original names are excluded from the isolated count.

| Historical theorem | Isolated theorem |
|---|---|
| `Concise.CompatibleLogic.mem_coordinateSubspace` | `Concise.Front.compute_CompatibleLogic_mem_coordinateSubspace` |
| `Concise.CompatibleLogic.mem_coordinateSubspace._simp_1` | `Concise.Front.compute_CompatibleLogic_mem_coordinateSubspace__simp_1` |
| `Concise.CubicCertificate.formula_supported` | `Concise.Front.acceptsCubic` |
| `Concise.FoundationBoundary.diagonal_outside_supported_fragment` | `Concise.Front.rejectsDiagonal` |
| `Concise.FrameCompletionExtension.auxiliaryFrame.eq_1` | `Concise.Front.compute_FrameCompletionExtension_auxiliaryFrame_eq_1` |
| `Concise.FrameCompletionExtension.auxiliaryFrame.eq_2` | `Concise.Front.compute_FrameCompletionExtension_auxiliaryFrame_eq_2` |
| `Concise.FrameCompletionExtension.auxiliaryFrame.eq_3` | `Concise.Front.compute_FrameCompletionExtension_auxiliaryFrame_eq_3` |
| `Concise.FrameCompletionExtension.auxiliaryFrame.eq_5` | `Concise.Front.compute_FrameCompletionExtension_auxiliaryFrame_eq_5` |
| `Concise.FrameCompletionExtension.auxiliaryFrame.eq_6` | `Concise.Front.compute_FrameCompletionExtension_auxiliaryFrame_eq_6` |
| `Concise.NativeFiniteSumSemantics.evalSum.eq_1` | `Concise.Front.compute_NativeFiniteSumSemantics_evalSum_eq_1` |
| `Concise.NativeGeometrySemantics.evalMonomial.eq_1` | `Concise.Front.compute_NativeGeometrySemantics_evalMonomial_eq_1` |
| `Concise.NativeGeometrySemantics.evalPolynomial.eq_1` | `Concise.Front.compute_NativeGeometrySemantics_evalPolynomial_eq_1` |
| `Concise.NativeGeometrySemantics.evalTerm.eq_1` | `Concise.Front.compute_NativeGeometrySemantics_evalTerm_eq_1` |
| `Concise.NativeGeometrySemantics.evalTerm.eq_2` | `Concise.Front.compute_NativeGeometrySemantics_evalTerm_eq_2` |
| `Concise.NativeGeometrySemantics.evalTerm.eq_3` | `Concise.Front.compute_NativeGeometrySemantics_evalTerm_eq_3` |
| `Concise.ProjectiveArithmetic.Construction.Valid.eq_1` | `Concise.Front.compute_ProjectiveArithmetic_Construction_Valid_eq_1` |
| `Concise.ProjectiveArithmetic.Construction.eval.eq_1` | `Concise.Front.compute_ProjectiveArithmetic_Construction_eval_eq_1` |

## Proofs after operation substitution

These comparisons use the historical environment. The original names are excluded from the isolated count.

| Historical theorem | Isolated theorem |
|---|---|
| `Concise.NativeFiniteSumSemantics.evalSum.eq_2` | `Concise.Front.rowStep` |
| `Concise.NativeFiniteSumSemantics.evalSum_congr` | `Concise.Front.rowsAgree` |
| `Concise.NativeFiniteSumSemantics.eval_instantiate` | `Concise.Front.instantiateFree` |
| `Concise.NativeGeometrySemantics.evalFormula.eq_1` | `Concise.Front.formulaEq` |
| `Concise.NativeGeometrySemantics.evalFormula.eq_2` | `Concise.Front.formulaNe` |
| `Concise.NativeGeometrySemantics.evalFormula.eq_3` | `Concise.Front.formulaAnd` |
| `Concise.NativeGeometrySemantics.evalFormula.eq_4` | `Concise.Front.formulaImp` |
| `Concise.NativeGeometrySemantics.evalFormula.eq_5` | `Concise.Front.formulaAll` |
| `Concise.NativeGeometrySemantics.evalTerm.eq_4` | `Concise.Front.termNeg` |
| `Concise.NativeGeometrySemantics.evalTerm.eq_5` | `Concise.Front.termAdd` |
| `Concise.NativeGeometrySemantics.evalTerm.eq_6` | `Concise.Front.termMul` |
| `Concise.NativeGeometrySemantics.evalTerm.eq_7` | `Concise.Front.termInv` |
| `Concise.NativeGeometrySemantics.evalTerm.eq_8` | `Concise.Front.termConj` |
| `Concise.NativeGeometrySemantics.evalTerm_update_of_not_occurs` | `Concise.Front.unmentioned` |
| `Concise.NativeIdealSemantics.EqHolds.eq_1` | `Concise.Front.arbitraryEquations` |
| `Concise.NativeIdealSemantics.eqHolds_append` | `Concise.Front.equationsAppend` |
| `Concise.NativeIdealSemantics.eqHolds_cons` | `Concise.Front.equationsCons` |
| `Concise.NativeIdealSemantics.eqHolds_nil` | `Concise.Front.equationsEmpty` |
| `Concise.NativeUniquePairSemantics.eval_assign_of_free` | `Concise.Front.pairFree` |
| `Concise.NativeUniquePairSemantics.eval_substitute` | `Concise.Front.replacePair` |

## Nine open direct proofs reduced to single axiom references

Each remaining reference occurs in the old proof body. All its other dependencies pass the new checks. No open proof is imported into the verified environment.

| Open proof | Remaining axiom |
|---|---|
| `Multiset.Mem._proof_1` | `propext` |
| `Multiset.Nodup._proof_1` | `propext` |
| `Multiset.cons._proof_1` | `Quot.sound` |
| `Multiset.erase._proof_1` | `Quot.sound` |
| `Multiset.map._proof_1` | `Quot.sound` |
| `Multiset.ndunion._proof_1` | `Quot.sound` |
| `Quot.map._proof_1` | `Quot.sound` |
| `Quotient.map₂._proof_1` | `Quot.sound` |
| `Real.definition._proof_1._@.Mathlib.Data.Real.Basic.1175651576._hygCtx._hyg.8` | `propext` |

## The 23 supporting statements with clear types

The earlier theorem twoRules derives the 19 listed consequences and all eight arithmetic statements. The earlier equivalence fourRules retains two further multiset equalities. All four retained premises remain open.

| Role | Original name | Checked proposition |
|---|---|---|
| Premise | `Quot.map._proof_1` | `unaryCompatibility` |
| Premise | `Real.definition._proof_1._@.Mathlib.Data.Real.Basic.1175651576._hygCtx._hyg.8` | `orderTarget` |
| Also open | `Multiset.Mem._proof_1` | `memLaw` |
| Also open | `Multiset.Nodup._proof_1` | `nodupLaw` |
| Consequence | `Quotient.map₂._proof_1` | `binaryCompatibility` |
| Consequence | `EquivLike.toFunLike._proof_1` | `forgetInverse` |
| Consequence | `Pi.addZeroClass._proof_1` | `zeroLeftLaw` |
| Consequence | `Pi.addZeroClass._proof_2` | `zeroRightLaw` |
| Consequence | `Pi.mulAction._proof_2` | `scalarOneLaw` |
| Consequence | `Pi.addSemigroup._proof_1` | `addAssocLaw` |
| Consequence | `Function.smulCommClass` | `commuteLaw` |
| Consequence | `Pi.subNegMonoid._proof_4` | `negativeLaw` |
| Consequence | `Pi.mulAction._proof_1` | `actionLaw` |
| Consequence | `LinearMap.instDistribMulAction._proof_1` | `mapAction` |
| Consequence | `LinearMap.instDistribMulAction._proof_2` | `mapIdentity` |
| Consequence | `LinearEquiv.arrowCongrAddEquiv._proof_1` | `arrowLeft` |
| Consequence | `LinearEquiv.arrowCongrAddEquiv._proof_2` | `arrowRight` |
| Consequence | `LinearEquiv.arrowCongrAddEquiv._proof_3` | `arrowSum` |
| Consequence | `Multiset.cons._proof_1` | `consLaw` |
| Consequence | `Multiset.map._proof_1` | `mapLaw` |
| Consequence | `Multiset.erase._proof_1` | `eraseLaw` |
| Consequence | `Multiset.ndunion._proof_1` | `unionLaw` |
| Consequence | `Concise.ProjectiveInterpretation.ofComplex._proof_1` | `chartConclusion` |

## Additional supporting declaration

| Historical declaration | Kind | Checked body |
|---|---|---|
| `List.mem_append` | theorem | `Concise.Front.splitAppend` |

## Previously proved original statements

| Historical declaration | Kind | Checked body |
|---|---|---|
| `Concise.CompatibleLogic.axis.eq_1` | theorem | `Concise.Front.CompatibleLogic_axis_eq_1` |
| `Concise.CubicBridge.coefficient_source` | theorem | `Concise.Front.coefficient_source` |
| `Concise.CubicBridge.model_weights` | theorem | `Concise.Front.model_weights` |
| `Concise.ExteriorGeometry.e0.eq_1` | theorem | `Concise.Front.ExteriorGeometry_e0_eq_1` |
| `Concise.ExteriorGeometry.e1.eq_1` | theorem | `Concise.Front.ExteriorGeometry_e1_eq_1` |
| `Concise.ExteriorGeometry.e2.eq_1` | theorem | `Concise.Front.ExteriorGeometry_e2_eq_1` |
| `Concise.HamiltonianNormalization.base.eq_1` | theorem | `Concise.Front.HamiltonianNormalization_base_eq_1` |
| `Concise.HamiltonianNormalization.base_affine` | theorem | `Concise.Front.HamiltonianNormalization_base_affine` |
| `Concise.HermitianCycles.affineLift.eq_1` | theorem | `Concise.Front.HermitianCycles_affineLift_eq_1` |
| `Concise.LogarithmDomain.left.eq_1` | theorem | `Concise.Front.LogarithmDomain_left_eq_1` |
| `Concise.NativeExpansionMeaning.labelOf.eq_1` | theorem | `Concise.Front.NativeExpansionMeaning_labelOf_eq_1` |
| `Concise.NativeExpansionMeaning.pointOf.eq_1` | theorem | `Concise.Front.NativeExpansionMeaning_pointOf_eq_1` |
| `Concise.NativeFiniteSumSemantics.instantiate.eq_1` | theorem | `Concise.Front.NativeFiniteSumSemantics_instantiate_eq_1` |
| `Concise.NativeFiniteSumSemantics.instantiate.eq_2` | theorem | `Concise.Front.NativeFiniteSumSemantics_instantiate_eq_2` |
| `Concise.NativeFiniteSumSemantics.instantiate.eq_def` | theorem | `Concise.Front.NativeFiniteSumSemantics_instantiate_eq_def` |
| `Concise.NativeFrameKernelMeaning.directionOf.eq_1` | theorem | `Concise.Front.NativeFrameKernelMeaning_directionOf_eq_1` |
| `Concise.NativeFrameKernelMeaning.firstPoint.eq_1` | theorem | `Concise.Front.NativeFrameKernelMeaning_firstPoint_eq_1` |
| `Concise.NativeFrameKernelMeaning.secondPoint.eq_1` | theorem | `Concise.Front.NativeFrameKernelMeaning_secondPoint_eq_1` |
| `Concise.NativeFrameKernelMeaning.valuation.eq_1` | theorem | `Concise.Front.NativeFrameKernelMeaning_valuation_eq_1` |
| `Concise.NativeFrameKernelMeaning.valuation.eq_2` | theorem | `Concise.Front.NativeFrameKernelMeaning_valuation_eq_2` |
| `Concise.NativeFrameKernelMeaning.valuation.eq_3` | theorem | `Concise.Front.NativeFrameKernelMeaning_valuation_eq_3` |
| `Concise.NativeFrameKernelMeaning.valuation.eq_4` | theorem | `Concise.Front.NativeFrameKernelMeaning_valuation_eq_4` |
| `Concise.NativeFrameKernelMeaning.valuation.eq_5` | theorem | `Concise.Front.NativeFrameKernelMeaning_valuation_eq_5` |
| `Concise.NativeFrameKernelMeaning.valuation.eq_6` | theorem | `Concise.Front.NativeFrameKernelMeaning_valuation_eq_6` |
| `Concise.NativeFrameKernelMeaning.valuation.eq_7` | theorem | `Concise.Front.NativeFrameKernelMeaning_valuation_eq_7` |
| `Concise.NativeFrameKernelMeaning.valuation.eq_8` | theorem | `Concise.Front.NativeFrameKernelMeaning_valuation_eq_8` |
| `Concise.NativeKernelReturnMeaning.valuation.eq_1` | theorem | `Concise.Front.NativeKernelReturnMeaning_valuation_eq_1` |
| `Concise.NativeKernelReturnMeaning.valuation.eq_2` | theorem | `Concise.Front.NativeKernelReturnMeaning_valuation_eq_2` |
| `Concise.NativeKernelReturnMeaning.valuation.eq_3` | theorem | `Concise.Front.NativeKernelReturnMeaning_valuation_eq_3` |
| `Concise.NativeKernelReturnMeaning.valuation.eq_4` | theorem | `Concise.Front.NativeKernelReturnMeaning_valuation_eq_4` |
| `Concise.NativeKernelReturnMeaning.valuation.eq_5` | theorem | `Concise.Front.NativeKernelReturnMeaning_valuation_eq_5` |
| `Concise.NativeKernelReturnMeaning.valuation.eq_6` | theorem | `Concise.Front.NativeKernelReturnMeaning_valuation_eq_6` |
| `Concise.NativeKernelReturnMeaning.valuation.eq_7` | theorem | `Concise.Front.NativeKernelReturnMeaning_valuation_eq_7` |
| `Concise.NativeKernelReturnMeaning.valuation.eq_8` | theorem | `Concise.Front.NativeKernelReturnMeaning_valuation_eq_8` |
| `Concise.NativeKernelReturnMeaning.valuation.eq_9` | theorem | `Concise.Front.NativeKernelReturnMeaning_valuation_eq_9` |
| `Concise.NativeKernelReturnProblemMeaning.firstPoint.eq_1` | theorem | `Concise.Front.NativeKernelReturnProblemMeaning_firstPoint_eq_1` |
| `Concise.NativeKernelReturnProblemMeaning.secondPoint.eq_1` | theorem | `Concise.Front.NativeKernelReturnProblemMeaning_secondPoint_eq_1` |
| `Concise.NativeUniquePairSemantics.allParameters_of_forall` | theorem | `Concise.Front.NativeUniquePairSemantics_allParameters_of_forall` |
| `Concise.NativeUniquePairSemantics.assignPair.eq_1` | theorem | `Concise.Front.NativeUniquePairSemantics_assignPair_eq_1` |
| `Concise.NoncompactPairing.anchor.eq_1` | theorem | `Concise.Front.NoncompactPairing_anchor_eq_1` |
| `Concise.NoncompactPairing.tail.eq_1` | theorem | `Concise.Front.NoncompactPairing_tail_eq_1` |
| `Concise.ProductSolution.sixValues.eq_1` | theorem | `Concise.Front.ProductSolution_sixValues_eq_1` |
| `Concise.ProductSolution.sixValues.eq_2` | theorem | `Concise.Front.ProductSolution_sixValues_eq_2` |
| `Concise.ProductSolution.sixValues.eq_3` | theorem | `Concise.Front.ProductSolution_sixValues_eq_3` |
| `Concise.ProductSolution.sixValues.eq_4` | theorem | `Concise.Front.ProductSolution_sixValues_eq_4` |
| `Concise.ProductSolution.sixValues.eq_5` | theorem | `Concise.Front.ProductSolution_sixValues_eq_5` |
| `Concise.ProductSolution.sixValues.eq_6` | theorem | `Concise.Front.ProductSolution_sixValues_eq_6` |
| `Concise.ProductSolution.sixValues.eq_7` | theorem | `Concise.Front.ProductSolution_sixValues_eq_7` |
| `Concise.ProjectiveArithmetic.coordinates.eq_1` | theorem | `Concise.Front.ProjectiveArithmetic_coordinates_eq_1` |
| `Concise.ProjectiveArithmetic.frame.eq_1` | theorem | `Concise.Front.ProjectiveArithmetic_frame_eq_1` |
| `Concise.ProjectiveArithmetic.frame.eq_2` | theorem | `Concise.Front.ProjectiveArithmetic_frame_eq_2` |
| `Concise.ProjectiveArithmetic.frame.eq_3` | theorem | `Concise.Front.ProjectiveArithmetic_frame_eq_3` |
| `Concise.ProjectiveArithmetic.frame.eq_4` | theorem | `Concise.Front.ProjectiveArithmetic_frame_eq_4` |
| `Concise.ProjectiveArithmetic.frame.eq_5` | theorem | `Concise.Front.ProjectiveArithmetic_frame_eq_5` |
| `Concise.ProjectiveArithmetic.frame.eq_6` | theorem | `Concise.Front.ProjectiveArithmetic_frame_eq_6` |
| `Concise.ProjectiveArithmetic.numberPoint.eq_1` | theorem | `Concise.Front.ProjectiveArithmetic_numberPoint_eq_1` |
| `Concise.ProjectiveArithmetic.number_nonzero` | theorem | `Concise.Front.numberNonzero` |
| `Concise.ProjectorCertificateSemantics.fourValues.eq_1` | theorem | `Concise.Front.ProjectorCertificateSemantics_fourValues_eq_1` |
| `Concise.ProjectorCertificateSemantics.fourValues.eq_2` | theorem | `Concise.Front.ProjectorCertificateSemantics_fourValues_eq_2` |
| `Concise.ProjectorCertificateSemantics.fourValues.eq_3` | theorem | `Concise.Front.ProjectorCertificateSemantics_fourValues_eq_3` |
| `Concise.ProjectorCertificateSemantics.fourValues.eq_4` | theorem | `Concise.Front.ProjectorCertificateSemantics_fourValues_eq_4` |
| `Concise.ProjectorCertificateSemantics.fourValues.eq_5` | theorem | `Concise.Front.ProjectorCertificateSemantics_fourValues_eq_5` |
| `Concise.TrianglePhase.affineTail.eq_1` | theorem | `Concise.Front.TrianglePhase_affineTail_eq_1` |

## Previously unresolved common rational obligations

| Historical declaration | Kind | Checked body |
|---|---|---|
| `Rat.addCommGroup._proof_1` | theorem | `Concise.Front.acgOne` |
| `Rat.addCommGroup._proof_2` | theorem | `Concise.Front.acgTwo` |
| `Rat.addCommGroup._proof_3` | theorem | `Concise.Front.acgThree` |
| `Rat.add_assoc` | theorem | `Concise.Front.plusAssoc` |
| `Rat.add_mul` | theorem | `Concise.Front.distributive` |
| `Rat.commGroupWithZero._proof_1` | theorem | Original |
| `Rat.commGroupWithZero._proof_2` | theorem | Original |
| `Rat.commGroupWithZero._proof_4` | theorem | `Concise.Front.cgFour` |
| `Rat.commGroupWithZero._proof_5` | theorem | `Concise.Front.cgFive` |
| `Rat.commRing._proof_1` | theorem | Original |
| `Rat.commRing._proof_10` | theorem | `Concise.Front.crTen` |
| `Rat.commRing._proof_11` | theorem | `Concise.Front.crEleven` |
| `Rat.commRing._proof_12` | theorem | `Concise.Front.crTwelve` |
| `Rat.commRing._proof_13` | theorem | `Concise.Front.crThirteen` |
| `Rat.commRing._proof_14` | theorem | `Concise.Front.crFourteen` |
| `Rat.commRing._proof_2` | theorem | `Concise.Front.crTwo` |
| `Rat.commRing._proof_4` | theorem | `Concise.Front.crFour` |
| `Rat.commRing._proof_5` | theorem | Original |
| `Rat.commRing._proof_6` | theorem | Original |
| `Rat.commRing._proof_8` | theorem | Original |
| `Rat.commRing._proof_9` | theorem | Original |
| `Rat.instField._proof_1` | theorem | `Concise.Front.fieldOne` |
| `Rat.instField._proof_2` | theorem | `Concise.Front.fieldTwo` |
| `Rat.instField._proof_3` | theorem | `Concise.Front.fieldThree` |
| `Rat.instField._proof_4` | theorem | `Concise.Front.fieldFour` |
| `Rat.instIsStrictOrderedRing` | theorem | `Concise.Front.sharpOrder` |
| `Rat.le_antisymm` | theorem | `Concise.Front.antisymm` |
| `Rat.le_trans` | theorem | `Concise.Front.transitive` |
| `Rat.mul_add` | theorem | `Concise.Front.distributeLeft` |
| `Rat.mul_assoc` | theorem | `Concise.Front.timesAssoc` |
| `Rat.mul_inv_cancel` | theorem | `Concise.Front.inverse` |
| `Rat.neg_add_cancel` | theorem | `Concise.Front.negCancel` |
| `Rat.pow_succ` | theorem | `Concise.Front.power` |

## Other shared obligations

| Historical declaration | Kind | Checked body |
|---|---|---|
| `CauSeq.equiv._proof_1` | theorem | `Concise.Front.equivalent` |
| `CauSeq.instAdd._proof_1` | theorem | Original |
| `CauSeq.instNeg._proof_1` | theorem | Original |
| `CauSeq.instSub._proof_1` | theorem | `Concise.Front.difference` |
| `CauSeq.ofEq._proof_1` | theorem | `Concise.Front.pointwise` |
| `Field.div_eq_mul_inv` | theorem | Original |
| `Field.inv_zero` | theorem | Original |
| `Field.mul_inv_cancel` | theorem | Original |
| `Field.nnqsmul_def` | theorem | Original |
| `Field.nnratCast_def` | theorem | Original |
| `Field.qsmul_def` | theorem | Original |
| `Field.ratCast_def` | theorem | Original |
| `Field.toNontrivial` | theorem | Original |
| `Field.toSemifield._proof_1` | theorem | Original |
| `Field.zpow_neg'` | theorem | Original |
| `Field.zpow_succ'` | theorem | Original |
| `Field.zpow_zero'` | theorem | Original |
| `IsAbsoluteValue.abs_isAbsoluteValue` | theorem | `Concise.Front.absolute` |
| `Rat.add._proof_2` | theorem | Original |
| `Rat.add._proof_3` | theorem | Original |
| `Rat.add._proof_4` | theorem | Original |
| `Rat.add_comm` | theorem | `Concise.Front.addCommute` |
| `Rat.add_zero` | theorem | `Concise.Front.plusZero` |
| `Rat.commGroupWithZero._proof_3` | theorem | Original |
| `Rat.commGroupWithZero._proof_6` | theorem | `Concise.Front.nontrivial` |
| `Rat.commRing._proof_3` | theorem | Original |
| `Rat.commRing._proof_7` | theorem | Original |
| `Rat.inv._proof_1` | theorem | `Concise.Front.negative` |
| `Rat.inv._proof_2` | theorem | Original |
| `Rat.inv._proof_3` | theorem | `Concise.Front.positive` |
| `Rat.inv._proof_4` | theorem | Original |
| `Rat.inv_zero` | theorem | Original |
| `Rat.le_refl` | theorem | `Concise.Front.reflexive` |
| `Rat.le_total` | theorem | `Concise.Front.total` |
| `Rat.lt_iff_le_not_ge` | theorem | `Concise.Front.strictOrder` |
| `Rat.maybeNormalize._proof_1` | theorem | Original |
| `Rat.maybeNormalize._proof_2` | theorem | Original |
| `Rat.mul._proof_1` | theorem | Original |
| `Rat.mul._proof_2` | theorem | Original |
| `Rat.mul._proof_3` | theorem | `Concise.Front.productReduced` |
| `Rat.mul._proof_4` | theorem | Original |
| `Rat.mul._proof_5` | theorem | Original |
| `Rat.mul._proof_6` | theorem | Original |
| `Rat.mul_comm` | theorem | `Concise.Front.commute` |
| `Rat.mul_one` | theorem | `Concise.Front.timesUnit` |
| `Rat.mul_zero` | theorem | `Concise.Front.timesZero` |
| `Rat.normalize.den_nz` | theorem | Original |
| `Rat.normalize.dvd_den` | theorem | Original |
| `Rat.normalize.dvd_num` | theorem | `Concise.Front.ratDivides` |
| `Rat.normalize.reduced` | theorem | `Concise.Front.reduced` |
| `Rat.ofInt._proof_1` | theorem | `Concise.Front.oneCoprime` |
| `Rat.one_mul` | theorem | `Concise.Front.unitTimes` |
| `Rat.pow._proof_1` | theorem | `Concise.Front.powerDen` |
| `Rat.pow._proof_2` | theorem | Original |
| `Rat.pow_zero` | theorem | `Concise.Front.powZero` |
| `Rat.sub._proof_1` | theorem | Original |
| `Rat.sub._proof_2` | theorem | Original |
| `Rat.sub_eq_add_neg` | theorem | `Concise.Front.subtract` |
| `Rat.zero_add` | theorem | `Concise.Front.zeroPlus` |
| `Rat.zero_mul` | theorem | `Concise.Front.zeroTimes` |
| `Rat.zpow_zero` | theorem | Original |
| `Semifield.div_eq_mul_inv` | theorem | Original |
| `Semifield.inv_zero` | theorem | Original |
| `Semifield.mul_inv_cancel` | theorem | Original |
| `Semifield.nnqsmul_def` | theorem | Original |
| `Semifield.nnratCast_def` | theorem | Original |
| `Semifield.toNontrivial` | theorem | Original |
| `Semifield.zpow_neg'` | theorem | Original |
| `Semifield.zpow_succ'` | theorem | Original |
| `Semifield.zpow_zero'` | theorem | Original |
| `SubtractionMonoid.toSubNegZeroMonoid._proof_1` | theorem | `Concise.Front.negZero` |
| `instDistribLatticeOfLinearOrder._proof_1` | theorem | Original |
| `instDistribLatticeOfLinearOrder._proof_2` | theorem | Original |
| `instDistribLatticeOfLinearOrder._proof_3` | theorem | Original |
| `instDistribLatticeOfLinearOrder._proof_4` | theorem | Original |
| `le_max_left` | theorem | `Concise.Front.highLeft` |
| `le_max_right` | theorem | `Concise.Front.highRight` |
| `max_le` | theorem | `Concise.Front.highBound` |
| `min_le_left` | theorem | `Concise.Front.lowLeft` |
| `min_le_right` | theorem | `Concise.Front.lowRight` |

## Further checked obligations

| Historical declaration | Kind | Checked body |
|---|---|---|
| `AddMonoidHom.comp._proof_1` | theorem | `Concise.Front.composeZero` |
| `AddMonoidHom.comp._proof_2` | theorem | `Concise.Front.composeAddition` |
| `Algebra.to_smulCommClass` | theorem | `Concise.Front.algebraCommuting` |
| `CauSeq.add_equiv_add` | theorem | `Concise.Front.addEquiv` |
| `CauSeq.instLTAbs._proof_1` | theorem | Original |
| `CauSeq.instMul._proof_1` | theorem | `Concise.Front.productCauchy` |
| `CauSeq.mul_equiv_mul` | theorem | `Concise.Front.productEquiv` |
| `CauSeq.neg_equiv_neg` | theorem | `Concise.Front.negEquiv` |
| `Complex.addGroupWithOne._proof_3` | theorem | `Concise.Front.complexNatCast` |
| `Concise.AffineStabilizerMoment.feature._proof_1` | theorem | Original |
| `Concise.CompactProjectionOptimality.feature._proof_1` | theorem | Original |
| `Concise.CrossPole.alternatingProduct._proof_1` | theorem | Original |
| `Concise.CubicBridge.monomial._proof_1` | theorem | Original |
| `Concise.HermitianCycles.affineLift._proof_1` | theorem | Original |
| `Concise.HyperbolicMetric.affinePoint._proof_1` | theorem | Original |
| `Concise.HyperbolicPositiveCone.tailFeature._proof_1` | theorem | Original |
| `Concise.HyperbolicPositiveCone.tailFeature._proof_2` | theorem | Original |
| `Concise.HyperbolicTopology.Ball._proof_1` | theorem | Original |
| `Concise.NativeFrameKernelMeaning.valuation._proof_1` | theorem | Original |
| `Concise.NativeKernelReturnMeaning.valuation._proof_1` | theorem | Original |
| `Concise.NoncompactPairing.tail._proof_1` | theorem | Original |
| `Concise.ProjectiveArithmetic.Number._proof_1` | theorem | Original |
| `Concise.RadialMoment.radialLift._proof_1` | theorem | Original |
| `Concise.SignedMetricReadout.Ball._proof_1` | theorem | Original |
| `Concise.TrianglePhase.pairPacket._proof_1` | theorem | Original |
| `DivisionMonoid.toDivInvOneMonoid._proof_1` | theorem | `Concise.Front.multiplicativeInverse` |
| `Drk.FPL.CompactCubicSections.monomial._proof_1` | theorem | Original |
| `Drk.FPL.CompactCubicSections.weights._proof_1` | theorem | Original |
| `Drk.FPL.CompactCubicSections.weights._proof_2` | theorem | Original |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_1` | theorem | `Concise.Front.decAProof1` |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_2` | theorem | `Concise.Front.decAProof2` |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_3` | theorem | `Concise.Front.decAProof3` |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_4` | theorem | `Concise.Front.decAProof4` |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_5` | theorem | `Concise.Front.decAProof5` |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_6` | theorem | `Concise.Front.decAProof6` |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_7` | theorem | `Concise.Front.decAProof7` |
| `Drk.Logicality.NativeArithmetic.decodeAProof._proof_8` | theorem | `Concise.Front.decAProof8` |
| `Drk.Logicality.NativeArithmetic.decodeATerm._proof_1` | theorem | `Concise.Front.decATerm1` |
| `Drk.Logicality.NativeArithmetic.decodeATerm._proof_2` | theorem | `Concise.Front.decATerm2` |
| `Drk.Logicality.NativeArithmetic.decodeATerm._proof_3` | theorem | `Concise.Front.decATerm3` |
| `Drk.Logicality.NativeArithmetic.decodeATerm._proof_4` | theorem | `Concise.Front.decATerm4` |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_1` | theorem | `Concise.Front.decNFormula1` |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_2` | theorem | `Concise.Front.decNFormula2` |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_3` | theorem | `Concise.Front.decNFormula3` |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_4` | theorem | `Concise.Front.decNFormula4` |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_5` | theorem | `Concise.Front.decNFormula5` |
| `Drk.Logicality.NativeArithmetic.decodeNFormula._proof_6` | theorem | `Concise.Front.decNFormula6` |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_1` | theorem | `Concise.Front.decNProof1` |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_2` | theorem | `Concise.Front.decNProof2` |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_3` | theorem | `Concise.Front.decNProof3` |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_4` | theorem | `Concise.Front.decNProof4` |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_5` | theorem | `Concise.Front.decNProof5` |
| `Drk.Logicality.NativeArithmetic.decodeNProof._proof_6` | theorem | `Concise.Front.decNProof6` |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_1` | theorem | `Concise.Front.decTraceProof1` |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_2` | theorem | `Concise.Front.decTraceProof2` |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_3` | theorem | `Concise.Front.decTraceProof3` |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_4` | theorem | `Concise.Front.decTraceProof4` |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_5` | theorem | `Concise.Front.decTraceProof5` |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_6` | theorem | `Concise.Front.decTraceProof6` |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_7` | theorem | `Concise.Front.decTraceProof7` |
| `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_8` | theorem | `Concise.Front.decTraceProof8` |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_1` | theorem | `Concise.Front.inferTrace1` |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_2` | theorem | `Concise.Front.inferTrace2` |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_3` | theorem | `Concise.Front.inferTrace3` |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_4` | theorem | `Concise.Front.inferTrace4` |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_5` | theorem | `Concise.Front.inferTrace5` |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_6` | theorem | `Concise.Front.inferTrace6` |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_7` | theorem | `Concise.Front.inferTrace7` |
| `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_8` | theorem | `Concise.Front.inferTrace8` |
| `Equiv.Perm.instPowNat._proof_1` | theorem | `Concise.Front.permLeft` |
| `Equiv.Perm.instPowNat._proof_2` | theorem | `Concise.Front.permRight` |
| `Fin.cons._proof_1` | theorem | Original |
| `Fin.induction.go._proof_1` | theorem | Original |
| `Fin.succRec._proof_1` | theorem | Original |
| `Function.Injective.mulZeroClass._proof_3` | theorem | `Concise.Front.preserveZeroLeft` |
| `Function.Injective.mulZeroClass._proof_4` | theorem | `Concise.Front.preserveZeroRight` |
| `IsCauSeq.const` | theorem | `Concise.Front.constant` |
| `LinearEquiv.conj._proof_1` | theorem | `Concise.Front.compWithIdentity` |
| `LinearEquiv.conj._proof_2` | theorem | `Concise.Front.compWithInverse` |
| `LinearEquiv.conj._proof_3` | theorem | `Concise.Front.compWithIdentityRev` |
| `LinearEquiv.conj._proof_4` | theorem | `Concise.Front.compWithInverseRev` |
| `LinearEquiv.instEquivLike._proof_1` | theorem | `Concise.Front.linearData` |
| `LinearEquiv.left_inv` | theorem | Original |
| `LinearEquiv.right_inv` | theorem | Original |
| `LinearEquiv.symm._proof_1` | theorem | Original |
| `LinearEquiv.symm._proof_2` | theorem | Original |
| `LinearMap.addCommMonoid._proof_3` | theorem | Original |
| `LinearMap.addCommMonoid._proof_4` | theorem | Original |
| `LinearMap.addCommMonoid._proof_5` | theorem | Original |
| `LinearMap.comp._proof_2` | theorem | `Concise.Front.linearComposeAdd` |
| `LinearMap.comp._proof_3` | theorem | `Concise.Front.linearComposeScale` |
| `LinearMap.instAdd._proof_1` | theorem | `Concise.Front.sumMapAdd` |
| `LinearMap.instAdd._proof_2` | theorem | `Concise.Front.sumMapScale` |
| `LinearMap.instSMul._proof_1` | theorem | `Concise.Front.scaleMapAdd` |
| `LinearMap.instSMul._proof_2` | theorem | `Concise.Front.scaleMapScale` |
| `LinearMap.instZero._proof_1` | theorem | `Concise.Front.nullMapAdd` |
| `LinearMap.instZero._proof_2` | theorem | `Concise.Front.nullMapScale` |
| `LinearMap.inverse._proof_1` | theorem | `Concise.Front.inverseMapAdd` |
| `LinearMap.inverse._proof_2` | theorem | `Concise.Front.inverseMapScale` |
| `List.Perm.foldr_eq` | theorem | `Concise.Front.reorderFold` |
| `List.mem_finRange` | theorem | `Concise.Front.allFiniteIndices` |
| `List.nodup_finRange` | theorem | `Concise.Front.noRepeatedIndices` |
| `MulHom.comp._proof_1` | theorem | `Concise.Front.composeProduct` |
| `Nat.cast_nonneg'` | theorem | `Concise.Front.castNonnegative` |
| `Nat.instAddCancelCommMonoid._proof_1` | theorem | `Concise.Front.natCancellation` |
| `Nat.instNeZeroSucc` | theorem | Original |
| `Nat.instNonAssocSemiring._proof_1` | theorem | `Concise.Front.natOneLeft` |
| `Nat.instNonAssocSemiring._proof_2` | theorem | `Concise.Front.natOneRight` |
| `Nat.instNonAssocSemiring._proof_3` | theorem | `Concise.Front.natCastZero` |
| `Nat.instNonAssocSemiring._proof_4` | theorem | `Concise.Front.natCastSucc` |
| `Nat.instNonUnitalSemiring._proof_1` | theorem | `Concise.Front.natSemiAssoc` |
| `Nat.instSemiring._proof_1` | theorem | `Concise.Front.natPowZero` |
| `Nat.instSemiring._proof_2` | theorem | `Concise.Front.natPowSucc` |
| `Nat.mul_assoc` | theorem | `Concise.Front.natMulAssoc` |
| `Nat.right_distrib` | theorem | `Concise.Front.natRightDist` |
| `NonUnitalRingHom.comp._proof_1` | theorem | Original |
| `NonUnitalRingHom.comp._proof_2` | theorem | Original |
| `Nonneg.nsmul._proof_1` | theorem | `Concise.Front.scalarNonnegative` |
| `PiLp.innerProductSpace._proof_1` | theorem | Original |
| `Real.commRing._proof_14` | theorem | `Concise.Front.realZeroCast` |
| `Real.commRing._proof_23` | theorem | Original |
| `Real.equivCauchy._proof_1` | theorem | Original |
| `RingEquiv.instEquivLike._proof_1` | theorem | `Concise.Front.equivalenceData` |
| `RingHom.comp._proof_1` | theorem | `Concise.Front.composeOne` |
| `RingHom.comp._proof_2` | theorem | Original |
| `RingHom.comp._proof_3` | theorem | Original |
| `RingHom.comp._proof_4` | theorem | Original |
| `RingHomInvPair.ids` | theorem | Original |
| `Units.instDivInvMonoid._proof_3` | theorem | Original |
| `Units.instDivInvMonoid._proof_4` | theorem | `Concise.Front.integerUnitZero` |
| `Units.instDivInvMonoid._proof_5` | theorem | `Concise.Front.integerUnitStep` |
| `Units.instDivInvMonoid._proof_6` | theorem | `Concise.Front.integerUnitReverse` |
| `Units.instGroup._proof_1` | theorem | `Concise.Front.cancelUnit` |
| `Units.instMonoid._proof_1` | theorem | `Concise.Front.unitsRight` |
| `Units.instMonoid._proof_2` | theorem | `Concise.Front.unitsLeft` |
| `Units.instMonoid._proof_3` | theorem | `Concise.Front.unitsPowerZero` |
| `Units.instMonoid._proof_5` | theorem | `Concise.Front.unitsPowerSuccessor` |
| `_private.Init.Data.Nat.Bitwise.Basic.0.Nat.bitwise._unary._proof_1` | theorem | `Concise.Front.bitwiseDecrease` |
| `crossProduct._proof_1` | theorem | Original |
| `nsmul_add` | theorem | `Concise.Front.smulSum` |

## Further checked declarations

| Historical declaration | Kind | Checked body |
|---|---|---|
| `CauSeq.Completion.Cauchy` | definition | Original |
| `CauSeq.Completion.Cauchy.ring._proof_28` | theorem | Original |
| `CauSeq.Completion.instIntCastCauchy` | definition | Original |
| `CauSeq.Completion.instNNRatCast` | definition | Original |
| `CauSeq.Completion.instNatCastCauchy` | definition | Original |
| `CauSeq.Completion.instOneCauchy` | definition | Original |
| `CauSeq.Completion.instRatCast` | definition | Original |
| `CauSeq.Completion.instZeroCauchy` | definition | Original |
| `CauSeq.Completion.mk` | definition | Original |
| `CauSeq.Completion.ofRat` | definition | Original |
| `CauSeq.Completion.ofRat_intCast` | theorem | Original |
| `CauSeq.Completion.ofRat_natCast` | theorem | Original |
| `CauSeq.Completion.ofRat_ratCast` | theorem | Original |
| `CauSeq.IsComplete` | inductive | Original |
| `CauSeq.IsComplete.isComplete` | theorem | Original |
| `CauSeq.IsComplete.mk` | constructor | Original |
| `CauSeq.LimZero` | definition | Original |
| `CauSeq.Pos` | definition | Original |
| `CauSeq.addGroup._proof_3` | theorem | Original |
| `CauSeq.addGroup._proof_4` | theorem | Original |
| `CauSeq.addGroupWithOne._proof_5` | theorem | Original |
| `CauSeq.add_limZero` | theorem | `Concise.Front.sumVanishes` |
| `CauSeq.add_pos` | theorem | `Concise.Front.positiveSum` |
| `CauSeq.bounded` | theorem | `Concise.Front.allBound` |
| `CauSeq.bounded'` | theorem | `Concise.Front.allBoundAbove` |
| `CauSeq.cauchy` | theorem | Original |
| `CauSeq.cauchy₃` | theorem | `Concise.Front.noDrift` |
| `CauSeq.coe_add` | theorem | Original |
| `CauSeq.coe_mul` | theorem | Original |
| `CauSeq.coe_neg` | theorem | Original |
| `CauSeq.coe_pow` | theorem | Original |
| `CauSeq.coe_smul` | theorem | Original |
| `CauSeq.coe_sub` | theorem | Original |
| `CauSeq.complete` | theorem | Original |
| `CauSeq.const` | definition | Original |
| `CauSeq.const_add` | theorem | Original |
| `CauSeq.const_apply` | theorem | Original |
| `CauSeq.const_equiv` | theorem | `Concise.Front.constantSame` |
| `CauSeq.const_le` | theorem | `Concise.Front.weakConstant` |
| `CauSeq.const_limZero` | theorem | `Concise.Front.constantZero` |
| `CauSeq.const_lt` | theorem | `Concise.Front.strictConstant` |
| `CauSeq.const_mul` | theorem | Original |
| `CauSeq.const_neg` | theorem | Original |
| `CauSeq.const_pos` | theorem | Original |
| `CauSeq.const_sub` | theorem | Original |
| `CauSeq.equiv` | definition | Original |
| `CauSeq.equiv._proof_2` | theorem | `Concise.Front.sameVanishes` |
| `CauSeq.equiv._proof_3` | theorem | `Concise.Front.reverseVanishes` |
| `CauSeq.equiv._proof_4` | theorem | `Concise.Front.chainVanishes` |
| `CauSeq.instAdd` | definition | Original |
| `CauSeq.instIntCast` | definition | Original |
| `CauSeq.instLEAbs` | definition | Original |
| `CauSeq.instLTAbs` | definition | Original |
| `CauSeq.instMaxAbs.match_1` | definition | Original |
| `CauSeq.instMul` | definition | Original |
| `CauSeq.instNatCast` | definition | Original |
| `CauSeq.instNeg` | definition | Original |
| `CauSeq.instOne` | definition | Original |
| `CauSeq.instPowNat` | definition | Original |
| `CauSeq.instPowNat._proof_1` | theorem | `Concise.Front.scalarPowers` |
| `CauSeq.instPreorderAbs` | definition | Original |
| `CauSeq.instPreorderAbs._proof_1` | theorem | Original |
| `CauSeq.instPreorderAbs._proof_2` | theorem | `Concise.Front.preChain` |
| `CauSeq.instPreorderAbs._proof_3` | theorem | `Concise.Front.preStrict` |
| `CauSeq.instPreorderAbs.match_1` | definition | Original |
| `CauSeq.instPreorderAbs.match_3` | definition | Original |
| `CauSeq.instSMul` | definition | Original |
| `CauSeq.instSMul._proof_1` | theorem | Original |
| `CauSeq.instSub` | definition | Original |
| `CauSeq.instZero` | definition | Original |
| `CauSeq.le_antisymm` | theorem | `Concise.Front.weakAntisymmetric` |
| `CauSeq.le_of_eq_of_le` | theorem | `Concise.Front.weakAfter` |
| `CauSeq.le_of_le_of_eq` | theorem | `Concise.Front.weakBefore` |
| `CauSeq.limZero_congr` | theorem | `Concise.Front.equivalentLimit` |
| `CauSeq.lt_irrefl` | theorem | `Concise.Front.neverStrict` |
| `CauSeq.lt_of_eq_of_lt` | theorem | `Concise.Front.strictAfter` |
| `CauSeq.lt_of_lt_of_eq` | theorem | `Concise.Front.strictBefore` |
| `CauSeq.lt_trans` | theorem | `Concise.Front.strictSequenceChain` |
| `CauSeq.mul_limZero_left` | theorem | `Concise.Front.leftVanishes` |
| `CauSeq.mul_limZero_right` | theorem | `Concise.Front.rightVanishes` |
| `CauSeq.mul_pos` | theorem | `Concise.Front.positiveProduct` |
| `CauSeq.neg_limZero` | theorem | `Concise.Front.minusVanishes` |
| `CauSeq.not_limZero_of_pos` | theorem | `Concise.Front.positivePersists` |
| `CauSeq.ofEq` | definition | Original |
| `CauSeq.pos_add_limZero` | theorem | `Concise.Front.positivePerturbed` |
| `CauSeq.ring._proof_3` | theorem | Original |
| `CauSeq.ring._proof_4` | theorem | Original |
| `CauSeq.sub_apply` | theorem | Original |
| `CauSeq.sub_equiv_sub` | theorem | `Concise.Front.subtractRespect` |
| `CauSeq.zero_limZero` | theorem | `Concise.Front.zeroVanishes` |
| `Field` | inductive | Original |
| `Int.add_assoc` | theorem | `Concise.Front.combine` |
| `Int.add_comm` | theorem | `Concise.Front.intSwapSum` |
| `Int.add_mul` | theorem | `Concise.Front.distR` |
| `Int.ediv_one` | theorem | `Concise.Front.edivUnit` |
| `Int.mul_add` | theorem | `Concise.Front.intDist` |
| `Int.mul_assoc` | theorem | `Concise.Front.intAssoc` |
| `Int.mul_comm` | theorem | `Concise.Front.exchange` |
| `Int.natAbs_mul` | theorem | `Concise.Front.intAbsMul` |
| `Int.natAbs_pow` | theorem | `Concise.Front.intAbsPow` |
| `Int.pow_succ` | theorem | `Concise.Front.intPow` |
| `IsCauSeq` | definition | Original |
| `IsCauSeq.add` | theorem | `Concise.Front.sumCauchy` |
| `IsCauSeq.neg` | theorem | `Concise.Front.negCauchy` |
| `LinearOrder.toLattice` | definition | Original |
| `List.Perm.eq_nil` | theorem | `Concise.Front.permEmpty` |
| `List.Perm.erase` | theorem | `Concise.Front.permGeneralErase` |
| `List.Perm.foldl_eq` | theorem | `Concise.Front.permFold` |
| `List.Perm.insert` | theorem | `Concise.Front.permGeneralInsert` |
| `List.Perm.length_eq` | theorem | `Concise.Front.permLength` |
| `List.Perm.map` | theorem | `Concise.Front.permMap` |
| `List.Perm.mem_iff` | theorem | `Concise.Front.permMem` |
| `List.Perm.nil_eq` | theorem | `Concise.Front.emptyPerm` |
| `List.Perm.nodup_iff` | theorem | `Concise.Front.permUnique` |
| `List.Perm.pairwise_iff` | theorem | `Concise.Front.permPairs` |
| `List.Perm.subset` | theorem | `Concise.Front.permSubset` |
| `List.Perm.union` | theorem | `Concise.Front.permGeneralUnion` |
| `List.Perm.union_left` | theorem | `Concise.Front.permGeneralLeft` |
| `List.Perm.union_right` | theorem | `Concise.Front.permGeneralRight` |
| `Nat.Coprime.pow` | theorem | `Concise.Front.powGcd` |
| `Nat.div_gcd_pos_of_pos_left` | theorem | `Concise.Front.divPosL` |
| `Nat.div_gcd_pos_of_pos_right` | theorem | `Concise.Front.divPosR` |
| `Nat.div_one` | theorem | `Concise.Front.divUnit` |
| `Nat.dvd_gcd` | theorem | `Concise.Front.greatest` |
| `Nat.gcd_comm` | theorem | `Concise.Front.flipGcd` |
| `Nat.gcd_dvd` | theorem | `Concise.Front.euclidDvd` |
| `Nat.gcd_one_right` | theorem | `Concise.Front.unitGcd` |
| `Nat.gcd_succ` | theorem | `Concise.Front.succGcd` |
| `Nat.gcd_zero_left` | theorem | `Concise.Front.zeroGcd` |
| `Nat.succ_ne_zero` | theorem | `Concise.Front.successor` |
| `Rat.add` | definition | Original |
| `Rat.add.aux` | theorem | `Concise.Front.addReduced` |
| `Rat.addCommGroup` | definition | Original |
| `Rat.addCommMonoid` | definition | Original |
| `Rat.addCommSemigroup` | definition | Original |
| `Rat.addGroup` | definition | Original |
| `Rat.addMonoid` | definition | Original |
| `Rat.add_left_comm` | theorem | Original |
| `Rat.add_neg_cancel` | theorem | Original |
| `Rat.add_right_cancel` | theorem | Original |
| `Rat.cast_def` | theorem | Original |
| `Rat.commGroupWithZero` | definition | Original |
| `Rat.commMonoid` | definition | Original |
| `Rat.commRing` | definition | Original |
| `Rat.commSemiring` | definition | Original |
| `Rat.den_intCast` | theorem | Original |
| `Rat.div` | definition | Original |
| `Rat.divInt` | definition | Original |
| `Rat.div_def` | theorem | Original |
| `Rat.instAdd` | definition | Original |
| `Rat.instDistribLattice` | definition | Original |
| `Rat.instDistribSMul` | definition | Original |
| `Rat.instDistribSMul._proof_1` | theorem | Original |
| `Rat.instDistribSMul._proof_2` | theorem | Original |
| `Rat.instDiv` | definition | Original |
| `Rat.instDivisionRing` | definition | Original |
| `Rat.instField` | definition | Original |
| `Rat.instIntCast` | definition | Original |
| `Rat.instInv` | definition | Original |
| `Rat.instLattice` | definition | Original |
| `Rat.instMul` | definition | Original |
| `Rat.instNNRatCast` | definition | Original |
| `Rat.instNatCast` | definition | Original |
| `Rat.instOfNat` | definition | Original |
| `Rat.instPartialOrder` | definition | Original |
| `Rat.instPowInt` | definition | Original |
| `Rat.instPowNat` | definition | Original |
| `Rat.instPreorder` | definition | Original |
| `Rat.instSemilatticeInf` | definition | Original |
| `Rat.instSub` | definition | Original |
| `Rat.instZeroLEOneClass` | theorem | Original |
| `Rat.intCast_neg` | theorem | Original |
| `Rat.intCast_one` | theorem | Original |
| `Rat.inv` | definition | Original |
| `Rat.linearOrder` | definition | Original |
| `Rat.maybeNormalize` | definition | Original |
| `Rat.mkRat_eq_divInt` | theorem | Original |
| `Rat.monoid` | definition | Original |
| `Rat.mul` | definition | Original |
| `Rat.neg_sub` | theorem | Original |
| `Rat.nontrivial` | theorem | Original |
| `Rat.normalize` | definition | Original |
| `Rat.normalize._proof_1` | theorem | Original |
| `Rat.normalize._proof_2` | theorem | Original |
| `Rat.normalize._proof_3` | theorem | Original |
| `Rat.normalize._proof_4` | theorem | Original |
| `Rat.numDenCasesOn.match_1` | definition | Original |
| `Rat.num_intCast` | theorem | Original |
| `Rat.ofInt` | definition | Original |
| `Rat.pow` | definition | Original |
| `Rat.pow_def._proof_2` | theorem | Original |
| `Rat.rawCast` | definition | Original |
| `Rat.semiring` | definition | Original |
| `Rat.smulDivisionRing` | definition | Original |
| `Rat.smul_def` | theorem | Original |
| `Rat.smul_one_eq_cast` | theorem | Original |
| `Rat.sub` | definition | Original |
| `Rat.sub.aux` | theorem | `Concise.Front.subReduced` |
| `Rat.zpow` | definition | Original |
| `Rat.zpow_natCast` | theorem | Original |
| `Semifield` | inductive | Original |
| `sub_nonneg` | theorem | `Concise.Front.subtractNonnegative` |
| `sub_pos` | theorem | `Concise.Front.subtractPositive` |

## Propositions used in the conditional reductions

These expressions are checked against the original types. Their historical proofs are absent from the replay.

- `unaryCompatibility` records `Quot.map._proof_1`
- `binaryCompatibility` records `Quotient.map₂._proof_1`
- `forgetInverse` records `EquivLike.toFunLike._proof_1`
- `parameterConclusion` records `Concise.NativeFiniteSumSemantics.allParameters_self`
- `frameConclusion` records `Concise.NativeFrameKernelMeaning.allParameters_self`
- `returnConclusion` records `Concise.NativeKernelReturnProblemMeaning.allParameters_self`
- `pointConclusion` records `Concise.ProjectiveArithmetic.numberPoint_ne_zero`
- `chartConclusion` records `Concise.ProjectiveInterpretation.ofComplex._proof_1`
- `momentConclusion` records `Concise.AffineStabilizerMoment.affineLift_nonzero`
- `metricConclusion` records `Concise.SignedMetricReadout.affineLift_nonzero`
- `tailConclusion` records `Concise.TrianglePhase.affineTail_lift`
- `zeroLeftLaw` records `Pi.addZeroClass._proof_1`
- `zeroRightLaw` records `Pi.addZeroClass._proof_2`
- `scalarOneLaw` records `Pi.mulAction._proof_2`
- `numeralRule` records `Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_1`
- `functionRule` records `Concise.CrossPole.crossPole_eq_zero_iff._simp_1_1`
- `divisionRule` records `Concise.QuadranceSpread.pointLineSpread_zero_iff._simp_1_1`
- `addAssocLaw` records `Pi.addSemigroup._proof_1`
- `commuteLaw` records `Function.smulCommClass`
- `negativeLaw` records `Pi.subNegMonoid._proof_4`
- `actionLaw` records `Pi.mulAction._proof_1`
- `mapAction` records `LinearMap.instDistribMulAction._proof_1`
- `mapIdentity` records `LinearMap.instDistribMulAction._proof_2`
- `arrowLeft` records `LinearEquiv.arrowCongrAddEquiv._proof_1`
- `arrowRight` records `LinearEquiv.arrowCongrAddEquiv._proof_2`
- `arrowSum` records `LinearEquiv.arrowCongrAddEquiv._proof_3`
- `memLaw` records `Multiset.Mem._proof_1`
- `nodupLaw` records `Multiset.Nodup._proof_1`
- `eraseLaw` records `Multiset.erase._proof_1`
- `unionLaw` records `Multiset.ndunion._proof_1`
- `mapLaw` records `Multiset.map._proof_1`
- `consLaw` records `Multiset.cons._proof_1`
- `completedEquality` records `CauSeq.Completion.mk_eq`
- `completedZero` records `CauSeq.Completion.mk_eq_zero`
- `completedEmbedding` records `CauSeq.Completion.ofRat_injective`
- `completedRing` records `CauSeq.Completion.Cauchy.instNonTrivial`
- `completedDivision` records `CauSeq.Completion.Cauchy.divisionRing._proof_7`
- `completedField` records `CauSeq.Completion.Cauchy.field._proof_6`
- `orderTarget` records `Real.definition._proof_1._@.Mathlib.Data.Real.Basic.1175651576._hygCtx._hyg.8`

## Statements with cleared type dependencies and open proofs (8)

- `Concise.AffineStabilizerMoment.affineLift_nonzero`
- `Concise.NativeFiniteSumSemantics.allParameters_self`
- `Concise.NativeFrameKernelMeaning.allParameters_self`
- `Concise.NativeKernelReturnProblemMeaning.allParameters_self`
- `Concise.ProjectiveArithmetic.numberPoint_ne_zero`
- `Concise.ProjectiveInterpretation.ofComplex._proof_1`
- `Concise.SignedMetricReadout.affineLift_nonzero`
- `Concise.TrianglePhase.affineTail_lift`

## Matrix statements requiring the generic equivalence projection proof (2)

- `Concise.NativeExpansionMeaning.matrixOf.eq_1`
- `Concise.NativeKernelReturnProblemMeaning.matrixOf.eq_1`

## Finite set and multiset dependencies (16)

- `Concise.ConstructiveCompleteness.traceSupported_derivation`
- `Concise.ConstructiveCompleteness.traceSupported_derivation._simp_1_1`
- `Concise.ConstructiveScope.formulaClosed_legacy`
- `Concise.ConstructiveScope.formula_mem_legacy`
- `Concise.ConstructiveScope.formula_mem_legacy._simp_1_11`
- `Concise.ConstructiveScope.formula_mem_legacy._simp_1_8`
- `Concise.ConstructiveScope.formula_mem_legacy._simp_1_9`
- `Concise.ConstructiveScope.recognized_legacy`
- `Concise.ConstructiveScope.termClosed_legacy`
- `Concise.ConstructiveScope.term_mem_legacy`
- `Concise.ConstructiveScope.term_mem_legacy._simp_1_11`
- `Concise.ConstructiveScope.term_mem_legacy._simp_1_7`
- `Concise.ConstructiveScope.term_mem_legacy._simp_1_9`
- `Concise.CubicCertificate.countTerm_closed`
- `Concise.CubicCertificate.formula_closed`
- `Concise.ScopeCompletenessLegacy.supported_iff`

## Unary quotient compatibility (7)

- `Concise.AffineStabilizerMoment.realSign.eq_1`
- `Concise.AffineStabilizerMoment.sign_ne_zero`
- `Concise.AffineStabilizerMoment.sign_ofReal`
- `Concise.BisectorReadouts.sign.eq_1`
- `Concise.HamiltonianNormalization.sign.eq_1`
- `Concise.LogarithmDomain.right.eq_1`
- `Concise.TrianglePhase.zeroProductTriangle.eq_1`

## Binary quotient compatibility (8)

- `Concise.FrameCompletionExtension.auxiliaryFrame.eq_1`
- `Concise.FrameCompletionExtension.auxiliaryFrame.eq_2`
- `Concise.FrameCompletionExtension.auxiliaryFrame.eq_3`
- `Concise.FrameCompletionExtension.auxiliaryFrame.eq_4`
- `Concise.FrameCompletionExtension.auxiliaryFrame.eq_5`
- `Concise.FrameCompletionExtension.auxiliaryFrame.eq_6`
- `Concise.FrameCompletionExtension.auxiliaryFrame_standard`
- `Concise.ProjectiveFrameCalibration.unitPoint.eq_1`

## Both quotient compatibility statements (282)

- `Concise.AffineStabilizerMoment.extend._proof_1`
- `Concise.AffineStabilizerMoment.feature.eq_1`
- `Concise.AffineStabilizerMoment.localForm._proof_1`
- `Concise.ArbitraryHermitianGeometry.exteriorCoordinates._proof_1`
- `Concise.ArbitraryHermitianGeometry.gram._proof_1`
- `Concise.ArbitraryHermitianGeometry.inducedSesq._proof_1`
- `Concise.ArbitraryHermitianGeometry.matrixSesq._proof_1`
- `Concise.ArbitraryHermitianGeometry.poleEquiv._proof_1`
- `Concise.BisectorDescent.scale_factor_pos`
- `Concise.CarriedArithmetic.covectorAction._proof_1`
- `Concise.CarriedArithmetic.covectorAction._proof_2`
- `Concise.CarriedArithmetic.covectorAction._proof_3`
- `Concise.CarriedArithmetic.covectorAction._proof_4`
- `Concise.CarriedArithmetic.covectorAction._proof_5`
- `Concise.CarriedInterpretation.finite_of_number_equivalent`
- `Concise.CarriedInterpretation.originRepresentative._proof_1`
- `Concise.CarriedInterpretation.unitRepresentative._proof_1`
- `Concise.ChartAdmission.origin._proof_1`
- `Concise.ChartAdmission.origin.eq_1`
- `Concise.ChartAdmission.restrictKernel.eq_1`
- `Concise.CommutatorSpread.commutatorSpread._proof_2`
- `Concise.CompactAngularDistance.feature_smul`
- `Concise.CompactProjectionOptimality.feature.eq_1`
- `Concise.CompactProjectionOptimality.feature_ne_zero`
- `Concise.CrossPole.alternatingProduct.eq_1`
- `Concise.CrossPole.alternatingProduct_eq_crossProduct`
- `Concise.CubicBridge.model_monomial`
- `Concise.CubicSolution.complex_identity_of_accepted`
- `Concise.DiagonalPackets.PhaseDomain.eq_1`
- `Concise.DiagonalPackets.cyclicProduct.eq_1`
- `Concise.DiagonalPackets.diagonal_factor_positive`
- `Concise.DiagonalPackets.phaseDomain_iff_entries`
- `Concise.ExteriorGeometry.crossAlternating._proof_1`
- `Concise.ExteriorGeometry.crossEquiv._proof_1`
- `Concise.ExteriorGeometry.crossLift._proof_1`
- `Concise.ExteriorGeometry.exteriorForm._proof_1`
- `Concise.ExteriorGeometry.vector_expansion`
- `Concise.FieldIncidenceSolution.division_finite_iff_of_accepted`
- `Concise.FieldIncidenceSolution.division_of_accepted`
- `Concise.FieldIncidenceSolution.division_origin_zero_of_accepted`
- `Concise.FieldIncidenceSolution.reciprocal_finite_iff_of_accepted`
- `Concise.FieldIncidenceSolution.reciprocal_of_accepted`
- `Concise.FieldIncidenceSolution.reciprocal_zero_infinity_of_accepted`
- `Concise.FourFamilySelection.ChartDomain.eq_1`
- `Concise.FrameCompletion.meet_axis_left`
- `Concise.FrameCompletion.meet_axis_right`
- `Concise.FrameCompletion.numberLine.eq_1`
- `Concise.FrameCompletion.power_returns_to_axis`
- `Concise.FrameCompletionExtension.add_auxiliary_independent`
- `Concise.FrameCompletionExtension.auxiliaryFrame_general_position`
- `Concise.FrameCompletionExtension.auxiliary_construction_independent`
- `Concise.FrameCompletionExtension.auxiliary_meet_axis_left`
- `Concise.FrameCompletionExtension.auxiliary_meet_axis_right`
- `Concise.FrameCompletionExtension.auxiliary_power_returns_to_axis`
- `Concise.FrameCompletionExtension.mul_auxiliary_independent`
- `Concise.FrameCompletionExtension.neg_auxiliary_independent`
- `Concise.FrameCompletionExtension.numberLine_incident_iff`
- `Concise.FrameCompletionExtension.power_auxiliary_independent`
- `Concise.FrameCompletionExtension.sub_auxiliary_independent`
- `Concise.GenericTraceProjectors.SpecialUnitaryCondition._proof_1`
- `Concise.GenericTraceProjectors.projector._proof_1`
- `Concise.GenericTraceProjectors.rankOne._proof_1`
- `Concise.GramTriangle.normalized_gram_identity._simp_1_2`
- `Concise.HamiltonianNormalization.sign_sq`
- `Concise.HyperbolicBallEstimate.affine_energy_le_one`
- `Concise.HyperbolicBallEstimate.coordinateGap.eq_1`
- `Concise.HyperbolicBallEstimate.coordinateGap_nonneg`
- `Concise.HyperbolicMetric.affinePoint._proof_2`
- `Concise.HyperbolicPositiveCone.Positive.eq_1`
- `Concise.HyperbolicPositiveCone.diagonal_eq_energy._simp_1_3`
- `Concise.HyperbolicPositiveCone.energy.eq_1`
- `Concise.HyperbolicPositiveCone.positive_affineLift_iff`
- `Concise.HyperbolicPositiveCone.positive_time_ne_zero`
- `Concise.HyperbolicPositiveCone.tailEnergy.eq_1`
- `Concise.HyperbolicPositiveCone.tailEnergy_nonneg`
- `Concise.HyperbolicPositiveCone.tailFeature.eq_1`
- `Concise.HyperbolicTopology.ballProjection._proof_1`
- `Concise.HyperbolicTopology.vectorProjection._proof_1`
- `Concise.HyperbolicTriangle.energy_smul`
- `Concise.HyperbolicTriangle.energy_zero`
- `Concise.HyperbolicTriangle.positive_nonzero`
- `Concise.HyperbolicTriangle.positive_smul`
- `Concise.IncidenceCoordinates.addition_certified`
- `Concise.IncidenceCoordinates.addition_of_accepted`
- `Concise.IncidenceCoordinates.addition_of_formula`
- `Concise.IncidenceCoordinates.construction_meaning`
- `Concise.IncidenceCoordinates.cross_meaning`
- `Concise.IncidenceCoordinates.frame_meaning`
- `Concise.IncidenceCoordinates.multiplication_certified`
- `Concise.IncidenceCoordinates.multiplication_of_accepted`
- `Concise.IncidenceCoordinates.multiplication_of_formula`
- `Concise.IncidenceCoordinates.value.eq_1`
- `Concise.IncidenceCoordinates.value_add`
- `Concise.IncidenceCoordinates.value_mul`
- `Concise.IncidenceCoordinates.value_of_balanced`
- `Concise.IncidenceCoordinates.value_one`
- `Concise.IncidenceCoordinates.value_sub`
- `Concise.IncidenceCoordinates.value_x`
- `Concise.IncidenceCoordinates.value_y`
- `Concise.IncidenceCoordinates.value_zero`
- `Concise.IncidenceCoordinates.vectorValue.eq_1`
- `Concise.IncidenceCoordinates.vector_of_balanced`
- `Concise.IncidenceNegSubCoordinates.negation_certified`
- `Concise.IncidenceNegSubCoordinates.negation_of_accepted`
- `Concise.IncidenceNegSubCoordinates.negation_of_formula`
- `Concise.IncidenceNegSubCoordinates.subtraction_certified`
- `Concise.IncidenceNegSubCoordinates.subtraction_of_accepted`
- `Concise.IncidenceNegSubCoordinates.subtraction_of_formula`
- `Concise.IncidenceReciprocalCoordinates.division_certified`
- `Concise.IncidenceReciprocalCoordinates.division_finite_iff_of_formula`
- `Concise.IncidenceReciprocalCoordinates.division_of_accepted`
- `Concise.IncidenceReciprocalCoordinates.division_of_formula`
- `Concise.IncidenceReciprocalCoordinates.division_origin_zero_of_formula`
- `Concise.IncidenceReciprocalCoordinates.reciprocal_certified`
- `Concise.IncidenceReciprocalCoordinates.reciprocal_finite_iff_of_formula`
- `Concise.IncidenceReciprocalCoordinates.reciprocal_of_accepted`
- `Concise.IncidenceReciprocalCoordinates.reciprocal_of_formula`
- `Concise.IncidenceReciprocalCoordinates.reciprocal_zero_infinity_of_formula`
- `Concise.IncidenceSolution.addition_of_accepted`
- `Concise.IncidenceSolution.multiplication_of_accepted`
- `Concise.IncidenceValidity.addition_of_accepted`
- `Concise.IncidenceValidity.addition_of_formula`
- `Concise.IncidenceValidity.division_of_accepted`
- `Concise.IncidenceValidity.division_of_formula`
- `Concise.IncidenceValidity.division_valid_iff_of_formula`
- `Concise.IncidenceValidity.multiplication_of_accepted`
- `Concise.IncidenceValidity.multiplication_of_formula`
- `Concise.IncidenceValidity.negation_of_accepted`
- `Concise.IncidenceValidity.negation_of_formula`
- `Concise.IncidenceValidity.reciprocal_of_accepted`
- `Concise.IncidenceValidity.reciprocal_of_formula`
- `Concise.IncidenceValidity.subtraction_of_accepted`
- `Concise.IncidenceValidity.subtraction_of_formula`
- `Concise.IncidenceValidity.valid_iff_nonzero`
- `Concise.IncidenceValidity.valid_of_nonzero`
- `Concise.KernelFromCore.complexInterpretation._proof_1`
- `Concise.KernelFromCore.complexInterpretation._proof_2`
- `Concise.KernelFromCore.complexInterpretation._proof_3`
- `Concise.KernelFromCore.complexInterpretation._proof_4`
- `Concise.KernelFromCore.complexInterpretation._proof_5`
- `Concise.KernelFromCore.complexInterpretation._proof_6`
- `Concise.KernelFromCore.complexInterpretation._proof_7`
- `Concise.KernelFromCore.complexInterpretation._proof_8`
- `Concise.KernelFromCore.complexInterpretation.eq_1`
- `Concise.KernelFromCore.complex_power`
- `Concise.KernelFromCore.complex_repeatAdd`
- `Concise.KernelFromCore.cube_as_table`
- `Concise.PowerCertificateSemantics.eval_mulRecipe`
- `Concise.PowerCertificateSemantics.power_data`
- `Concise.PowerCertificateSemantics.power_of_formula`
- `Concise.PowerCertificateSemantics.power_valid_of_formula`
- `Concise.PowerCertificateSemantics.unit_of_formula`
- `Concise.PowerCertificateSemantics.valid_mulRecipe`
- `Concise.ProductSolution.denominator_factorization`
- `Concise.ProductSolution.numerator_factorization`
- `Concise.ProjectionCoefficientSemantics.scalar_reductions_of_formula`
- `Concise.ProjectiveArithmetic.Construction.Valid.eq_1`
- `Concise.ProjectiveArithmetic.Construction.Valid.eq_2`
- `Concise.ProjectiveArithmetic.Construction.Valid.eq_3`
- `Concise.ProjectiveArithmetic.Construction.Valid.eq_def`
- `Concise.ProjectiveArithmetic.Construction.eval._proof_1`
- `Concise.ProjectiveArithmetic.Construction.eval.eq_1`
- `Concise.ProjectiveArithmetic.Construction.eval.eq_2`
- `Concise.ProjectiveArithmetic.Construction.eval.eq_3`
- `Concise.ProjectiveArithmetic.Construction.eval.eq_def`
- `Concise.ProjectiveArithmetic.Construction.eval_equivalent`
- `Concise.ProjectiveArithmetic.Construction.valid_equivalent`
- `Concise.ProjectiveArithmetic.Construction.valid_nonzero`
- `Concise.ProjectiveArithmetic.Incident.eq_1`
- `Concise.ProjectiveArithmetic.add_associative`
- `Concise.ProjectiveArithmetic.add_commutative`
- `Concise.ProjectiveArithmetic.add_coordinates`
- `Concise.ProjectiveArithmetic.add_finite`
- `Concise.ProjectiveArithmetic.add_valid`
- `Concise.ProjectiveArithmetic.arithmetic_valid`
- `Concise.ProjectiveArithmetic.equivalent_cross`
- `Concise.ProjectiveArithmetic.equivalent_nonzero`
- `Concise.ProjectiveArithmetic.equivalent_refl`
- `Concise.ProjectiveArithmetic.equivalent_symm`
- `Concise.ProjectiveArithmetic.equivalent_trans`
- `Concise.ProjectiveArithmetic.finite_of_equivalent`
- `Concise.ProjectiveArithmetic.frame_equivalent`
- `Concise.ProjectiveArithmetic.frame_general_position`
- `Concise.ProjectiveArithmetic.frame_units`
- `Concise.ProjectiveArithmetic.incident_equivalent`
- `Concise.ProjectiveArithmetic.join_incident_left`
- `Concise.ProjectiveArithmetic.join_incident_right`
- `Concise.ProjectiveArithmetic.join_unique`
- `Concise.ProjectiveArithmetic.meet_incident_left`
- `Concise.ProjectiveArithmetic.meet_incident_right`
- `Concise.ProjectiveArithmetic.meet_unique`
- `Concise.ProjectiveArithmetic.mul_associative`
- `Concise.ProjectiveArithmetic.mul_commutative`
- `Concise.ProjectiveArithmetic.mul_coordinates`
- `Concise.ProjectiveArithmetic.mul_distributive`
- `Concise.ProjectiveArithmetic.mul_finite`
- `Concise.ProjectiveArithmetic.mul_valid`
- `Concise.ProjectiveArithmetic.neg_coordinates`
- `Concise.ProjectiveArithmetic.neg_finite`
- `Concise.ProjectiveArithmetic.neg_involutive`
- `Concise.ProjectiveArithmetic.neg_valid`
- `Concise.ProjectiveArithmetic.power.eq_1`
- `Concise.ProjectiveArithmetic.power.eq_2`
- `Concise.ProjectiveArithmetic.power.eq_def`
- `Concise.ProjectiveArithmetic.raise_coordinates`
- `Concise.ProjectiveArithmetic.sub_coordinates`
- `Concise.ProjectiveArithmetic.sub_eq_add_neg`
- `Concise.ProjectiveArithmetic.sub_finite`
- `Concise.ProjectiveArithmetic.sub_valid`
- `Concise.ProjectiveArithmetic.unit._proof_1`
- `Concise.ProjectiveArithmetic.unit.eq_1`
- `Concise.ProjectiveFrameCalibration.Calibrated._proof_1`
- `Concise.ProjectiveFrameCalibration.add_independent`
- `Concise.ProjectiveFrameCalibration.calibrated_iff_of_equivalent`
- `Concise.ProjectiveFrameCalibration.construction_independent`
- `Concise.ProjectiveFrameCalibration.meet_axis_left`
- `Concise.ProjectiveFrameCalibration.meet_axis_right`
- `Concise.ProjectiveFrameCalibration.mul_independent`
- `Concise.ProjectiveFrameCalibration.neg_independent`
- `Concise.ProjectiveFrameCalibration.power_independent`
- `Concise.ProjectiveFrameCalibration.power_returns_to_axis`
- `Concise.ProjectiveFrameCalibration.sub_independent`
- `Concise.ProjectiveFrameCalibration.transverse_coordinates`
- `Concise.ProjectiveInterpretation.add_assoc`
- `Concise.ProjectiveInterpretation.add_classOf`
- `Concise.ProjectiveInterpretation.add_comm`
- `Concise.ProjectiveInterpretation.add_respects`
- `Concise.ProjectiveInterpretation.add_zero`
- `Concise.ProjectiveInterpretation.certified_product`
- `Concise.ProjectiveInterpretation.classOf_eq_iff`
- `Concise.ProjectiveInterpretation.complex_certified_product`
- `Concise.ProjectiveInterpretation.complex_denominator_factorization`
- `Concise.ProjectiveInterpretation.complex_numerator_factorization`
- `Concise.ProjectiveInterpretation.complex_product_of_formula`
- `Concise.ProjectiveInterpretation.denominator_factorization`
- `Concise.ProjectiveInterpretation.denominator_product`
- `Concise.ProjectiveInterpretation.mul_add`
- `Concise.ProjectiveInterpretation.mul_assoc`
- `Concise.ProjectiveInterpretation.mul_classOf`
- `Concise.ProjectiveInterpretation.mul_comm`
- `Concise.ProjectiveInterpretation.mul_ne_zero`
- `Concise.ProjectiveInterpretation.mul_one`
- `Concise.ProjectiveInterpretation.mul_respects`
- `Concise.ProjectiveInterpretation.mul_zero`
- `Concise.ProjectiveInterpretation.numerator_factorization`
- `Concise.ProjectiveInterpretation.numerator_product`
- `Concise.ProjectiveInterpretation.ofComplex.eq_1`
- `Concise.ProjectiveInterpretation.ofComplex_ne_zero`
- `Concise.ProjectiveInterpretation.originRepresentative._proof_1`
- `Concise.ProjectiveInterpretation.originRepresentative.eq_1`
- `Concise.ProjectiveInterpretation.product_of_formula`
- `Concise.ProjectiveInterpretation.projectiveSetoid._proof_1`
- `Concise.ProjectiveInterpretation.zero.eq_1`
- `Concise.ProjectiveReciprocal.division_coordinates`
- `Concise.ProjectiveReciprocal.division_valid`
- `Concise.ProjectiveReciprocal.negativeDiagonal_coordinates`
- `Concise.ProjectiveReciprocal.reciprocalOrdinate_coordinates`
- `Concise.ProjectiveReciprocal.reciprocalPivot_coordinates`
- `Concise.ProjectiveReciprocal.reciprocal_coordinates`
- `Concise.ProjectiveReciprocal.reciprocal_representatives_valid`
- `Concise.ProjectiveReciprocal.reciprocal_valid`
- `Concise.ProjectiveReciprocal.reciprocal_zero_infinity`
- `Concise.ProjectorCertificateSemantics.factor_of_formula`
- `Concise.ProjectorCovariance.coadjoint_lift_independent`
- `Concise.ProjectorCovariance.conj_one`
- `Concise.ProjectorCovariance.conjugation_lift_independent`
- `Concise.ProjectorCovariance.rayAction._proof_1`
- `Concise.ProjectorCovariance.rayCentered._proof_1`
- `Concise.ProjectorCovariance.rayMoment._proof_1`
- `Concise.ProjectorCovariance.scaledLift._proof_1`
- `Concise.ProjectorCovariance.scaledLift._proof_2`
- `Concise.ProjectorCovariance.scaledLift_apply`
- `Concise.ProjectorCovariance.scaledLift_symm_apply`
- `Concise.RadialMoment.origin._proof_1`
- `Concise.RadialMoment.origin.eq_1`
- `Concise.RadialMoment.radialLift.eq_1`
- `Concise.SignedIncidenceSolution.addition_of_accepted`
- `Concise.SignedIncidenceSolution.multiplication_of_accepted`
- `Concise.SignedIncidenceSolution.negation_of_accepted`
- `Concise.SignedIncidenceSolution.subtraction_of_accepted`
- `Concise.SignedMetricReadout.noncompactDistance._proof_1`
- `Concise.TrianglePhase.omega_normSq._simp_1_1`

## Joint equivalences

The list below links the historical conjunction to asymmetric compact readings, the four nonvanishing tests, the sign theorem and a relational test. The conjunction is assembled in the same order as the comparison table. Those equivalences require quotient soundness at universe 1 only. The table lists the earlier individual proofs, which have different dependencies.

[Conjunction and proofs](Joint.lean) · [Cubic computation](Gate.lean)

## Conditional kernel replay

The comparison checks each historical statement and records the axioms reached by its proof. A separate kernel run takes these same principles as explicit proof arguments.

| Historical theorem | Body | Type dependencies | Proof dependencies |
|---|---|---|---|
| `Concise.AffineStabilizerMoment.affineLift_nonzero` | Concise.Front.Lifted.nonzeroMoment | None | propext |
| `Concise.AffineStabilizerMoment.realSign.eq_1` | Original | Quot.sound | Quot.sound |
| `Concise.AffineStabilizerMoment.sign_ne_zero` | Concise.Front.Lifted.sign | Quot.sound | Quot.sound, propext |
| `Concise.AffineStabilizerMoment.sign_ofReal` | Concise.Front.Lifted.atReal | Quot.sound | Quot.sound |
| `Concise.BisectorReadouts.sign.eq_1` | Original | Quot.sound | Quot.sound |
| `Concise.CrossPole.alternatingProduct.eq_1` | Original | Quot.sound | Quot.sound |
| `Concise.DiagonalPackets.PhaseDomain.eq_1` | Original | Quot.sound | Quot.sound |
| `Concise.DiagonalPackets.cyclicProduct.eq_1` | Original | Quot.sound | Quot.sound |
| `Concise.DiagonalPackets.phaseDomain_iff_entries` | Concise.Front.Lifted.phase | Quot.sound | Quot.sound |
| `Concise.FrameCompletionExtension.auxiliaryFrame.eq_1` | Original | Quot.sound | Quot.sound |
| `Concise.FrameCompletionExtension.auxiliaryFrame.eq_2` | Original | Quot.sound | Quot.sound |
| `Concise.FrameCompletionExtension.auxiliaryFrame.eq_3` | Original | Quot.sound | Quot.sound |
| `Concise.FrameCompletionExtension.auxiliaryFrame.eq_4` | Original | Quot.sound | Quot.sound |
| `Concise.FrameCompletionExtension.auxiliaryFrame.eq_5` | Original | Quot.sound | Quot.sound |
| `Concise.FrameCompletionExtension.auxiliaryFrame.eq_6` | Original | Quot.sound | Quot.sound |
| `Concise.FrameCompletionExtension.auxiliaryFrame_standard` | Concise.Front.Lifted.standard | Quot.sound | Quot.sound |
| `Concise.HamiltonianNormalization.sign.eq_1` | Original | Quot.sound | Quot.sound |
| `Concise.KernelFromCore.complexInterpretation._proof_8` | Concise.Front.Lifted.distribute | Quot.sound | Quot.sound |
| `Concise.LogarithmDomain.right.eq_1` | Original | Quot.sound | Quot.sound |
| `Concise.NativeExpansionMeaning.matrixOf.eq_1` | Original | Quot.sound | Quot.sound |
| `Concise.NativeFiniteSumSemantics.allParameters_self` | Concise.Front.Lifted.parameters | None | Quot.sound |
| `Concise.NativeFrameKernelMeaning.allParameters_self` | Concise.Front.Lifted.frameParameters | None | Quot.sound |
| `Concise.NativeKernelReturnProblemMeaning.allParameters_self` | Concise.Front.Lifted.returnParameters | None | Quot.sound |
| `Concise.NativeKernelReturnProblemMeaning.matrixOf.eq_1` | Original | Quot.sound | Quot.sound |
| `Concise.ProductSolution.denominator_factorization` | Concise.Front.Lifted.denominator | Quot.sound | Quot.sound |
| `Concise.ProductSolution.numerator_factorization` | Concise.Front.Lifted.numerator | Quot.sound | Quot.sound |
| `Concise.ProjectionCoefficientSemantics.scalar_reductions_of_formula` | Concise.Front.Lifted.recoverReductions | Quot.sound | Quot.sound |
| `Concise.ProjectiveArithmetic.numberPoint_ne_zero` | Concise.Front.Lifted.nonzeroPoint | None | propext |
| `Concise.ProjectiveFrameCalibration.unitPoint.eq_1` | Original | Quot.sound | Quot.sound |
| `Concise.ProjectiveInterpretation.ofComplex._proof_1` | Concise.Front.Lifted.nonzeroChart | None | propext |
| `Concise.ProjectorCertificateSemantics.factor_of_formula` | Concise.Front.Lifted.factor | Quot.sound | Quot.sound |
| `Concise.RadialMoment.radialLift.eq_1` | Original | Quot.sound | Quot.sound |
| `Concise.SignedMetricReadout.affineLift_nonzero` | Concise.Front.Lifted.nonzeroMetric | None | propext |
| `Concise.TrianglePhase.affineTail_lift` | Concise.Front.Lifted.tail | None | Quot.sound |
| `Concise.TrianglePhase.zeroProductTriangle.eq_1` | Original | Quot.sound | Quot.sound |

