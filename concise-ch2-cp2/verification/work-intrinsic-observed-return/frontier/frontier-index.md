# Cauchy and rational support inventory

All declarations below keep the historical names and types. The combined Lean input and [kernel report](frontier-audit.json) retain the precise signatures and proof map. A supporting theorem already counted in an earlier package is not a new historical recovery.

## Twelve earlier exposed obligations

- `Rat.add._proof_2` checked
- `Rat.add._proof_4` checked
- `Rat.commGroupWithZero._proof_6` checked
- `Rat.le_antisymm` open
- `Rat.le_refl` checked
- `Rat.le_total` checked
- `Rat.le_trans` open
- `Rat.lt_iff_le_not_ge` checked
- `Rat.mul._proof_3` checked
- `Rat.pow._proof_2` checked
- `Rat.sub._proof_1` checked
- `Rat.sub._proof_2` checked

## Checked shared obligations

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

## Additional checked obligations

| Historical declaration | Kind | Checked body |
|---|---|---|
| `CauSeq.instLTAbs._proof_1` | theorem | Original |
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
| `Drk.FPL.CompactCubicSections.monomial._proof_1` | theorem | Original |
| `Drk.FPL.CompactCubicSections.weights._proof_1` | theorem | Original |
| `Drk.FPL.CompactCubicSections.weights._proof_2` | theorem | Original |
| `Fin.cons._proof_1` | theorem | Original |
| `Fin.induction.go._proof_1` | theorem | Original |
| `Fin.succRec._proof_1` | theorem | Original |
| `Nat.instNeZeroSucc` | theorem | Original |
| `PiLp.innerProductSpace._proof_1` | theorem | Original |
| `crossProduct._proof_1` | theorem | Original |

## Additional support checked

| Historical declaration | Kind | Checked body |
|---|---|---|
| `CauSeq.Completion.Cauchy` | definition | Original |
| `CauSeq.Completion.Cauchy.ring._proof_28` | theorem | Original |
| `CauSeq.Completion.mk` | definition | Original |
| `CauSeq.LimZero` | definition | Original |
| `CauSeq.Pos` | definition | Original |
| `CauSeq.addGroup._proof_3` | theorem | Original |
| `CauSeq.cauchy` | theorem | Original |
| `CauSeq.coe_add` | theorem | Original |
| `CauSeq.coe_neg` | theorem | Original |
| `CauSeq.coe_sub` | theorem | Original |
| `CauSeq.equiv` | definition | Original |
| `CauSeq.instAdd` | definition | Original |
| `CauSeq.instLEAbs` | definition | Original |
| `CauSeq.instLTAbs` | definition | Original |
| `CauSeq.instMaxAbs.match_1` | definition | Original |
| `CauSeq.instNeg` | definition | Original |
| `CauSeq.instPreorderAbs._proof_1` | theorem | Original |
| `CauSeq.instPreorderAbs.match_1` | definition | Original |
| `CauSeq.instPreorderAbs.match_3` | definition | Original |
| `CauSeq.instSMul._proof_1` | theorem | Original |
| `CauSeq.instSub` | definition | Original |
| `CauSeq.ofEq` | definition | Original |
| `CauSeq.sub_apply` | theorem | Original |
| `Field` | inductive | Original |
| `Int.add_comm` | theorem | `Concise.Front.intSwapSum` |
| `Int.ediv_one` | theorem | `Concise.Front.edivUnit` |
| `Int.mul_comm` | theorem | `Concise.Front.exchange` |
| `Int.natAbs_mul` | theorem | `Concise.Front.intAbsMul` |
| `Int.natAbs_pow` | theorem | `Concise.Front.intAbsPow` |
| `IsCauSeq` | definition | Original |
| `IsCauSeq.add` | theorem | `Concise.Front.sumCauchy` |
| `IsCauSeq.neg` | theorem | `Concise.Front.negCauchy` |
| `LinearOrder.toLattice` | definition | Original |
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
| `Rat.cast_def` | theorem | Original |
| `Rat.den_intCast` | theorem | Original |
| `Rat.div` | definition | Original |
| `Rat.divInt` | definition | Original |
| `Rat.div_def` | theorem | Original |
| `Rat.instAdd` | definition | Original |
| `Rat.instDistribSMul` | definition | Original |
| `Rat.instDistribSMul._proof_1` | theorem | Original |
| `Rat.instDistribSMul._proof_2` | theorem | Original |
| `Rat.instDiv` | definition | Original |
| `Rat.instIntCast` | definition | Original |
| `Rat.instInv` | definition | Original |
| `Rat.instMul` | definition | Original |
| `Rat.instNNRatCast` | definition | Original |
| `Rat.instNatCast` | definition | Original |
| `Rat.instOfNat` | definition | Original |
| `Rat.instPowInt` | definition | Original |
| `Rat.instPowNat` | definition | Original |
| `Rat.instSub` | definition | Original |
| `Rat.instZeroLEOneClass` | theorem | Original |
| `Rat.intCast_neg` | theorem | Original |
| `Rat.intCast_one` | theorem | Original |
| `Rat.inv` | definition | Original |
| `Rat.maybeNormalize` | definition | Original |
| `Rat.mkRat_eq_divInt` | theorem | Original |
| `Rat.mul` | definition | Original |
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
| `Rat.smulDivisionRing` | definition | Original |
| `Rat.smul_def` | theorem | Original |
| `Rat.smul_one_eq_cast` | theorem | Original |
| `Rat.sub` | definition | Original |
| `Rat.sub.aux` | theorem | `Concise.Front.subReduced` |
| `Rat.zpow` | definition | Original |
| `Rat.zpow_natCast` | theorem | Original |
| `Semifield` | inductive | Original |

## Remaining common rational obligations

These names occur in every one of the 370 Cauchy cases. Their proof dependencies can overlap. The report gives the complete residual list for each of the 386 candidates.

- `Rat.addCommGroup._proof_1`
- `Rat.addCommGroup._proof_2`
- `Rat.addCommGroup._proof_3`
- `Rat.add_assoc`
- `Rat.add_mul`
- `Rat.commGroupWithZero._proof_1`
- `Rat.commGroupWithZero._proof_2`
- `Rat.commGroupWithZero._proof_4`
- `Rat.commGroupWithZero._proof_5`
- `Rat.commRing._proof_1`
- `Rat.commRing._proof_10`
- `Rat.commRing._proof_11`
- `Rat.commRing._proof_12`
- `Rat.commRing._proof_13`
- `Rat.commRing._proof_14`
- `Rat.commRing._proof_2`
- `Rat.commRing._proof_4`
- `Rat.commRing._proof_5`
- `Rat.commRing._proof_6`
- `Rat.commRing._proof_8`
- `Rat.commRing._proof_9`
- `Rat.instField._proof_1`
- `Rat.instField._proof_2`
- `Rat.instField._proof_3`
- `Rat.instField._proof_4`
- `Rat.instIsStrictOrderedRing`
- `Rat.le_antisymm`
- `Rat.le_trans`
- `Rat.mul_add`
- `Rat.mul_assoc`
- `Rat.mul_inv_cancel`
- `Rat.neg_add_cancel`
- `Rat.pow_succ`

## Next statements whose type dependencies clear the graph test

After applying the checked repairs, no axiom remains reachable from the types of the following obligations. Their proof bodies still have dependencies. This is a graph calculation and supplies no proofs.

- `Rat.addCommGroup._proof_1`
- `Rat.addCommGroup._proof_2`
- `Rat.addCommGroup._proof_3`
- `Rat.add_assoc`
- `Rat.add_mul`
- `Rat.instField._proof_3`
- `Rat.le_antisymm`
- `Rat.le_trans`
- `Rat.mul_add`
- `Rat.mul_assoc`
- `Rat.mul_inv_cancel`
- `Rat.neg_add_cancel`
- `Rat.pow_succ`
