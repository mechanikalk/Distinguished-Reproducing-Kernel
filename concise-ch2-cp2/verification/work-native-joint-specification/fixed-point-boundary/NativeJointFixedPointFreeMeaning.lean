import NativeJointFixedPointFreeQuotient
import NativeJointActualOperatorNonfield

/-! The actual complex phase-one companion is fixed-point-free by its existing
orthogonality identity and positivity of the two-coordinate Hermitian norm.
This concerns the positive tangent point-pair form, not anisotropy of the
indefinite three-coordinate CH² homogeneous form. Complex/real arithmetic and
the existing companion comparison remain; this does not make the same property
a closed native datum theorem or remove its geometric foundations. -/
noncomputable section
namespace Concise.NativeJointFixedPointFreeMeaning
open NativeJointActualOperatorNonfield NativeJointFixedPointFreeCore

/-- The existing companion orthogonality convention: conjugate-linear in x. -/
def pairing (x y : ActualPoint) : ℂ :=
  star x.1.down * y.1.down + star x.2.down * y.2.down

theorem companion_orthogonal (x : ActualPoint) : pairing x (actualTurn.act x) = 0 := by
  have h := Drk.FPL.CarriedAnchorFrame.companion_orthogonal (1 : ℂ) ![x.1.down, x.2.down]
  simpa only [pairing, actualTurn, NativeJointOperatorScalarsMeaning.canonicalQuarterTurn,
    NativeJointOperatorScalarsMeaning.actualQuarterTurn, NativeJointQuarterTurnMeaning.QuarterTurn,
    NativeJointSentenceMeaning.complexOps, Drk.FPL.CarriedAnchorFrame.companion,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul] using h

theorem pairing_anisotropic (x : ActualPoint) (h : pairing x x = 0) : x = actualGroup.zero := by
  have hc : ((Complex.normSq x.1.down + Complex.normSq x.2.down : ℝ) : ℂ) = 0 := by
    simpa only [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, ← Complex.star_def, pairing] using h
  have hr : Complex.normSq x.1.down + Complex.normSq x.2.down = 0 := by
    simpa only [Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re hc
  have h0 : Complex.normSq x.1.down = 0 :=
    le_antisymm (by linarith [Complex.normSq_nonneg x.2.down]) (Complex.normSq_nonneg x.1.down)
  have h1 : Complex.normSq x.2.down = 0 :=
    le_antisymm (by linarith [Complex.normSq_nonneg x.1.down]) (Complex.normSq_nonneg x.2.down)
  apply Prod.ext <;> apply ULift.ext
  · exact Complex.normSq_eq_zero.mp h0
  · exact Complex.normSq_eq_zero.mp h1

theorem actual_fixedPointFree : FixedPointFree actualGroup actualTurn :=
  fixedPointFree_of_orthogonal_anisotropic actualGroup actualTurn pairing 0
    companion_orthogonal pairing_anisotropic

theorem actual_no_two_torsion {x : ActualPoint}
    (h : actualGroup.add x x = actualGroup.zero) : x = actualGroup.zero :=
  no_two_torsion actualGroup actualTurn actual_fixedPointFree h

/-- Independent from the earlier lattice proof: the geometric positivity
bridge supplies the explicit premise of the Init-only algebraic implication. -/
theorem geometric_generated_two_ne_zero :
    ¬ NativeJointOperatorScalarsCore.ScalarWord.Equivalent actualGroup actualTurn twoWord .zero :=
  generated_two_ne_zero actualGroup actualTurn actual_fixedPointFree
    (NativeJointSentenceMeaning.complexOps.one, NativeJointSentenceMeaning.complexOps.zero)
    (NativeJointOperatorScalarsMeaning.point_nonzero _ NativeJointComplexRules.interpretation)

theorem geometric_quotient_two_ne_zero :
    NativeJointOperatorScalarsQuotient.ofWord actualGroup actualTurn twoWord ≠
      NativeJointOperatorScalarsQuotient.zero actualGroup actualTurn :=
  NativeJointFixedPointFreeQuotient.quotient_two_ne_zero actualGroup actualTurn actual_fixedPointFree
    (NativeJointSentenceMeaning.complexOps.one, NativeJointSentenceMeaning.complexOps.zero)
    (NativeJointOperatorScalarsMeaning.point_nonzero _ NativeJointComplexRules.interpretation)

end Concise.NativeJointFixedPointFreeMeaning
