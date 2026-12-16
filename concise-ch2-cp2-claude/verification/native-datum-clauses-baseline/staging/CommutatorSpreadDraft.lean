import Concise.GenericTraceProjectors
import Concise.HyperbolicPositiveCone

/-! Exact commutator spread on actual rank-one endomorphisms. The carrier is
an arbitrary finite-dimensional complex Hermitian space; only the two source
nonnull diagonals are required. No commutator trace law is supplied. -/
noncomputable section
namespace Concise.CommutatorSpreadDraft
open ArbitraryHermitianGeometry GenericTraceProjectors
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def commutator (B : HermitianForm V) (z w : V) : Module.End ℂ V :=
  projector B z * projector B w - projector B w * projector B z

def commutatorSpread (ε : ℂ) (B : HermitianForm V) (z w : V) : ℂ :=
  -ε / 2 * LinearMap.trace ℂ V ((commutator B z w) ^ 2)

/-- CDI3264–3275, with the exact source nonnull domain. -/
theorem commutator_square_trace (B : HermitianForm V)
    (hB : ∀ x y, B y x = star (B x y)) (z w : V)
    (hz : B z z ≠ 0) (hw : B w w ≠ 0) :
    LinearMap.trace ℂ V ((commutator B z w) ^ 2) =
      2 * pairModulus B z w * (pairModulus B z w - 1) := by
  simp only [commutator, pow_two, sub_mul, mul_sub, map_sub,
    projector, smul_mul_assoc, mul_smul_comm, rankOne_mul,
    map_smul, rankOne_trace, smul_eq_mul, pairModulus]
  rw [hB z w, Complex.normSq_eq_conj_mul_self]
  simp only [starRingEnd_apply]
  field_simp
  ring

/-- CDI3276–3280. The scalar identity holds for every ε, hence both signs. -/
theorem commutator_spread (ε : ℂ) (B : HermitianForm V)
    (hB : ∀ x y, B y x = star (B x y)) (z w : V)
    (hz : B z z ≠ 0) (hw : B w w ≠ 0) :
    commutatorSpread ε B z w = -ε * pairModulus B z w * (pairModulus B z w - 1) := by
  rw [commutatorSpread, commutator_square_trace B hB z w hz hw]
  ring

/-- Both face specializations of CDI3282–3289. The noncompact formula holds
on every nonisotropic pair, so in particular on the stated interior domain. -/
theorem commutator_spread_formula (ε : ℂ) (B : HermitianForm V)
    (hB : ∀ x y, B y x = star (B x y)) (z w : V)
    (hz : B z z ≠ 0) (hw : B w w ≠ 0) :
    LinearMap.trace ℂ V ((commutator B z w) ^ 2) =
        2 * pairModulus B z w * (pairModulus B z w - 1) ∧
    commutatorSpread ε B z w = -ε * pairModulus B z w * (pairModulus B z w - 1) ∧
    commutatorSpread 1 B z w = pairModulus B z w * (1 - pairModulus B z w) ∧
    commutatorSpread (-1) B z w = pairModulus B z w * (pairModulus B z w - 1) := by
  refine ⟨commutator_square_trace B hB z w hz hw,
    commutator_spread ε B hB z w hz hw, ?_, ?_⟩
  · rw [commutator_spread 1 B hB z w hz hw]
    ring
  · rw [commutator_spread (-1) B hB z w hz hw]
    ring

omit [FiniteDimensional ℂ V] in
/-- The commutator uses the actual representatives only through their rays. -/
theorem commutator_of_same_rays (B : HermitianForm V) (z z' w w' : V)
    (hz : B z z ≠ 0) (hz' : B z' z' ≠ 0)
    (hw : B w w ≠ 0) (hw' : B w' w' ≠ 0)
    (hzz : Projectivization.mk ℂ z (nonisotropic_ne_zero B z hz) =
      Projectivization.mk ℂ z' (nonisotropic_ne_zero B z' hz'))
    (hww : Projectivization.mk ℂ w (nonisotropic_ne_zero B w hw) =
      Projectivization.mk ℂ w' (nonisotropic_ne_zero B w' hw')) :
    commutator B z w = commutator B z' w' := by
  rw [commutator, commutator, projector_of_same_ray B z z' hz hz' hzz,
    projector_of_same_ray B w w' hw hw' hww]

omit [FiniteDimensional ℂ V] in
theorem commutatorSpread_of_same_rays (ε : ℂ) (B : HermitianForm V) (z z' w w' : V)
    (hz : B z z ≠ 0) (hz' : B z' z' ≠ 0)
    (hw : B w w ≠ 0) (hw' : B w' w' ≠ 0)
    (hzz : Projectivization.mk ℂ z (nonisotropic_ne_zero B z hz) =
      Projectivization.mk ℂ z' (nonisotropic_ne_zero B z' hz'))
    (hww : Projectivization.mk ℂ w (nonisotropic_ne_zero B w hw) =
      Projectivization.mk ℂ w' (nonisotropic_ne_zero B w' hw')) :
    commutatorSpread ε B z w = commutatorSpread ε B z' w' := by
  rw [commutatorSpread, commutatorSpread,
    commutator_of_same_rays B z z' w w' hz hz' hw hw' hzz hww]

omit [FiniteDimensional ℂ V] in
/-- Includes the manuscript's opposite noncompact homogeneous-form sign. -/
theorem commutator_form_scale (B : HermitianForm V) (c : ℂ) (hc : c ≠ 0) (z w : V) :
    commutator (c • B) z w = commutator B z w := by
  simp only [commutator, projector_form_scale B c hc]

omit [FiniteDimensional ℂ V] in
theorem commutatorSpread_form_scale (ε : ℂ) (B : HermitianForm V)
    (c : ℂ) (hc : c ≠ 0) (z w : V) :
    commutatorSpread ε (c • B) z w = commutatorSpread ε B z w := by
  rw [commutatorSpread, commutatorSpread, commutator_form_scale B c hc]

open HermitianCycles

def matrixCommutator (compact : Bool) (z w : Homogeneous) : TraceProjectors.Operator :=
  TraceProjectors.projector compact z * TraceProjectors.projector compact w -
    TraceProjectors.projector compact w * TraceProjectors.projector compact z

def matrixSpread (compact : Bool) (z w : Homogeneous) : ℂ :=
  -(if compact then 1 else -1 : ℂ) / 2 * Matrix.trace ((matrixCommutator compact z w) ^ 2)

/-- Literal endomorphism/matrix identification, including multiplication order. -/
theorem matrixCommutator_toLin (compact : Bool) (z w : Homogeneous) :
    Matrix.toLin' (matrixCommutator compact z w) = commutator (signedForm compact) z w := by
  change Matrix.toLinAlgEquiv' (matrixCommutator compact z w) = _
  rw [matrixCommutator, map_sub, map_mul, map_mul]
  change Matrix.toLin' (TraceProjectors.projector compact z) *
      Matrix.toLin' (TraceProjectors.projector compact w) -
      Matrix.toLin' (TraceProjectors.projector compact w) *
      Matrix.toLin' (TraceProjectors.projector compact z) = _
  rw [signed_matrix_projector, signed_matrix_projector]
  rfl

theorem signed_pairModulus (compact : Bool) (z w : Homogeneous) :
    pairModulus (signedForm compact) z w = GramTriangle.pairEta compact z w := by
  simp only [pairModulus, GramTriangle.pairEta, signedForm_apply]

/-- Actual signed matrix trace, with no positive/interior or off-diagonal guard. -/
theorem matrix_commutator_square_trace (compact : Bool) (z w : Homogeneous)
    (hz : signedHermitian compact z z ≠ 0) (hw : signedHermitian compact w w ≠ 0) :
    Matrix.trace ((matrixCommutator compact z w) ^ 2) =
      2 * GramTriangle.pairEta compact z w * (GramTriangle.pairEta compact z w - 1) := by
  rw [← Matrix.trace_toLin'_eq ((matrixCommutator compact z w) ^ 2)]
  change LinearMap.trace ℂ Homogeneous
    (Matrix.toLinAlgEquiv' ((matrixCommutator compact z w) ^ 2)) = _
  rw [map_pow]
  change LinearMap.trace ℂ Homogeneous
    ((Matrix.toLin' (matrixCommutator compact z w)) ^ 2) = _
  rw [matrixCommutator_toLin]
  simpa only [signed_pairModulus] using
    commutator_square_trace (signedForm compact) (signedForm_hermitian compact) z w
      (by simpa only [signedForm_apply] using hz)
      (by simpa only [signedForm_apply] using hw)

theorem matrix_spread (compact : Bool) (z w : Homogeneous)
    (hz : signedHermitian compact z z ≠ 0) (hw : signedHermitian compact w w ≠ 0) :
    matrixSpread compact z w = -(if compact then 1 else -1 : ℂ) *
      GramTriangle.pairEta compact z w * (GramTriangle.pairEta compact z w - 1) := by
  rw [matrixSpread, matrix_commutator_square_trace compact z w hz hw]
  ring

theorem compact_spread (z w : Homogeneous)
    (hz : signedHermitian true z z ≠ 0) (hw : signedHermitian true w w ≠ 0) :
    matrixSpread true z w = GramTriangle.pairEta true z w * (1 - GramTriangle.pairEta true z w) := by
  rw [matrix_spread true z w hz hw]
  simp only [ite_true]
  ring

/-- Exactly the source's interior ball guard, discharged into the derived
nonnull domain; the formula itself already holds on all nonisotropic rays. -/
theorem noncompact_interior_spread (u v : Affine)
    (hu : Complex.normSq (u 0) + Complex.normSq (u 1) < 1)
    (hv : Complex.normSq (v 0) + Complex.normSq (v 1) < 1) :
    matrixSpread false (affineLift u) (affineLift v) =
      GramTriangle.pairEta false (affineLift u) (affineLift v) *
        (GramTriangle.pairEta false (affineLift u) (affineLift v) - 1) := by
  have hz := HyperbolicPositiveCone.positive_diagonal_ne_zero (affineLift u)
    ((HyperbolicPositiveCone.positive_affineLift_iff u).2 hu)
  have hw := HyperbolicPositiveCone.positive_diagonal_ne_zero (affineLift v)
    ((HyperbolicPositiveCone.positive_affineLift_iff v).2 hv)
  simpa only [Bool.false_eq_true, ite_false, neg_neg, one_mul] using
    matrix_spread false (affineLift u) (affineLift v) hz hw

end Concise.CommutatorSpreadDraft
