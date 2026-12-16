import Concise.QuadranceSpread
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
Actual 3×3 signed rank-one matrices for CDI, Trace Projector Packets.
The carrier is the existing diag(1,ε,ε) complex model, for both faces and
all nonisotropic vectors, including exterior noncompact points. No unit-ball
restriction or nonzero off-diagonal pairing is imposed. Matrix entries and
normalization use the existing complex field. `SpecialUnitaryCondition` is
the trace-zero/h-skew-adjoint matrix locus from the manuscript's proof; no
new Lie-subalgebra structure or internal proof-member assertion is made.
-/

noncomputable section
namespace Concise.TraceProjectorDraft
open HermitianCycles
open scoped Matrix

abbrev Operator := Matrix (Fin 3) (Fin 3) ℂ

def dualRow (compact : Bool) (z : Homogeneous) : Homogeneous :=
  ![star (z 0), (if compact then 1 else -1) * star (z 1),
    (if compact then 1 else -1) * star (z 2)]

def rankOne (compact : Bool) (z w : Homogeneous) : Operator :=
  Matrix.vecMulVec z (dualRow compact w)

def projector (compact : Bool) (z : Homogeneous) : Operator :=
  (signedHermitian compact z z)⁻¹ • rankOne compact z z

def centered (compact : Bool) (z : Homogeneous) : Operator :=
  projector compact z - (1 / 3 : ℂ) • (1 : Operator)

def SelfAdjoint (compact : Bool) (A : Operator) : Prop :=
  ∀ x y : Homogeneous,
    signedHermitian compact (A *ᵥ x) y = signedHermitian compact x (A *ᵥ y)

def SpecialUnitaryCondition (compact : Bool) (A : Operator) : Prop :=
  Matrix.trace A = 0 ∧ ∀ x y : Homogeneous,
    signedHermitian compact (A *ᵥ x) y + signedHermitian compact x (A *ᵥ y) = 0

theorem dualRow_dot (compact : Bool) (x z : Homogeneous) :
    dualRow compact z ⬝ᵥ x = signedHermitian compact x z := by
  cases compact <;> simp [dualRow, dotProduct, Fin.sum_univ_three, signedHermitian] <;> ring

theorem dot_dualRow (compact : Bool) (x z : Homogeneous) :
    x ⬝ᵥ dualRow compact z = signedHermitian compact x z := by
  rw [dotProduct_comm, dualRow_dot]

theorem rankOne_action (compact : Bool) (z w x : Homogeneous) :
    rankOne compact z w *ᵥ x = signedHermitian compact x w • z := by
  rw [rankOne, Matrix.vecMulVec_mulVec, dualRow_dot]
  ext i
  exact mul_comm _ _

theorem rankOne_trace (compact : Bool) (z w : Homogeneous) :
    Matrix.trace (rankOne compact z w) = signedHermitian compact z w := by
  rw [rankOne, Matrix.trace_vecMulVec, dot_dualRow]

theorem rankOne_mul (compact : Bool) (z w u v : Homogeneous) :
    rankOne compact z w * rankOne compact u v =
      signedHermitian compact u w • rankOne compact z v := by
  rw [rankOne, rankOne, Matrix.vecMulVec_mul_vecMulVec, dualRow_dot,
    Matrix.vecMulVec_smul]
  rfl

theorem projector_action (compact : Bool) (z x : Homogeneous) :
    projector compact z *ᵥ x =
      (signedHermitian compact x z / signedHermitian compact z z) • z := by
  rw [projector, Matrix.smul_mulVec, rankOne_action, smul_smul]
  congr 1
  exact (div_eq_inv_mul _ _).symm

/-- This matrix acts as the actual component removed by the existing projection. -/
theorem projector_discarded (compact : Bool) (z x : Homogeneous) :
    projector compact z *ᵥ x = QuadranceSpread.discarded compact x z := by
  rw [projector_action, QuadranceSpread.discarded_eq]

theorem projector_idempotent (compact : Bool) (z : Homogeneous)
    (hz : signedHermitian compact z z ≠ 0) :
    projector compact z * projector compact z = projector compact z := by
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, projector_action, projector_action,
    QuadranceSpread.pairing_smul_left, div_mul_cancel₀ _ hz]

theorem projector_trace (compact : Bool) (z : Homogeneous)
    (hz : signedHermitian compact z z ≠ 0) :
    Matrix.trace (projector compact z) = 1 := by
  rw [projector, Matrix.trace_smul, rankOne_trace, smul_eq_mul, inv_mul_cancel₀ hz]

theorem centered_trace (compact : Bool) (z : Homogeneous)
    (hz : signedHermitian compact z z ≠ 0) :
    Matrix.trace (centered compact z) = 0 := by
  rw [centered, Matrix.trace_sub, projector_trace compact z hz,
    Matrix.trace_smul, Matrix.trace_one]
  norm_num

theorem projector_scale (compact : Bool) (z : Homogeneous) (a : ℂ)
    (ha : a ≠ 0) (hz : signedHermitian compact z z ≠ 0) :
    projector compact (a • z) = projector compact z := by
  apply Matrix.mulVec_injective
  funext x
  rw [projector_action, projector_action, QuadranceSpread.pairing_smul_right,
    signedHermitian_smul, smul_smul]
  congr 1
  have hsa : star a ≠ 0 := by simpa using ha
  field_simp

theorem projector_selfAdjoint (compact : Bool) (z : Homogeneous) :
    SelfAdjoint compact (projector compact z) := by
  intro x y
  rw [projector_action, projector_action, QuadranceSpread.pairing_smul_left,
    QuadranceSpread.pairing_smul_right, star_div₀, QuadranceSpread.diagonal_star,
    ← signedHermitian_swap compact y z]
  ring

theorem centered_selfAdjoint (compact : Bool) (z : Homogeneous) :
    SelfAdjoint compact (centered compact z) := by
  intro x y
  simp only [centered, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    QuadranceSpread.pairing_sub_left, QuadranceSpread.pairing_sub_right, QuadranceSpread.pairing_smul_left,
    QuadranceSpread.pairing_smul_right]
  rw [projector_selfAdjoint compact z x y]
  norm_num

theorem imaginary_centered_specialUnitary (compact : Bool) (z : Homogeneous)
    (hz : signedHermitian compact z z ≠ 0) :
    SpecialUnitaryCondition compact (Complex.I • centered compact z) := by
  constructor
  · rw [Matrix.trace_smul, centered_trace compact z hz, smul_zero]
  · intro x y
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, QuadranceSpread.pairing_smul_left,
      QuadranceSpread.pairing_smul_right, centered_selfAdjoint compact z x y]
    simp

theorem projector_pair_trace (compact : Bool) (z w : Homogeneous) :
    Matrix.trace (projector compact z * projector compact w) =
      GramTriangle.pairEta compact z w := by
  rw [projector, projector, Matrix.smul_mul, Matrix.mul_smul, rankOne_mul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, rankOne_trace]
  simp only [smul_eq_mul, GramTriangle.pairEta]
  rw [← QuadranceSpread.pair_product]
  ring

theorem centered_pair_trace (compact : Bool) (z w : Homogeneous)
    (hz : signedHermitian compact z z ≠ 0) (hw : signedHermitian compact w w ≠ 0) :
    Matrix.trace (centered compact z * centered compact w) =
      GramTriangle.pairEta compact z w - 1 / 3 := by
  simp only [centered, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    projector_pair_trace, projector_trace compact z hz, projector_trace compact w hw,
    Matrix.trace_one, Fintype.card_fin]
  ring

theorem nonisotropic_ne_zero (compact : Bool) (z : Homogeneous)
    (hz : signedHermitian compact z z ≠ 0) : z ≠ 0 := by
  intro h
  subst z
  simp [signedHermitian] at hz

/-- Equality in the actual projectivization, not only a named scaling relation. -/
theorem projector_of_same_ray (compact : Bool) (z w : Homogeneous)
    (hz : signedHermitian compact z z ≠ 0) (hw : signedHermitian compact w w ≠ 0)
    (h : Projectivization.mk ℂ z (nonisotropic_ne_zero compact z hz) =
      Projectivization.mk ℂ w (nonisotropic_ne_zero compact w hw)) :
    projector compact z = projector compact w := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ z w _ _).1 h
  rw [← ha]
  exact projector_scale compact w (a : ℂ) a.ne_zero hw

/-- CDI3089–3104, all stated equations in the actual signed carrier.
The final conjunct uses exactly the defining matrix equations explained at
CDI3135–3138; Lie-subalgebra closure and group-tangent identification are separate. -/
theorem projector_descent (compact : Bool) (z : Homogeneous)
    (hz : signedHermitian compact z z ≠ 0) :
    (∀ w (hw : signedHermitian compact w w ≠ 0),
      Projectivization.mk ℂ z (nonisotropic_ne_zero compact z hz) =
        Projectivization.mk ℂ w (nonisotropic_ne_zero compact w hw) →
      projector compact z = projector compact w) ∧
    projector compact z * projector compact z = projector compact z ∧
    Matrix.trace (projector compact z) = 1 ∧
    Matrix.trace (centered compact z) = 0 ∧
    SelfAdjoint compact (projector compact z) ∧
    SelfAdjoint compact (centered compact z) ∧
    SpecialUnitaryCondition compact (Complex.I • centered compact z) :=
  ⟨fun w hw h => projector_of_same_ray compact z w hz hw h,
    projector_idempotent compact z hz, projector_trace compact z hz,
    centered_trace compact z hz, projector_selfAdjoint compact z,
    centered_selfAdjoint compact z, imaginary_centered_specialUnitary compact z hz⟩

/-- CDI3141–3161. Both diagonal nonnull hypotheses are retained; no distinctness,
nonorthogonality, or compact/noncompact-interior positivity premise is used. -/
theorem pair_modulus_as_projector_trace (compact : Bool) (z w : Homogeneous)
    (hz : signedHermitian compact z z ≠ 0) (hw : signedHermitian compact w w ≠ 0) :
    Matrix.trace (projector compact z * projector compact w) =
      GramTriangle.pairEta compact z w ∧
    Matrix.trace (centered compact z * centered compact w) =
      GramTriangle.pairEta compact z w - 1 / 3 :=
  ⟨projector_pair_trace compact z w, centered_pair_trace compact z w hz hw⟩

/-- The m=3 component of CDI3195–3219, in the source's reverse operator order.
This does not assert the full arbitrary-length cycle theorem. -/
theorem triangle_projector_trace (compact : Bool) (x y z : Homogeneous) :
    Matrix.trace (projector compact z * projector compact y * projector compact x) =
      omega compact x y z := by
  simp only [projector, Matrix.smul_mul, Matrix.mul_smul, rankOne_mul,
    Matrix.trace_smul, rankOne_trace, smul_eq_mul,
    omega, Drk.FPL.KernelTriplePhase.normalizedTriple, Drk.FPL.KernelTriplePhase.triple]
  ring

end Concise.TraceProjectorDraft
