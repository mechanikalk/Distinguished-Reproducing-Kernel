import Concise.TraceProjectorDraft
import Concise.ArbitraryHermitianGeometry
import Mathlib.LinearAlgebra.Trace

/-!
Basis-free rank-one projectors for an arbitrary complex Hermitian carrier.
Actual linear endomorphisms and their intrinsic Mathlib trace are used. The
Hermitian symmetry premise specifies the input form; no projector or trace
law is assumed. Global nondegeneracy is unnecessary for these identities;
the exact nonnull vector domains suffice. Dimension three is needed only
for centering by 1/3. No signature classification, internal certificate,
Lie-subalgebra closure or tangent-group identification is claimed.
-/

noncomputable section
namespace Concise.GenericTraceProjectorDraft
open ArbitraryHermitianGeometry
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def functional (B : HermitianForm V) (z : V) : V →ₗ[ℂ] ℂ where
  toFun x := B x z
  map_add' x y := by simp
  map_smul' a x := by simp

def rankOne (B : HermitianForm V) (z w : V) : Module.End ℂ V :=
  (functional B w).smulRight z

def projector (B : HermitianForm V) (z : V) : Module.End ℂ V :=
  (B z z)⁻¹ • rankOne B z z

def centered (B : HermitianForm V) (z : V) : Module.End ℂ V :=
  projector B z - (1 / 3 : ℂ) • 1

def SelfAdjoint (B : HermitianForm V) (A : Module.End ℂ V) : Prop :=
  ∀ x y, B (A x) y = B x (A y)

def SpecialUnitaryCondition (B : HermitianForm V) (A : Module.End ℂ V) : Prop :=
  LinearMap.trace ℂ V A = 0 ∧ ∀ x y, B (A x) y + B x (A y) = 0

theorem rankOne_action (B : HermitianForm V) (z w x : V) :
    rankOne B z w x = B x w • z := rfl

theorem projector_action (B : HermitianForm V) (z x : V) :
    projector B z x = (B x z / B z z) • z := by
  simp only [projector, LinearMap.smul_apply, rankOne_action, smul_smul]
  rw [← div_eq_inv_mul]

theorem rankOne_mul (B : HermitianForm V) (z w u v : V) :
    rankOne B z w * rankOne B u v = B u w • rankOne B z v := by
  ext x
  simp only [Module.End.mul_apply, rankOne_action, map_smul, LinearMap.smul_apply, smul_smul]
  rw [mul_comm]

theorem projector_idempotent (B : HermitianForm V) (z : V) (hz : B z z ≠ 0) :
    projector B z * projector B z = projector B z := by
  ext x
  change projector B z (projector B z x) = projector B z x
  rw [projector_action B z x, map_smul, projector_action, div_self hz, one_smul]

theorem projector_scale (B : HermitianForm V) (z : V) (a : ℂ)
    (ha : a ≠ 0) (hz : B z z ≠ 0) : projector B (a • z) = projector B z := by
  ext x
  simp only [projector_action, map_smul, LinearMap.smul_apply,
    LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, smul_smul]
  congr 1
  have hsa : star a ≠ 0 := star_ne_zero.mpr ha
  field_simp

/-- Projector normalization cancels a global nonzero rescaling of the form.
This includes the manuscript's opposite noncompact signature convention. -/
theorem projector_form_scale (B : HermitianForm V) (c : ℂ) (hc : c ≠ 0) (z : V) :
    projector (c • B) z = projector B z := by
  apply LinearMap.ext
  intro x
  simp only [projector_action, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hc]

theorem nonisotropic_ne_zero (B : HermitianForm V) (z : V) (hz : B z z ≠ 0) : z ≠ 0 := by
  intro h
  subst z
  simp at hz

theorem projector_of_same_ray (B : HermitianForm V) (z w : V)
    (hz : B z z ≠ 0) (hw : B w w ≠ 0)
    (h : Projectivization.mk ℂ z (nonisotropic_ne_zero B z hz) =
      Projectivization.mk ℂ w (nonisotropic_ne_zero B w hw)) :
    projector B z = projector B w := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ z w _ _).1 h
  rw [← ha]
  exact projector_scale B w (a : ℂ) a.ne_zero hw

theorem projector_selfAdjoint (B : HermitianForm V)
    (hB : ∀ x y, B y x = star (B x y)) (z : V) : SelfAdjoint B (projector B z) := by
  intro x y
  simp only [projector_action, map_smul, LinearMap.smul_apply,
    LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, star_div₀]
  rw [← hB z z, ← hB y z]
  ring

theorem centered_selfAdjoint (B : HermitianForm V)
    (hB : ∀ x y, B y x = star (B x y)) (z : V) : SelfAdjoint B (centered B z) := by
  intro x y
  simp only [centered, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_sub, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul]
  rw [projector_selfAdjoint B hB z x y]
  norm_num

section Finite
variable [FiniteDimensional ℂ V]

theorem rankOne_trace (B : HermitianForm V) (z w : V) :
    LinearMap.trace ℂ V (rankOne B z w) = B z w := by
  exact LinearMap.trace_smulRight (functional B w) z

theorem projector_trace (B : HermitianForm V) (z : V) (hz : B z z ≠ 0) :
    LinearMap.trace ℂ V (projector B z) = 1 := by
  rw [projector, map_smul, rankOne_trace, smul_eq_mul, inv_mul_cancel₀ hz]

theorem centered_trace (B : HermitianForm V) (hdim : Module.finrank ℂ V = 3)
    (z : V) (hz : B z z ≠ 0) : LinearMap.trace ℂ V (centered B z) = 0 := by
  rw [centered, map_sub, projector_trace B z hz, map_smul, LinearMap.trace_one, hdim]
  norm_num

theorem imaginary_centered_specialUnitary (B : HermitianForm V)
    (hB : ∀ x y, B y x = star (B x y)) (hdim : Module.finrank ℂ V = 3)
    (z : V) (hz : B z z ≠ 0) :
    SpecialUnitaryCondition B (Complex.I • centered B z) := by
  constructor
  · rw [map_smul, centered_trace B hdim z hz, smul_zero]
  · intro x y
    simp only [LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
      LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul]
    rw [centered_selfAdjoint B hB z x y]
    simp

theorem projector_pair_trace (B : HermitianForm V)
    (hB : ∀ x y, B y x = star (B x y)) (z w : V) :
    LinearMap.trace ℂ V (projector B z * projector B w) = pairModulus B z w := by
  rw [projector, projector, smul_mul_assoc, mul_smul_comm, rankOne_mul,
    map_smul, map_smul, map_smul, rankOne_trace]
  simp only [smul_eq_mul, pairModulus]
  rw [hB z w, Complex.normSq_eq_conj_mul_self]
  simp only [starRingEnd_apply]
  ring

theorem centered_pair_trace (B : HermitianForm V)
    (hB : ∀ x y, B y x = star (B x y)) (hdim : Module.finrank ℂ V = 3)
    (z w : V) (hz : B z z ≠ 0) (hw : B w w ≠ 0) :
    LinearMap.trace ℂ V (centered B z * centered B w) = pairModulus B z w - 1 / 3 := by
  simp only [centered, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, map_sub, map_smul, smul_eq_mul,
    projector_pair_trace B hB, projector_trace B z hz, projector_trace B w hw,
    LinearMap.trace_one, hdim]
  ring

/-- The complete CDI3089–3104 equations on any three-dimensional complex
Hermitian carrier. No auxiliary basis or signature reduction is selected. -/
theorem projector_descent (B : HermitianForm V)
    (hB : ∀ x y, B y x = star (B x y)) (hdim : Module.finrank ℂ V = 3)
    (z : V) (hz : B z z ≠ 0) :
    (∀ w (hw : B w w ≠ 0),
      Projectivization.mk ℂ z (nonisotropic_ne_zero B z hz) =
        Projectivization.mk ℂ w (nonisotropic_ne_zero B w hw) →
      projector B z = projector B w) ∧
    projector B z * projector B z = projector B z ∧
    LinearMap.trace ℂ V (projector B z) = 1 ∧
    LinearMap.trace ℂ V (centered B z) = 0 ∧
    SelfAdjoint B (projector B z) ∧ SelfAdjoint B (centered B z) ∧
    SpecialUnitaryCondition B (Complex.I • centered B z) :=
  ⟨fun w hw h => projector_of_same_ray B z w hz hw h,
    projector_idempotent B z hz, projector_trace B z hz, centered_trace B hdim z hz,
    projector_selfAdjoint B hB z, centered_selfAdjoint B hB z,
    imaginary_centered_specialUnitary B hB hdim z hz⟩

theorem pair_modulus_as_projector_trace (B : HermitianForm V)
    (hB : ∀ x y, B y x = star (B x y)) (hdim : Module.finrank ℂ V = 3)
    (z w : V) (hz : B z z ≠ 0) (hw : B w w ≠ 0) :
    LinearMap.trace ℂ V (projector B z * projector B w) = pairModulus B z w ∧
    LinearMap.trace ℂ V (centered B z * centered B w) = pairModulus B z w - 1 / 3 :=
  ⟨projector_pair_trace B hB z w, centered_pair_trace B hB hdim z w hz hw⟩

end Finite
/-- The actual signed model is a literal instance of the generic form. -/
def signedForm (compact : Bool) : HermitianForm HermitianCycles.Homogeneous :=
  matrixSesq (Matrix.diagonal ![1, if compact then 1 else -1,
    if compact then 1 else -1])

theorem signedForm_apply (compact : Bool) (x y : HermitianCycles.Homogeneous) :
    signedForm compact x y = HermitianCycles.signedHermitian compact x y := by
  cases compact <;> simp [signedForm, matrixSesq, form, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, HermitianCycles.signedHermitian] <;> ring

theorem signedForm_hermitian (compact : Bool) (x y : HermitianCycles.Homogeneous) :
    signedForm compact y x = star (signedForm compact x y) := by
  simp only [signedForm_apply]
  exact HermitianCycles.signedHermitian_swap compact x y

/-- Equality of actual endomorphism data, not only of their trace readouts. -/
theorem signed_matrix_projector (compact : Bool) (z : HermitianCycles.Homogeneous) :
    Matrix.toLin' (TraceProjectorDraft.projector compact z) =
      projector (signedForm compact) z := by
  apply LinearMap.ext
  intro x
  rw [Matrix.toLin'_apply, TraceProjectorDraft.projector_action,
    projector_action, signedForm_apply, signedForm_apply]

theorem signed_matrix_centered (compact : Bool) (z : HermitianCycles.Homogeneous) :
    Matrix.toLin' (TraceProjectorDraft.centered compact z) =
      centered (signedForm compact) z := by
  rw [TraceProjectorDraft.centered, map_sub, map_smul, Matrix.toLin'_one,
    signed_matrix_projector, centered]
  rfl

end Concise.GenericTraceProjectorDraft
