-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.QuadraticReturn

/-!
Consequences of the complex algebra constructed by the quadratic return test:
the normalized complex structure, actual exponential flow, exact half-return,
least positive full return, and a complex line from complete cyclic exhaustion.
The scalar module on the response is transported from the SAME generated
algebra. It is not supplied as an independent complex-space assumption.
-/

noncomputable section
namespace Drk.FPL.QuadraticReturn

local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

section Flow

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [CompleteSpace A]

/-- The normalized generator changes the return parameter, not the maintained K. -/
-- Review role: SUPPORT | QuadraticEuler.normalizedGenerator
def normalizedGenerator (Q : A) (w : ℝ) : A := w⁻¹ • Q

omit [FiniteDimensional ℝ A] [CompleteSpace A] in
-- Review role: SUPPORT | QuadraticEuler.normalized_image
theorem normalized_image (Q : A) {w : ℝ} (hw : 0 < w)
    (e : A ≃ₐ[ℝ] ℂ) (he : e Q = (w : ℂ) * Complex.I) :
    e (normalizedGenerator Q w) = Complex.I := by
  simp [normalizedGenerator, map_smul, he, Complex.real_smul, hw.ne']

omit [FiniteDimensional ℝ A] [CompleteSpace A] in
-- Review role: SUPPORT | QuadraticEuler.generator_square
theorem generator_square (Q : A) {w : ℝ} (e : A ≃ₐ[ℝ] ℂ)
    (he : e Q = (w : ℂ) * Complex.I) : Q ^ 2 = (-(w ^ 2)) • (1 : A) := by
  apply e.injective
  simp [map_pow, he, mul_pow, Complex.I_sq, map_smul, Complex.real_smul]

omit [FiniteDimensional ℝ A] [CompleteSpace A] in
-- Review role: SUPPORT | QuadraticEuler.normalized_square
theorem normalized_square (Q : A) {w : ℝ} (hw : 0 < w)
    (e : A ≃ₐ[ℝ] ℂ) (he : e Q = (w : ℂ) * Complex.I) :
    normalizedGenerator Q w ^ 2 = -(1 : A) := by
  apply e.injective
  rw [map_pow, normalized_image Q hw e he, Complex.I_sq, map_neg, map_one]

/-- Naturality of the actual convergent exponential under the constructed equivalence. -/
-- Review role: SUPPORT | QuadraticEuler.map_return_flow
theorem map_return_flow (Q : A) {w : ℝ} (e : A ≃ₐ[ℝ] ℂ)
    (he : e Q = (w : ℂ) * Complex.I) (t : ℝ) :
    e (NormedSpace.exp (t • Q)) = Complex.exp (((t * w : ℝ) : ℂ) * Complex.I) := by
  have hm := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) e
    e.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional (t • Q)
    (by simp [NormedSpace.expSeries_radius_eq_top])
  simpa [map_smul, he, Complex.real_smul, Complex.exp_eq_exp_ℂ, mul_assoc] using hm

-- Review role: SUPPORT | QuadraticEuler.return_flow_formula
theorem return_flow_formula (Q : A) {w : ℝ} (hw : 0 < w)
    (e : A ≃ₐ[ℝ] ℂ) (he : e Q = (w : ℂ) * Complex.I) (t : ℝ) :
    NormedSpace.exp (t • Q) =
      Real.cos (t * w) • (1 : A) + Real.sin (t * w) • normalizedGenerator Q w := by
  apply e.injective
  rw [map_return_flow Q e he, map_add, map_smul, map_smul, map_one,
    normalized_image Q hw e he, Complex.exp_mul_I]
  simp [Complex.real_smul, Complex.ofReal_cos, Complex.ofReal_sin]

/-- The exact Euler half-return for the original generator. -/
-- Review role: SUPPORT | QuadraticEuler.half_return
theorem half_return (Q : A) {w : ℝ} (hw : 0 < w)
    (e : A ≃ₐ[ℝ] ℂ) (he : e Q = (w : ℂ) * Complex.I) :
    NormedSpace.exp ((Real.pi / w) • Q) + 1 = 0 := by
  apply e.injective
  rw [map_add, map_one, map_zero, map_return_flow Q e he]
  simp [div_mul_cancel₀ _ hw.ne', Complex.exp_pi_mul_I]

/-- Euler's identity for J derived from the same return generator. -/
-- Review role: SUPPORT | QuadraticEuler.normalized_half_return
theorem normalized_half_return (Q : A) {w : ℝ} (hw : 0 < w)
    (e : A ≃ₐ[ℝ] ℂ) (he : e Q = (w : ℂ) * Complex.I) :
    NormedSpace.exp (Real.pi • normalizedGenerator Q w) + 1 = 0 := by
  simpa [normalizedGenerator, smul_smul, div_eq_mul_inv] using half_return Q hw e he

/-- All return times, not merely existence of a period. -/
-- Review role: SUPPORT | QuadraticEuler.return_iff_integer_turn
theorem return_iff_integer_turn (Q : A) {w : ℝ} (e : A ≃ₐ[ℝ] ℂ)
    (he : e Q = (w : ℂ) * Complex.I) (t : ℝ) :
    NormedSpace.exp (t • Q) = 1 ↔ ∃ n : ℤ, t * w = (n : ℝ) * (2 * Real.pi) := by
  rw [← e.injective.eq_iff, map_one, map_return_flow Q e he, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hi := congrArg Complex.im hn
    simpa using hi
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply Complex.ext <;> simp [hn]

-- Review role: SUPPORT | QuadraticEuler.full_return
theorem full_return (Q : A) {w : ℝ} (hw : 0 < w)
    (e : A ≃ₐ[ℝ] ℂ) (he : e Q = (w : ℂ) * Complex.I) :
    NormedSpace.exp ((2 * Real.pi / w) • Q) = 1 := by
  apply (return_iff_integer_turn Q e he _).mpr
  exact ⟨1, by simp [hw.ne']⟩

-- Review role: SUPPORT | QuadraticEuler.least_positive_return
theorem least_positive_return (Q : A) {w : ℝ} (hw : 0 < w)
    (e : A ≃ₐ[ℝ] ℂ) (he : e Q = (w : ℂ) * Complex.I)
    {t : ℝ} (ht : 0 < t) (hreturn : NormedSpace.exp (t • Q) = 1) :
    2 * Real.pi / w ≤ t := by
  obtain ⟨n, hn⟩ := (return_iff_integer_turn Q e he t).mp hreturn
  have hnpos : (0 : ℝ) < n := by nlinarith [mul_pos ht hw, Real.pi_pos]
  have hnint : (0 : ℤ) < n := by exact_mod_cast hnpos
  have hnge : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  apply (div_le_iff₀ hw).mpr
  nlinarith [Real.pi_pos]

-- Review role: SUPPORT | QuadraticEuler.flow_periodic
theorem flow_periodic (Q : A) {w : ℝ} (hw : 0 < w)
    (e : A ≃ₐ[ℝ] ℂ) (he : e Q = (w : ℂ) * Complex.I) :
    Function.Periodic (fun t : ℝ => NormedSpace.exp (t • Q)) (2 * Real.pi / w) := by
  intro t
  apply e.injective
  rw [map_return_flow Q e he, map_return_flow Q e he]
  have ha : (((t + 2 * Real.pi / w) * w : ℝ) : ℂ) * Complex.I =
      (((t * w : ℝ) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I := by
    rw [add_mul, div_mul_cancel₀ _ hw.ne']
    push_cast
    ring
  rw [ha, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

end Flow

section Cyclic

variable {A E : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]

/-- Complex scalars act through the inverse of the derived algebra equivalence. -/
-- Review role: SUPPORT | QuadraticEuler.complexModule
abbrev complexModule (e : A ≃ₐ[ℝ] ℂ) : Module ℂ E := Module.compHom E e.symm.toRingHom

/-- If the response already has the compatible real action, the derived
complex scalar action extends it without changing real scalar multiplication. -/
-- Review role: SUPPORT | QuadraticEuler.complex_action_extends_real
theorem complex_action_extends_real [Module ℝ E] [IsScalarTower ℝ A E]
    (e : A ≃ₐ[ℝ] ℂ) (r : ℝ) (v : E) :
    letI := complexModule (E := E) e
    (r : ℂ) • v = r • v := by
  change e.symm (algebraMap ℝ ℂ r) • v = r • v
  rw [e.symm.commutes, IsScalarTower.algebraMap_smul]

/-- C7's cyclic exhaustion identifies the ENTIRE response with the generated
scalar algebra. No finite-dimensional or complex-line premise is used. -/
-- Review role: ALTERNATIVE | QuadraticEuler.cyclicEquiv
def cyclicEquiv (e : A ≃ₐ[ℝ] ℂ) (u : E) (hu : u ≠ 0)
    (hcyclic : ∀ v : E, ∃ a : A, a • u = v) :
    letI := complexModule (E := E) e
    ℂ ≃ₗ[ℂ] E := by
  letI := complexModule (E := E) e
  apply LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ E u)
  constructor
  · exact smul_left_injective ℂ hu
  · intro v
    obtain ⟨a, ha⟩ := hcyclic v
    refine ⟨e a, ?_⟩
    change e.symm (e a) • u = v
    simpa using ha

-- Review role: ALTERNATIVE | QuadraticEuler.cyclic_complex_dimension
theorem cyclic_complex_dimension (e : A ≃ₐ[ℝ] ℂ) (u : E) (hu : u ≠ 0)
    (hcyclic : ∀ v : E, ∃ a : A, a • u = v) :
    letI := complexModule (E := E) e
    Module.finrank ℂ E = 1 := by
  letI := complexModule (E := E) e
  rw [← (cyclicEquiv e u hu hcyclic).finrank_eq]
  exact Module.finrank_self ℂ

-- Review role: ALTERNATIVE | QuadraticEuler.dimension_two_of_cyclic_response
theorem dimension_two_of_cyclic_response (e : A ≃ₐ[ℝ] ℂ) (u : E) (hu : u ≠ 0)
    (hcyclic : ∀ v : E, ∃ a : A, a • u = v) {n : ℕ}
    (hcount : letI := complexModule (E := E) e; Module.finrank ℂ E = n - 1) : n = 2 := by
  have hd := cyclic_complex_dimension e u hu hcyclic
  omega

end Cyclic

section Joint

variable {A E : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [Nontrivial A] [FiniteDimensional ℝ A] [CompleteSpace A]
    [AddCommGroup E] [Module A E]

/-- The complete paper implication: classify the SAME generated return algebra,
derive its Euler identity, and use its cyclic action to obtain one complex line. -/
-- Review role: ALTERNATIVE | QuadraticEuler.joint_scalar_horizontal_restriction
theorem joint_scalar_horizontal_restriction (Q : A) (hdim : Module.finrank ℝ A = 2)
    (hgen : Algebra.adjoin ℝ {Q} = ⊤)
    {τ : ℝ} (hτ : 0 < τ) (hperiod : NormedSpace.exp (τ • Q) = 1)
    (u : E) (hu : u ≠ 0) (hcyclic : ∀ v : E, ∃ a : A, a • u = v) :
    ∃ w : ℝ, 0 < w ∧ ∃ e : A ≃ₐ[ℝ] ℂ,
      e Q = (w : ℂ) * Complex.I ∧
      Q ^ 2 = (-(w ^ 2)) • (1 : A) ∧
      normalizedGenerator Q w ^ 2 = -(1 : A) ∧
      NormedSpace.exp ((Real.pi / w) • Q) + 1 = 0 ∧
      NormedSpace.exp (Real.pi • normalizedGenerator Q w) + 1 = 0 ∧
      (letI := complexModule (E := E) e; Module.finrank ℂ E = 1) := by
  obtain ⟨w, hw, e, he⟩ := complex_classification Q hdim hgen hτ hperiod
  exact ⟨w, hw, e, he, generator_square Q e he, normalized_square Q hw e he,
    half_return Q hw e he, normalized_half_return Q hw e he,
    cyclic_complex_dimension e u hu hcyclic⟩

end Joint
end Drk.FPL.QuadraticReturn
