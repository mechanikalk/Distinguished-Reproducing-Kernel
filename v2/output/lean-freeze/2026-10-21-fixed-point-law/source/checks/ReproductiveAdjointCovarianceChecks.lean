import Drk.Papers.NoFreeParameters.ReproductiveAdjointCovariance
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.ReproductiveAdjointCovariance
open scoped InnerProductSpace
open Filter Topology

private def quarter : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight Complex.I - Complex.imCLM.smulRight (1 : ℂ)

private theorem quarter_apply (z : ℂ) : quarter z = Complex.I * z := by
  apply Complex.ext <;>
    simp [quarter, Complex.real_smul, Complex.mul_re, Complex.mul_im]

private theorem quarter_skew : quarter.adjoint = -quarter := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [quarter_apply, Complex.inner, Complex.mul_re, Complex.mul_im]
  ring

private theorem conjugation_natural :
    Complex.reCLM.comp Complex.conjCLE.toContinuousLinearMap =
      (LinearIsometry.id : ℝ →ₗᵢ[ℝ] ℝ).toContinuousLinearMap.comp Complex.reCLM := by
  ext z
  change (star z).re = z.re
  simp

private theorem conjugation_covariant :
    Complex.conjCLE.toContinuousLinearMap.adjoint.comp
      ((gram Complex.reCLM).comp Complex.conjCLE.toContinuousLinearMap) =
        gram Complex.reCLM :=
  gram_covariance_of_naturality _ _ _ (LinearIsometry.id) conjugation_natural

-- The local Gram operator detects the same radical as an evaluation,
-- including an evaluation with a nontrivial kernel.
example : Complex.I ∈ (gram Complex.reCLM).ker ∧
    (1 : ℂ) ∉ (gram Complex.reCLM).ker := by
  rw [gram_ker]
  simp

-- A real-linear, conjugating carrier transport descends without any
-- assumption of complex linearity or a complex value representation.
example (z : ℂ) :
    quotientEquiv Complex.reCLM Complex.reCLM Complex.conjLIE
      conjugation_covariant (Submodule.Quotient.mk z) =
        Submodule.Quotient.mk (star z) := by
  rfl

-- Local covariance can hold even when the carrier map doubles norms:
-- the transported target evaluation and source evaluation agree.
example :
    let U : ℝ →L[ℝ] ℝ := 2 • ContinuousLinearMap.id ℝ ℝ
    U.adjoint.comp ((gram (ContinuousLinearMap.id ℝ ℝ)).comp U) = gram U ∧
      ‖U 1‖ = 2 := by
  dsimp only
  constructor
  · exact gram_covariance_of_naturality _ _ _ (LinearIsometry.id) (by ext; simp)
  · norm_num

-- The value embedding is permitted to increase ambient value dimension.
-- Here a real evaluation embeds isometrically into the complex plane.
example (E : ℝ →L[ℝ] ℝ) :
    gram (Complex.ofRealLI.toContinuousLinearMap.comp E) = gram E := by
  have h := gram_covariance_of_naturality E
    (Complex.ofRealLI.toContinuousLinearMap.comp E)
    (ContinuousLinearMap.id ℝ ℝ) Complex.ofRealLI (by simp)
  simpa using h

-- A genuine skew-adjoint quarter generator does NOT preserve the real
-- evaluation radical. This tests the need for local stationarity only;
-- it is not a counterexample to the full reproductive specification.
example : quarter.adjoint = -quarter ∧ Complex.reCLM Complex.I = 0 ∧
    Complex.reCLM (quarter Complex.I) = -1 := by
  refine ⟨quarter_skew, by simp, ?_⟩
  simp [quarter_apply]

-- The same generator is incompatible with stationarity of that specific
-- local Gram operator, even though it is skew-adjoint globally.
example : quarter.adjoint.comp (gram Complex.reCLM) +
    (gram Complex.reCLM).comp quarter ≠ 0 := by
  intro hs
  have h := generator_preserves_nullspace Complex.reCLM quarter quarter_skew hs
    (x := Complex.I) (by simp)
  norm_num [quarter_apply] at h

-- A nonconstant operator-norm differentiable flow with zero evaluation
-- exercises the calculus bridge without imposing hidden rank or unitarity.
example :
    (ContinuousLinearMap.id ℝ ℝ).adjoint.comp (gram (0 : ℝ →L[ℝ] ℝ)) +
      (gram (0 : ℝ →L[ℝ] ℝ)).comp (ContinuousLinearMap.id ℝ ℝ) = 0 := by
  apply stationary_of_gram_flow (0 : ℝ →L[ℝ] ℝ)
    (fun t : ℝ => t • ContinuousLinearMap.id ℝ ℝ + 1)
  · simp
  · convert ((hasDerivAt_id (0 : ℝ)).smul_const
      (ContinuousLinearMap.id ℝ ℝ)).add
        (hasDerivAt_const (0 : ℝ) (1 : ℝ →L[ℝ] ℝ)) using 1
    simp only [one_smul, add_zero]
  · filter_upwards [] with t
    simp [gram]

#print axioms gram_adjoint
#print axioms gram_ker
#print axioms gram_comp
#print axioms norm_of_gram_covariance
#print axioms nullspace_transport_iff
#print axioms nullspace_map
#print axioms quotientEquiv_mk
#print axioms gram_covariance_of_naturality
#print axioms stationary_of_gram_flow
#print axioms gram_commutes_of_skew_stationary
#print axioms generator_preserves_nullspace
