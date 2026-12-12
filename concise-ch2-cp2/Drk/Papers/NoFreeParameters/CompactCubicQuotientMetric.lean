import Drk.Papers.NoFreeParameters.CompactCubicEvaluationFiber
import Drk.Papers.NoFreeParameters.ProjectiveKernelTransport
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
The evaluation quotient metric is calculated from the actual compact cubic
kernel. All ten coefficients are retained. Dividing each coefficient by the
square root of its multinomial weight realizes the kernel's Gram pairing in
Euclidean space. Cauchy--Schwarz and an explicit scaled kernel section then
give the attained minimum energy for a prescribed evaluation value.

The raw cubic chart transition is an isometry for these quotient metrics.
Passing to unit metric frames removes only its positive radial factor:
the unit-circle transition is still the cubic phase. Neither a new Hilbert
pairing chosen to repair reproduction nor a candidate H/O base descent is
assumed or obtained here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicQuotientMetric

open CompactCubicSections CompactCubicEvaluationFiber KernelJetCarrier
open scoped InnerProductSpace

private def weight (i : Fin 10) : ℝ := (weights i).re

private theorem weight_pos (i : Fin 10) : 0 < weight i := by
  fin_cases i <;> norm_num [weight, weights]

private theorem weight_cast (i : Fin 10) : (weight i : ℂ) = weights i := by
  fin_cases i <;> norm_num [weight, weights]

private def rootWeight (i : Fin 10) : ℂ := (Real.sqrt (weight i) : ℂ)

private theorem rootWeight_ne_zero (i : Fin 10) : rootWeight i ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (weight_pos i)))

private theorem rootWeight_sq (i : Fin 10) : rootWeight i ^ 2 = weights i := by
  rw [rootWeight, ← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt (weight_pos i)), weight_cast]

private theorem rootWeight_star (i : Fin 10) : star (rootWeight i) = rootWeight i := by
  simp [rootWeight]

/-- Full coefficient realization with the weights already calculated from K3. -/
-- Review role: SUPPORT | CompactCubicQuotientMetric.feature
def feature : (Fin 10 → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 10) where
  toFun c := WithLp.toLp 2 (fun i => c i / rootWeight i)
  invFun v i := v i * rootWeight i
  left_inv c := by
    funext i
    simp [rootWeight_ne_zero]
  right_inv v := by
    ext i
    simp [rootWeight_ne_zero]
  map_add' c d := by
    ext i
    simp [add_div]
  map_smul' a c := by
    ext i
    simp [mul_div_assoc]

/-- Coefficient energy; its pairing is identified with the actual kernel below. -/
-- Review role: SUPPORT | CompactCubicQuotientMetric.coefficientEnergy
def coefficientEnergy (c : Fin 10 → ℂ) : ℝ := ‖feature c‖ ^ 2

/-- The feature norm is exactly the inverse-multinomial coefficient energy. -/
-- Review role: BRIDGE | CompactCubicQuotientMetric.coefficientEnergy_formula
theorem coefficientEnergy_formula (c : Fin 10 → ℂ) :
    coefficientEnergy c = ∑ i, Complex.normSq (c i) / (weights i).re := by
  rw [coefficientEnergy, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  change ‖c i / rootWeight i‖ ^ 2 = _
  rw [Complex.sq_norm, Complex.normSq_div, rootWeight,
    Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (weight_pos i).le]
  rfl

/-- The literal positive diagonal, before any normalized evaluation. -/
-- Review role: SUPPORT | CompactCubicQuotientMetric.diagonal
def diagonal (z : Vec) : ℝ :=
  (1 + Complex.normSq (z 0) + Complex.normSq (z 1)) ^ 3

private theorem diagonal_pos (z : Vec) : 0 < diagonal z := by
  have h0 := Complex.normSq_nonneg (z 0)
  have h1 := Complex.normSq_nonneg (z 1)
  unfold diagonal
  positivity

/-- Evaluation is reproduced by the SAME actual kernel coefficient vector. -/
-- Review role: MAIN | CompactCubicQuotientMetric.feature_reproducing
theorem feature_reproducing (z : Vec) (c : Fin 10 → ℂ) :
    inner ℂ (feature (kernelCoefficients z)) (feature c) = synthesis c z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i, (c i / rootWeight i) * star (kernelCoefficients z i / rootWeight i)) = _
  rw [synthesis_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [kernelCoefficients, ← rootWeight_sq, star_div₀, star_mul,
    star_pow, rootWeight_star, star_star]
  field_simp [rootWeight_ne_zero]

/-- The induced complete-carrier pairing has exactly the original kernel
Gram matrix. The ten actual probe sections already span this carrier. -/
-- Review role: MAIN | CompactCubicQuotientMetric.feature_kernel_gram
theorem feature_kernel_gram (z w : Vec) :
    inner ℂ (feature (kernelCoefficients z)) (feature (kernelCoefficients w)) =
      kernel true 3 z w := by
  rw [feature_reproducing, ← kernelSection_eq_synthesis]
  rfl

-- Review role: BRIDGE | CompactCubicQuotientMetric.kernel_diagonal
theorem kernel_diagonal (z : Vec) : kernel true 3 z z = (diagonal z : ℂ) := by
  simp only [kernel, ite_true, overlap, Fin.sum_univ_two, diagonal]
  rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj]
  push_cast
  ring

private theorem kernel_feature_energy (z : Vec) :
    coefficientEnergy (kernelCoefficients z) = diagonal z := by
  have h := congrArg Complex.re (feature_kernel_gram z z)
  rw [kernel_diagonal] at h
  unfold coefficientEnergy
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact h

/-- Minimum evaluation energy, expressed in the coordinate of the derived
rank-two real quotient. Its attaining property is proved below. -/
-- Review role: SUPPORT | CompactCubicQuotientMetric.quotientEnergy
def quotientEnergy (z : Vec) (a : ℂ) : ℝ := Complex.normSq a / diagonal z

/-- Every finite section with the specified evaluation has at least this
energy. This is a consequence of the actual reproducing pairing. -/
-- Review role: MAIN | CompactCubicQuotientMetric.evaluation_energy_lower_bound
theorem evaluation_energy_lower_bound (z : Vec) (c : Fin 10 → ℂ) :
    quotientEnergy z (synthesis c z) ≤ coefficientEnergy c := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (feature (kernelCoefficients z)) (feature c)
  rw [feature_reproducing] at h
  have hsq := mul_self_le_mul_self (norm_nonneg (synthesis c z)) h
  have hbound : Complex.normSq (synthesis c z) ≤
      diagonal z * coefficientEnergy c := by
    rw [Complex.normSq_eq_norm_sq]
    calc
      _ ≤ (‖feature (kernelCoefficients z)‖ * ‖feature c‖) ^ 2 := by nlinarith
      _ = coefficientEnergy (kernelCoefficients z) * coefficientEnergy c := by
        unfold coefficientEnergy
        ring
      _ = diagonal z * coefficientEnergy c := by rw [kernel_feature_energy]
  exact (div_le_iff₀ (diagonal_pos z)).mpr (by simpa [mul_comm] using hbound)

/-- The scaled actual kernel section attains the lower bound; no minimizing
vector or quotient norm is supplied as an extra hypothesis. -/
-- Review role: MAIN | CompactCubicQuotientMetric.scaled_kernel_attains
theorem scaled_kernel_attains (z : Vec) (a : ℂ) :
    synthesis ((a / (diagonal z : ℂ)) • kernelCoefficients z) z = a ∧
      coefficientEnergy ((a / (diagonal z : ℂ)) • kernelCoefficients z) =
        quotientEnergy z a := by
  have hd : diagonal z ≠ 0 := ne_of_gt (diagonal_pos z)
  have hdc : (diagonal z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  constructor
  · rw [map_smul]
    change (a / (diagonal z : ℂ)) * synthesis (kernelCoefficients z) z = a
    rw [← kernelSection_eq_synthesis]
    change (a / (diagonal z : ℂ)) * kernel true 3 z z = a
    rw [kernel_diagonal]
    exact div_mul_cancel₀ a hdc
  · unfold coefficientEnergy
    rw [map_smul, norm_smul, mul_pow, norm_div, div_pow]
    change (‖a‖ ^ 2 / ‖(diagonal z : ℂ)‖ ^ 2) *
      coefficientEnergy (kernelCoefficients z) = _
    rw [kernel_feature_energy, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (diagonal_pos z)]
    unfold quotientEnergy
    rw [Complex.normSq_eq_norm_sq]
    field_simp

/-- The quotient energy is the attained minimum over the FULL actual
section carrier with the chosen evaluation, including all ten coefficients. -/
-- Review role: MAIN | CompactCubicQuotientMetric.section_quotient_minimum
theorem section_quotient_minimum (z : Vec) (a : ℂ) :
    ∃ f : sectionSpace, evaluation z f = a ∧
      coefficientEnergy (coordinateEquiv.symm f) = quotientEnergy z a ∧
      ∀ g : sectionSpace, evaluation z g = a →
        quotientEnergy z a ≤ coefficientEnergy (coordinateEquiv.symm g) := by
  refine ⟨coordinateEquiv ((a / (diagonal z : ℂ)) • kernelCoefficients z), ?_, ?_, ?_⟩
  · exact (scaled_kernel_attains z a).1
  · simpa using (scaled_kernel_attains z a).2
  · intro g hg
    have h := evaluation_energy_lower_bound z (coordinateEquiv.symm g)
    have he : synthesis (coordinateEquiv.symm g) z = a := by
      change evaluation z (coordinateEquiv (coordinateEquiv.symm g)) = a
      simpa using hg
    rw [he] at h
    exact h

/-- Coefficient permutation induced by exchanging the first two homogeneous
coordinates. Every one of the ten monomials is retained. -/
private def swapCoefficients (c : Fin 10 → ℂ) (i : Fin 10) : ℂ :=
  c (![3, 2, 1, 0, 6, 5, 4, 8, 7, 9] i)

private theorem swapCoefficients_twice (c : Fin 10 → ℂ) :
    swapCoefficients (swapCoefficients c) = c := by
  funext i
  fin_cases i <;> rfl

private theorem swap_energy (c : Fin 10 → ℂ) :
    coefficientEnergy (swapCoefficients c) = coefficientEnergy c := by
  rw [coefficientEnergy_formula, coefficientEnergy_formula]
  norm_num [Fin.sum_univ_succ, swapCoefficients, weights]
  ring!

private theorem second_evaluation_swap (c : Fin 10 → ℂ) (y : ℂ) :
    secondEvaluation y (coordinateEquiv c) = synthesis (swapCoefficients c) ![y, 0] := by
  change CompactKernelChartTransition.homogeneousCubic
    (coordinateEquiv.symm (coordinateEquiv c)) ![y, 1, 0] = _
  rw [LinearEquiv.symm_apply_apply]
  norm_num [CompactKernelChartTransition.homogeneousCubic, synthesis_apply,
    monomial, Fin.sum_univ_succ, firstDegree, secondDegree, swapCoefficients]
  simp only [show (![y, 1, 0] : Fin 3 → ℂ) 2 = 0 from rfl]
  ring!

/-- The second chart has the SAME minimum metric formula. This is derived
by the full homogeneous coefficient permutation; second-chart evaluation
is not silently confused with evaluation at another first-chart point. -/
-- Review role: MAIN | CompactCubicQuotientMetric.second_section_quotient_minimum
theorem second_section_quotient_minimum (y : ℂ) (a : ℂ) :
    ∃ f : sectionSpace, secondEvaluation y f = a ∧
      coefficientEnergy (coordinateEquiv.symm f) = quotientEnergy ![y, 0] a ∧
      ∀ g : sectionSpace, secondEvaluation y g = a →
        quotientEnergy ![y, 0] a ≤ coefficientEnergy (coordinateEquiv.symm g) := by
  let c := (a / (diagonal ![y, 0] : ℂ)) • kernelCoefficients ![y, 0]
  refine ⟨coordinateEquiv (swapCoefficients c), ?_, ?_, ?_⟩
  · rw [second_evaluation_swap, swapCoefficients_twice]
    exact (scaled_kernel_attains ![y, 0] a).1
  · rw [LinearEquiv.symm_apply_apply, swap_energy]
    exact (scaled_kernel_attains ![y, 0] a).2
  · intro g hg
    have he : synthesis (swapCoefficients (coordinateEquiv.symm g)) ![y, 0] = a := by
      rw [← second_evaluation_swap, LinearEquiv.apply_symm_apply]
      exact hg
    have h := evaluation_energy_lower_bound ![y, 0]
      (swapCoefficients (coordinateEquiv.symm g))
    rw [he, swap_energy] at h
    exact h

/-- The diagonal weight changes by the squared norm of the SAME cubic
coefficient transition, as calculated from exact kernel covariance. -/
-- Review role: BRIDGE | CompactCubicQuotientMetric.chart_diagonal
theorem chart_diagonal (x : ℂ) (hx : x ≠ 0) :
    diagonal ![x, 0] = Complex.normSq (x ^ 3) * diagonal ![x⁻¹, 0] := by
  have h := CompactKernelChartTransition.kernel_chart_transition x x hx hx
  rw [kernel_diagonal, kernel_diagonal, ← star_pow,
    Complex.star_def, Complex.mul_conj] at h
  exact_mod_cast h

/-- The derived real quotient transition is an exact isometry in the
kernel-induced quotient metrics, despite having raw multiplier x^3. -/
-- Review role: MAIN | CompactCubicQuotientMetric.chart_quotient_isometry
theorem chart_quotient_isometry (x : ℂ) (hx : x ≠ 0) (a : ℂ) :
    quotientEnergy ![x, 0] (chartTransition x hx a) =
      quotientEnergy ![x⁻¹, 0] a := by
  rw [chartTransition_apply]
  unfold quotientEnergy
  rw [map_mul, chart_diagonal x hx]
  exact mul_div_mul_left _ _ (Complex.normSq_pos.mpr (pow_ne_zero 3 hx)).ne'

/-- The same calculation applies to the actual weighted projective pullback.
Its multiplier is generated by the preserving homogeneous matrix, rather
than supplied as a new normalization to make the scalar kernel return. -/
-- Review role: MAIN | CompactCubicQuotientMetric.projective_quotient_isometry
theorem projective_quotient_isometry
    (g : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ)
    (hg : ProjectiveKernelTransport.PreservesForm true g) (z : Vec)
    (hz : ProjectiveKernelTransport.denominator g z ≠ 0) (a : ℂ) :
    quotientEnergy z
        (ProjectiveKernelTransport.sectionMultiplier true 3
          (ProjectiveKernelTransport.denominator g z) * a) =
      quotientEnergy (ProjectiveKernelTransport.projective g z) a := by
  let d := ProjectiveKernelTransport.denominator g z
  have h := ProjectiveKernelTransport.kernel_covariance true 3 g hg z z hz hz
  simp only [ProjectiveKernelTransport.sectionMultiplier, ite_true] at h ⊢
  rw [Complex.star_def, Complex.mul_conj, kernel_diagonal,
    kernel_diagonal] at h
  have hD : diagonal z = Complex.normSq (d ^ 3) *
      diagonal (ProjectiveKernelTransport.projective g z) := by
    exact_mod_cast h.symm
  unfold quotientEnergy
  rw [map_mul, hD]
  exact mul_div_mul_left _ _ (Complex.normSq_pos.mpr (pow_ne_zero 3 hz)).ne'

/-- The normalized frame transition retains the cubic unit phase. -/
-- Review role: SUPPORT | CompactCubicQuotientMetric.unitTransition
def unitTransition (x : ℂ) : ℂ := (x / (‖x‖ : ℂ)) ^ 3

private theorem sqrt_chart_diagonal (x : ℂ) (hx : x ≠ 0) :
    Real.sqrt (diagonal ![x, 0]) =
      ‖x‖ ^ 3 * Real.sqrt (diagonal ![x⁻¹, 0]) := by
  rw [chart_diagonal x hx, Real.sqrt_mul (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), norm_pow]

/-- Expressing the calculated chart transition in unit metric frames removes
only a positive radial factor. It does not erase the phase or degree. -/
-- Review role: MAIN | CompactCubicQuotientMetric.normalized_chart_transition
theorem normalized_chart_transition (x : ℂ) (hx : x ≠ 0) (a : ℂ) :
    chartTransition x hx a / (Real.sqrt (diagonal ![x, 0]) : ℂ) =
      unitTransition x * (a / (Real.sqrt (diagonal ![x⁻¹, 0]) : ℂ)) := by
  rw [chartTransition_apply, sqrt_chart_diagonal x hx]
  unfold unitTransition
  push_cast
  ring

-- Review role: MAIN | CompactCubicQuotientMetric.unitTransition_norm
theorem unitTransition_norm (x : ℂ) (hx : x ≠ 0) : ‖unitTransition x‖ = 1 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp [unitTransition, norm_pow, Complex.norm_real, hn]

/-- The metric-normalized transition on the actual equator is still exp(3it).
Thus the existing nonextension obstruction applies to the SAME circle law. -/
-- Review role: MAIN | CompactCubicQuotientMetric.unitTransition_circle
theorem unitTransition_circle (t : ℝ) :
    unitTransition (Complex.exp ((t : ℂ) * Complex.I)) =
      Complex.exp (((3 * t : ℝ) : ℂ) * Complex.I) := by
  have hn : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [unitTransition, hn]
  simpa using CompactKernelChartTransition.transition_circle t

end Drk.FPL.CompactCubicQuotientMetric
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
