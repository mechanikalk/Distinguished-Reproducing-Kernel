import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

/-!
Algebraic checks of the radial CH² connection coefficients.

The coefficient formulas below are those obtained analytically by applying
DLMF 15.8.2 to `₂F₁(-ν, ν + 2; 2; -x)`. The hypergeometric connection formula,
the radial differential equation, its operator domain, and its spectral
resolution are not formalized here. The results check the exact gamma
expressions, their Weyl reflection and unitary-axis behavior, and the change
of spectral parameter. No arithmetic zero-to-spectrum assertion is made.

At coincident exponents (including `ν = -1`) the two separate connection
coefficients are singular analytically. Mathlib's totalized gamma and division
must not be interpreted as their limiting connection coefficients. Nonzero
unitary frequency is therefore required for the scattering assertions.
-/

noncomputable section
namespace Drk.FPL.RadialCasimirScattering

open Complex
open scoped ComplexConjugate

/-- The coefficient of the boundary power with exponent `-ν`. -/
-- Review role: SUPPORT | RadialCasimirScattering.outgoingCoefficient
def outgoingCoefficient (ν : ℂ) : ℂ := Gamma (2 * ν + 2) / Gamma (ν + 2) ^ 2

/-- The coefficient of the Weyl-reflected boundary power with exponent `ν + 2`. -/
-- Review role: SUPPORT | RadialCasimirScattering.incomingCoefficient
def incomingCoefficient (ν : ℂ) : ℂ := Gamma (-2 * ν - 2) / Gamma (-ν) ^ 2

/-- The incoming/outgoing convention for the scalar scattering ratio. -/
-- Review role: SUPPORT | RadialCasimirScattering.scatteringRatio
def scatteringRatio (ν : ℂ) : ℂ := incomingCoefficient ν / outgoingCoefficient ν

-- Review role: SUPPORT | RadialCasimirScattering.weyl
def weyl (ν : ℂ) : ℂ := -ν - 2

-- Review role: SUPPORT | RadialCasimirScattering.unitaryParameter
def unitaryParameter (τ : ℝ) : ℂ := -1 + I * τ

-- Review role: SUPPORT | RadialCasimirScattering.weyl_involutive
theorem weyl_involutive (ν : ℂ) : weyl (weyl ν) = ν := by
  simp [weyl]

-- Review role: BRIDGE | RadialCasimirScattering.outgoing_weyl
theorem outgoing_weyl (ν : ℂ) : outgoingCoefficient (weyl ν) = incomingCoefficient ν := by
  unfold outgoingCoefficient incomingCoefficient weyl
  have hn : 2 * (-ν - 2) + 2 = -2 * ν - 2 := by ring
  have hd : -ν - 2 + 2 = -ν := by ring
  rw [hn, hd]

-- Review role: BRIDGE | RadialCasimirScattering.incoming_weyl
theorem incoming_weyl (ν : ℂ) : incomingCoefficient (weyl ν) = outgoingCoefficient ν := by
  rw [← outgoing_weyl, weyl_involutive]

-- Review role: BRIDGE | RadialCasimirScattering.scattering_reversal
theorem scattering_reversal (ν : ℂ)
    (hA : outgoingCoefficient ν ≠ 0) (hB : incomingCoefficient ν ≠ 0) :
    scatteringRatio ν * scatteringRatio (weyl ν) = 1 := by
  simp only [scatteringRatio, outgoing_weyl, incoming_weyl]
  field_simp

-- Review role: SUPPORT | RadialCasimirScattering.unitary_neg
theorem unitary_neg (τ : ℝ) : unitaryParameter (-τ) = weyl (unitaryParameter τ) := by
  simp only [unitaryParameter, weyl, ofReal_neg]
  ring

-- Review role: SUPPORT | RadialCasimirScattering.gamma_ne_zero_of_im_ne_zero
theorem gamma_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : Gamma z ≠ 0 := by
  apply Gamma_ne_zero
  intro n hn
  apply hz
  simpa using congrArg Complex.im hn

-- Review role: BRIDGE | RadialCasimirScattering.outgoing_unitary_ne_zero
theorem outgoing_unitary_ne_zero (τ : ℝ) (hτ : τ ≠ 0) :
    outgoingCoefficient (unitaryParameter τ) ≠ 0 := by
  apply div_ne_zero
  · apply gamma_ne_zero_of_im_ne_zero
    simpa [unitaryParameter] using hτ
  · apply pow_ne_zero
    apply Gamma_ne_zero_of_re_pos
    norm_num [unitaryParameter]

-- Review role: BRIDGE | RadialCasimirScattering.incoming_unitary_ne_zero
theorem incoming_unitary_ne_zero (τ : ℝ) (hτ : τ ≠ 0) :
    incomingCoefficient (unitaryParameter τ) ≠ 0 := by
  rw [← outgoing_weyl, ← unitary_neg]
  exact outgoing_unitary_ne_zero (-τ) (neg_ne_zero.mpr hτ)

-- Review role: BRIDGE | RadialCasimirScattering.scattering_unitary_reversal
theorem scattering_unitary_reversal (τ : ℝ) (hτ : τ ≠ 0) :
    scatteringRatio (unitaryParameter τ) * scatteringRatio (unitaryParameter (-τ)) = 1 := by
  rw [unitary_neg]
  exact scattering_reversal _ (outgoing_unitary_ne_zero τ hτ)
    (incoming_unitary_ne_zero τ hτ)

-- Review role: BRIDGE | RadialCasimirScattering.outgoing_unitary_conj
theorem outgoing_unitary_conj (τ : ℝ) :
    star (outgoingCoefficient (unitaryParameter τ)) =
      incomingCoefficient (unitaryParameter τ) := by
  have hn : conj (2 * unitaryParameter τ + 2) = -2 * unitaryParameter τ - 2 := by
    norm_num [unitaryParameter, Complex.conj_ofNat]
    ring
  have hd : conj (unitaryParameter τ + 2) = -unitaryParameter τ := by
    norm_num [unitaryParameter, Complex.conj_ofNat]
    ring
  simp only [outgoingCoefficient, incomingCoefficient, Complex.star_def, map_div₀, map_pow,
    ← Gamma_conj, hn, hd]

-- Review role: BRIDGE | RadialCasimirScattering.scattering_unitary_norm
theorem scattering_unitary_norm (τ : ℝ) (hτ : τ ≠ 0) :
    ‖scatteringRatio (unitaryParameter τ)‖ = 1 := by
  unfold scatteringRatio
  rw [← outgoing_unitary_conj, norm_div, norm_star]
  exact div_self (norm_ne_zero_iff.mpr (outgoing_unitary_ne_zero τ hτ))

/-- The scalar radial Casimir spectral polynomial in the boundary exponent. -/
-- Review role: SUPPORT | RadialCasimirScattering.casimirValue
def casimirValue (ν : ℂ) : ℂ := ν * (ν + 2)

-- Review role: BRIDGE | RadialCasimirScattering.casimir_weyl
theorem casimir_weyl (ν : ℂ) : casimirValue (weyl ν) = casimirValue ν := by
  unfold casimirValue weyl
  ring

-- Review role: BRIDGE | RadialCasimirScattering.casimir_arithmetic_parameter
theorem casimir_arithmetic_parameter (s : ℂ) :
    casimirValue (2 * s - 2) = 4 * s * (s - 1) := by
  unfold casimirValue
  ring

-- Review role: BRIDGE | RadialCasimirScattering.weyl_arithmetic_parameter
theorem weyl_arithmetic_parameter (s : ℂ) :
    weyl (2 * s - 2) = 2 * (1 - s) - 2 := by
  unfold weyl
  ring

-- Review role: BRIDGE | RadialCasimirScattering.casimir_unitary_value
theorem casimir_unitary_value (τ : ℝ) :
    casimirValue (unitaryParameter τ) = ((-1 - τ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [casimirValue, unitaryParameter, pow_two] <;> ring

/-- A spectral value on the radial continuous-spectrum half-line forces the
critical real part under the specified change of parameter. This is algebra
conditional on spectral membership, not a theorem asserting that zeta zeros
belong to this spectrum. -/
-- Review role: BRIDGE | RadialCasimirScattering.critical_line_of_real_spectral_value
theorem critical_line_of_real_spectral_value (s : ℂ) (ell : ℝ)
    (hell : ell ≤ -1) (hs : casimirValue (2 * s - 2) = (ell : ℂ)) : s.re = 1 / 2 := by
  rw [casimir_arithmetic_parameter] at hs
  have hr := congrArg Complex.re hs
  have hi := congrArg Complex.im hs
  simp at hr hi
  by_cases hsi : s.im = 0
  · rw [hsi] at hr
    nlinarith [sq_nonneg (2 * s.re - 1)]
  · have hf : (2 * s.re - 1) * s.im = 0 := by nlinarith [hi]
    have he := (mul_eq_zero.mp hf).resolve_right hsi
    linarith

end Drk.FPL.RadialCasimirScattering
