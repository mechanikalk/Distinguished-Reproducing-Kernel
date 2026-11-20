import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! PDF 7.8, 7.11-7.12 and 8.2, 8.5: exact finite algebra.
Positive denominators and nonzero couplings are hypotheses. No mass,
reproduction, or geometric duality identification is hidden in these formulas. -/
noncomputable section
namespace Particles.ResponseAlgebra

def phaseSchur (h c2 omega2 lambda : ℝ) := h + c2 / (omega2 + lambda)

theorem phaseSchur_strict (h c2 omega2 lambda : ℝ)
    (hc : 0 < c2) (hd : 0 < omega2 + lambda) :
    h < phaseSchur h c2 omega2 lambda := by
  exact lt_add_of_pos_right _ (div_pos hc hd)

theorem phaseSchur_zero_coupling (h omega2 lambda : ℝ) :
    phaseSchur h 0 omega2 lambda = h := by simp [phaseSchur]

theorem locked_null_iff (k c2 omega2 lambda : ℝ) :
    phaseSchur (-k^2) c2 omega2 lambda = 0 ↔
      k^2 = c2 / (omega2 + lambda) := by
  unfold phaseSchur
  constructor <;> intro h <;> linarith

/-- Characteristic expression for [[-omega2,b],[conj b,mu2]], c2=|b|². -/
def mixedCharacteristic (omega2 mu2 c2 lambda : ℝ) :=
  (-omega2 - lambda)*(mu2 - lambda) - c2

theorem mixedCharacteristic_expansion (omega2 mu2 c2 lambda : ℝ) :
    mixedCharacteristic omega2 mu2 c2 lambda =
      lambda^2 + (omega2-mu2)*lambda - omega2*mu2-c2 := by
  unfold mixedCharacteristic
  ring

theorem mixed_no_zero (omega2 mu2 c2 : ℝ)
    (hw : 0 < omega2) (hm : 0 < mu2) (hc : 0 ≤ c2) :
    mixedCharacteristic omega2 mu2 c2 0 ≠ 0 := by
  unfold mixedCharacteristic
  have hp := mul_pos hw hm
  nlinarith

/-- Even at zero mixing, the displayed 2x2 block has no zero eigenvalue. -/
theorem decoupling_not_zero_eigenvalue : mixedCharacteristic 1 1 0 0 = -1 := by
  norm_num [mixedCharacteristic]

def lorentzForm (theta phase : ℝ) := theta^2 - phase^2

theorem null_lines (theta phase : ℝ) :
    lorentzForm theta phase = 0 ↔ theta = phase ∨ theta = -phase := by
  have h : lorentzForm theta phase = (theta-phase)*(theta+phase) := by
    unfold lorentzForm
    ring
  rw [h, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

theorem reflection_preserves_form (theta phase : ℝ) :
    lorentzForm (-theta) phase = lorentzForm theta phase := by
  unfold lorentzForm
  ring

/-- A chosen real reflection swaps the null lines. Its identification with
Cartan compact dual continuation is a separate, unproved bridge. -/
theorem reflection_swaps_null (theta phase : ℝ) (h : theta = phase) :
    -theta = -phase := congrArg Neg.neg h

end Particles.ResponseAlgebra
