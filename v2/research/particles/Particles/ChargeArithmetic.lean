import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! PDF 7.4-7.6: arithmetic with an explicit texture choice. This module
does not derive that choice, the multiplet list, or a physical mixing angle. -/
namespace Particles.ChargeArithmetic

def charge (t w k : ℚ) : ℚ := (-2*t + 3*w + 3*k) / 6

/-- This texture assignment supplies the four desired values. The PDF does
not give a rule selecting it; it is visible here, rather than inferred. -/
def chosenTexture (t : ℚ) : ℚ := 2*t - 1

theorem four_chosen_charges :
    charge 0 (chosenTexture 0) 1 = 0 ∧
    charge 0 (chosenTexture 0) (-1) = -1 ∧
    charge 1 (chosenTexture 1) 1 = 2/3 ∧
    charge 1 (chosenTexture 1) (-1) = -1/3 := by
  norm_num [charge, chosenTexture]

theorem texture_changes_charge (t w k : ℚ) :
    charge t (w + 2) k = charge t w k + 1 := by
  unfold charge
  ring

/-- Central-character congruence for kernel element
(zeta^(-2) I3, zeta^3 I2, zeta), with integral U(1) weight n.
`ChargeDescent` and `TensorCharge` prove the descent criterion and check
explicit matrix representations; they do not select the particle list. -/
def centralCongruence (t w n : ℤ) : Prop := (n - 2*t + 3*w) % 6 = 0

theorem centralCongruence_shift (t w n : ℤ) :
    centralCongruence t w (n + 6) ↔ centralCongruence t w n := by
  unfold centralCongruence
  omega

theorem centralCongruence_not_unique :
    centralCongruence 0 0 0 ∧ centralCongruence 0 0 6 ∧ (0 : ℤ) ≠ 6 := by
  norm_num [centralCongruence]

theorem multiplet_size : 3*2 + 3*1 + 3*1 + 1*2 + 1*1 = (15 : ℕ) := by decide

theorem charge_square_trace :
    3*(2/3 : ℚ)^2 + 3*(-1/3 : ℚ)^2 + 0^2 + (-1)^2 = 8/3 := by norm_num

theorem paper_trace_ratio : (1/2 : ℚ) / (8/3) = 3/16 := by norm_num

/-- If T3 acts on the same three colored doublets and one lepton doublet,
its trace includes the colored doublets as well. -/
theorem all_doublets_trace_ratio :
    (3*((1/2 : ℚ)^2 + (-1/2)^2) + ((1/2)^2 + (-1/2)^2)) /
      (3*(2/3)^2 + 3*(-1/3)^2 + 0^2 + (-1)^2) = 3/4 := by norm_num

end Particles.ChargeArithmetic
