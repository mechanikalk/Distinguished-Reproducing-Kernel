import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Algebraic coverage of the already fixed complex carrier by its full unit
phase family. This legacy comparison imports Mathlib explicitly. It does not
construct the phase carrier from nothing or derive a complex completion. -/
namespace Concise.NativeFullPhaseCoverage
open Complex

noncomputable section

def UnitPhase (z : ℂ) : Prop := star z * z = 1

def cayley (r : ℝ) : ℂ := ((r : ℂ) - I) / ((r : ℂ) + I)

theorem cayley_denominator_ne_zero (r : ℝ) : (r : ℂ) + I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi

theorem cayley_numerator_ne_zero (r : ℝ) : (r : ℂ) - I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi

theorem cayley_unit (r : ℝ) : UnitPhase (cayley r) := by
  unfold UnitPhase cayley
  simp only [star_div₀,star_sub,star_add,Complex.star_def,Complex.conj_ofReal,
    Complex.conj_I,sub_neg_eq_add,← sub_eq_add_neg]
  field_simp [cayley_denominator_ne_zero r,cayley_numerator_ne_zero r]
  <;> ring

theorem one_sub_cayley_ne_zero (r : ℝ) : 1 - cayley r ≠ 0 := by
  intro h
  have hu : cayley r = 1 := (sub_eq_zero.mp h).symm
  have he : (r : ℂ) - I = (r : ℂ) + I :=
    (div_eq_one_iff_eq (cayley_denominator_ne_zero r)).mp hu
  have hi := congrArg Complex.im he
  norm_num at hi

theorem recover_real (r : ℝ) :
    (r : ℂ) = I * (1 + cayley r) / (1 - cayley r) := by
  apply (eq_div_iff (one_sub_cayley_ne_zero r)).mpr
  unfold cayley
  field_simp [cayley_denominator_ne_zero r]
  ring_nf

theorem imaginary_unit_phase : UnitPhase I := by
  simp [UnitPhase,Complex.star_def]

/-- Every real coordinate is a finite expression in one Cayley phase and I. -/
theorem real_in_phase_closure (P : ℂ → Prop)
    (hone : P 1) (hneg : ∀ a, P a → P (-a))
    (hadd : ∀ a b, P a → P b → P (a+b))
    (hmul : ∀ a b, P a → P b → P (a*b))
    (hinv : ∀ a, P a → P a⁻¹)
    (hphase : ∀ a, UnitPhase a → P a) (r : ℝ) : P (r : ℂ) := by
  rw [recover_real,div_eq_mul_inv]
  exact hmul _ _ (hmul _ _ (hphase I imaginary_unit_phase)
    (hadd _ _ hone (hphase _ (cayley_unit r))))
    (hinv _ (hadd _ _ hone (hneg _ (hphase _ (cayley_unit r)))))

/-- The whole complex carrier is covered when its full unit-phase family is
already available. No square-root selection or completion argument is used. -/
theorem unit_phase_generates_complex (P : ℂ → Prop)
    (hone : P 1) (hneg : ∀ a, P a → P (-a))
    (hadd : ∀ a b, P a → P b → P (a+b))
    (hmul : ∀ a b, P a → P b → P (a*b))
    (hinv : ∀ a, P a → P a⁻¹)
    (hphase : ∀ a, UnitPhase a → P a) (z : ℂ) : P z := by
  have hr := real_in_phase_closure P hone hneg hadd hmul hinv hphase z.re
  have hi := real_in_phase_closure P hone hneg hadd hmul hinv hphase z.im
  have h := hadd _ _ hr (hmul _ _ (hphase I imaginary_unit_phase) hi)
  simpa only [mul_comm I,Complex.re_add_im] using h

end
end Concise.NativeFullPhaseCoverage
