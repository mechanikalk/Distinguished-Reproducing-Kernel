import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith

/-!
# The Gaussian rational field inside ℂ

Both coordinates of a Gaussian rational are rational numbers. The
coordinate formulas for inversion use their sum of squares and keep
the result inside the field. A positive real square in this field must
have rational square root, ruling out 2 and 3. Multiplication by i
also rules out a square root of −3.
-/

noncomputable section

namespace CompactDualSpectrum.Direct

/-- The Gaussian rationals as a subfield of the complex numbers. -/
def K : Subfield ℂ where
  carrier := {x | ∃ a b : ℚ, x.re = a ∧ x.im = b}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩
    exact ⟨a+c, b+d, by simp [ha, hb, hc, hd]⟩
  neg_mem' := by
    rintro x ⟨a, b, ha, hb⟩
    exact ⟨-a, -b, by simp [ha, hb]⟩
  mul_mem' := by
    rintro x y ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩
    exact ⟨a*c-b*d, a*d+b*c, by simp [Complex.mul_re, Complex.mul_im, ha, hb, hc, hd]⟩
  inv_mem' := by
    rintro x ⟨a, b, ha, hb⟩
    exact ⟨a/(a*a+b*b), -b/(a*a+b*b), by
      simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, ha, hb]⟩

theorem gauss_mem (a b : ℚ) : (a : ℂ) + (b : ℂ) * Complex.I ∈ K :=
  ⟨a, b, by simp⟩

theorem mem_K_iff {x : ℂ} :
    x ∈ K ↔ ∃ a b : ℚ, x = (a : ℂ) + (b : ℂ) * Complex.I := by
  constructor
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨a, b, Complex.ext (by simp [ha]) (by simp [hb])⟩
  · rintro ⟨a, b, rfl⟩
    exact gauss_mem a b

theorem star_mem {x : ℂ} (hx : x ∈ K) : star x ∈ K := by
  obtain ⟨a, b, ha, hb⟩ := hx
  exact ⟨a, -b, by simp [Complex.star_def, ha, hb]⟩

/-- A square root of a positive real number is real, hence rational in K. -/
theorem no_sqrt_irrational {x : ℂ} (hx : x ∈ K) {t : ℝ} (ht : 0 < t)
    (hi : Irrational (Real.sqrt t)) : x^2 ≠ (t : ℂ) := by
  intro he
  obtain ⟨a, _, ha, _⟩ := hx
  have hr := congrArg Complex.re he
  have him := congrArg Complex.im he
  rw [sq, Complex.mul_re, Complex.ofReal_re] at hr
  rw [sq, Complex.mul_im, Complex.ofReal_im, mul_comm x.im, ← two_mul] at him
  have hne : x.re ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hr
    nlinarith [sq_nonneg x.im]
  have hz : x.im = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp him).resolve_left two_ne_zero)).resolve_left hne
  rw [hz, mul_zero, sub_zero, ← sq, ha] at hr
  apply hi.ne_rat |a|
  rw [← hr, Real.sqrt_sq_eq_abs, Rat.cast_abs]

theorem no_sqrt_two {x : ℂ} (hx : x ∈ K) : x^2 ≠ 2 := by
  simpa only [Complex.ofReal_ofNat] using
    no_sqrt_irrational hx (by norm_num : (0 : ℝ) < 2) irrational_sqrt_two

theorem no_sqrt_three {x : ℂ} (hx : x ∈ K) : x^2 ≠ 3 := by
  have hi : Irrational (Real.sqrt 3) := by simpa using Nat.prime_three.irrational_sqrt
  simpa only [Complex.ofReal_ofNat] using
    no_sqrt_irrational hx (by norm_num : (0 : ℝ) < 3) hi

theorem no_sqrt_neg_three {x : ℂ} (hx : x ∈ K) : x^2 ≠ -3 := by
  intro he
  have hI : Complex.I ∈ K := by simpa using gauss_mem 0 1
  apply no_sqrt_three (K.mul_mem hx hI)
  rw [mul_pow, he, Complex.I_sq]
  ring

#print axioms gauss_mem
#print axioms mem_K_iff
#print axioms star_mem
#print axioms no_sqrt_two
#print axioms no_sqrt_neg_three

end CompactDualSpectrum.Direct
