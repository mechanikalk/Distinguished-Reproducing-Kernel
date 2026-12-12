import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! A Gaussian prime-power shift across the midpoint of a doubled log window.
The prime shift d = m log N(p) enters here only through positivity of d.
Tests are extended by zero. -/
noncomputable section
open Set MeasureTheory
open scoped Interval
namespace CompactDualSpectrum

/-- On the right half-window the negatively shifted reflection cannot overlap
the original packet. -/
theorem reflected_backward_product_eq_zero {f : ℝ → ℂ} {X d : ℝ}
    (hf : Function.support f ⊆ Ioo 0 X) (hd : 0 < d) (x : ℝ) :
    star (f x) * f (-(x + d)) = 0 := by
  by_cases hx : f x = 0
  · simp [hx]
  · have hxpos := (hf hx).1
    have hoff : f (-(x + d)) = 0 := by
      by_contra h
      have := (hf h).1
      linarith
    rw [hoff, mul_zero]

/-- The support of the surviving reflection term is precisely localized
by the two translated half-window constraints. -/
theorem reflected_forward_product_support {f : ℝ → ℂ} {X d : ℝ}
    (hf : Function.support f ⊆ Ioo 0 X) :
    Function.support (fun x : ℝ ↦ star (f x) * f (d - x)) ⊆
      Ioo (max 0 (d - X)) (min X d) := by
  intro x hx
  change star (f x) * f (d - x) ≠ 0 at hx
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hx
  have h₃ : f x ≠ 0 := by
    intro heq
    exact h₁ (by simp [heq])
  obtain ⟨hxpos, hxX⟩ := hf h₃
  obtain ⟨hypos, hyX⟩ := hf h₂
  exact ⟨max_lt hxpos (by linarith), lt_min hxX (by linarith)⟩

/-- For T_d h(x) = h(x-d) and h(x) = f(-x), the sum of the actual Bochner
integrals pairing f with T_d h and T_{-d} h is the indicated Hankel integral.
The statement holds in particular for smooth compactly supported tests. -/
theorem reflected_prime_translate_pairing {f : ℝ → ℂ} {X d : ℝ}
    (hf : Function.support f ⊆ Ioo 0 X) (hd : 0 < d) :
    (∫ x : ℝ, star (f x) * f (-(x - d))) +
      (∫ x : ℝ, star (f x) * f (-(x + d))) =
      ∫ x in Ioo (max 0 (d - X)) (min X d), star (f x) * f (d - x) := by
  simp only [neg_sub, reflected_backward_product_eq_zero hf hd, integral_zero, add_zero]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioo (max 0 (d - X)) (min X d)
  · simp [hx]
  · rw [indicator_of_notMem hx]
    exact Classical.not_not.mp (fun hn ↦ hx (reflected_forward_product_support hf hn))

/-- A prime shift at least as long as the doubled half-window contributes
zero to the reflected cross form. -/
theorem reflected_prime_translate_pairing_eq_zero {f : ℝ → ℂ} {X d : ℝ}
    (hf : Function.support f ⊆ Ioo 0 X) (hd : 0 < d) (hfar : 2 * X ≤ d) :
    (∫ x : ℝ, star (f x) * f (-(x - d))) +
      (∫ x : ℝ, star (f x) * f (-(x + d))) = 0 := by
  rw [reflected_prime_translate_pairing hf hd]
  have h : min X d ≤ max 0 (d - X) :=
    (min_le_left X d).trans ((show X ≤ d - X by linarith).trans (le_max_right _ _))
  simp [Ioo_eq_empty_of_le h]


/-- On the overlap of a half-window with its reflection about d/2, both
parity signs have an exact square formula. The endpoints satisfy a+b=d. -/
theorem reflected_overlap_squares (f : ℝ → ℂ) (hf : Continuous f) (a b d : ℝ)
    (hd : a + b = d) :
    let energy := ∫ x in a..b, Complex.normSq (f x)
    let cross := ∫ x in a..b, (star (f x) * f (d-x)).re
    (∫ x in a..b, Complex.normSq (f x + f (d-x))) = 2 * energy + 2 * cross ∧
    (∫ x in a..b, Complex.normSq (f x - f (d-x))) = 2 * energy - 2 * cross := by
  dsimp only
  have hc : Continuous (fun x : ℝ => f (d-x)) := hf.comp (continuous_const.sub continuous_id)
  let E := fun x : ℝ => Complex.normSq (f x)
  let D := fun x : ℝ => Complex.normSq (f (d-x))
  let K := fun x : ℝ => (star (f x) * f (d-x)).re
  have hE : Continuous E := Complex.continuous_normSq.comp hf
  have hD : Continuous D := Complex.continuous_normSq.comp hc
  have hK : Continuous K := Complex.continuous_re.comp (hf.star.mul hc)
  have hmass : (∫ x in a..b, D x) = ∫ x in a..b, E x := by
    change (∫ x in a..b, E (d-x)) = _
    rw [intervalIntegral.integral_comp_sub_left, show d-b = a by linarith,
      show d-a = b by linarith]
  have hadd (x : ℝ) : Complex.normSq (f x + f (d-x)) = E x + D x + 2 * K x := by
    simp only [E, D, K, Complex.normSq_add, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hsub (x : ℝ) : Complex.normSq (f x - f (d-x)) = E x + D x - 2 * K x := by
    simp only [E, D, K, Complex.normSq_sub, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hsum : IntervalIntegrable (fun x ↦ E x + D x) volume a b :=
    (hE.add hD).intervalIntegrable _ _
  have hcross : IntervalIntegrable (fun x ↦ 2 * K x) volume a b :=
    (continuous_const.mul hK).intervalIntegrable _ _
  constructor
  · simp_rw [hadd]
    rw [intervalIntegral.integral_add hsum hcross,
      intervalIntegral.integral_add (hE.intervalIntegrable ..) (hD.intervalIntegrable ..),
      hmass, intervalIntegral.integral_const_mul]
    change _ = 2 * (∫ x in a..b, E x) + 2 * ∫ x in a..b, K x
    ring
  · simp_rw [hsub]
    rw [intervalIntegral.integral_sub hsum hcross,
      intervalIntegral.integral_add (hE.intervalIntegrable ..) (hD.intervalIntegrable ..),
      hmass, intervalIntegral.integral_const_mul]
    change _ = 2 * (∫ x in a..b, E x) - 2 * ∫ x in a..b, K x
    ring


/-- The real part of the reflected pairing costs at most the energy in the
actual overlap. This is uniform in the packet and valid for each active edge. -/
theorem reflected_prime_overlap_bound (f : ℝ → ℂ) (hf : Continuous f)
    {X d : ℝ} (hd : 0 < d) (hwithin : d ≤ 2 * X) :
    let a := max 0 (d-X)
    let b := min X d
    |∫ x in a..b, (star (f x) * f (d-x)).re| ≤ ∫ x in a..b, Complex.normSq (f x) := by
  dsimp only
  have hX : 0 < X := by linarith
  have hab : max 0 (d-X) ≤ min X d := by
    exact max_le (le_min hX.le hd.le) (le_min (by linarith) (by linarith))
  have hmid : max 0 (d-X) + min X d = d := by
    rcases le_total d X with h | h
    · rw [max_eq_left (by linarith), min_eq_right h, zero_add]
    · rw [max_eq_right (by linarith), min_eq_left h, sub_add_cancel]
  obtain ⟨hsum, hdiff⟩ := reflected_overlap_squares f hf _ _ d hmid
  have hp := intervalIntegral.integral_nonneg (μ := volume) hab
    (fun x _ ↦ Complex.normSq_nonneg (f x + f (d-x)))
  have hm := intervalIntegral.integral_nonneg (μ := volume) hab
    (fun x _ ↦ Complex.normSq_nonneg (f x - f (d-x)))
  rw [hsum] at hp
  rw [hdiff] at hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.reflected_backward_product_eq_zero
#print axioms CompactDualSpectrum.reflected_forward_product_support
#print axioms CompactDualSpectrum.reflected_prime_translate_pairing
#print axioms CompactDualSpectrum.reflected_prime_translate_pairing_eq_zero
#print axioms CompactDualSpectrum.reflected_overlap_squares
#print axioms CompactDualSpectrum.reflected_prime_overlap_bound
