import SelbergZeta.AbelTransform
import SelbergZeta.HyperbolicCoordinates

/-!
The explicit hyperbolic orbital term in Selberg's normalization. This evaluates
the actual upper-half-plane integral for a dilation of length t over a strip of
logarithmic height L. Applying this to every conjugacy class still requires
geometric conjugacy and centralizer classification. No spectral trace or zeta
identification is assumed or claimed here.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory UpperHalfPlane Set

namespace SelbergZeta

def hyperbolicOffset (t : ℝ) : ℝ := Real.exp t + Real.exp (-t) - 2

def hyperbolicDenominator (t : ℝ) : ℝ := Real.exp (t / 2) - Real.exp (-t / 2)

def selbergTransformG (Φ : ℝ → ℂ) (t : ℝ) : ℂ := abelTransform Φ (hyperbolicOffset t)

theorem hyperbolicDenominator_pos {t : ℝ} (ht : 0 < t) :
    0 < hyperbolicDenominator t := by
  apply sub_pos.mpr
  apply Real.exp_lt_exp.mpr
  linarith

theorem hyperbolicDenominator_sq (t : ℝ) :
    hyperbolicDenominator t ^ 2 = hyperbolicOffset t := by
  have hp : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hn : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hm : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  dsimp [hyperbolicDenominator, hyperbolicOffset]
  nlinarith

theorem hyperbolicOffset_dilation (t : ℝ) :
    (Real.exp t - 1) ^ 2 / Real.exp t = hyperbolicOffset t := by
  unfold hyperbolicOffset
  rw [Real.exp_neg]
  field_simp
  ring

theorem selbergTransformG_even (Φ : ℝ → ℂ) (t : ℝ) :
    selbergTransformG Φ (-t) = selbergTransformG Φ t := by
  simp only [selbergTransformG, hyperbolicOffset, neg_neg, add_comm]

/-- The normal-form orbital integral equals L g(t)/(exp(t/2)-exp(-t/2)).
Both integrability assumptions concern explicit integrands and no orbital value
or spectral identity is supplied as a hypothesis. -/
theorem hyperbolic_dilation_orbital_integral (Φ : ℝ → ℂ) {t L : ℝ}
    (ht : 0 < t) (hL : 0 ≤ L)
    (hi : IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ •
      Φ (hyperbolicOffset t * (1 + (p.1 / p.2) ^ 2)))
      (univ ×ˢ Ioc 1 (Real.exp L)) volume)
    (hA : Integrable (fun x : ℝ ↦ Φ (hyperbolicOffset t + x ^ 2))) :
    (∫ z in {z : ℍ | z.im ∈ Ioc 1 (Real.exp L)},
      Φ (pointPairVariable z ((⟨Real.exp t, Real.exp_pos t⟩ : {r : ℝ // 0 < r}) • z))) =
      (L / hyperbolicDenominator t) • selbergTransformG Φ t := by
  have hs : MeasurableSet {z : ℍ | z.im ∈ Ioc 1 (Real.exp L)} :=
    measurableSet_Ioc.preimage continuous_im.measurable
  have he : (∫ z in {z : ℍ | z.im ∈ Ioc 1 (Real.exp L)},
      Φ (pointPairVariable z ((⟨Real.exp t, Real.exp_pos t⟩ : {r : ℝ // 0 < r}) • z))) =
      ∫ z in {z : ℍ | z.im ∈ Ioc 1 (Real.exp L)},
        Φ (hyperbolicOffset t * (1 + (z.re / z.im) ^ 2)) := by
    apply setIntegral_congr_fun hs
    intro z _hz
    dsimp only
    rw [pointPairVariable_dilation, hyperbolicOffset_dilation]
  rw [he]
  change (∫ z in {z : ℍ | z.im ∈ Ioc 1 (Real.exp L)},
    Φ (hyperbolicOffset t * (1 + ((z : ℂ).re / (z : ℂ).im) ^ 2))) = _
  rw [hyperbolic_strip_coordinates (fun w : ℂ ↦
    Φ (hyperbolicOffset t * (1 + (w.re / w.im) ^ 2))) (by norm_num) hi]
  change (∫ y in Ioc 1 (Real.exp L), ∫ x : ℝ,
    (y ^ 2)⁻¹ • Φ (hyperbolicOffset t * (1 + (x / y) ^ 2))) = _
  rw [← intervalIntegral.integral_of_le (Real.one_le_exp_iff.mpr hL),
    ← hyperbolicDenominator_sq t,
    hyperbolic_strip_integral Φ (hyperbolicDenominator_pos ht) L,
    hyperbolicDenominator_sq t, ← abelTransform_eq_radialAbel Φ _ hA]
  rfl

end SelbergZeta
