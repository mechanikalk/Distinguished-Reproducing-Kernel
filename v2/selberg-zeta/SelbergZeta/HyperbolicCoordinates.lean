import SelbergZeta.HyperbolicIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp

/-!
Coordinate integration for the actual invariant upper-half-plane measure.
This supplies the measure-theoretic link from orbital integrals on ℍ to
Lebesgue integrals with density y⁻², including the Fubini hypotheses.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory UpperHalfPlane Set
open scoped NNReal

namespace SelbergZeta

theorem hyperbolic_setIntegral_coe (F : ℂ → ℂ) {s : Set ℍ} (hs : MeasurableSet s) :
    (∫ z in s, F (z : ℂ)) =
      ∫ w : ℂ in UpperHalfPlane.coe '' s, (w.im ^ 2)⁻¹ • F w := by
  have hw : Measurable (fun z : ℍ ↦ (1 / (⟨z.im, z.im_pos.le⟩ : ℝ≥0)) ^ 2) := by
    apply measurable_coe_nnreal_real_iff.mp
    change Measurable (fun z : ℍ ↦ (1 / z.im) ^ 2)
    exact (measurable_const.div continuous_im.measurable).pow_const 2
  rw [UpperHalfPlane.volume_def, setIntegral_withDensity_eq_setIntegral_smul hw _ hs]
  have hm : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
  have ht := hm.setIntegral_image_emb measurableEmbedding_coe
    (fun w : ℂ ↦ (w.im ^ 2)⁻¹ • F w) s
  rw [Measure.restrict_restrict (measurableEmbedding_coe.measurableSet_image.mpr hs),
    inter_eq_left.mpr (image_subset_range _ _)] at ht
  rw [ht]
  apply setIntegral_congr_fun hs
  intro z _hz
  change ((1 / z.im) ^ 2 : ℝ) • F (z : ℂ) = (z.im ^ 2)⁻¹ • F (z : ℂ)
  simp only [one_div, inv_pow]

theorem upperHalfPlane_image_height_strip {a b : ℝ} (ha : 0 < a) :
    UpperHalfPlane.coe '' {z : ℍ | z.im ∈ Ioc a b} = {z : ℂ | z.im ∈ Ioc a b} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    exact ⟨⟨z, ha.trans hz.1⟩, hz, rfl⟩

/-- Fubini in upper-half-plane coordinates; the integrability premise concerns
the original density-weighted integrand, not a precomputed orbital value. -/
theorem hyperbolic_strip_coordinates (F : ℂ → ℂ) {a b : ℝ} (ha : 0 < a)
    (hi : IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ •
      F (Complex.measurableEquivRealProd.symm p)) (univ ×ˢ Ioc a b) volume) :
    (∫ z in {z : ℍ | z.im ∈ Ioc a b}, F (z : ℂ)) =
      ∫ y in Ioc a b, ∫ x : ℝ, (y ^ 2)⁻¹ •
        F (Complex.measurableEquivRealProd.symm (x, y)) := by
  have hstrip : MeasurableSet {z : ℍ | z.im ∈ Ioc a b} :=
    measurableSet_Ioc.preimage continuous_im.measurable
  rw [hyperbolic_setIntegral_coe F hstrip,
    upperHalfPlane_image_height_strip ha]
  have ht := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ • F (Complex.measurableEquivRealProd.symm p))
    (univ ×ˢ Ioc a b)
  have hs : Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ Ioc a b) =
      {z : ℂ | z.im ∈ Ioc a b} := by ext z; simp
  rw [hs] at ht
  have he (w : ℂ) : Complex.measurableEquivRealProd.symm (w.re, w.im) = w := rfl
  simp only [Complex.measurableEquivRealProd_apply, he] at ht
  rw [ht]
  change (∫ p in univ ×ˢ Ioc a b, (p.2 ^ 2)⁻¹ •
    F (Complex.measurableEquivRealProd.symm p) ∂volume.prod volume) = _
  change IntegrableOn _ _ (volume.prod volume) at hi
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hi
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  exact integral_prod_symm _ hi

end SelbergZeta
