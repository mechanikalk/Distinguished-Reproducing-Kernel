import SelbergZeta.HyperbolicCoordinates
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
Green's identity for the actual hyperbolic differential expression on compactly
supported test functions in the upper half-plane. The cancellation of the
hyperbolic density and the Laplacian's `y²` factor is explicit. This is a local
identity; descent, completion of the quotient energy space, and Rellich
compactness are not inferred from it.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set UpperHalfPlane

namespace SelbergZeta

def coordinateDerivative (f : ℝ × ℝ → ℂ) (e p : ℝ × ℝ) : ℂ := fderiv ℝ f p e

theorem coordinateDerivative_contDiff {f : ℝ × ℝ → ℂ} {n m : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (e : ℝ × ℝ) :
    ContDiff ℝ m (coordinateDerivative f e) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

def coordinateLaplacian (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  coordinateDerivative (coordinateDerivative f (1, 0)) (1, 0) p +
    coordinateDerivative (coordinateDerivative f (0, 1)) (0, 1) p

theorem coordinateDerivative_horizontal {f : ℝ × ℝ → ℂ}
    (hf : Differentiable ℝ f) (x y : ℝ) :
    deriv (fun t : ℝ ↦ f (t, y)) x = coordinateDerivative f (1, 0) (x, y) := by
  exact ((hf (x, y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv

theorem coordinateDerivative_vertical {f : ℝ × ℝ → ℂ}
    (hf : Differentiable ℝ f) (x y : ℝ) :
    deriv (fun t : ℝ ↦ f (x, t)) y = coordinateDerivative f (0, 1) (x, y) := by
  exact ((hf (x, y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv

/-- The Frechet-coordinate expression is the paper's coordinate Laplacian. -/
theorem hyperbolicLaplacian_eq_coordinate {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (x y : ℝ) :
    hyperbolicLaplacian (fun a b ↦ f (a, b)) x y =
      (y : ℂ) ^ 2 * coordinateLaplacian f (x, y) := by
  have hd := hf.differentiable (by norm_num)
  have hx := (coordinateDerivative_contDiff hf (m := 1) (by norm_num) (1, 0)).differentiable
    (by norm_num)
  have hy := (coordinateDerivative_contDiff hf (m := 1) (by norm_num) (0, 1)).differentiable
    (by norm_num)
  have ex : (fun a ↦ deriv (fun b ↦ f (b, y)) a) =
      fun a ↦ coordinateDerivative f (1, 0) (a, y) :=
    funext fun a ↦ coordinateDerivative_horizontal hd a y
  have ey : deriv (fun b ↦ f (x, b)) =
      fun b ↦ coordinateDerivative f (0, 1) (x, b) :=
    funext fun b ↦ coordinateDerivative_vertical hd x b
  unfold hyperbolicLaplacian coordinateLaplacian
  rw [ex, ey, coordinateDerivative_horizontal hx, coordinateDerivative_vertical hy]

/-- One directional integration by parts, with all integrability derived from
smoothness and compact support of the first test function. -/
theorem coordinateDerivative_green {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f)
    (e : ℝ × ℝ) :
    (∫ p : ℝ × ℝ, star (f p) *
      coordinateDerivative (coordinateDerivative g e) e p) =
      - ∫ p : ℝ × ℝ, star (coordinateDerivative f e p) * coordinateDerivative g e p := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  have hdf : ContDiff ℝ 1 (coordinateDerivative f e) :=
    coordinateDerivative_contDiff hf (by norm_num) e
  have hdg : ContDiff ℝ 1 (coordinateDerivative g e) :=
    coordinateDerivative_contDiff hg (by norm_num) e
  have hddg : Continuous (coordinateDerivative (coordinateDerivative g e) e) :=
    (coordinateDerivative_contDiff hdg (m := 0) (by norm_num) e).continuous
  have hsf : HasCompactSupport (fun p ↦ star (f p)) :=
    hfc.comp_left (map_zero (starRingEnd ℂ))
  have hsdf : HasCompactSupport (fun p ↦ star (coordinateDerivative f e p)) :=
    (hfc.fderiv_apply ℝ e).comp_left (map_zero (starRingEnd ℂ))
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := B)
    (μ := (volume : Measure (ℝ × ℝ))) (v := e) (f := f) (g := coordinateDerivative g e)
    ((hdf.continuous.star.mul hdg.continuous).integrable_of_hasCompactSupport hsdf.mul_right)
    ((hf.continuous.star.mul hddg).integrable_of_hasCompactSupport hsf.mul_right)
    ((hf.continuous.star.mul hdg.continuous).integrable_of_hasCompactSupport hsf.mul_right)
    (fun p _ ↦ hf.differentiable (by norm_num) p)
    (fun p _ ↦ hdg.differentiable (by norm_num) p)

def dirichletDensity (f g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  star (coordinateDerivative f (1, 0) p) * coordinateDerivative g (1, 0) p +
    star (coordinateDerivative f (0, 1) p) * coordinateDerivative g (0, 1) p

theorem coordinateLaplacian_green {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f) :
    (∫ p : ℝ × ℝ, star (f p) * coordinateLaplacian g p) =
      - ∫ p : ℝ × ℝ, dirichletDensity f g p := by
  have hd (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ 2 F) (e : ℝ × ℝ) :
      ContDiff ℝ 1 (coordinateDerivative F e) :=
    coordinateDerivative_contDiff hF (by norm_num) e
  have hsf : HasCompactSupport (fun p ↦ star (f p)) :=
    hfc.comp_left (map_zero (starRingEnd ℂ))
  have hi (e : ℝ × ℝ) : Integrable (fun p ↦ star (f p) *
      coordinateDerivative (coordinateDerivative g e) e p) :=
    (hf.continuous.star.mul
      (coordinateDerivative_contDiff (hd g hg e) (m := 0) (by norm_num) e).continuous).integrable_of_hasCompactSupport
        hsf.mul_right
  have he (e : ℝ × ℝ) : Integrable (fun p ↦
      star (coordinateDerivative f e p) * coordinateDerivative g e p) :=
    ((hd f hf e).continuous.star.mul (hd g hg e).continuous).integrable_of_hasCompactSupport
      ((hfc.fderiv_apply ℝ e).comp_left (map_zero (starRingEnd ℂ))).mul_right
  simp only [coordinateLaplacian, mul_add, dirichletDensity]
  rw [integral_add (hi _) (hi _), integral_add (he _) (he _),
    coordinateDerivative_green hf hg hfc, coordinateDerivative_green hf hg hfc]
  ring

/-- Coordinate change for the hyperbolic integral, before applying Fubini. -/
theorem hyperbolic_integral_realProd (F : ℝ × ℝ → ℂ) :
    (∫ z : ℍ, F (z.re, z.im)) =
      ∫ p : ℝ × ℝ in univ ×ˢ Ioi 0, (p.2 ^ 2)⁻¹ • F p := by
  have ht := hyperbolic_setIntegral_coe (fun w : ℂ ↦ F (w.re, w.im)) MeasurableSet.univ
  rw [setIntegral_univ, image_univ, UpperHalfPlane.range_coe] at ht
  change (∫ z : ℍ, F ((z : ℂ).re, (z : ℂ).im)) = _
  rw [ht]
  have hm := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ • F p) (univ ×ˢ Ioi 0)
  have hs : Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ Ioi 0) =
      upperHalfPlaneSet := by ext z; simp
  rw [hs] at hm
  exact hm

/-- Green's identity with actual hyperbolic area and the paper's Laplacian sign.
The first test function has compact support contained in the upper half-plane. -/
theorem hyperbolicLaplacian_green {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f)
    (hpos : Function.support f ⊆ univ ×ˢ Ioi (0 : ℝ)) :
    (∫ z : ℍ, star (f (z.re, z.im)) *
      hyperbolicLaplacian (fun x y ↦ g (x, y)) z.re z.im) =
      - ∫ p : ℝ × ℝ, dirichletDensity f g p := by
  rw [hyperbolic_integral_realProd
    (fun p ↦ star (f p) * hyperbolicLaplacian (fun x y ↦ g (x, y)) p.1 p.2)]
  have he : (∫ p : ℝ × ℝ in univ ×ˢ Ioi 0, (p.2 ^ 2)⁻¹ •
      (star (f p) * hyperbolicLaplacian (fun x y ↦ g (x, y)) p.1 p.2)) =
      ∫ p : ℝ × ℝ in univ ×ˢ Ioi 0, star (f p) * coordinateLaplacian g p := by
    apply setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi)
    intro p hp
    have hy : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp.2)
    dsimp only
    rw [hyperbolicLaplacian_eq_coordinate hg, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_pow]
    field_simp
  rw [he, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact coordinateLaplacian_green hf hg hfc
  · intro p hp
    have hz : f p = 0 := by
      by_contra hn
      exact hp (hpos hn)
    simp [hz]

end SelbergZeta
