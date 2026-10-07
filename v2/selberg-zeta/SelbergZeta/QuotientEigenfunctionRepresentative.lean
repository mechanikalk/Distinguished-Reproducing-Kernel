import SelbergZeta.QuotientSmoothEigenfunctions
import SelbergZeta.SmoothRepresentativeGluing

/-! Global smooth automorphic representatives of weak quotient eigenvectors.
The patching step is unique on overlaps and preserves the quotient L² class. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set UpperHalfPlane
open scoped ContDiff Topology

namespace SelbergZeta

theorem hyperbolic_volume_openPos : (volume : Measure ℍ).IsOpenPosMeasure := by
  letI : ((volume : Measure ℂ).comap UpperHalfPlane.coe).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume isOpenEmbedding_coe
  have h : (volume : Measure ℂ).comap UpperHalfPlane.coe ≪ (volume : Measure ℍ) := by
    rw [hyperbolic_euclideanMeasure_eq]
    exact withDensity_absolutelyContinuous _ _
  exact h.isOpenPosMeasure

/-- A.e. equality in upper-half-plane coordinates transfers to hyperbolic
volume, with its actual density. -/
theorem euclidean_ae_to_hyperbolic {f g : ℂ → ℂ}
    (h : f =ᵐ[(volume : Measure ℂ).restrict {w : ℂ | 0 < w.im}] g) :
    (fun z : ℍ ↦ f z) =ᵐ[(volume : Measure ℍ)] (fun z : ℍ ↦ g z) := by
  have hp : MeasurePreserving UpperHalfPlane.coe ((volume : Measure ℂ).comap UpperHalfPlane.coe)
      ((volume : Measure ℂ).restrict {w : ℂ | 0 < w.im}) := by
    refine ⟨measurable_coe, ?_⟩
    rw [measurableEmbedding_coe.map_comap, UpperHalfPlane.range_coe]
  have hh := hp.quasiMeasurePreserving.ae h
  rw [UpperHalfPlane.volume_def]
  exact (withDensity_absolutelyContinuous _ _).ae_eq hh

/-- The unique smooth representative of an automorphic L² lift remains
pointwise automorphic, including on the sides of a fundamental domain. -/
theorem smooth_automorphic_representative_invariant
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ) (F : ℂ → ℂ)
    (hF : ContDiffOn ℝ ∞ F {w : ℂ | 0 < w.im})
    (he : quotientLiftCoordinates (G := Γ) q =ᵐ[volume.restrict {w : ℂ | 0 < w.im}] F)
    (g : Γ) (z : ℍ) : F (g • z : ℍ) = F z := by
  letI := hyperbolic_volume_openPos
  have hc : Continuous (fun z : ℍ ↦ F z) :=
    hF.continuousOn.comp_continuous continuous_coe (fun z ↦ z.im_pos)
  have hh : (fun z : ℍ ↦ q (Quotient.mk _ z)) =ᵐ[volume] (fun z : ℍ ↦ F z) := by
    simpa only [quotientLiftCoordinates, UpperHalfPlane.ofComplex_apply] using euclidean_ae_to_hyperbolic he
  have hg := (measurePreserving_smul g (volume : Measure ℍ)).quasiMeasurePreserving.ae hh
  have heq : (fun z : ℍ ↦ F (g • z : ℍ)) =ᵐ[volume] (fun z : ℍ ↦ F z) := by
    filter_upwards [hh, hg] with w hw hgw
    rw [← hgw, ← hw, quotient_lift_invariant q g w]
  have hgcont : Continuous (fun z : ℍ ↦ (g • z : ℍ).coe) := by
    have ht := (subgroup_action_contDiff Γ g).continuousOn.comp_continuous continuous_coe
      (fun z : ℍ ↦ z.im_pos)
    simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using ht
  have hFc : Continuous (fun z : ℍ ↦ F (g • z : ℍ)) :=
    hF.continuousOn.comp_continuous hgcont (fun z ↦ (g • z : ℍ).im_pos)
  exact congrFun (Measure.eq_of_ae_eq heq hFc hc) z

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
  {D : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
  (hDc : IsCompact (closure D))
  (hDo : IsOpen D) (hdisj : ∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' D) D)
  [IsFiniteMeasure (volume.restrict D)]

include hD hDc in
/-- Every eigenvector of the constructed variational quotient Laplacian has
a single smooth automorphic representative in exactly the same quotient L²
class. Smoothness, automorphy, and the local PDE are not assumed. -/
theorem quotientWeakEigenfunction_smooth_representative
    (x : Lp ℂ 2 (orbitMeasure (G := Γ) volume D)) (ev : ℂ)
    (hx : ∃ hx : x ∈ (quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj).domain,
      quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj ⟨x, hx⟩ = ev • x) :
    ∃ q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ,
      ContDiffOn ℝ ∞ (quotientLiftCoordinates (G := Γ) q) {w : ℂ | 0 < w.im} ∧
      x =ᵐ[orbitMeasure (G := Γ) volume D] q := by
  obtain ⟨F, hF, he⟩ := smooth_representative_of_local (quotientLiftCoordinates (G := Γ) x)
    (quotientWeakEigenfunction_local_smooth Γ hD hDc hDo hdisj x ev hx)
  have hFi := smooth_automorphic_representative_invariant Γ x F hF he
  let q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ := Quotient.lift (fun z : ℍ ↦ F z) (by
    rintro z w ⟨g, rfl⟩
    exact hFi g w)
  have hcont : Continuous (fun z : ℍ ↦ F z) :=
    hF.continuousOn.comp_continuous continuous_coe (fun z ↦ z.im_pos)
  have hqm : Measurable q := measurable_from_quotient.mpr hcont.measurable
  refine ⟨q, ?_, ?_⟩
  · apply hF.congr
    intro w hw
    change F (UpperHalfPlane.ofComplex w : ℍ) = F w
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  · change ∀ᵐ y ∂(volume.restrict D).map (Quotient.mk (MulAction.orbitRel Γ ℍ)), x y = q y
    apply (ae_map_iff measurable_quotient_mk''.aemeasurable
      (measurableSet_eq_fun (Lp.stronglyMeasurable x).measurable hqm)).mpr
    have hh := euclidean_ae_to_hyperbolic he
    apply ae_restrict_of_ae
    simpa only [quotientLiftCoordinates, UpperHalfPlane.ofComplex_apply] using hh

end SelbergZeta
