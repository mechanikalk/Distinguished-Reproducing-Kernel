import SelbergZeta.QuotientSobolevInjective
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Topology.Algebra.ConstMulAction

/-!
Compactly supported smooth functions on the covering half-plane can be
periodized for a properly discontinuous smooth action. Proper discontinuity
is used to prove local finiteness of the sum. For tests supported in an open
domain with disjoint translates, periodization agrees with the original test
on the domain, including its first derivatives.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set UpperHalfPlane Filter
open scoped ContDiff Topology

namespace SelbergZeta

variable {G : Type*} [Group G] [MulAction G ℍ]

def smoothAutomorphicPeriodization (f : ℂ → ℂ) :
    Quotient (MulAction.orbitRel G ℍ) → ℂ :=
  Quotient.lift (fun z : ℍ ↦ ∑' g : G, f (g • z : ℍ)) (by
    rintro a b ⟨g, rfl⟩
    simpa only [Equiv.coe_mulRight, mul_smul] using
      (Equiv.mulRight g).tsum_eq (fun h : G ↦ f (h • b : ℍ)))

theorem smoothAutomorphicPeriodization_mk (f : ℂ → ℂ) (z : ℍ) :
    smoothAutomorphicPeriodization (G := G) f (Quotient.mk _ z) =
      ∑' g : G, f (g • z : ℍ) := rfl

theorem hyperbolicComplexTest_memLp {D : Set ℍ} {f : ℂ → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ range UpperHalfPlane.coe) :
    MemLp (fun z : ℍ ↦ f (z : ℂ)) 2 (volume.restrict D) := by
  have hK : IsCompact (UpperHalfPlane.coe ⁻¹' tsupport f) :=
    (isEmbedding_coe.isInducing.isCompact_preimage_iff hs).mpr hc
  exact (hf.comp continuous_coe).memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK fun _ hz ↦ subset_tsupport _ hz)

/-- Smoothness of the periodization follows from a locally finite sum;
convergence or smoothness of that sum is not assumed. -/
theorem smoothAutomorphicPeriodization_contDiff [ProperlyDiscontinuousSMul G ℍ]
    (ha : ∀ g : G, ContDiffOn ℝ ∞ (fun w : ℂ ↦ (g • ofComplex w : ℍ).coe)
      {w : ℂ | 0 < w.im})
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ range UpperHalfPlane.coe) :
    ContDiffOn ℝ ∞ (quotientLiftCoordinates (smoothAutomorphicPeriodization (G := G) f))
      {w : ℂ | 0 < w.im} := by
  classical
  intro w hw
  have hK : IsCompact (UpperHalfPlane.coe ⁻¹' tsupport f) :=
    (isEmbedding_coe.isInducing.isCompact_preimage_iff hs).mpr hc
  obtain ⟨V, hV, hVn⟩ := exists_compact_mem_nhds (ofComplex w)
  have hfin := finite_disjoint_inter_image (Γ := G) hV hK
  have heq : quotientLiftCoordinates (smoothAutomorphicPeriodization (G := G) f) =ᶠ[𝓝 w]
      fun v ↦ ∑ g ∈ hfin.toFinset, f (g • ofComplex v : ℍ) := by
    filter_upwards [(contMDiffAt_ofComplex (n := ∞) hw).continuousAt hVn] with v hv
    change (∑' g : G, f (g • ofComplex v : ℍ)) = _
    apply tsum_eq_sum
    intro g hg
    by_contra hfg
    apply hg
    apply hfin.mem_toFinset.mpr
    exact ⟨g • ofComplex v, ⟨ofComplex v, hv, rfl⟩, subset_tsupport f hfg⟩
  have hsum : ContDiffAt ℝ ∞ (fun v ↦ ∑ g ∈ hfin.toFinset, f (g • ofComplex v : ℍ)) w := by
    apply ContDiffAt.sum
    intro g _
    exact hf.contDiffAt.comp w ((ha g).contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hw))
  exact (hsum.congr_of_eventuallyEq heq).contDiffWithinAt

theorem smoothAutomorphicPeriodization_eq {D : Set ℍ}
    (hdisj : ∀ g : G, g ≠ 1 → Disjoint ((g • ·) '' D) D)
    {f : ℂ → ℂ} (hs : tsupport f ⊆ UpperHalfPlane.coe '' D)
    {z : ℍ} (hz : z ∈ D) :
    smoothAutomorphicPeriodization (G := G) f (Quotient.mk _ z) = f (z : ℂ) := by
  rw [smoothAutomorphicPeriodization_mk]
  have hzero (g : G) (hg : g ≠ 1) : f (g • z : ℍ) = 0 := by
    by_contra h
    obtain ⟨v, hv, hev⟩ := hs (subset_tsupport f h)
    have he : v = g • z := coe_injective hev
    rw [he] at hv
    exact Set.disjoint_left.mp (hdisj g hg) ⟨z, hz, rfl⟩ hv
  simpa using tsum_eq_single (1 : G) hzero

theorem smoothAutomorphicPeriodization_fderiv {D : Set ℍ} (hD : IsOpen D)
    (hdisj : ∀ g : G, g ≠ 1 → Disjoint ((g • ·) '' D) D)
    {f : ℂ → ℂ} (hs : tsupport f ⊆ UpperHalfPlane.coe '' D)
    {z : ℍ} (hz : z ∈ D) :
    fderiv ℝ (quotientLiftCoordinates (smoothAutomorphicPeriodization (G := G) f)) (z : ℂ) =
      fderiv ℝ f (z : ℂ) := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(isOpenEmbedding_coe.isOpenMap _ hD).mem_nhds ⟨z, hz, rfl⟩]
    with w hw
  obtain ⟨v, hv, rfl⟩ := hw
  simpa [quotientLiftCoordinates] using smoothAutomorphicPeriodization_eq hdisj hs hv

end SelbergZeta
