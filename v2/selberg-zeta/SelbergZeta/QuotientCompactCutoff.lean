import SelbergZeta.UpperHalfPlaneCutoff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Existence of a single compactly supported coordinate cutoff equal to one
on a relatively compact fundamental domain in the upper half-plane. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set UpperHalfPlane
open scoped SchwartzMap ContDiff Topology Manifold

namespace SelbergZeta

theorem upperHalfPlane_compact_cutoff {D : Set ℍ} (hD : IsCompact (closure D)) :
    ∃ χ : 𝓢(ℂ, ℂ), HasCompactSupport χ ∧
      tsupport χ ⊆ {w : ℂ | 0 < w.im} ∧ ∀ z ∈ D, χ (z : ℂ) = 1 := by
  have hS := hD.image continuous_coe
  have hs : UpperHalfPlane.coe '' closure D ⊆ {w : ℂ | 0 < w.im} := by
    rintro w ⟨z, _, rfl⟩
    exact z.im_pos
  obtain ⟨K, hK, hSK, hKU⟩ := exists_compact_between hS isOpen_upperHalfPlaneSet hs
  obtain ⟨f, hf1, hf0, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, ℂ)) (n := ⊤) hS.isClosed hSK
  have hfc : HasCompactSupport (fun w ↦ (f w : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro w hw
    by_contra hn
    exact hw (by simp only [hf0 w hn, Complex.ofReal_zero])
  let χ := hfc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp f.contMDiff.contDiff)
  refine ⟨χ, hfc, ?_, ?_⟩
  · have ht : tsupport (fun w ↦ (f w : ℂ)) ⊆ K :=
      closure_minimal (fun w hw ↦ by
        by_contra hn
        exact hw (by simp only [hf0 w hn, Complex.ofReal_zero])) hK.isClosed
    exact ht.trans hKU
  · intro z hz
    change (f (z : ℂ) : ℂ) = 1
    rw [hf1.self_of_nhdsSet _ ⟨z, subset_closure hz, rfl⟩, Complex.ofReal_one]

theorem upperHalfPlane_cutoff_chart (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) :
    ∃ K : Set ℍ, IsCompact K ∧ tsupport χ ⊆ UpperHalfPlane.coe '' K := by
  have hr : tsupport χ ⊆ range UpperHalfPlane.coe := by
    intro w hw
    exact ⟨⟨w, hs hw⟩, rfl⟩
  refine ⟨UpperHalfPlane.coe ⁻¹' tsupport χ,
    (isEmbedding_coe.isInducing.isCompact_preimage_iff hr).mpr hc, ?_⟩
  intro w hw
  exact ⟨⟨w, hs hw⟩, hw, rfl⟩

end SelbergZeta
