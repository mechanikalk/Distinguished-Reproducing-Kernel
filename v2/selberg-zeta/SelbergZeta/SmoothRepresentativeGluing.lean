import SelbergZeta.WeakSobolevSmoothRepresentative
import Mathlib.Topology.Compactness.Lindelof

/-! Smooth local representatives of the same measurable function agree on
open overlaps and glue to a single smooth representative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ContDiff Topology

namespace SelbergZeta

/-- Null sets do not obstruct gluing: continuity makes equality on open
chart overlaps pointwise, and a countable subcover gives global a.e. equality. -/
theorem smooth_representative_of_local {Ω : Set ℂ} (f : ℂ → ℂ)
    (hloc : ∀ z ∈ Ω, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ Ω ∧
      ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧ f =ᵐ[volume.restrict U] F) :
    ∃ F : ℂ → ℂ, ContDiffOn ℝ ∞ F Ω ∧ f =ᵐ[volume.restrict Ω] F := by
  classical
  choose U hU hzU hUΩ F hF hFae using (fun z : Ω ↦ hloc z z.2)
  have hover (z w : Ω) : EqOn (F z) (F w) (U z ∩ U w) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) ?_ ((hU z).inter (hU w))
      (hF z).continuous.continuousOn (hF w).continuous.continuousOn
    have hz : f =ᵐ[volume.restrict (U z ∩ U w)] F z :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hFae z)
    have hw : f =ᵐ[volume.restrict (U z ∩ U w)] F w :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hFae w)
    exact hz.symm.trans hw
  let G : ℂ → ℂ := fun z ↦ if hz : z ∈ Ω then F ⟨z, hz⟩ z else 0
  have hG (z : Ω) : EqOn G (F z) (U z) := by
    intro w hw
    have hwΩ := hUΩ z hw
    change (if h : w ∈ Ω then F ⟨w, h⟩ w else 0) = F z w
    rw [dif_pos hwΩ]
    exact hover ⟨w, hwΩ⟩ z ⟨hzU ⟨w, hwΩ⟩, hw⟩
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    apply ContDiffAt.contDiffWithinAt
    apply (hF ⟨z, hz⟩).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(hU ⟨z, hz⟩).mem_nhds (hzU ⟨z, hz⟩)] with w hw
    exact hG ⟨z, hz⟩ hw
  · have hcover : Ω ⊆ ⋃ z : Ω, U z := by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨S, hS, hSc⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover U hU hcover
    apply ae_restrict_of_ae_restrict_of_subset hSc
    apply (ae_eq_restrict_biUnion_iff U hS f G).mpr
    intro z _
    apply (hFae z).trans
    filter_upwards [ae_restrict_mem (hU z).measurableSet] with w hw
    exact (hG z hw).symm

/-- Smooth representatives are unique pointwise on any open overlap. -/
theorem smooth_representative_unique {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f F G : ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F Ω) (hG : ContDiffOn ℝ ∞ G Ω)
    (hfF : f =ᵐ[volume.restrict Ω] F) (hfG : f =ᵐ[volume.restrict Ω] G) :
    EqOn F G Ω :=
  Measure.eqOn_open_of_ae_eq (hfF.symm.trans hfG) hΩ hF.continuousOn hG.continuousOn

end SelbergZeta
