import SelbergZeta.QuotientChartSobolev
import SelbergZeta.QuotientSmoothCoreCoordinates

/-! Independence of the completed weak gradient from the compact chart used
to construct it. Agreement is proved on chart overlaps by smooth-core density. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set UpperHalfPlane
open scoped ENNReal

namespace SelbergZeta

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A B : Set X}

def restrictSubsetL2 (hAB : A ⊆ B) : Lp ℂ 2 (μ.restrict B) →L[ℂ] Lp ℂ 2 (μ.restrict A) :=
  dominatedL2 (N := 1) (by
    simpa only [Nat.cast_one, one_smul] using Measure.restrict_mono_set μ hAB)

theorem restrictSubsetL2_ae (hAB : A ⊆ B) (u : Lp ℂ 2 (μ.restrict B)) :
    restrictSubsetL2 hAB u =ᵐ[μ.restrict A] u := dominatedL2_ae _ u

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
  {D K L : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
  (hDc : IsCompact (closure D)) (hK : IsCompact K) (hL : IsCompact L)

def quotientChartFrame (i : Fin 2) :
    quotientSobolev (G := Γ) D →L[ℂ] Lp ℂ 2 (volume.restrict K) :=
  (quotientEnergyGradientComponent (G := Γ) K i).comp
    ((quotientSobolev (G := Γ) K).subtypeL.comp (quotientSobolevChart Γ hD hDc hK))

theorem quotientChartFrame_core_ae (q : quotientSmoothCore (G := Γ) D) (i : Fin 2) :
    quotientChartFrame Γ hD hDc hK i (quotientSmoothCoreInclusion (G := Γ) D q) =ᵐ[volume.restrict K]
      quotientFrameDerivative (G := Γ) q.1 (quotientFrameAxis i) := by
  change quotientEnergyGradientComponent (G := Γ) K i (quotientSobolevChart Γ hD hDc hK
    (quotientSmoothCoreInclusion (G := Γ) D q)).1 =ᵐ[volume.restrict K] _
  rw [quotientSobolevChart_on_core]
  let r := quotientSmoothCoreRestrict Γ hD hDc hK q
  have hr : r.1 = q.1 := quotientSmoothCoreRestrict_value Γ hD hDc hK q
  simpa only [hr] using quotientSmoothCore_gradient_ae K r i

theorem quotientChartFrame_overlap (u : quotientSobolev (G := Γ) D) (i : Fin 2) :
    restrictSubsetL2 (μ := (volume : Measure ℍ)) (inter_subset_left (s := K) (t := L))
      (quotientChartFrame Γ hD hDc hK i u) =
    restrictSubsetL2 (μ := (volume : Measure ℍ)) (inter_subset_right (s := K) (t := L))
      (quotientChartFrame Γ hD hDc hL i u) := by
  refine (quotientSmoothCoreInclusion_denseRange (G := Γ) D).induction_on u ?_ ?_
  · exact isClosed_eq
      ((restrictSubsetL2 (μ := (volume : Measure ℍ)) inter_subset_left).continuous.comp
        (quotientChartFrame Γ hD hDc hK i).continuous)
      ((restrictSubsetL2 (μ := (volume : Measure ℍ)) inter_subset_right).continuous.comp
        (quotientChartFrame Γ hD hDc hL i).continuous)
  · intro q
    apply Lp.ext
    have hk := (Measure.restrict_mono_set (volume : Measure ℍ)
      (inter_subset_left (s := K) (t := L))).absolutelyContinuous.ae_eq
        (quotientChartFrame_core_ae Γ hD hDc hK q i)
    have hl := (Measure.restrict_mono_set (volume : Measure ℍ)
      (inter_subset_right (s := K) (t := L))).absolutelyContinuous.ae_eq
        (quotientChartFrame_core_ae Γ hD hDc hL q i)
    exact ((restrictSubsetL2_ae inter_subset_left _).trans hk).trans
      ((restrictSubsetL2_ae inter_subset_right _).trans hl).symm

end SelbergZeta
