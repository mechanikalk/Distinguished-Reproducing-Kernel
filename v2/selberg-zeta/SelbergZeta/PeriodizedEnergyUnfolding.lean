import SelbergZeta.PeriodizedTestDifferential
import SelbergZeta.PeriodizedTestCore
import SelbergZeta.Unfolding

/-! Unfolding of the Dirichlet pairing with arbitrary periodized compact
tests. All differentiations of the sum and integral exchanges are justified. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set UpperHalfPlane
open scoped ContDiff

namespace SelbergZeta

def complexDifferentialPairingRight (A : ℂ →L[ℝ] ℂ) : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ where
  toFun B := complexDifferentialPairing A B
  map_add' B C := by simp [complexDifferentialPairing, mul_add, add_add_add_comm]
  map_smul' r B := by simp [complexDifferentialPairing, Complex.real_smul, mul_left_comm]
  cont := by unfold complexDifferentialPairing; fun_prop

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [ProperlyDiscontinuousSMul Γ ℍ]

theorem summable_periodized_test_differential {f : ℂ → ℂ}
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ range UpperHalfPlane.coe) (z : ℍ) :
    Summable (fun g : Γ ↦ (fderiv ℝ f (g • z : ℍ)).comp
      (UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ g.1) z)) := by
  have hK : IsCompact (UpperHalfPlane.coe ⁻¹' tsupport f) :=
    (isEmbedding_coe.isInducing.isCompact_preimage_iff hs).mpr hc
  apply summable_of_ne_finset_zero (s := (finite_disjoint_inter_image (Γ := Γ) (isCompact_singleton (x := z)) hK).toFinset)
  intro g hg
  have hn : (g • z : ℍ).coe ∉ tsupport f := by
    intro h
    apply hg
    exact (finite_disjoint_inter_image (Γ := Γ) (isCompact_singleton (x := z)) hK).mem_toFinset.mpr ⟨g • z, ⟨z, mem_singleton z, rfl⟩, h⟩
  rw [fderiv_of_notMem_tsupport ℝ hn]
  ext w
  rfl

omit [ProperlyDiscontinuousSMul Γ ℍ] in
def hyperbolicBilinearDensity (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ)
    (f : ℂ → ℂ) (z : ℍ) : ℂ :=
  (z.im : ℂ) ^ 2 * complexDifferentialPairing
    (fderiv ℝ (quotientLiftCoordinates (G := Γ) q) (z : ℂ)) (fderiv ℝ f (z : ℂ))

/-- Pointwise unfolding of the energy density, including supports crossing
identified domain sides. -/
theorem hyperbolicBilinearDensity_periodization
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ)
    (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates (G := Γ) q) {w : ℂ | 0 < w.im})
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ range UpperHalfPlane.coe) (z : ℍ) :
    hyperbolicBilinearDensity Γ q
      (quotientLiftCoordinates (G := Γ) (smoothAutomorphicPeriodization (G := Γ) f)) z =
      ∑' g : Γ, hyperbolicBilinearDensity Γ q f (g • z) := by
  unfold hyperbolicBilinearDensity
  rw [smoothAutomorphicPeriodization_fderiv_tsum Γ hf hc hs]
  change (z.im : ℂ) ^ 2 * (complexDifferentialPairingRight
    (fderiv ℝ (quotientLiftCoordinates (G := Γ) q) (z : ℂ))) (∑' g : Γ, _) = _
  rw [ContinuousLinearMap.map_tsum _ (summable_periodized_test_differential Γ hc hs z),
    ← tsum_mul_left]
  apply tsum_congr
  intro g
  change (z.im : ℂ) ^ 2 * complexDifferentialPairing _ _ = _
  rw [quotientLiftCoordinates_action_fderiv Γ q hq g z]
  exact complexDifferentialPairing_smulFDeriv g.1 z _ _

omit [ProperlyDiscontinuousSMul Γ ℍ] in
theorem hyperbolicBilinearDensity_integrable
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ)
    (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates (G := Γ) q) {w : ℂ | 0 < w.im})
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ range UpperHalfPlane.coe) :
    Integrable (hyperbolicBilinearDensity Γ q f) := by
  have hq' : Continuous (fun z : ℍ ↦ fderiv ℝ (quotientLiftCoordinates (G := Γ) q) (z : ℂ)) :=
    (hq.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet (by simp)).comp_continuous
      continuous_coe (fun z ↦ z.im_pos)
  have hf' : Continuous (fun z : ℍ ↦ fderiv ℝ f (z : ℂ)) :=
    (hf.continuous_fderiv (by simp)).comp continuous_coe
  have hcont : Continuous (hyperbolicBilinearDensity Γ q f) := by
    unfold hyperbolicBilinearDensity complexDifferentialPairing
    fun_prop
  apply hcont.integrable_of_hasCompactSupport
  have hK : IsCompact (UpperHalfPlane.coe ⁻¹' tsupport f) :=
    (isEmbedding_coe.isInducing.isCompact_preimage_iff hs).mpr hc
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro z hz
  by_contra hn
  apply hz
  unfold hyperbolicBilinearDensity complexDifferentialPairing
  rw [fderiv_of_notMem_tsupport ℝ hn]
  simp

/-- The energy integral unfolds with absolute integral convergence derived
from compact support, smoothness and the actual fundamental domain. -/
theorem integral_hyperbolicBilinearDensity_periodization [Countable Γ]
    {D : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ)
    (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates (G := Γ) q) {w : ℂ | 0 < w.im})
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ range UpperHalfPlane.coe) :
    (∫ z in D, hyperbolicBilinearDensity Γ q
      (quotientLiftCoordinates (G := Γ) (smoothAutomorphicPeriodization (G := Γ) f)) z) =
      ∫ z, hyperbolicBilinearDensity Γ q f z := by
  simp_rw [hyperbolicBilinearDensity_periodization Γ q hq hf hc hs]
  exact integral_periodization volume hD (hyperbolicBilinearDensity_integrable Γ q hq hf hc hs)

end SelbergZeta
