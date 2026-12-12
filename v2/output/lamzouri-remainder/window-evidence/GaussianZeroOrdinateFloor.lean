import DirichletBetaPositive
import RealZeroExclusion
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open Set Filter
open scoped Topology
namespace CompactDualSpectrum

private abbrev floorChar : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma floorChar_ne_one : floorChar ≠ 1 := by
  intro he
  have heq := DFunLike.congr_fun he (3 : ZMod 4)
  have hu : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.one_apply hu] at heq
  change ((ZMod.χ₄ 3 : ℤ) : ℂ) = 1 at heq
  norm_num [ZMod.χ₄] at heq

private lemma zeta_eventually_ne_zero_at_one :
    ∀ᶠ z : ℂ in 𝓝 1, riemannZeta z ≠ 0 := by
  have hp := riemannZeta_residue_one.eventually_ne (one_ne_zero : (1 : ℂ) ≠ 0)
  filter_upwards [eventually_nhdsWithin_iff.mp hp] with z hz
  rcases eq_or_ne z 1 with rfl | hne
  · exact riemannZeta_one_ne_zero
  · exact right_ne_zero_of_mul (hz hne)

/-- A zero-free rectangle above and below every compact interval [a,1] of
the positive real axis. The proof uses the residue of zeta at the pole,
real-axis nonvanishing of both factors, and compactness. -/
theorem gaussian_exists_zero_free_height {a : ℝ} (ha : 0 < a) :
    ∃ h : ℝ, 0 < h ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ 1 → |s.im| ≤ h →
      riemannZeta s * floorChar.LFunction s ≠ 0 := by
  let K : Set ℂ := Complex.ofReal '' Icc a 1
  let V : Set ℂ := {z | riemannZeta z * floorChar.LFunction z ≠ 0}
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hsub : K ⊆ interior V := by
    rintro _ ⟨x, hx, rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hβ := (floorChar.differentiable_LFunction floorChar_ne_one).continuous.continuousAt
      |>.eventually_ne (dirichletBeta_ne_zero_of_pos (ha.trans_le hx.1))
    have hζ : ∀ᶠ z in 𝓝 (x : ℂ), riemannZeta z ≠ 0 := by
      rcases lt_or_eq_of_le hx.2 with hlt | rfl
      · have hne : (x : ℂ) ≠ 1 := by exact_mod_cast hlt.ne
        exact (differentiableAt_riemannZeta hne).continuousAt.eventually_ne
          (CompactDualRoot.zeta_real_strip_ne_zero (ha.trans_le hx.1) hlt)
      · simpa using zeta_eventually_ne_zero_at_one
    filter_upwards [hζ, hβ] with z hz hb
    exact mul_ne_zero hz hb
  obtain ⟨d, hd, hthick⟩ := hK.exists_thickening_subset_open isOpen_interior hsub
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro s ha' hb' him
  apply interior_subset (hthick (Metric.mem_thickening_iff.mpr ?_))
  refine ⟨(s.re : ℂ), ⟨s.re, ⟨ha', hb'⟩, rfl⟩, ?_⟩
  rw [Complex.dist_of_re_eq (by simp)]
  simpa [Real.dist_eq] using him.trans_lt (half_lt_self hd)

end CompactDualSpectrum
#print axioms CompactDualSpectrum.gaussian_exists_zero_free_height
