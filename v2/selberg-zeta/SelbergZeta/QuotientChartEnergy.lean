import SelbergZeta.HyperbolicEnergyInvariant
import SelbergZeta.QuotientChartL2

/-!
Smooth quotient energy controls the differential on every compact chart,
including charts crossing fundamental-domain edges. The group covariance of
the differential and the finite overlap bound are both proved in dependencies.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Set UpperHalfPlane
open scoped ContDiff ENNReal

namespace SelbergZeta

theorem complex_realCLM_norm_le (A : ℂ →L[ℝ] ℂ) : ‖A‖ ≤ ‖A 1‖ + ‖A Complex.I‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simp [Complex.real_smul, Complex.re_add_im]
  calc
    ‖A z‖ = ‖z.re • A 1 + z.im • A Complex.I‖ := by
      conv_lhs => rw [hz, map_add, map_smul, map_smul]
    _ ≤ ‖z.re • A 1‖ + ‖z.im • A Complex.I‖ := norm_add_le _ _
    _ = |z.re| * ‖A 1‖ + |z.im| * ‖A Complex.I‖ := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖z‖ * ‖A 1‖ + ‖z‖ * ‖A Complex.I‖ := by
      gcongr
      · exact Complex.abs_re_le_norm z
      · exact Complex.abs_im_le_norm z
    _ = _ := by ring

theorem invariant_memLp_on_compact {G X : Type*} [Group G] [Countable G]
    [TopologicalSpace X] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    [ProperlyDiscontinuousSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]
    {D K : Set X} (hD : IsFundamentalDomain G D μ) (hDc : IsCompact (closure D))
    (hK : IsCompact K) (f : X → ℝ) (hfm : Measurable f)
    (hfi : ∀ g : G, ∀ x : X, f (g • x) = f x) (hf : MemLp f 2 (μ.restrict D)) :
    MemLp f 2 (μ.restrict K) := by
  let q : Quotient (MulAction.orbitRel G X) → ℝ := Quotient.lift f (by
    rintro x y ⟨g, rfl⟩
    exact hfi g y)
  have hqm : Measurable q := measurable_from_quotient.mpr hfm
  have hq : MemLp q 2 (orbitMeasure (G := G) μ D) :=
    (memLp_map_measure_iff hqm.aestronglyMeasurable measurable_quotient_mk''.aemeasurable).mpr hf
  obtain ⟨N, hN⟩ := compact_orbitMeasure_le hD hDc hK
  exact (hq.of_measure_le_smul (by simp) hN).comp_measurePreserving
    (quotient_projection_measurePreserving μ K)

theorem invariant_eLpNorm_compact_bound {G X : Type*} [Group G] [Countable G]
    [TopologicalSpace X] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    [ProperlyDiscontinuousSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]
    {D K : Set X} (hD : IsFundamentalDomain G D μ) (hDc : IsCompact (closure D))
    (hK : IsCompact K) :
    ∃ N : ℕ, ∀ (f : X → ℝ), Measurable f → (∀ g : G, ∀ x : X, f (g • x) = f x) →
      eLpNorm f 2 (μ.restrict K) ≤ (N : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm f 2 (μ.restrict D) := by
  obtain ⟨N, hN⟩ := compact_orbitMeasure_le hD hDc hK
  refine ⟨N, fun f hfm hfi ↦ ?_⟩
  let q : Quotient (MulAction.orbitRel G X) → ℝ := Quotient.lift f (by
    rintro x y ⟨g, rfl⟩
    exact hfi g y)
  have hqm : Measurable q := measurable_from_quotient.mpr hfm
  have hmap (S : Set X) : eLpNorm q 2 (orbitMeasure (G := G) μ S) =
      eLpNorm f 2 (μ.restrict S) :=
    eLpNorm_map_measure hqm.aestronglyMeasurable measurable_quotient_mk''.aemeasurable
  have hm := eLpNorm_mono_measure (p := 2) q hN
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num)] at hm
  simpa only [hmap, smul_eq_mul, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat] using hm

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))

instance subgroupHyperbolicVolumeInvariant : SMulInvariantMeasure Γ ℍ volume where
  measure_preimage_smul g _ hs :=
    SMulInvariantMeasure.measure_preimage_smul (μ := (volume : Measure ℍ))
      (Matrix.SpecialLinearGroup.mapGL ℝ g.1) hs

theorem quotientHyperbolicDifferential_continuous
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ)
    (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {w : ℂ | 0 < w.im}) :
    Continuous (quotientHyperbolicDifferential Γ q) := by
  have hd : Continuous (fun z : ℍ ↦ fderiv ℝ (quotientLiftCoordinates q) (z : ℂ)) :=
    (hq.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet (by simp)).comp_continuous
      continuous_coe (fun z ↦ z.im_pos)
  exact continuous_im.smul hd

theorem quotientHyperbolicDifferential_le_frames
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ) (z : ℍ) :
    ‖quotientHyperbolicDifferential Γ q z‖ ≤
      ‖quotientFrameDerivative q 1 z‖ + ‖quotientFrameDerivative q Complex.I z‖ :=
  complex_realCLM_norm_le (quotientHyperbolicDifferential Γ q z)

theorem quotientHyperbolicDifferential_sq_le_frames
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ) (z : ℍ) :
    ‖quotientHyperbolicDifferential Γ q z‖ ^ 2 ≤
      2 * (‖quotientFrameDerivative q 1 z‖ ^ 2 + ‖quotientFrameDerivative q Complex.I z‖ ^ 2) := by
  have h := quotientHyperbolicDifferential_le_frames Γ q z
  nlinarith [norm_nonneg (quotientHyperbolicDifferential Γ q z),
    norm_nonneg (quotientFrameDerivative q 1 z), norm_nonneg (quotientFrameDerivative q Complex.I z),
    sq_nonneg (‖quotientFrameDerivative q 1 z‖ - ‖quotientFrameDerivative q Complex.I z‖)]

theorem quotientHyperbolicDifferential_memLp {D : Set ℍ}
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ)
    (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {w : ℂ | 0 < w.im})
    (hx : MemLp (quotientFrameDerivative q 1) 2 (volume.restrict D))
    (hy : MemLp (quotientFrameDerivative q Complex.I) 2 (volume.restrict D)) :
    MemLp (fun z ↦ ‖quotientHyperbolicDifferential Γ q z‖) 2 (volume.restrict D) := by
  apply (hx.norm.add hy.norm).mono'
    (quotientHyperbolicDifferential_continuous Γ q hq).norm.aestronglyMeasurable
  filter_upwards [] with z
  simpa only [norm_norm] using quotientHyperbolicDifferential_le_frames Γ q z

/-- Both frame components of a smooth quotient function are L² on arbitrary
compact charts, without requiring the chart to avoid identified sides. -/
theorem quotientFrameDerivative_compact_memLp [Countable Γ]
    [ProperlyDiscontinuousSMul Γ ℍ]
    {D K : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
    (hDc : IsCompact (closure D)) (hK : IsCompact K)
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ)
    (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {w : ℂ | 0 < w.im})
    (hx : MemLp (quotientFrameDerivative q 1) 2 (volume.restrict D))
    (hy : MemLp (quotientFrameDerivative q Complex.I) 2 (volume.restrict D)) (e : ℂ) :
    MemLp (quotientFrameDerivative q e) 2 (volume.restrict K) := by
  have hd := invariant_memLp_on_compact hD hDc hK
    (fun z ↦ ‖quotientHyperbolicDifferential Γ q z‖)
    (quotientHyperbolicDifferential_continuous Γ q hq).norm.measurable
    (quotientHyperbolicDifferential_norm_invariant Γ q hq)
    (quotientHyperbolicDifferential_memLp Γ q hq hx hy)
  apply (hd.const_mul ‖e‖).mono'
    ((quotientHyperbolicDifferential_continuous Γ q hq).clm_apply continuous_const).aestronglyMeasurable
  filter_upwards [] with z
  simpa only [mul_comm] using (quotientHyperbolicDifferential Γ q z).le_opNorm e

theorem quotient_differential_compact_bound [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
    {D K : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
    (hDc : IsCompact (closure D)) (hK : IsCompact K) :
    ∃ N : ℕ, ∀ (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ),
      ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {w : ℂ | 0 < w.im} →
      ∫⁻ z in K, ENNReal.ofReal (‖quotientHyperbolicDifferential Γ q z‖ ^ 2) ≤
        N * ∫⁻ z in D, ENNReal.ofReal (‖quotientHyperbolicDifferential Γ q z‖ ^ 2) := by
  obtain ⟨N, hN⟩ := compact_automorphic_lintegral_bound hD hDc hK
  refine ⟨N, fun q hq ↦ hN _ (fun g z ↦ ?_)⟩
  rw [quotientHyperbolicDifferential_norm_invariant Γ q hq g z]

theorem quotientFrameDerivative_compact_norm_bound [Countable Γ]
    [ProperlyDiscontinuousSMul Γ ℍ]
    {D K : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
    (hDc : IsCompact (closure D)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ)
      (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {w : ℂ | 0 < w.im})
      (hx : MemLp (quotientFrameDerivative q 1) 2 (volume.restrict D))
      (hy : MemLp (quotientFrameDerivative q Complex.I) 2 (volume.restrict D)) (e : ℂ),
      ‖(quotientFrameDerivative_compact_memLp Γ hD hDc hK q hq hx hy e).toLp
        (quotientFrameDerivative q e)‖ ≤ C * ‖e‖ *
        (‖hx.toLp (quotientFrameDerivative q 1)‖ + ‖hy.toLp (quotientFrameDerivative q Complex.I)‖) := by
  obtain ⟨N, hN⟩ := invariant_eLpNorm_compact_bound hD hDc hK
  refine ⟨(N : ℝ) ^ (1 / 2 : ℝ), Real.rpow_nonneg (by positivity) _, ?_⟩
  intro q hq hx hy e
  let f := fun z ↦ ‖quotientHyperbolicDifferential Γ q z‖
  have hm : Measurable f := (quotientHyperbolicDifferential_continuous Γ q hq).norm.measurable
  have hi := quotientHyperbolicDifferential_norm_invariant Γ q hq
  have hfd := quotientHyperbolicDifferential_memLp Γ q hq hx hy
  have hfk := invariant_memLp_on_compact hD hDc hK f hm hi hfd
  have hnorm : ‖hfk.toLp f‖ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * ‖hfd.toLp f‖ := by
    have hh := ENNReal.toReal_mono (by finiteness) (hN f hm hi)
    simpa only [Lp.norm_toLp, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_natCast] using hh
  have hframes : ‖hfd.toLp f‖ ≤ ‖hx.toLp _‖ + ‖hy.toLp _‖ := by
    have hh : ‖hfd.toLp f‖ ≤ ‖hx.norm.toLp (fun z ↦ ‖quotientFrameDerivative q 1 z‖) +
        hy.norm.toLp (fun z ↦ ‖quotientFrameDerivative q Complex.I z‖)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hfd.coeFn_toLp, hx.norm.coeFn_toLp, hy.norm.coeFn_toLp,
        Lp.coeFn_add (hx.norm.toLp _) (hy.norm.toLp _)] with z h₁ h₂ h₃ h₄
      change (hfd.toLp f) z = f z at h₁
      rw [h₁, h₄]
      simp only [Pi.add_apply, h₂, h₃, f, Real.norm_eq_abs, abs_norm,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact quotientHyperbolicDifferential_le_frames Γ q z
    apply hh.trans
    have hn := norm_add_le (hx.norm.toLp _) (hy.norm.toLp _)
    simpa only [Lp.norm_toLp, eLpNorm_norm] using hn
  have he : ‖(quotientFrameDerivative_compact_memLp Γ hD hDc hK q hq hx hy e).toLp _‖ ≤
      ‖e‖ * ‖hfk.toLp f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(quotientFrameDerivative_compact_memLp Γ hD hDc hK q hq hx hy e).coeFn_toLp,
      hfk.coeFn_toLp] with z h₁ h₂
    rw [h₁, h₂]
    simpa only [f, norm_norm, mul_comm] using (quotientHyperbolicDifferential Γ q z).le_opNorm e
  calc
    _ ≤ ‖e‖ * ‖hfk.toLp f‖ := he
    _ ≤ ‖e‖ * ((N : ℝ) ^ (1 / 2 : ℝ) * (‖hx.toLp _‖ + ‖hy.toLp _‖)) := by
      exact mul_le_mul_of_nonneg_left (hnorm.trans
        (mul_le_mul_of_nonneg_left hframes (Real.rpow_nonneg (by positivity) _))) (norm_nonneg e)
    _ = _ := by ring

end SelbergZeta
