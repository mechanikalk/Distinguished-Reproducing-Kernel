import SelbergZeta.CoordinateSobolev

/-!
Classical smooth functions lie in the weak Sobolev graph, and its inclusion
has dense range. The proof uses integration by parts and the fundamental lemma
for distributions, so no Sobolev density theorem is postulated.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

namespace SelbergZeta

theorem coordinateTestDerivativeL2_inner {Ω : Set (ℝ × ℝ)} (φ : coordinateTest Ω)
    (e : ℝ × ℝ) (u : Lp ℂ 2 (volume.restrict Ω)) :
    inner ℂ (coordinateTestDerivativeL2 φ e) u =
      ∫ p in Ω, (fderiv ℝ φ.1 p e) • u p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp
    ((Complex.continuous_ofReal.comp
      (((φ.2.1.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous)).memLp_of_hasCompactSupport
      ((φ.2.2.1.fderiv_apply ℝ e).comp_left Complex.ofReal_zero))] with p hp
  change inner ℂ ((coordinateTestDerivativeL2 φ e) p) (u p) = _
  change (coordinateTestDerivativeL2 φ e) p = (fderiv ℝ φ.1 p e : ℂ) at hp
  rw [hp]
  simp [RCLike.inner_apply, Complex.real_smul, mul_comm]

/-- The classical first-order integration by parts on an open coordinate domain.
Only the test function needs compact support. -/
theorem coordinateTest_integration_by_parts {Ω : Set (ℝ × ℝ)}
    (φ : coordinateTest Ω) {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (e : ℝ × ℝ) :
    (∫ p in Ω, φ.1 p • coordinateDerivative f e p) =
      - ∫ p in Ω, (fderiv ℝ φ.1 p e) • f p := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  have hdφ : Continuous (fun p ↦ fderiv ℝ φ.1 p e) :=
    ((φ.2.1.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hdf : Continuous (coordinateDerivative f e) :=
    (coordinateDerivative_contDiff hf (m := 0) (by norm_num) e).continuous
  have hs : tsupport (fun p ↦ fderiv ℝ φ.1 p e) ⊆ Ω :=
    (tsupport_fderiv_apply_subset (f := φ.1) ℝ e).trans φ.2.2.2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ ?_),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ ?_)]
  · exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      ((hdφ.smul hf.continuous).integrable_of_hasCompactSupport
        (φ.2.2.1.fderiv_apply ℝ e).smul_right)
      ((φ.2.1.continuous.smul hdf).integrable_of_hasCompactSupport φ.2.2.1.smul_right)
      ((φ.2.1.continuous.smul hf.continuous).integrable_of_hasCompactSupport φ.2.2.1.smul_right)
      (fun p _ ↦ φ.2.1.differentiable (by simp) p)
      (fun p _ ↦ hf.differentiable (by norm_num) p)
  · have hz : fderiv ℝ φ.1 p e = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun p ↦ fderiv ℝ φ.1 p e) (fun h ↦ hp (hs h))
    simp [hz]
  · have hz : φ.1 p = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hp (φ.2.2.2 h))
    simp [hz]

def coordinateSmoothJet (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℂ)
    (h0 : MemLp f 2 (volume.restrict Ω))
    (h1 : ∀ i : Fin 2, MemLp (coordinateDerivative f (coordinateAxis i)) 2 (volume.restrict Ω)) :
    coordinateJet Ω :=
  WithLp.toLp 2 (Fin.cases (h0.toLp f)
    (fun i ↦ (h1 i).toLp (coordinateDerivative f (coordinateAxis i))))

theorem coordinateSmoothJet_mem {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (h0 : MemLp f 2 (volume.restrict Ω))
    (h1 : ∀ i : Fin 2, MemLp (coordinateDerivative f (coordinateAxis i)) 2 (volume.restrict Ω)) :
    coordinateSmoothJet Ω f h0 h1 ∈ coordinateSobolev Ω := by
  rw [coordinateSobolev_mem_iff]
  intro φ i
  change inner ℂ (coordinateTestL2 φ) ((h1 i).toLp _) +
    inner ℂ (coordinateTestDerivativeL2 φ (coordinateAxis i)) (h0.toLp f) = 0
  rw [coordinateTestL2_inner, coordinateTestDerivativeL2_inner]
  have hval : (∫ p in Ω, fderiv ℝ φ.1 p (coordinateAxis i) • (h0.toLp f) p) =
      ∫ p in Ω, fderiv ℝ φ.1 p (coordinateAxis i) • f p := by
    apply integral_congr_ae
    filter_upwards [h0.coeFn_toLp] with p hp using congrArg (fderiv ℝ φ.1 p (coordinateAxis i) • ·) hp
  have hder : (∫ p in Ω, φ.1 p • ((h1 i).toLp _) p) =
      ∫ p in Ω, φ.1 p • coordinateDerivative f (coordinateAxis i) p := by
    apply integral_congr_ae
    filter_upwards [(h1 i).coeFn_toLp] with p hp using congrArg (φ.1 p • ·) hp
  rw [hder, hval, coordinateTest_integration_by_parts φ hf]
  exact neg_add_cancel _

/-- Every compactly supported smooth real test, viewed as a complex function,
is the value component of a Sobolev element. -/
theorem coordinateTestL2_mem_range {Ω : Set (ℝ × ℝ)} (φ : coordinateTest Ω) :
    coordinateTestL2 φ ∈ (coordinateSobolevInclusion Ω).range := by
  let f : ℝ × ℝ → ℂ := fun p ↦ (φ.1 p : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp φ.2.1
  have hc : HasCompactSupport f := φ.2.2.1.comp_left Complex.ofReal_zero
  have h0 : MemLp f 2 (volume.restrict Ω) := hf.continuous.memLp_of_hasCompactSupport hc
  have h1 (i : Fin 2) :
      MemLp (coordinateDerivative f (coordinateAxis i)) 2 (volume.restrict Ω) :=
    (coordinateDerivative_contDiff hf (m := 0) (by simp) _).continuous.memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  refine ⟨⟨coordinateSmoothJet Ω f h0 h1,
    coordinateSmoothJet_mem (hf.of_le (by simp)) h0 h1⟩, ?_⟩
  rfl

/-- Density is proved from test-function separation; it is not an extra
hypothesis on the energy inclusion. -/
theorem coordinateSobolevInclusion_denseRange {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    DenseRange (coordinateSobolevInclusion Ω) := by
  change Dense ((coordinateSobolevInclusion Ω).range : Set (Lp ℂ 2 (volume.restrict Ω)))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  apply coordinateTestL2_separates hΩ
  intro φ
  exact Submodule.inner_right_of_mem_orthogonal (coordinateTestL2_mem_range φ) hu

theorem coordinateSobolev_norm_sq (Ω : Set (ℝ × ℝ)) (u : coordinateSobolev Ω) :
    ‖u‖ ^ 2 = ‖u.1 0‖ ^ 2 + ‖u.1 1‖ ^ 2 + ‖u.1 2‖ ^ 2 := by
  change ‖u.1‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_three, add_assoc]

end SelbergZeta
