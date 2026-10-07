import SelbergZeta.TemperedLocalization
import SelbergZeta.L2KernelCompact
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous

/-!
Spatial and frequency cutoffs make the Fourier transform compact. The kernel
rows are constructed from translations and the unitary Fourier transform;
their square integrability, rather than their compactness, is proved first.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Set FourierTransform
open scoped SchwartzMap InnerProductSpace

namespace SelbergZeta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def schwartzCutoffL2CLM (χ : 𝓢(E, ℂ)) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := schwartzCutoffL2 χ
      map_add' := fun u v ↦ Lp.add_smul (χ.toLp ⊤ volume) u v
      map_smul' := fun c u ↦ (Lp.smul_comm c _ u).symm }
    ‖χ.toLp ⊤ volume‖ (fun u ↦ Lp.norm_smul_le (χ.toLp ⊤ volume) u)

theorem schwartzCutoffL2CLM_apply (χ : 𝓢(E, ℂ)) (u : Lp ℂ 2 (volume : Measure E)) :
    schwartzCutoffL2CLM χ u = schwartzCutoffL2 χ u := rfl

def fourierCutoffRow (ψ : 𝓢(E, ℂ)) (x : E) : Lp ℂ 2 (volume : Measure E) :=
  𝓕 (DomAddAct.mk x +ᵥ
    (𝓕⁻ ((ψ.postcompCLM Complex.conjCLE.toContinuousLinearMap).toLp 2 volume) :
      Lp ℂ 2 (volume : Measure E)))

theorem fourierCutoffRow_continuous (ψ : 𝓢(E, ℂ)) : Continuous (fourierCutoffRow ψ) := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  unfold fourierCutoffRow
  exact continuous_fourier.comp (by fun_prop)

theorem fourierCutoffRow_norm (ψ : 𝓢(E, ℂ)) (x : E) :
    ‖fourierCutoffRow ψ x‖ =
      ‖(𝓕⁻ ((ψ.postcompCLM Complex.conjCLE.toContinuousLinearMap).toLp 2 volume) :
        Lp ℂ 2 (volume : Measure E))‖ := by
  simp only [fourierCutoffRow, Lp.norm_fourier_eq, DomAddAct.norm_vadd_Lp]

theorem localizedFourierRows_memLp (χ ψ : 𝓢(E, ℂ)) :
    MemLp (fun x ↦ star (χ x) • fourierCutoffRow ψ x) 2 volume := by
  refine ((χ.memLp 2 volume).norm.const_mul
    ‖(𝓕⁻ ((ψ.postcompCLM Complex.conjCLE.toContinuousLinearMap).toLp 2 volume) :
      Lp ℂ 2 (volume : Measure E))‖).mono'
    ((χ.continuous.star.smul (fourierCutoffRow_continuous ψ)).aestronglyMeasurable) ?_
  filter_upwards [] with x
  simp only [norm_smul, norm_star, fourierCutoffRow_norm, mul_comm]
  exact le_rfl

def localizedFourierKernel (χ ψ : 𝓢(E, ℂ)) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  kernelAnalysis ((localizedFourierRows_memLp χ ψ).toLp
    (fun x ↦ star (χ x) • fourierCutoffRow ψ x))

theorem localizedFourierKernel_compact (χ ψ : 𝓢(E, ℂ)) :
    IsCompactOperator (localizedFourierKernel χ ψ) := kernelAnalysis_compact _

theorem schwartz_toLp_translate (f : 𝓢(E, ℂ)) (x : E) :
    DomAddAct.mk x +ᵥ f.toLp 2 volume = (f.compSubConstCLM ℂ (-x)).toLp 2 volume := by
  apply Lp.ext
  have hf := (measurePreserving_add_left volume x).quasiMeasurePreserving.ae
    (f.coeFn_toLp 2 volume)
  filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk x) (f.toLp 2 volume),
    hf, (f.compSubConstCLM ℂ (-x)).coeFn_toLp 2 volume] with y hy hfy hty
  simpa [hty, sub_neg_eq_add, add_comm] using hy.trans hfy

theorem schwartz_fourier_translate (f : 𝓢(E, ℂ)) (x y : E) :
    (𝓕 (f.compSubConstCLM ℂ (-x)) : 𝓢(E, ℂ)) y =
      Real.fourierChar (inner ℝ x y) • (𝓕 f : 𝓢(E, ℂ)) y := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    volume (innerₗ E) (f : E → ℂ) x) y
  change 𝓕 (fun z ↦ f (z - -x)) y = _
  simpa only [sub_neg_eq_add, Function.comp_def, innerₗ_apply_apply] using h

theorem fourierCutoffRow_ae (ψ : 𝓢(E, ℂ)) (x : E) :
    fourierCutoffRow ψ x =ᵐ[volume]
      fun y ↦ (Real.fourierChar (inner ℝ x y) : ℂ) * star (ψ y) := by
  unfold fourierCutoffRow
  rw [SchwartzMap.toLp_fourierInv_eq, schwartz_toLp_translate, SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 ((𝓕⁻ (ψ.postcompCLM Complex.conjCLE.toContinuousLinearMap)).compSubConstCLM
    ℂ (-x)) : 𝓢(E, ℂ)).coeFn_toLp 2 volume] with y hy
  rw [hy, schwartz_fourier_translate, fourier_fourierInv_eq]
  rfl

theorem schwartzCutoffL2_toLp (χ f : 𝓢(E, ℂ)) :
    schwartzCutoffL2 χ (f.toLp 2 volume) =
      (SchwartzMap.smulLeftCLM ℂ χ f).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [schwartzCutoffL2_ae χ (f.toLp 2 volume), f.coeFn_toLp 2 volume,
    (SchwartzMap.smulLeftCLM ℂ χ f).coeFn_toLp 2 volume] with x hx hf hp
  simp only [hx, hf, hp, SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth,
    smul_eq_mul]

theorem fourierCutoffRow_inner (ψ f : 𝓢(E, ℂ)) (x : E) :
    inner ℂ (fourierCutoffRow ψ x) (f.toLp 2 volume) =
      (𝓕 (SchwartzMap.smulLeftCLM ℂ ψ f) : 𝓢(E, ℂ)) x := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply']
  change (∫ y, star (fourierCutoffRow ψ x y) * f.toLp 2 volume y) = _
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards [fourierCutoffRow_ae ψ x, f.coeFn_toLp 2 volume] with y hy hf
  rw [hy, hf, SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth]
  simp [star_mul, real_inner_comm, Circle.smul_def, mul_assoc, mul_comm, mul_left_comm]

theorem localizedFourierKernel_eq (χ ψ : 𝓢(E, ℂ)) :
    localizedFourierKernel χ ψ =
      (schwartzCutoffL2CLM χ).comp ((fourierCLM ℂ (Lp ℂ 2 (volume : Measure E))).comp
        (schwartzCutoffL2CLM ψ)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply DenseRange.induction_on
    (p := fun u : Lp ℂ 2 (volume : Measure E) ↦ localizedFourierKernel χ ψ u =
      ((schwartzCutoffL2CLM χ).comp ((fourierCLM ℂ (Lp ℂ 2 (volume : Measure E))).comp
        (schwartzCutoffL2CLM ψ))) u)
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ)
      (p := 2) ENNReal.ofNat_ne_top) u
  · exact isClosed_eq (localizedFourierKernel χ ψ).continuous
      ((schwartzCutoffL2CLM χ).comp ((fourierCLM ℂ (Lp ℂ 2 (volume : Measure E))).comp
        (schwartzCutoffL2CLM ψ))).continuous
  intro f
  change localizedFourierKernel χ ψ (f.toLp 2 volume) =
    schwartzCutoffL2 χ (𝓕 (schwartzCutoffL2 ψ (f.toLp 2 volume)))
  rw [schwartzCutoffL2_toLp, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [kernelAnalysis_apply_ae
    ((localizedFourierRows_memLp χ ψ).toLp (fun x ↦ star (χ x) • fourierCutoffRow ψ x))
    (f.toLp 2 volume),
    (localizedFourierRows_memLp χ ψ).coeFn_toLp,
    schwartzCutoffL2_ae χ ((𝓕 (SchwartzMap.smulLeftCLM ℂ ψ f) : 𝓢(E, ℂ)).toLp 2 volume),
    (𝓕 (SchwartzMap.smulLeftCLM ℂ ψ f) : 𝓢(E, ℂ)).coeFn_toLp 2 volume]
    with x hk hr hc hf
  change localizedFourierKernel χ ψ (f.toLp 2 volume) x = _
  rw [hc, hf]
  change kernelAnalysis _ (f.toLp 2 volume) x = _
  rw [hk, hr, inner_smul_left, fourierCutoffRow_inner]
  simp

/-- Cutting off both the spatial and frequency variables gives a compact operator. -/
theorem schwartzCutoff_fourier_compact (χ ψ : 𝓢(E, ℂ)) :
    IsCompactOperator ((schwartzCutoffL2CLM χ).comp
      ((fourierCLM ℂ (Lp ℂ 2 (volume : Measure E))).comp (schwartzCutoffL2CLM ψ))) := by
  rw [← localizedFourierKernel_eq]
  exact localizedFourierKernel_compact χ ψ

end SelbergZeta
