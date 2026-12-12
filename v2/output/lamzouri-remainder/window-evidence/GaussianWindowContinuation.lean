import ManuscriptSplitDensity
import DirichletBetaPositive
import RealZeroExclusion
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
open Set Function Filter MeasureTheory Complex DirichletCharacter
open scoped Topology Asymptotics
namespace CompactDualSpectrum.FloorIteration
open CompactDualHeight

/-- The full positive-norm Gaussian von Mangoldt window used in the Mellin integral. -/
def gaussianWFull : ℝ → ℂ :=
  normWindowSum (fun n ↦ (gaussianMangoldt n : ℂ)) (fun y ↦ (manuscriptWindow y : ℂ))

theorem gaussianWFull_eq_finiteGaussianSum {x : ℝ} (hx : 0 < x) :
    gaussianWFull x = ((finiteGaussianSum manuscriptWindow (2*x) x : ℝ) : ℂ) := by
  unfold gaussianWFull normWindowSum finiteGaussianSum
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊2*x⌋₊) (fun n hn ↦ ?_)]
  · push_cast
    exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  · by_cases h : n = 0
    · simp [h, gaussianMangoldt]
    have hw : manuscriptWindow (n/x) = 0 := Function.notMem_support.mp fun hW ↦
      hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h, Nat.le_floor ((div_le_iff₀ hx).mp
        (manuscriptWindow_support hW).2)⟩)
    simp [hw]

private abbrev betaX : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
private abbrev Z₁ (s : ℂ) := LFunctionTrivChar₁ 1 s * LFunction betaX s
private abbrev W (y : ℝ) : ℂ := manuscriptWindow y
private abbrev M := mellin W

private theorem betaX_ne_one : betaX ≠ 1 := by
  intro he
  have h := DFunLike.congr_fun he (3 : ZMod 4)
  have hu : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.one_apply hu] at h
  change ((ZMod.χ₄ 3 : ℤ) : ℂ) = 1 at h
  norm_num [ZMod.χ₄] at h

private theorem Z₁_diff : Differentiable ℂ Z₁ :=
  (differentiable_LFunctionTrivChar₁ 1).mul (differentiable_LFunction betaX_ne_one)

private theorem Z₁_eq {s : ℂ} (hs : s ≠ 1) : Z₁ s = (s-1) * gaussianWindowZeta s := by
  simp only [Z₁, LFunctionTrivChar₁, Function.update_of_ne hs, LFunctionTrivChar,
    LFunction_modOne_eq, gaussianWindowZeta]
  ring

private theorem Z₁_ne_real {r : ℝ} (hr : 0 < r) : Z₁ (r:ℂ) ≠ 0 := by
  have hb := dirichletBeta_ne_zero_of_pos hr
  by_cases h1 : r = 1
  · subst r
    exact mul_ne_zero (LFunctionTrivChar₁_apply_one_ne_zero 1) hb
  have hne : (r:ℂ) ≠ 1 := by exact_mod_cast h1
  rw [Z₁_eq hne]
  apply mul_ne_zero (sub_ne_zero.mpr hne)
  refine mul_ne_zero ?_ hb
  rcases lt_or_gt_of_ne h1 with h | h
  · exact CompactDualRoot.zeta_real_strip_ne_zero hr h
  · exact riemannZeta_ne_zero_of_one_lt_re (by simpa using h)

private theorem W_support : Function.support W ⊆ Icc (1/2) 2 :=
  fun _ hy ↦ Ioc_subset_Icc_self (manuscriptWindow_support (ofReal_ne_zero.mp hy))

private theorem W_cont : Continuous W := continuous_ofReal.comp manuscriptWindow_continuous

private theorem M_diff : Differentiable ℂ M :=
  differentiable_mellin_of_compact_annulus (by norm_num) W_cont.continuousOn W_support

private theorem dslopeM_diff : Differentiable ℂ (dslope M 1) :=
  differentiableOn_univ.mp <| (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    M_diff.differentiableOn

private theorem M_one : M 1 = (((∫ y in Set.Ioi 0, manuscriptWindow y) : ℝ) : ℂ) := by
  simp [M, mellin, W, integral_complex_ofReal]

/-- The Mellin transform in the reflected variable after subtracting its
linear density pole. The divided difference evaluates the removable point. -/
def gaussianWCenteredCont (z : ℂ) : ℂ :=
  dslope M 1 (-z) - M (-z) * (deriv Z₁ (-z) / Z₁ (-z))

/-- The centered Mellin transform is analytic at every negative real point. -/
theorem analyticAt_gaussianWCenteredCont {r : ℝ} (hr : r < 0) :
    AnalyticAt ℂ gaussianWCenteredCont (r : ℂ) := by
  have hs : Z₁ (-(r:ℂ)) ≠ 0 := by simpa using Z₁_ne_real (r := -r) (by linarith)
  have ha : AnalyticAt ℂ (fun s ↦ dslope M 1 s - M s * (deriv Z₁ s / Z₁ s)) (-(r:ℂ)) :=
    (dslopeM_diff.analyticAt _).sub ((M_diff.analyticAt _).mul
      ((Z₁_diff.analyticAt _).deriv.div (Z₁_diff.analyticAt _) hs))
  exact ha.comp (analyticAt_id.neg)

private theorem uncut_mellin {s : ℂ} (hs : 1 < s.re) :
    mellin gaussianWFull (-s) = (-deriv gaussianWindowZeta s / gaussianWindowZeta s) * M s := by
  exact (mellin_prime_window (fun n ↦ (gaussianMangoldt n : ℂ)) (by simp [gaussianMangoldt])
    W s (mellinConvergent_compact_window (by norm_num) W_cont.continuousOn W_support s)
      (gaussianMangoldt_LSeriesSummable hs)).trans (by rw [gaussianMangoldt_LSeries_eq_neg_logDeriv hs])

/-- Agreement with the convergent original integral throughout the starting
half-plane, including the simple counterterm with the exact window mass. -/
theorem gaussianWCenteredCont_eq {z : ℂ} (hz : z.re < -1) :
    gaussianWCenteredCont z = mellin gaussianWFull z +
      (((∫ y in Set.Ioi 0, manuscriptWindow y) : ℝ) : ℂ) / (z+1) := by
  let s := -z
  have hs : 1 < s.re := by simp [s]; linarith
  have hne : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hsub := sub_ne_zero.mpr hne
  have hZ : gaussianWindowZeta s ≠ 0 := mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hs)
    (LFunction_ne_zero_of_one_le_re (χ := betaX) (Or.inl betaX_ne_one) hs.le)
  have hD : DifferentiableAt ℂ gaussianWindowZeta s :=
    (differentiableAt_riemannZeta hne).mul (differentiable_LFunction betaX_ne_one s)
  have hev : Z₁ =ᶠ[𝓝 s] (fun w ↦ (w-1)*gaussianWindowZeta w) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with w hw using Z₁_eq hw
  have hder : deriv Z₁ s = gaussianWindowZeta s + (s-1)*deriv gaussianWindowZeta s := by
    rw [hev.deriv_eq, deriv_fun_mul (by fun_prop) hD, deriv_sub_const, deriv_id'', one_mul]
  have hzz : z = -s := (neg_neg z).symm
  rw [hzz, uncut_mellin hs, gaussianWCenteredCont, neg_neg, dslope_of_ne _ hne, slope_def_field,
    hder, Z₁_eq hne, ← M_one]
  have hminus : -s + 1 ≠ 0 := by intro h; apply hne; linear_combination -h
  generalize hval : gaussianWindowZeta s = a at hZ ⊢
  field_simp [hsub, hZ, hminus]
  ring

/-- The complex Mellin convention agrees with the real physical window at every scale. -/
theorem gaussianWFull_ofReal_re (x : ℝ) : ((gaussianWFull x).re : ℂ) = gaussianWFull x := by
  let a := ∑' n : ℕ, gaussianMangoldt n * manuscriptWindow (n / x)
  have h : gaussianWFull x = (a : ℂ) := by
    unfold a gaussianWFull normWindowSum
    simp only [Complex.ofReal_tsum, Complex.ofReal_mul]
  rw [h, Complex.ofReal_re]

theorem gaussianWFull_continuousOn : ContinuousOn gaussianWFull (Ioi 0) := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  obtain ⟨N,hN⟩ := exists_nat_ge (2*(y+1))
  let P t := ∑ n ∈ Finset.range (N+1), (gaussianMangoldt n : ℂ) * W (n/t)
  have hc : ContinuousAt P y := by
    dsimp only [P]
    apply tendsto_finset_sum
    intro n _
    exact continuousAt_const.mul (W_cont.continuousAt.comp
      (continuousAt_const.div continuousAt_id (ne_of_gt hy)))
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hy (lt_add_one y)] with t ht
  apply tsum_eq_sum
  intro n hn
  change (gaussianMangoldt n : ℂ)*W (n/t) = 0
  by_cases hW : W (n/t) = 0
  · rw [hW, mul_zero]
  · have hb := (div_le_iff₀ ht.1).mp (W_support hW).2
    have hle : (n:ℝ) ≤ N := hb.trans ((mul_le_mul_of_nonneg_left ht.2.le (by norm_num)).trans hN)
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hle)))).elim

theorem gaussianWFull_continuousOn_Ici_one : ContinuousOn gaussianWFull (Ici 1) :=
  gaussianWFull_continuousOn.mono (Set.Ici_subset_Ioi.mpr (by norm_num))

theorem gaussianWFull_zero_below_one {x : ℝ} (hx : 0 < x) (h1 : x < 1) : gaussianWFull x = 0 := by
  unfold gaussianWFull normWindowSum
  suffices h : ∀ n : ℕ, (gaussianMangoldt n : ℂ) * (manuscriptWindow (n/x) : ℂ) = 0 by simp only [h, tsum_zero]
  intro n
  by_cases hn : n ≤ 1
  · interval_cases n <;> simp [gaussianMangoldt]
  have ht : 2 < (n:ℝ)/x := (lt_div_iff₀ hx).mpr (by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith)
  have hw : manuscriptWindow (n/x) = 0 := Function.notMem_support.mp fun h ↦ ht.not_ge (manuscriptWindow_support h).2
  simp [hw]

private theorem gaussianWFull_bound {x : ℝ} (hx : 0 < x) :
    ‖gaussianWFull x‖ ≤ (128*(Real.log 4+4))*x := by
  rw [gaussianWFull_eq_finiteGaussianSum hx, Complex.norm_real, Real.norm_eq_abs]
  have ha : 0 ≤ finiteGaussianSum manuscriptWindow (2*x) x :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (manuscriptWindow_nonneg _) (gaussianMangoldt_bounds n).1
  rw [abs_of_nonneg ha]
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊2*x⌋₊, 64*ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n _
      calc
        _ ≤ 32*(2*ArithmeticFunction.vonMangoldt n) := mul_le_mul
          (manuscriptWindow_le_thirtyTwo _) (gaussianMangoldt_bounds n).2 (gaussianMangoldt_bounds n).1 (by norm_num)
        _ = _ := by ring
    _ = 64*Chebyshev.psi (2*x) := (Finset.mul_sum ..).symm
    _ ≤ 64*((Real.log 4+4)*(2*x)) := mul_le_mul_of_nonneg_left
      (Chebyshev.psi_le_const_mul_self (by positivity)) (by norm_num)
    _ = _ := by ring

theorem gaussianWFull_isBigO : gaussianWFull =O[atTop] (fun x : ℝ ↦ x) := by
  apply Asymptotics.IsBigO.of_bound (128*(Real.log 4+4))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simpa only [Real.norm_eq_abs, abs_of_pos hx] using gaussianWFull_bound hx

theorem gaussianWFull_re_continuousOn_Ici_one :
    ContinuousOn (fun x ↦ (gaussianWFull x).re) (Ici 1) :=
  continuous_re.comp_continuousOn gaussianWFull_continuousOn_Ici_one

theorem gaussianWFull_re_isBigO : (fun x ↦ (gaussianWFull x).re) =O[atTop] (fun x : ℝ ↦ x) :=
  (Asymptotics.isBigO_of_le _ (fun x ↦ Complex.abs_re_le_norm (gaussianWFull x))).trans
    gaussianWFull_isBigO

private theorem gaussianWFull_mellinConvergent {z : ℂ} (hz : z.re < -1) :
    MellinConvergent gaussianWFull z := by
  apply mellinConvergent_of_isBigO_rpow (a := -1) (b := z.re-1)
    (gaussianWFull_continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (by simpa using gaussianWFull_isBigO) hz _ (by linarith)
  apply Asymptotics.IsBigO.of_bound 0
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with x hx
  rw [gaussianWFull_zero_below_one hx.1 hx.2]
  simp

/-- At cutoff one the only correction is the exact elementary density integral.
The Gaussian coefficients at norms zero and one both vanish. -/
theorem gaussianWCenteredCont_eq_tail_one {z : ℂ} (hz : z.re < -1) :
    gaussianWCenteredCont z = ∫ t : ℝ in Set.Ici 1, (t:ℂ)^(z-1) *
      (((gaussianWFull t).re - (∫ y : ℝ in Set.Ioi 0, manuscriptWindow y)*t : ℝ) : ℂ) := by
  let D : ℝ := ∫ y : ℝ in Set.Ioi 0, manuscriptWindow y
  let f (t : ℝ) := (t:ℂ)^(z-1) * gaussianWFull t
  have hf₀ : IntegrableOn f (Ioi (0:ℝ)) := by
    simpa only [MellinConvergent, f, smul_eq_mul] using gaussianWFull_mellinConvergent hz
  have hf : IntegrableOn f (Ioi (1:ℝ)) := hf₀.mono_set (Ioi_subset_Ioi zero_le_one)
  have he : mellin gaussianWFull z = ∫ t in Ioi (1:ℝ), f t := by
    unfold mellin
    change (∫ t in Ioi (0:ℝ), f t) = _
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (1:ℝ)] with t hne
    by_cases ht : 1 < t
    · exact (Set.indicator_of_mem (show t ∈ Ioi (0:ℝ) from zero_lt_one.trans ht) _).trans
        (Set.indicator_of_mem (show t ∈ Ioi (1:ℝ) from ht) _).symm
    by_cases h0 : 0 < t
    · have h1 : t < 1 := lt_of_le_of_ne (not_lt.mp ht) hne
      simp only [Set.indicator_apply, Set.mem_Ioi, if_pos h0, if_neg ht, f,
        gaussianWFull_zero_below_one h0 h1, mul_zero]
    · simp only [Set.indicator_apply, Set.mem_Ioi, if_neg h0, if_neg ht]
  have hc : IntegrableOn (fun t : ℝ ↦ (D:ℂ)*(t:ℂ)^z) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hz zero_lt_one).const_mul _
  rw [integral_Ici_eq_integral_Ioi, gaussianWCenteredCont_eq hz, he]
  calc
    _ = (∫ t in Ioi (1:ℝ), f t) - ∫ t in Ioi (1:ℝ), (D:ℂ)*(t:ℂ)^z := by
      erw [MeasureTheory.integral_const_mul (μ := volume.restrict (Ioi (1:ℝ))) (D:ℂ), integral_Ioi_cpow_of_lt hz zero_lt_one]
      simp only [Complex.ofReal_one, Complex.one_cpow]
      dsimp only [D]
      ring
    _ = _ := by
      rw [← integral_sub hf hc]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have hpow : (t:ℂ)^(z-1) * t = (t:ℂ)^z := by
        calc
          _ = (t:ℂ)^((z-1)+1) := by rw [Complex.cpow_add _ _ ht0, Complex.cpow_one]
          _ = _ := by rw [sub_add_cancel]
      push_cast
      rw [gaussianWFull_ofReal_re]
      dsimp only [f, D] at *
      rw [← hpow]
      ring

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.gaussianWFull_eq_finiteGaussianSum
#print axioms CompactDualSpectrum.FloorIteration.gaussianWCenteredCont_eq
#print axioms CompactDualSpectrum.FloorIteration.analyticAt_gaussianWCenteredCont
#print axioms CompactDualSpectrum.FloorIteration.gaussianWCenteredCont_eq_tail_one
