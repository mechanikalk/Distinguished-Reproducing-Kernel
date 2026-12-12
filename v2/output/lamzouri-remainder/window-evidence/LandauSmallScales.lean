import LandauSqrtBarrier
import LandauPositiveJet

noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology ComplexOrder Asymptotics
namespace CompactDualSpectrum.FloorIteration

private theorem tail_has_fixed_sign {H : ℝ → ℝ} {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε)
    (hc : ContinuousOn H (Ici 1))
    (h : ∀ x, A ≤ x → ε*Real.sqrt x < |H x|) :
    ∃ d : ℝ, ∀ x ∈ Ici A, 0 ≤ d*H x - ε*Real.sqrt x := by
  have hzero (x : ℝ) (hx : A ≤ x) : H x ≠ 0 := by
    intro he
    have hs := h x hx
    rw [he,abs_zero] at hs
    exact (not_lt_of_ge (mul_nonneg hε.le (Real.sqrt_nonneg _))) hs
  have hcA := hc.mono (Ici_subset_Ici.mpr hA)
  by_cases hp : ∃ x ∈ Ici A, 0 < H x
  · obtain ⟨p,hp,hp'⟩ := hp
    refine ⟨1, fun x hx ↦ ?_⟩
    have hx' : 0 ≤ H x := by
      by_contra! hn
      obtain ⟨y,hy,hyz⟩ := isPreconnected_Ici.intermediate_value hx hp hcA
        (show (0:ℝ) ∈ Icc (H x) (H p) from ⟨hn.le,hp'.le⟩)
      exact hzero y hy hyz
    rw [one_mul,sub_nonneg]
    simpa only [abs_of_nonneg hx'] using (h x hx).le
  · push Not at hp
    refine ⟨-1, fun x hx ↦ ?_⟩
    rw [neg_one_mul,sub_nonneg]
    simpa only [abs_of_nonpos (hp x hx)] using (h x hx).le

private theorem barrier_residue {K : ℂ → ℂ} {ε : ℝ}
    (hc : ContinuousAt K ((-(1/2):ℝ):ℂ)) :
    Tendsto (fun r : ℝ ↦ (-(1/2)-r) * (K r + (ε:ℂ)/((r:ℂ)+1/2)).re)
      (𝓝[<] (-(1/2):ℝ)) (𝓝 (-ε)) := by
  let b := (-(1/2):ℝ)
  have hK : ContinuousAt (fun r : ℝ ↦ (K r).re) b :=
    Complex.continuous_re.continuousAt.comp (hc.comp Complex.continuous_ofReal.continuousAt)
  have h : Tendsto (fun r : ℝ ↦ (b-r)*(K r).re - ε) (𝓝[<] b) (𝓝 (-ε)) := by
    have hc₀ : ContinuousAt (fun r : ℝ ↦ b-r) b := continuousAt_const.sub continuousAt_id
    have ht := (hc₀.mul hK).tendsto.sub_const ε
    simpa only [Pi.mul_apply,sub_self,zero_mul,zero_sub] using ht.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := b) (s := Iio b)] with r hr
  have hz : r+1/2 ≠ 0 := by dsimp [b,Iio] at hr; linarith
  rw [Complex.add_re,show (r:ℂ)+1/2 = ((r+1/2:ℝ):ℂ) by push_cast; rfl,
    Complex.div_ofReal_re,Complex.ofReal_re]
  dsimp only [b]
  rw [mul_add,show (-(1/2)-r)*(ε/(r+1/2)) = -ε by
    rw [show (-(1/2):ℝ)-r = -(r+1/2) by ring,neg_mul,mul_comm,div_mul_cancel₀ _ hz]]
  ring

/-- If a continuous real function of at most linear growth has a tail Mellin
transform that continues holomorphically along the real segment from -2 through
-1/2, it approaches zero on the square-root scale arbitrarily far out. -/
theorem landau_recurrent_sqrt_small {H : ℝ → ℝ} {B : ℂ → ℂ}
    (hc : ContinuousOn H (Ici 1)) (hH : H =O[atTop] fun t : ℝ ↦ t)
    (hB : ∀ r ∈ Icc (-2 : ℝ) (-(1/2)), AnalyticAt ℂ B (r : ℂ))
    (hM : ∀ z : ℂ, z.re < -1 → B z = ∫ t in Ici (1:ℝ), (t:ℂ)^(z-1) * (H t:ℂ))
    {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ x : ℝ, A ≤ x ∧ |H x| ≤ ε*Real.sqrt x := by
  by_contra! h
  obtain ⟨d,hd⟩ := tail_has_fixed_sign hA hε hc h
  let f := fun t : ℝ ↦ d*H t-ε*Real.sqrt t
  have hfc : ContinuousOn f (Ici 1) := landau_sqrt_barrier_continuousOn hc d ε
  have hfO : f =O[atTop] fun t : ℝ ↦ t := landau_sqrt_barrier_isBigO hH d ε
  let L := fun z : ℂ ↦ ∫ t in Ico 1 A, (t:ℂ)^(z-1) * (f t:ℂ)
  let K := fun z : ℂ ↦ (d:ℂ)*B z - L z
  let F := fun z : ℂ ↦ K z + (ε:ℂ)/(z+1/2)
  have hL : Differentiable ℂ L := landau_mellin_cutoff_differentiable hA hfc
  have hK (r : ℝ) (hr : r ∈ Icc (-2 : ℝ) (-(1/2))) : AnalyticAt ℂ K (r:ℂ) :=
    (analyticAt_const.mul (hB r hr)).sub (hL.analyticAt _)
  have hF (r : ℝ) (hr : r ∈ Ico (-2 : ℝ) (-(1/2))) : AnalyticAt ℂ F (r:ℂ) := by
    refine (hK r (Ico_subset_Icc_self hr)).add (analyticAt_const.div (analyticAt_id.add analyticAt_const) ?_)
    intro hz
    have he := congrArg Complex.re hz
    norm_num at he
    linarith [hr.2]
  have heq : F =ᶠ[𝓝 (-2:ℂ)] (fun z : ℂ ↦ ∫ t in Ici A, (t:ℂ)^(z-1) * (f t:ℂ)) := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (show (-2:ℂ).re < -1 by norm_num)] with z hz
    have hb := landau_sqrt_barrier_mellin hc hH d ε hz
    have hs := landau_mellin_tail_split hA hfc hfO hz
    change (∫ t in Ici (1:ℝ), (t:ℂ)^(z-1) * (f t:ℂ)) = _ at hb
    rw [hs, ← hM z hz] at hb
    dsimp only [F,K,L]
    linear_combination -hb
  have hpos (n : ℕ) : 0 ≤ iteratedDeriv n F ((-2:ℝ):ℂ) := by
    norm_num only [Complex.ofReal_neg,Complex.ofReal_ofNat]
    rw [heq.iteratedDeriv_eq n]
    exact landau_tail_mellin_moments_nonneg hA (hfc.mono (Ici_subset_Ici.mpr hA)) hfO hd n
  have hr := barrier_residue (ε := ε) (hK (-(1/2)) ⟨by norm_num,le_rfl⟩).continuousAt
  have hn := nonneg_mellin_left_residue (a := -2) (b := -(1/2)) (F := F)
    (by norm_num) hF hpos (by exact hr)
  linarith

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.landau_recurrent_sqrt_small
