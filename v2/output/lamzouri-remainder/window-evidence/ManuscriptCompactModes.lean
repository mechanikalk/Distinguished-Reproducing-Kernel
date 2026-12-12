import ManuscriptSplitCancellation

noncomputable section
open MeasureTheory Filter Finset Set ArithmeticFunction
open scoped Topology ContDiff
namespace CompactDualSpectrum.FloorIteration
open CompactDualHeight ArithmeticFunction.vonMangoldt

private abbrev progression := residueClass (1 : ZMod 4)
def manuscriptSplitLog (n : ℕ) : ℝ := if n.Prime then progression n else 0
private def powerTail (n : ℕ) : ℂ := if n.Prime then 0 else (progression n : ℂ)

theorem manuscriptSplitLog_wiener :
    IsWienerIkehara manuscriptSplitLog (Real.log 4 + 4) (1/2)
      (fun s ↦ LFunctionResidueClassAux (1 : ZMod 4) s - LSeries powerTail s) := by
  have ht : LSeriesSummable powerTail 1 := by
    apply (Complex.summable_ofReal.mpr (summable_residueClass_non_primes_div (1 : ZMod 4))).congr
    intro n
    by_cases h : n = 0
    · simp [h,LSeries.term]
    · by_cases hp : n.Prime <;> simp [LSeries.term_of_ne_zero h,powerTail,hp,progression]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, split_residue_wiener_ikehara.continuousOn.sub ?_, fun s hs ↦ ?_⟩
  · dsimp [manuscriptSplitLog]
    split <;> simp [residueClass_nonneg]
  · apply le_trans _ (split_residue_wiener_ikehara.sum_range_le n)
    apply sum_le_sum
    intro i _
    by_cases hi : i.Prime <;> simp [manuscriptSplitLog,hi,residueClass_nonneg]
  · exact continuousOn_tsum (u := fun n ↦ ‖LSeries.term powerTail 1 n‖)
      (fun n ↦ (show Continuous (fun z ↦ LSeries.term powerTail z n) from
        continuous_iff_continuousAt.mpr fun z ↦ (LSeries.hasDerivAt_term _ _ z).continuousAt).continuousOn)
      ht.norm (fun n z hz ↦ LSeries.norm_term_le_of_re_le_re powerTail (s := 1) (s' := z) hz n)
  · have htail := ht.of_re_le_re (show (1 : ℂ).re ≤ s.re from (show 1 < s.re from hs).le)
    have hall : LSeriesSummable (fun n ↦ (progression n : ℂ)) s :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re <| (abscissaOfAbsConv_residueClass_le_one (1 : ZMod 4)).trans_lt
        (by exact_mod_cast (show 1 < s.re from hs))
    have hf : (fun n ↦ (manuscriptSplitLog n : ℂ)) = (fun n ↦ (progression n : ℂ)) - powerTail := by
      funext n
      by_cases h : n.Prime <;> simp [manuscriptSplitLog,powerTail,h]
    rw [split_residue_wiener_ikehara.eqOn hs]
    change _ = LSeries (fun n ↦ (manuscriptSplitLog n : ℂ)) s - _
    rw [hf,LSeries_sub hall htail]
    ring

private abbrev shape (v : ℝ) := manuscriptDyadicWeight v ^ 2

private theorem shape_support : Function.support shape ⊆ Icc (1/2) 4 := by
  intro y hy
  by_contra h
  have h₁ : manuscriptWindow y = 0 := by
    by_contra hw
    obtain ⟨a,b⟩ := manuscriptWindow_support hw
    exact h ⟨a.le,by linarith⟩
  have h₂ : manuscriptWindow (y/2) = 0 := by
    by_contra hw
    obtain ⟨a,b⟩ := manuscriptWindow_support hw
    exact h ⟨by linarith,by linarith⟩
  exact hy (by simp [shape,manuscriptDyadicWeight,h₁,h₂])

private theorem shape_smooth : ContDiff ℝ ∞ shape := by
  unfold shape manuscriptDyadicWeight
  have := manuscriptWindow_contDiff
  fun_prop

private def mass (x : ℝ) := ∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊, Real.log p * shape (p/x)

theorem manuscriptSplitLog_tsum_eq_split_window {ψ : ℝ → ℝ} (hs : Function.support ψ ⊆ Icc (1/2) 4)
    {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, manuscriptSplitLog n * ψ (n/x)) = ∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊, Real.log p * ψ (p/x) := by
  have he (n : ℕ) : manuscriptSplitLog n = if n.Prime ∧ n%4 = 1 then Real.log n else 0 := by
    have hm : (n : ZMod 4) = 1 ↔ n%4 = 1 := by
      rw [← (ZMod.val_injective 4).eq_iff, ZMod.val_natCast, ZMod.val_one_eq_one_mod]
    by_cases hp : n.Prime <;> simp [manuscriptSplitLog,progression,residueClass,indicator_apply,
      hm,hp,vonMangoldt_apply_prime]
  rw [tsum_eq_sum (s := PrimeTorus.splitPrimes ⌊4*x⌋₊) (fun n hn ↦ ?_)]
  · exact sum_congr rfl fun n hn ↦ by rw [he,if_pos (mem_filter.mp hn).2]
  · rw [he]
    split_ifs with hp
    · suffices hw : ψ (n/x) = 0 by rw [hw,mul_zero]
      by_contra hw
      exact hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.1.pos,Nat.le_floor ((div_le_iff₀ hx).mp
        (hs hw).2)⟩,hp⟩)
    · rw [zero_mul]

/-- Smooth density of ordinary split primes in the complete physical cutoff,
with the residue one half of the progression one modulo four. -/
theorem tendsto_smooth_split_prime_sum {ψ : ℝ → ℝ} (hc : ContDiff ℝ ∞ ψ)
    (hs : Function.support ψ ⊆ Icc (1/2) 4) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊, Real.log p * ψ (p/x))/x) atTop
      (𝓝 ((1/2) * ∫ t in Ioi 0, ψ t)) := by
  have h := WienerIkehara.tendsto_sum_div_smooth_real manuscriptSplitLog_wiener hc
    (compact_of_support_interval hs) (fun y hy ↦
      lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ((closure_minimal hs isClosed_Icc) hy).1)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [manuscriptSplitLog_tsum_eq_split_window hs hx]

private theorem mass_limit : Tendsto (fun x ↦ mass x/x) atTop
    (𝓝 ((1/2) * ∫ t in Ioi 0, shape t)) :=
  tendsto_smooth_split_prime_sum shape_smooth shape_support

/-- The diagonal mass constant is strictly positive for the manuscript packet. -/
theorem manuscript_dyadic_square_mass_pos :
    0 < ∫ t : ℝ in Ioi 0, manuscriptDyadicWeight t ^ 2 := by
  have hz : manuscriptWindow (1/2) = 0 := by
    by_contra h
    exact (lt_irrefl _) (manuscriptWindow_support h).1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ ?_)]
  · apply shape_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (compact_of_support_interval shape_support) (fun _ ↦ sq_nonneg _) (x := 1)
    change (2*manuscriptWindow 1 - manuscriptWindow (1/2))^2 ≠ 0
    rw [hz,sub_zero]
    exact pow_ne_zero 2 (mul_ne_zero (by norm_num) manuscriptWindow_one_pos.ne')
  · by_contra he
    exact hy (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (shape_support he).1)

private def energy (x : ℝ) := ∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊,
  (PrimeTorus.primeWeight manuscriptWindow x p)^2

private theorem weight_eq (p : ℕ) (x : ℝ) : PrimeTorus.primeWeight manuscriptWindow x p =
    2 * Real.log p * manuscriptDyadicWeight (p/x) := by
  simp only [PrimeTorus.primeWeight,manuscriptDyadicWeight,show (p : ℝ)/x/2=p/(2*x) by ring]

private theorem energy_log_error {x : ℝ} (hx : 0 < x) :
    |energy x - 4*Real.log x*mass x| ≤ 4*Real.log 4*mass x := by
  unfold energy mass
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro p hp
  rw [weight_eq]
  have hprime := (mem_filter.mp hp).2.1
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
  have hlam : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
  by_cases hv : shape (p/x) = 0
  · have h := sq_eq_zero_iff.mp hv
    simp [hv,h]
  · have hlow := (shape_support hv).1
    have hup := (shape_support hv).2
    have hl : -Real.log 4 ≤ Real.log (p/x) := by
      have h := Real.log_le_log (by norm_num : (0:ℝ)<4⁻¹) (show (4:ℝ)⁻¹ ≤ p/x by linarith)
      rwa [Real.log_inv] at h
    have h := abs_le.mpr ⟨hl,Real.log_le_log (div_pos hp0 hx) hup⟩
    have he : (2*Real.log p*manuscriptDyadicWeight (p/x))^2 -
        4*Real.log x*(Real.log p*shape (p/x)) =
        Real.log (p/x) * (4*Real.log p*shape (p/x)) := by
      rw [Real.log_div hp0.ne' hx.ne']
      unfold shape
      ring
    have hnonneg : 0 ≤ 4*Real.log p*shape (p/x) := mul_nonneg (by positivity) (sq_nonneg _)
    rw [he,abs_mul,abs_of_nonneg hnonneg]
    calc
      _ ≤ Real.log 4 * (4 * Real.log p * shape (p / x)) :=
        mul_le_mul_of_nonneg_right h hnonneg
      _ = _ := by ring

/-- The exact leading constant of the Haar mean square of the manuscript's
signed angular polynomial on the compact torus. -/
theorem manuscript_compact_energy_asymptotic :
    Tendsto (fun x : ℝ ↦
      ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
        (PrimeTorus.circlePacket ⌊4*x⌋₊ (PrimeTorus.primeWeight manuscriptWindow x))‖ ^ 2 /
          (x * Real.log x)) atTop (𝓝 (2 * ∫ t in Ioi 0, manuscriptDyadicWeight t ^ 2)) := by
  have hlim : Tendsto (fun x : ℝ ↦ energy x/(x*Real.log x) - 4*(mass x/x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have ht := (mass_limit.const_mul (4*Real.log 4)).mul Real.tendsto_log_atTop.inv_tendsto_atTop
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ abs_nonneg _)) _ (by simpa using ht)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog := Real.log_pos hx
    have hx0 : 0 < x := by linarith
    rw [show energy x/(x*Real.log x) - 4*(mass x/x) =
      (energy x - 4*Real.log x*mass x)/(x*Real.log x) by field_simp,
      abs_div,abs_of_pos (mul_pos hx0 hlog)]
    calc
      _ ≤ (4*Real.log 4*mass x)/(x*Real.log x) :=
        div_le_div_of_nonneg_right (energy_log_error hx0) (by positivity)
      _ = _ := by ring
  have H := hlim.add (mass_limit.const_mul 4)
  simpa only [sub_add_cancel,zero_add,← mul_assoc,show (4:ℝ)*(1/2) = 2 by norm_num,
    PrimeTorus.haar_parseval,energy,shape] using H

/-- Dividing the compact Haar energy by the physical scale leaves an
unbounded diagonal contribution. -/
theorem manuscript_compact_energy_div_scale_atTop :
    Tendsto (fun x : ℝ ↦
      ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
        (PrimeTorus.circlePacket ⌊4*x⌋₊ (PrimeTorus.primeWeight manuscriptWindow x))‖ ^ 2 / x)
      atTop atTop := by
  have h := manuscript_compact_energy_asymptotic.pos_mul_atTop
    (mul_pos (by norm_num) manuscript_dyadic_square_mass_pos) Real.tendsto_log_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  field_simp [ne_of_gt (Real.log_pos hx)]

/-- The growing diagonal forces an angular excursion beyond any fixed
square-root envelope at every sufficiently large scale. -/
theorem manuscript_large_angular_value (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∃ t : AddCircle (1:ℝ), C*Real.sqrt x <
      ‖PrimeTorus.circlePacket ⌊4*x⌋₊ (PrimeTorus.primeWeight manuscriptWindow x) t‖ := by
  filter_upwards [manuscript_compact_energy_div_scale_atTop.eventually_gt_atTop (C^2),
    eventually_gt_atTop (0:ℝ)] with x hE hx
  let F := PrimeTorus.circlePacket ⌊4*x⌋₊ (PrimeTorus.primeWeight manuscriptWindow x)
  let L := ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := (1:ℝ))) ℂ
  have hn : ‖L‖ ≤ 1 := by
    simpa [L,measureUnivNNReal] using
      (ContinuousMap.toLp_norm_le (E := ℂ) (p := 2) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := (1:ℝ))))
  by_contra! h
  have hf : ‖F‖ ≤ C*Real.sqrt x := F.norm_le_of_nonempty.mpr h
  have hL : ‖L F‖ ≤ C*Real.sqrt x :=
    (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hn (norm_nonneg F)).trans (by simpa using hf))
  have hb := pow_le_pow_left₀ (norm_nonneg _) hL 2
  rw [mul_pow,Real.sq_sqrt hx.le] at hb
  exact (not_lt_of_ge ((div_le_iff₀ hx).mpr hb)) hE

open scoped InnerProductSpace ComplexConjugate

/-- Translating the actual angular prime polynomial gives the vectors in
the Gram representation of its compact covariance. -/
def manuscriptAngularVector (x : ℝ) (t : AddCircle (1:ℝ)) :
    MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1:ℝ))) :=
  ∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊,
    ((PrimeTorus.primeWeight manuscriptWindow x p : ℂ) * fourier (p : ℤ) t) • fourierLp (T := (1:ℝ)) 2 (p : ℤ)

/-- The angular polynomial with squared actual prime coefficients is a
positive-definite function on the torus, via this explicit Gram factorization. -/
theorem manuscript_compact_covariance_gram (x : ℝ) (s t : AddCircle (1:ℝ)) :
    PrimeTorus.circlePacket ⌊4*x⌋₊ (fun p ↦ (PrimeTorus.primeWeight manuscriptWindow x p)^2) (t-s) =
      ⟪manuscriptAngularVector x s, manuscriptAngularVector x t⟫_ℂ := by
  have ho := (orthonormal_fourier (T := (1:ℝ))).comp (fun p : ℕ ↦ (p : ℤ)) Nat.cast_injective
  unfold manuscriptAngularVector PrimeTorus.circlePacket
  have hGram := ho.inner_sum (fun p ↦
    (PrimeTorus.primeWeight manuscriptWindow x p : ℂ) * fourier (p : ℤ) s) (fun p ↦
    (PrimeTorus.primeWeight manuscriptWindow x p : ℂ) * fourier (p : ℤ) t) (PrimeTorus.splitPrimes ⌊4*x⌋₊)
  simp only [Function.comp_apply] at hGram
  rw [hGram]
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro p _
  rw [map_mul,Complex.conj_ofReal,Complex.ofReal_pow]
  have hf : fourier (p:ℤ) (t-s) = fourier (p:ℤ) t * conj (fourier (p:ℤ) s) := by
    simp only [sub_eq_add_neg,fourier_apply,smul_add,smul_neg,AddCircle.toCircle_add,
      AddCircle.toCircle_neg,Circle.coe_mul,Circle.coe_inv_eq_conj]
  rw [hf]
  ring

/-- Ordered correlations of distinct split primes at the physical angular
identity retain the signs of the manuscript's two-scale weights. -/
def manuscriptDistinctPrimePairs (x : ℝ) : ℝ :=
  let P := PrimeTorus.splitPrimes ⌊4*x⌋₊
  let a := PrimeTorus.primeWeight manuscriptWindow x
  ∑ p ∈ P, a p * ∑ q ∈ P.erase p, a q

private theorem pairs_eq (x : ℝ) : manuscriptDistinctPrimePairs x =
    splitDifference manuscriptWindow x ^ 2 - energy x := by
  let P := PrimeTorus.splitPrimes ⌊4*x⌋₊
  let a := PrimeTorus.primeWeight manuscriptWindow x
  have hS : splitDifference manuscriptWindow x = ∑ p ∈ P, a p := by
    rw [manuscript_split_sum]
    exact sum_congr rfl (fun p _ ↦ (weight_eq p x).symm)
  change (∑ p ∈ P, a p * ∑ q ∈ P.erase p, a q) = _
  rw [hS,pow_two,Finset.sum_mul,energy,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  have H := Finset.sum_erase_add P a hp
  change a p * _ = a p * _ - a p ^ 2
  rw [←H]
  ring

/-- A uniform frequency-one bound would force a negative, explicitly
sized leading correlation of distinct ordinary split primes. -/
theorem manuscript_pair_limit_of_frequency_one_bound {C : ℝ}
    (hC : ∀ x : ℝ, 4 ≤ x → |splitDifference manuscriptWindow x| ≤ C*Real.sqrt x) :
    Tendsto (fun x : ℝ ↦ manuscriptDistinctPrimePairs x/(x*Real.log x)) atTop
      (𝓝 (-(2 * ∫ t in Ioi 0, manuscriptDyadicWeight t ^ 2))) := by
  have hsmall : Tendsto (fun x : ℝ ↦ splitDifference manuscriptWindow x ^ 2/(x*Real.log x))
      atTop (𝓝 0) := by
    have ht := Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (C^2)
    apply squeeze_zero' _ _ (by simpa using ht)
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
      exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (Real.log_pos hx).le)
    · filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx
      have hpos : 0 < x := by linarith
      have hlog := Real.log_pos (show 1 < x by linarith)
      have hb := pow_le_pow_left₀ (abs_nonneg _) (hC x hx) 2
      rw [sq_abs,mul_pow,Real.sq_sqrt hpos.le] at hb
      calc
        _ ≤ (C^2*x)/(x*Real.log x) := div_le_div_of_nonneg_right hb (by positivity)
        _ = _ := by field_simp
  have hE : Tendsto (fun x : ℝ ↦ energy x/(x*Real.log x)) atTop
      (𝓝 (2 * ∫ t in Ioi 0, manuscriptDyadicWeight t ^ 2)) := by
    simpa only [PrimeTorus.haar_parseval,energy] using manuscript_compact_energy_asymptotic
  simpa only [pairs_eq,sub_div,zero_sub] using hsmall.sub hE

/-- At all sufficiently large real scales the positive and negative
frequency-one coefficients each have linear total mass on ordinary split
primes. This is a fixed-packet estimate with the physical cutoff. -/
theorem manuscript_both_sign_masses_linear :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c*x ≤ ∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊, max (PrimeTorus.primeWeight manuscriptWindow x p) 0 ∧
      c*x ≤ ∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊, max (-(PrimeTorus.primeWeight manuscriptWindow x p)) 0 := by
  let J := ∫ y in Ioi 0, shape y
  have hJ : 0 < J := manuscript_dyadic_square_mass_pos
  refine ⟨J/512,by positivity,?_⟩
  have hm := mass_limit.eventually (lt_mem_nhds (show J/4 < (1/2)*J by linarith))
  have hs := tendsto_manuscript_split_div.abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < J/256 by simpa using (show 0 < J/256 by positivity)))
  filter_upwards [hm, hs, eventually_gt_atTop (0:ℝ)] with x hm hs hx
  let P := PrimeTorus.splitPrimes ⌊4*x⌋₊
  let a := PrimeTorus.primeWeight manuscriptWindow x
  have H : mass x ≤ 32 * ∑ p ∈ P, |a p| := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hlog := Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le : (1:ℝ) ≤ p)
    have hV : |manuscriptDyadicWeight (p/x)| ≤ 64 := by
      unfold manuscriptDyadicWeight
      refine abs_le.mpr ⟨?_,?_⟩ <;> linarith [manuscriptWindow_le_thirtyTwo (p/x),
        manuscriptWindow_le_thirtyTwo (p/x/2), manuscriptWindow_nonneg (p/x), manuscriptWindow_nonneg (p/x/2)]
    dsimp only [a]
    rw [weight_eq,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hlog)]
    have hsq := mul_le_mul_of_nonneg_right hV (abs_nonneg (manuscriptDyadicWeight (p/x)))
    rw [←sq, sq_abs] at hsq
    change Real.log p * manuscriptDyadicWeight (p/x)^2 ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hsq hlog]
  have Hs : splitDifference manuscriptWindow x = ∑ p ∈ P, a p := by
    rw [manuscript_split_sum]
    exact sum_congr rfl (fun p _ ↦ (weight_eq p x).symm)
  rw [abs_div,abs_of_pos hx,Hs] at hs
  have hv := (lt_div_iff₀ hx).mp hm
  have hb := abs_lt.mp ((div_lt_iff₀ hx).mp hs)
  have signs (p : ℕ) : |a p| = max (a p) 0 + max (-(a p)) 0 ∧
      a p = max (a p) 0 - max (-(a p)) 0 := by
    rcases le_total 0 (a p) with h | h
    · simp [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · simp [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  have ht := Finset.sum_congr (s₁ := P) rfl (fun p _ ↦ (signs p).1)
  have hd := Finset.sum_congr (s₁ := P) rfl (fun p _ ↦ (signs p).2)
  rw [sum_add_distrib] at ht
  rw [sum_sub_distrib] at hd
  change J/512*x ≤ ∑ p ∈ P, max (a p) 0 ∧ J/512*x ≤ ∑ p ∈ P, max (-(a p)) 0
  constructor <;> linarith

private theorem circlePacket_coefficient_unique (N : ℕ) (a b : ℕ → ℝ)
    (hab : PrimeTorus.circlePacket N a = PrimeTorus.circlePacket N b) :
    ∀ p ∈ PrimeTorus.splitPrimes N, a p = b p := by
  have h : PrimeTorus.circlePacket N (fun p ↦ a p-b p) = 0 := by
    ext t
    have he := congrArg (fun f : C(AddCircle (1:ℝ),ℂ) ↦ f t) hab
    simpa only [PrimeTorus.circlePacket, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, Complex.ofReal_sub, sub_mul, sum_sub_distrib, ContinuousMap.zero_apply]
      using sub_eq_zero.mpr he
  have hP := PrimeTorus.haar_parseval N (fun p ↦ a p-b p)
  rw [h,_root_.map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hP
  intro p hp
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun q _ ↦ sq_nonneg (a q-b q))).mp hP.symm p hp))

/-- The signed polynomial of the actual split primes cannot be realized
with nonnegative spectral weights on their compact circle modes, even if
those weights can be chosen anew at every scale. -/
theorem manuscript_eventually_no_nonnegative_spectrum :
    ∀ᶠ x : ℝ in atTop, ¬ ∃ b : ℕ → ℝ, (∀ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊, 0 ≤ b p) ∧
      PrimeTorus.circlePacket ⌊4*x⌋₊ (PrimeTorus.primeWeight manuscriptWindow x) =
        PrimeTorus.circlePacket ⌊4*x⌋₊ b := by
  obtain ⟨c,hc,h⟩ := manuscript_both_sign_masses_linear
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with x h hx
  rintro ⟨b,hb,he⟩
  have hzero : (∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊, max (-(PrimeTorus.primeWeight manuscriptWindow x p)) 0) = 0 := by
    apply sum_eq_zero
    intro p hp
    rw [circlePacket_coefficient_unique _ _ _ he p hp,max_eq_right (neg_nonpos.mpr (hb p hp))]
  have hh := h.2
  rw [hzero] at hh
  exact (not_lt_of_ge hh) (mul_pos hc hx)

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.tendsto_smooth_split_prime_sum
#print axioms CompactDualSpectrum.FloorIteration.manuscript_dyadic_square_mass_pos
#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_energy_asymptotic
#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_energy_div_scale_atTop
#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_covariance_gram
#print axioms CompactDualSpectrum.FloorIteration.manuscript_large_angular_value

#print axioms CompactDualSpectrum.FloorIteration.manuscript_pair_limit_of_frequency_one_bound

#print axioms CompactDualSpectrum.FloorIteration.manuscript_both_sign_masses_linear

#print axioms CompactDualSpectrum.FloorIteration.manuscript_eventually_no_nonnegative_spectrum
