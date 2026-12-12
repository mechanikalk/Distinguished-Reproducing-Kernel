import ManuscriptFrequencyOne
import SignedSplitScaleAverage

noncomputable section
open Set Filter MeasureTheory CompactDualHeight
open scoped Topology
namespace CompactDualSpectrum.FloorIteration

/-- Normalized weight remaining when the two endpoint counts have scale ratio b. -/
def manuscriptEndpointWeight (b u : ℝ) : ℝ :=
  manuscriptWindow u - manuscriptWindow (u/b)/b

/-- This is an identity of ordinary finite split-prime sums, with the cutoff
chosen to include both complete endpoint windows. -/
theorem manuscriptEndpointWeight_prime_sum {b x : ℝ} (hb : 1 ≤ b) (hx : 0 < x) :
    PrimeTorus.primeSum ⌊2*(b*x)⌋₊ (manuscriptEndpointWeight b) x =
      splitWindow manuscriptWindow x - splitWindow manuscriptWindow (b*x)/b := by
  have hbx : x ≤ b*x := le_mul_of_one_le_left hx.le hb
  rw [splitWindow_eq_of_cutoff _ manuscriptWindow_support hx (T := 2*(b*x)) (by linarith),
      splitWindow_eq_of_cutoff _ manuscriptWindow_support (hx.trans_le hbx) (T := 2*(b*x)) le_rfl]
  unfold PrimeTorus.primeSum
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [manuscriptEndpointWeight, show (p:ℝ)/x/b = p/(b*x) by ring]
  ring

/-- Summing all the intermediate signed windows gives exactly this one
physical test, evaluated on split primes up to the larger endpoint. -/
theorem manuscriptEndpointWeight_dyadic_ladder {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (∑ j ∈ Finset.range k, splitDifference manuscriptWindow (2^j*x)/(2^j*x)) =
      2/x * PrimeTorus.primeSum ⌊2*((2:ℝ)^k*x)⌋₊ (manuscriptEndpointWeight ((2:ℝ)^k)) x := by
  rw [split_dyadic_telescope manuscriptWindow manuscriptWindow_support hx,
    manuscriptEndpointWeight_prime_sum (one_le_pow₀ (by norm_num)) hx]
  ring

/-- At scale ratio b the density normalization multiplies each Mellin value
by 1 − b^(s−1). This calculation also covers the square pair b=4. -/
theorem manuscriptEndpointWeight_mellin {b : ℝ} (hb : 0 < b) (s : ℂ) :
    mellin (fun u ↦ (manuscriptEndpointWeight b u : ℂ)) s =
      (1-(b:ℂ)^(s-1))*mellin (fun u ↦ (manuscriptWindow u : ℂ)) s := by
  let W := fun u : ℝ ↦ (manuscriptWindow u : ℂ)
  have hc := (Complex.continuous_ofReal.comp manuscriptWindow_continuous).continuousOn
    (s := Icc (1/2) 2)
  have hsupp : Function.support W ⊆ Icc (1/2) 2 :=
    fun _ hu ↦ Ioc_subset_Icc_self (manuscriptWindow_support (Complex.ofReal_ne_zero.mp hu))
  have hW : MellinConvergent W s := mellinConvergent_compact_window (by norm_num) hc hsupp s
  have hd : MellinConvergent (fun y ↦ W (y/b)) s := by
    simpa only [div_eq_mul_inv,mul_comm b⁻¹] using
      (MellinConvergent.comp_mul_left (f := W) (s := s) (a := b⁻¹) (inv_pos.mpr hb)).mpr hW
  have hm : mellin (fun y ↦ W (y/b)) s = (b:ℂ)^s * mellin W s := by
    have h := mellin_comp_mul_right W s (a := b⁻¹) (inv_pos.mpr hb)
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hb.le]; exact Real.pi_pos.ne),
      Complex.cpow_neg, inv_inv, smul_eq_mul] at h
    simpa only [div_eq_mul_inv] using h
  have h := (hasMellin_sub hW (hd.const_smul ((b:ℂ)⁻¹))).2
  rw [mellin_const_smul, hm, smul_eq_mul] at h
  have he (u : ℝ) : (manuscriptEndpointWeight b u : ℂ) =
      W u - ((b:ℂ)⁻¹) • W (u/b) := by simp [manuscriptEndpointWeight,W,div_eq_mul_inv,mul_comm]
  simp_rw [he]
  rw [h, Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hb.ne'), Complex.cpow_one]
  ring

/-- The exact distance of the multiplier from one depends only on the
real part. In particular one cannot tune the height to remove a strip zero. -/
theorem manuscriptEndpointWeight_multiplier_error {b : ℝ} (hb : 0 < b) (s : ℂ) :
    ‖(1-(b:ℂ)^(s-1))-1‖ = b^(s.re-1) := by
  rw [show (1-(b:ℂ)^(s-1))-1 = -((b:ℂ)^(s-1)) by ring, norm_neg,
    Complex.norm_cpow_eq_rpow_re_of_pos hb, Complex.sub_re, Complex.one_re]

/-- Every endpoint ratio at least two retains a fixed positive fraction of
the Mellin coefficient at a point strictly to the left of one. -/
theorem manuscriptEndpointWeight_mellin_lower {b : ℝ} (hb : 2 ≤ b) {s : ℂ} (hs : s.re < 1) :
    (1 - (2:ℝ)^(s.re-1)) * ‖mellin (fun u ↦ (manuscriptWindow u : ℂ)) s‖ ≤
      ‖mellin (fun u ↦ (manuscriptEndpointWeight b u : ℂ)) s‖ := by
  have hb₀ : 0 < b := by linarith
  rw [manuscriptEndpointWeight_mellin hb₀, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := norm_sub_norm_le (1:ℂ) ((b:ℂ)^(s-1))
  rw [norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hb₀, Complex.sub_re, Complex.one_re] at h
  have hmono := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) hb (by linarith : s.re-1 ≤ 0)
  linarith

theorem manuscriptEndpointWeight_mellin_ne_zero {b : ℝ} (hb : 1 < b) {s : ℂ}
    (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    mellin (fun u ↦ (manuscriptEndpointWeight b u : ℂ)) s ≠ 0 := by
  rw [manuscriptEndpointWeight_mellin (zero_lt_one.trans hb)]
  apply mul_ne_zero _ (manuscriptWindow_mellin_ne_zero _ (by
    norm_num [Complex.sub_re,abs_le]; constructor <;> linarith))
  intro hz
  have h := manuscriptEndpointWeight_multiplier_error (zero_lt_one.trans hb) s
  rw [hz,zero_sub,norm_neg,norm_one] at h
  exact (ne_of_lt (Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith : s.re-1<0))) h.symm

/-- Along an arbitrarily long dyadic ladder, the normalized Mellin value
converges back to the Mellin value of the original manuscript packet. -/
theorem tendsto_manuscriptEndpointWeight_dyadic_mellin {s : ℂ} (hs : s.re < 1) :
    Tendsto (fun k : ℕ ↦ mellin (fun u ↦ (manuscriptEndpointWeight ((2:ℝ)^k) u : ℂ)) s)
      atTop (𝓝 (mellin (fun u ↦ (manuscriptWindow u : ℂ)) s)) := by
  have hr := (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have hm : Tendsto (fun k : ℕ ↦ 1-(((2:ℝ)^k:ℝ):ℂ)^(s-1)) atTop (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun k : ℕ ↦ ((2:ℝ)^k)^(s.re-1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,neg_sub] using hr
    exact hpow.congr fun k ↦ (manuscriptEndpointWeight_multiplier_error (by positivity : 0 < (2:ℝ)^k) s).symm
  have h := hm.mul_const (mellin (fun u ↦ (manuscriptWindow u : ℂ)) s)
  rw [one_mul] at h
  exact h.congr fun k ↦ (manuscriptEndpointWeight_mellin (by positivity : 0 < (2:ℝ)^k) s).symm

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscriptEndpointWeight_prime_sum
#print axioms CompactDualSpectrum.FloorIteration.manuscriptEndpointWeight_mellin
#print axioms CompactDualSpectrum.FloorIteration.manuscriptEndpointWeight_multiplier_error
#print axioms CompactDualSpectrum.FloorIteration.manuscriptEndpointWeight_mellin_ne_zero
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptEndpointWeight_dyadic_mellin

#print axioms CompactDualSpectrum.FloorIteration.manuscriptEndpointWeight_dyadic_ladder
#print axioms CompactDualSpectrum.FloorIteration.manuscriptEndpointWeight_mellin_lower
