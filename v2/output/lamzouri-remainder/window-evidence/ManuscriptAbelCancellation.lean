import ManuscriptSmoothWindow
import FloorSplitPrimes
import FinitePrimeWindowTail
import Mathlib.NumberTheory.LSeries.PrimesInAP

noncomputable section
open Set MeasureTheory Filter Finset ArithmeticFunction
open scoped Topology
namespace CompactDualSpectrum.FloorIteration

private def progression (n : ℕ) : ℂ := (vonMangoldt.residueClass (1 : ZMod 4) n : ℂ)
private def higherPowers (n : ℕ) : ℂ := if n.Prime then 0 else progression n
private def primeCoeff : ℕ → ℂ := (2 : ℂ) • (progression - higherPowers)

private theorem primeCoeff_eq (n : ℕ) : primeCoeff n =
    if n.Prime ∧ n%4 = 1 then 2 * (Real.log n : ℂ) else 0 := by
  have hmod : (n : ZMod 4) = 1 ↔ n % 4 = 1 := by
    rw [← (ZMod.val_injective 4).eq_iff, ZMod.val_natCast, ZMod.val_one_eq_one_mod]
  by_cases hp : n.Prime
  · simp [primeCoeff, progression, higherPowers, hp, vonMangoldt.residueClass,
      indicator_apply, hmod, vonMangoldt_apply_prime hp]
    split_ifs <;> simp
  · simp [primeCoeff, higherPowers, hp]

private theorem higherPowers_at_one : LSeriesSummable higherPowers 1 := by
  have raw := vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod 4)
  apply ((Complex.summable_ofReal).mpr raw).congr
  intro n
  by_cases h : n = 0
  · simp [h,LSeries.term]
  · by_cases hp : n.Prime <;> simp [LSeries.term_of_ne_zero h, higherPowers,progression,hp]

private theorem higherPowers_continuousOn :
    ContinuousOn (LSeries higherPowers) {z | 1 ≤ z.re} := by
  apply continuousOn_tsum (u := fun n ↦ ‖LSeries.term higherPowers 1 n‖)
    (fun n ↦ (show Continuous (fun z ↦ LSeries.term higherPowers z n) from
      continuous_iff_continuousAt.mpr fun z ↦ (LSeries.hasDerivAt_term _ _ z).continuousAt).continuousOn)
    higherPowers_at_one.norm
  exact fun n z hz ↦ LSeries.norm_term_le_of_re_le_re higherPowers (s := 1) (s' := z) hz n

private theorem progression_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable progression s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re <| (vonMangoldt.abscissaOfAbsConv_residueClass_le_one (1 : ZMod 4)).trans_lt
    (by exact_mod_cast hs)

private theorem cutoff_eq_prime_window (y X : ℝ) (hy : 0 < y) (hcut : 2*y ≤ X) :
    normWindowSum primeCoeff (fun t ↦ (CompactDualHeight.manuscriptWindow t : ℂ)) y =
      (PrimeTorus.primeSum ⌊X⌋₊ CompactDualHeight.manuscriptWindow y : ℂ) := by
  unfold normWindowSum PrimeTorus.primeSum
  rw [tsum_eq_sum (s := PrimeTorus.splitPrimes ⌊X⌋₊) (fun n hn ↦ ?_),Complex.ofReal_sum]
  · exact sum_congr rfl fun p hp ↦ by simp [primeCoeff_eq p,(mem_filter.mp hp).2]
  · rw [primeCoeff_eq]
    split_ifs with hp
    · suffices h : CompactDualHeight.manuscriptWindow ((n:ℝ)/y) = 0 by simp [h]
      by_contra hw
      have hle := ((div_le_iff₀ hy).mp (CompactDualHeight.manuscriptWindow_support hw).2).trans hcut
      exact hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.1.pos,Nat.le_floor hle⟩,hp⟩)
    · rw [zero_mul]

private abbrev W (y : ℝ) : ℂ := (CompactDualHeight.manuscriptWindow y : ℂ)
private theorem W_cont : Continuous W := Complex.continuous_ofReal.comp CompactDualHeight.manuscriptWindow_continuous
private theorem W_supp : Function.support W ⊆ Icc (1/2) 2 :=
  fun _ ht ↦ Ioc_subset_Icc_self (CompactDualHeight.manuscriptWindow_support (Complex.ofReal_ne_zero.mp ht))

private theorem split_mellin {s : ℂ} (hs : 1 < s.re) :
    mellin (fun x ↦ (splitDifference CompactDualHeight.manuscriptWindow x : ℂ)) (-s) =
      ((2:ℂ) - (2:ℂ)^s) * mellin W s * LSeries primeCoeff s := by
  have ht := LSeriesSummable.of_re_le_re (show (1:ℂ).re ≤ s.re from hs.le) higherPowers_at_one
  rw [← mellin_dyadic_normWindowSum primeCoeff (by simp [primeCoeff_eq]) W
    (by norm_num) W_cont.continuousOn W_supp s (((progression_summable hs).sub ht).smul 2)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change _ • _ = _ • _
  congr 1
  have hx0 : 0 < x := hx
  dsimp only [W]
  rw [cutoff_eq_prime_window x (4*x) hx0 (by linarith),
    cutoff_eq_prime_window (2*x) (4*x) (by positivity) (by linarith)]
  simp [splitDifference]

private def multiplier (s : ℂ) : ℂ := 2 - (2:ℂ)^s
private def abelExtension (s : ℂ) : ℂ :=
  2 * mellin W s * dslope multiplier 1 s *
    (1/2 + (s-1) * (vonMangoldt.LFunctionResidueClassAux (1 : ZMod 4) s - LSeries higherPowers s))

private theorem extension_agrees {s : ℂ} (hs : 1 < s.re) :
    mellin (fun x ↦ (splitDifference CompactDualHeight.manuscriptWindow x : ℂ)) (-s) = abelExtension s := by
  have hne : s ≠ 1 := by rintro rfl; norm_num at hs
  have hfull := progression_summable hs
  have htail := LSeriesSummable.of_re_le_re (show (1 : ℂ).re ≤ s.re from hs.le) higherPowers_at_one
  have he := vonMangoldt.eqOn_LFunctionResidueClassAux (a := (1 : ZMod 4)) isUnit_one hs
  change vonMangoldt.LFunctionResidueClassAux (1 : ZMod 4) s =
    LSeries progression s - ((Nat.totient 4 : ℕ) : ℂ)⁻¹/(s-1) at he
  rw [show Nat.totient 4 = 2 by decide] at he
  rw [split_mellin hs,primeCoeff,LSeries_smul,LSeries_sub hfull htail,abelExtension,
    dslope_of_ne _ hne, slope_def_field, he]
  simp only [multiplier,Complex.cpow_one,sub_self,sub_zero,Nat.cast_ofNat]
  field_simp [sub_ne_zero.mpr hne]
  ring

private theorem abelExtension_continuousOn : ContinuousOn abelExtension {s | 1 ≤ s.re} := by
  have hm : Differentiable ℂ multiplier := (differentiable_const (2:ℂ)).sub
    (differentiable_id.const_cpow (.inl (by norm_num)))
  have hd := ((Complex.differentiableOn_dslope (c := (1:ℂ)) Filter.univ_mem).mpr hm.differentiableOn).continuousOn
  have hw := (differentiable_mellin_of_compact_annulus (by norm_num) W_cont.continuousOn W_supp).continuous
  unfold abelExtension
  exact (((continuous_const.mul hw).continuousOn.mul (continuousOn_univ.mp hd).continuousOn).mul
    (continuousOn_const.add ((continuous_id.sub continuous_const).continuousOn.mul
      ((vonMangoldt.continuousOn_LFunctionResidueClassAux _).sub higherPowers_continuousOn))))

private theorem abelExtension_one : abelExtension 1 =
    -2 * (Real.log 2 : ℂ) * CompactDualHeight.boxResponse (1/2)^2 := by
  have hd : HasDerivAt multiplier (-(Complex.log 2 * 2)) 1 := by
    convert (Complex.hasStrictDerivAt_const_cpow (x := (2:ℂ)) (y := (1:ℂ))
      (.inl (by norm_num))).hasDerivAt.const_sub 2 using 1
    simp [mul_comm]
  rw [abelExtension,dslope_same,hd.deriv,CompactDualHeight.manuscriptWindow_mellin 1 (by norm_num)]
  rw [show (1:ℂ)-1/2 = 1/2 by norm_num, Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  ring

/-- Abel averaging of the actual signed prime sum has a finite, explicitly
evaluated limit as the real Mellin parameter decreases to one. -/
theorem manuscript_split_abel_limit :
    Tendsto (fun σ : ℝ ↦ mellin (fun x ↦ (splitDifference CompactDualHeight.manuscriptWindow x : ℂ)) (-(σ : ℂ)))
      (𝓝[>] 1) (𝓝 (-2 * (Real.log 2 : ℂ) * CompactDualHeight.boxResponse (1/2)^2)) := by
  have hc : ContinuousOn (fun σ : ℝ ↦ abelExtension (σ:ℂ)) (Set.Ici 1) :=
    abelExtension_continuousOn.comp Complex.continuous_ofReal.continuousOn (fun _ hs ↦ hs)
  have ht := (hc 1 (Set.mem_Ici.mpr (le_refl (1:ℝ)))).mono Ioi_subset_Ici_self
  rw [← abelExtension_one, ← Complex.ofReal_one]
  exact ht.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun _ hs ↦ (extension_agrees hs).symm)

/-- The dyadic multiplier kills every nonconstant integral harmonic in log
scale. The approach is from the entire open half-plane of absolute convergence. -/
theorem manuscript_split_abel_harmonic (k : ℤ) (hk : k ≠ 0) :
    let τ : ℝ := k * (2*Real.pi)/Real.log 2
    Tendsto (fun z : ℂ ↦ mellin (fun x ↦ (splitDifference CompactDualHeight.manuscriptWindow x : ℂ)) (-z))
      (𝓝[{s : ℂ | 1 < s.re}] (1 + (τ:ℂ)*Complex.I)) (𝓝 0) := by
  intro τ
  let z := 1 + (τ:ℂ)*Complex.I
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hτ : τ ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk)
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)) hlog.ne'
  have hzre : z.re = 1 := by simp [z]
  have hzne : z ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    simp [z, hτ] at hi
  have hcLog : Complex.log 2 = (Real.log 2 : ℂ) := by
    simpa only [Complex.ofReal_ofNat] using (Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)).symm
  have hlogne : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog.ne'
  have hzpow : (2:ℂ)^z = 2 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    have he : Complex.log 2 * z = Complex.log 2 + (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
      dsimp only [z,τ]
      push_cast
      rw [hcLog]
      field_simp
    rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_log (by norm_num),mul_one]
  have hZ : abelExtension z = 0 := by
    rw [abelExtension,dslope_of_ne _ hzne,slope_def_field]
    simp [multiplier,hzpow]
  have ht := (abelExtension_continuousOn z (show 1 ≤ z.re from hzre.ge)).mono
    (show {s : ℂ | 1 < s.re} ⊆ {s : ℂ | 1 ≤ s.re} from fun z hs ↦ (show 1 < z.re from hs).le)
  rw [← hZ]
  exact ht.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun _ hs ↦ (extension_agrees hs).symm)

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_split_abel_limit
#print axioms CompactDualSpectrum.FloorIteration.manuscript_split_abel_harmonic
