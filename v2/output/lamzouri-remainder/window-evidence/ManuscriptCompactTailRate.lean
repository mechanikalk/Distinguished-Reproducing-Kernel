import ManuscriptCompactReconstruction

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CompactDualSpectrum.FloorIteration
open CompactDualHeight

private theorem orbitCoeff_bound (k : ℕ) {n : ℤ} (hn : n ≠ 0) :
    ‖manuscriptOrbitCoeff n‖ ≤
      (2:ℝ)^(2*k*(k+1)+16*k) * (1/|(n:ℝ)|)^(4*k) := by
  let b := |(n:ℝ)|
  let t := -2*Real.pi*(n:ℝ)/4
  have hb : 0 < b := abs_pos.mpr (by exact_mod_cast hn)
  have htmag : |t| = (Real.pi/2)*b := by
    simp [t, b, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    ring
  have htpos : 0 < |t| := by rw [htmag]; positivity
  have hfrac : (3/4)/|t| ≤ 1/b := by
    rw [div_le_div_iff₀ htpos hb, htmag]
    nlinarith [mul_le_mul_of_nonneg_right Real.two_le_pi hb.le]
  have h := boxResponse_imag_decay k (abs_pos.mp htpos)
  have hnorm : ‖manuscriptOrbitCoeff n‖ =
      (1/4 : ℝ) * ‖boxResponse ((t:ℂ)*Complex.I)‖^2 := by
    rw [manuscriptOrbitCoeff, norm_mul, norm_pow]
    norm_num [t]
  rw [hnorm]
  refine (show (1/4:ℝ)*‖boxResponse ((t:ℂ)*Complex.I)‖^2 ≤ ‖boxResponse ((t:ℂ)*Complex.I)‖^2
    by linarith [sq_nonneg ‖boxResponse ((t:ℂ)*Complex.I)‖]).trans ?_
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hfrac _) (by positivity))

private theorem orbitCoeff_outside {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 2 ≤ k)
    (hcut : Real.sqrt x ≤ (2:ℝ)^(k^2)) {n : ℤ} (hn : n ∉ manuscriptOrbitBand k) :
    (2:ℝ)^(20*(k-1)) * x * ‖manuscriptOrbitCoeff n‖ ≤ 1/(n:ℝ)^2 := by
  have hband : (2:ℝ)^(k+10) < |(n:ℝ)| := by
    have hi : (2:ℤ)^(k+10) < |n| := by
      by_contra! h
      exact hn (Finset.mem_Icc.mpr (abs_le.mp h))
    exact_mod_cast hi
  let b := |(n:ℝ)|
  have hb : 0 < b := (by positivity : 0 < (2:ℝ)^(k+10)).trans hband
  have hn' : n ≠ 0 := by rintro rfl; simp [b] at hb
  have hx' : x ≤ (2:ℝ)^(2*k^2) := by
    rw [mul_comm, pow_mul, ← Real.sq_sqrt hx.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hcut _
  have he : 20*(k-1)+2*k^2+(2*k*(k+1)+16*k) = (k+10)*(4*k-2) := by
    have h₁ : 1 ≤ k := by omega
    have h₂ : 2 ≤ 4*k := by omega
    zify [h₁,h₂]
    ring
  have hbig : (2:ℝ)^(20*(k-1)) * (2:ℝ)^(2*k^2) * (2:ℝ)^(2*k*(k+1)+16*k) ≤ b^(4*k-2) := by
    rw [←pow_add,←pow_add,he,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hband.le _
  have hdiv : b^(4*k-2)/b^(4*k) ≤ 1/b^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
    exact le_of_eq (congrArg (fun m : ℕ ↦ b^m) (by omega))
  calc
    _ ≤ ((2:ℝ)^(20*(k-1)) * (2:ℝ)^(2*k^2)) *
        ((2:ℝ)^(2*k*(k+1)+16*k) * (1/b)^(4*k)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx' (by positivity))
        (orbitCoeff_bound k hn') (norm_nonneg _) (by positivity)
    _ = ((2:ℝ)^(20*(k-1)) * (2:ℝ)^(2*k^2) * (2:ℝ)^(2*k*(k+1)+16*k)) / b^(4*k) := by
      rw [one_div_pow]; ring
    _ ≤ b^(4*k-2)/b^(4*k) := div_le_div_of_nonneg_right hbig (by positivity)
    _ ≤ 1/b^2 := hdiv
    _ = _ := by simp [b]

/-- All omitted compact Fourier coefficients, weighted by the physical scale,
retain twenty extra powers of two for every unit of depth above one. -/
theorem manuscriptOrbitCoeff_weighted_tail_rate {x : ℝ} (hx : 0 < x) :
    ((2:ℝ)^(20*(manuscriptOrbitDepth x-1))*x) *
      (∑' n : {j : ℤ // j ∉ manuscriptOrbitBand (manuscriptOrbitDepth x)}, ‖manuscriptOrbitCoeff n.val‖)
      ≤ ∑' n : ℤ, 1/(n:ℝ)^2 := by
  let k := manuscriptOrbitDepth x
  let F := manuscriptOrbitBand k
  let N := (2:ℝ)^(20*(k-1))
  have hsum : Summable (fun n : ℤ ↦ 1/(n:ℝ)^2) := Real.summable_one_div_int_pow.mpr (by norm_num)
  rw [←tsum_mul_left]
  apply (((summable_manuscriptOrbitCoeff.subtype (↑F : Set ℤ)ᶜ).mul_left (N*x)).tsum_le_tsum
      (fun n ↦ orbitCoeff_outside hx (le_max_left ..) (manuscriptOrbitDepth_covers hx) n.property)
      (hsum.subtype _)).trans
  exact Summable.tsum_subtype_le _ _ (fun _ ↦ by positivity) hsum

/-- At the canonical bandwidth the remaining coefficient decay pays for the entire
physical scale and a further factor exponential in the box depth. -/
theorem manuscriptCompactPrimeSum_absolute_rate {x : ℝ} (hx : 0 < x) :
    (2:ℝ)^(20*(manuscriptOrbitDepth x-1)) *
      ‖(splitDifference manuscriptWindow x : ℂ) - (Real.sqrt x : ℂ) * manuscriptCompactPrimeSum x‖ ≤
        manuscriptOrbitTailConstant := by
  let k := manuscriptOrbitDepth x
  let F := manuscriptOrbitBand k
  let N := (2:ℝ)^(20*(k-1))
  let K := (2+Real.sqrt 2)*(16*Real.log 4)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have htail := manuscriptOrbitCoeff_weighted_tail_rate hx
  have he : (splitDifference manuscriptWindow x : ℂ) - (Real.sqrt x : ℂ)*manuscriptCompactPrimeSum x =
      (Real.sqrt x : ℂ) * (((splitDifference manuscriptWindow x/Real.sqrt x : ℝ):ℂ)-manuscriptCompactPrimeSum x) := by
    push_cast
    have h : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp [h]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  change N * (Real.sqrt x * ‖_ - manuscriptCompactPrimeSum x‖) ≤ _
  calc
    _ ≤ N * (Real.sqrt x * ((2+Real.sqrt 2)*(16*Real.log 4*Real.sqrt x) *
        ∑' n : {j : ℤ // j ∉ F}, ‖manuscriptOrbitCoeff n.val‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (manuscriptOrbit_truncation_bound hx F) hs.le) hN
    _ = K*((N*x)*(∑' n : {j : ℤ // j ∉ F}, ‖manuscriptOrbitCoeff n.val‖)) := by
      dsimp only [K]
      nth_rw 3 [←Real.sq_sqrt hx.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htail hK


private abbrev gain (x : ℝ) := (2:ℝ)^(20*(manuscriptOrbitDepth x-1))

private theorem gain_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : gain x ≤ gain y := by
  have h : manuscriptOrbitDepth x ≤ manuscriptOrbitDepth y := by
    unfold manuscriptOrbitDepth
    apply max_le_max_left
    apply Nat.ceil_mono
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    exact Real.log_le_log (Real.sqrt_pos.mpr hx) (Real.sqrt_le_sqrt hxy)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem gain_tendsto : Tendsto gain atTop atTop := by
  apply (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
  refine tendsto_atTop.2 fun m ↦ ?_
  filter_upwards [tendsto_manuscriptOrbitDepth.eventually_ge_atTop (m+1)] with x hx
  omega

/-- Multiplying the entire omitted coefficient mass by the physical scale
still gives a quantity tending to zero at the canonical bandwidth. -/
theorem tendsto_manuscriptOrbitCoeff_scale_mul_tail :
    Tendsto (fun x : ℝ ↦ x *
      ∑' n : {j : ℤ // j ∉ manuscriptOrbitBand (manuscriptOrbitDepth x)}, ‖manuscriptOrbitCoeff n.val‖)
      atTop (𝓝 0) := by
  let K := ∑' n : ℤ, 1/(n:ℝ)^2
  refine squeeze_zero' (g := fun x ↦ K*(gain x)⁻¹) ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact mul_nonneg hx.le (tsum_nonneg fun _ ↦ norm_nonneg _)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [←div_eq_mul_inv,le_div_iff₀ (by dsimp [gain]; positivity),mul_comm,←mul_assoc]
    exact manuscriptOrbitCoeff_weighted_tail_rate hx
  · simpa using gain_tendsto.inv_tendsto_atTop.const_mul K

private theorem raw_unit {x : ℝ} (hx : 0 < x) :
    gain x * (Real.sqrt x * ‖manuscriptCompactPrimeSum x -
       ((splitDifference manuscriptWindow x / Real.sqrt x : ℝ):ℂ)‖) ≤ manuscriptOrbitTailConstant := by
  have hs := Real.sqrt_pos.mpr hx
  have he : (splitDifference manuscriptWindow x : ℂ) - (Real.sqrt x : ℂ)*manuscriptCompactPrimeSum x =
      (Real.sqrt x : ℂ) * (((splitDifference manuscriptWindow x/Real.sqrt x : ℝ):ℂ)-manuscriptCompactPrimeSum x) := by
    push_cast
    have h : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp [h]
  have h := manuscriptCompactPrimeSum_absolute_rate hx
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,norm_sub_rev] at h
  exact h

private theorem sqrt_two_pow (j : ℕ) : Real.sqrt ((2:ℝ)^j) = (Real.sqrt 2)^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]

/-- In ordinary prime-count units, reconstructing the centered unsigned count
has the same depth-dependent accuracy as the signed finite cutoff. -/
theorem manuscriptCompactReconstruction_absolute_rate {x : ℝ} (hx : 0 < x) :
    (2:ℝ)^(20*(manuscriptOrbitDepth x-1)) *
      ‖(Real.sqrt x : ℂ)*manuscriptCompactReconstruction x -
        ((splitWindow manuscriptWindow x - (∫ y in Set.Ioi 0, manuscriptWindow y)*x : ℝ):ℂ)‖
        ≤ manuscriptOrbitTailConstant := by
  let C := manuscriptOrbitTailConstant
  let G := fun t : ℝ ↦ manuscriptCompactPrimeSum t - ((splitDifference manuscriptWindow t/Real.sqrt t:ℝ):ℂ)
  let T := fun j : ℕ ↦ (((Real.sqrt 2)⁻¹^j/2 : ℝ):ℂ)*G (2^j*x)
  have hs := Real.sqrt_pos.mpr hx
  have hn : 0 ≤ gain x := by dsimp [gain]; positivity
  have hb (j : ℕ) : ‖((gain x * Real.sqrt x : ℝ):ℂ)*T j‖ ≤ ((1/2:ℝ)^j/2)*C := by
    let y := (2:ℝ)^j*x
    have hy : 0 < y := by dsimp [y]; positivity
    have hxy : x ≤ y := by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)) hx.le)
    have hw : 0 ≤ (Real.sqrt 2)⁻¹^j/2 := by positivity
    have he : Real.sqrt x * ((Real.sqrt 2)⁻¹^j/2) = ((1/2:ℝ)^j/2) * Real.sqrt y := by
      dsimp only [y]
      rw [Real.sqrt_mul (by positivity),sqrt_two_pow,one_div_pow,inv_pow]
      have hs₂ : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
      have hpow : (2:ℝ)^j = ((Real.sqrt 2)^j)^2 := by rw [←pow_mul, Nat.mul_comm, pow_mul,hs₂]
      rw [hpow]
      field_simp
    dsimp only [T]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,abs_of_pos hs,abs_of_nonneg hw]
    change _ * (_ * ‖G y‖) ≤ _
    calc
      _ = ((1/2:ℝ)^j/2)*(gain x*(Real.sqrt y*‖G y‖)) := by
        rw [show gain x * Real.sqrt x * (((Real.sqrt 2)⁻¹ ^ j / 2) * ‖G y‖) =
          gain x * (Real.sqrt x * ((Real.sqrt 2)⁻¹ ^ j / 2)) * ‖G y‖ by ring,he]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (gain_mono hx hxy)
        (mul_nonneg (Real.sqrt_nonneg y) (norm_nonneg _))).trans (raw_unit hy)) (by positivity)
  have hgeom : HasSum (fun j : ℕ ↦ ((1/2:ℝ)^j/2)*C) C := by
    convert ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_right (C/2)) using 1
    · ext n; ring
    · ring
  have hsum := tsum_of_norm_bounded hgeom hb
  rw [tsum_mul_left] at hsum
  have hT := manuscriptCompactReconstruction_error_series hx
  change _ = ∑' j : ℕ, T j at hT
  rw [←hT] at hsum
  let E := splitWindow manuscriptWindow x - (∫ y in Set.Ioi 0, manuscriptWindow y)*x
  have he : ((gain x*Real.sqrt x : ℝ):ℂ) * (manuscriptCompactReconstruction x-((E/Real.sqrt x:ℝ):ℂ)) =
      (gain x:ℂ) * ((Real.sqrt x : ℂ)*manuscriptCompactReconstruction x-(E:ℂ)) := by
    push_cast
    field_simp [show (Real.sqrt x:ℂ) ≠ 0 by exact_mod_cast hs.ne']
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] at hsum
  exact hsum

private theorem error_tendsto {F : ℝ → ℂ}
    (h : ∀ x : ℝ, 0 < x → gain x * ‖F x‖ ≤ manuscriptOrbitTailConstant) :
    Tendsto F atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (g := fun x ↦ manuscriptOrbitTailConstant*(gain x)⁻¹) (.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [←div_eq_mul_inv,le_div_iff₀ (by dsimp [gain]; positivity),mul_comm]
    exact h x hx
  · simpa using gain_tendsto.inv_tendsto_atTop.const_mul manuscriptOrbitTailConstant

/-- The finite cutoff reproduces the signed ordinary prime sum with error tending
to zero in the original units, including the logarithmic prime weights. -/
theorem tendsto_manuscriptCompactPrimeSum_absolute_error :
    Tendsto (fun x : ℝ ↦ (splitDifference manuscriptWindow x : ℂ) -
      (Real.sqrt x : ℂ)*manuscriptCompactPrimeSum x) atTop (𝓝 0) :=
  error_tendsto fun _ hx ↦ manuscriptCompactPrimeSum_absolute_rate hx

/-- The difference between the centered ordinary prime count and the dyadic
reconstruction also tends to zero in the original prime-count units. -/
theorem tendsto_manuscriptCompactReconstruction_absolute_error :
    Tendsto (fun x : ℝ ↦ (Real.sqrt x : ℂ)*manuscriptCompactReconstruction x -
      ((splitWindow manuscriptWindow x - (∫ y in Set.Ioi 0, manuscriptWindow y)*x : ℝ):ℂ)) atTop (𝓝 0) :=
  error_tendsto fun _ hx ↦ manuscriptCompactReconstruction_absolute_rate hx

/-- At every positive scale, both approximations have absolute error below
one part in 4096, in the original logarithmic prime weights. -/
theorem manuscriptCompact_both_errors_lt {x : ℝ} (hx : 0 < x) :
    max
      ‖(splitDifference manuscriptWindow x : ℂ) - (Real.sqrt x : ℂ)*manuscriptCompactPrimeSum x‖
      ‖(Real.sqrt x : ℂ)*manuscriptCompactReconstruction x -
        ((splitWindow manuscriptWindow x - (∫ y in Set.Ioi 0, manuscriptWindow y)*x : ℝ):ℂ)‖
        < 1/4096 := by
  have hk : 2 ≤ manuscriptOrbitDepth x := le_max_left ..
  have hg : (2:ℝ)^20 ≤ gain x := pow_le_pow_right₀ (by norm_num) (by omega)
  have bound {a : ℝ} (ha : 0 ≤ a) (h : gain x*a ≤ manuscriptOrbitTailConstant) : a < 1/4096 := by
    have hh := ((mul_le_mul_of_nonneg_right hg ha).trans h).trans_lt manuscriptOrbitTailConstant_lt
    linarith
  exact max_lt (bound (norm_nonneg _) (manuscriptCompactPrimeSum_absolute_rate hx))
    (bound (norm_nonneg _) (manuscriptCompactReconstruction_absolute_rate hx))

end CompactDualSpectrum.FloorIteration
#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompactPrimeSum_absolute_rate
#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompactReconstruction_absolute_rate
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptCompactPrimeSum_absolute_error
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptCompactReconstruction_absolute_error
#print axioms CompactDualSpectrum.FloorIteration.manuscriptOrbitCoeff_weighted_tail_rate
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptOrbitCoeff_scale_mul_tail
#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompact_both_errors_lt
