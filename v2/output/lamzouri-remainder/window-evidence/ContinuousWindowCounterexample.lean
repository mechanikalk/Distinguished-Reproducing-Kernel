import SplitPrimeVariation
import CompletedCutoffDetection
import CompletedPrimePowerError
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.UrysohnsBounded

noncomputable section
open Finset
open BoundedContinuousFunction
namespace CompactDualSpectrum.PrimeTorus

/-- At a single scale the two split-prime sampling grids are disjoint:
every split prime is odd. A sup-norm-one continuous multiplier can therefore
assign opposite signs to the two grids simultaneously. -/
theorem exists_split_grid_multiplier (N : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ f : ℝ →ᵇ ℝ, ‖f‖ ≤ 1 ∧ ∀ p ∈ splitPrimes N,
      f ((p : ℝ)/x) = 1 ∧ f ((p : ℝ)/(2*x)) = -1 := by
  classical
  let S := splitPrimes N
  let a := fun p : ℕ ↦ (p : ℝ)/(2*x)
  let b := fun p : ℕ ↦ (p : ℝ)/x
  have hd : Disjoint (a '' (S : Set ℕ)) (b '' (S : Set ℕ)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨q,hq,rfl⟩ ⟨p,_,he⟩
    change (p : ℝ)/x = q/(2*x) at he
    have h := (div_eq_div_iff hx.ne' (by positivity : 2*x ≠ 0)).mp he
    have hq' : (q : ℝ) = 2*p := by
      apply mul_right_cancel₀ hx.ne'
      linarith only [h]
    have hnat : q = 2*p := by exact_mod_cast hq'
    have hmod : q%4 = 1 := (mem_filter.mp hq).2.2
    omega
  obtain ⟨f,hfa,hfb,hf⟩ := exists_bounded_mem_Icc_of_closed_of_le
    (S.finite_toSet.image a).isClosed (S.finite_toSet.image b).isClosed hd
    (by norm_num : (-1 : ℝ) ≤ 1)
  refine ⟨f, (BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ) ≤ 1)).mpr
    (fun t ↦ abs_le.mpr (hf t)), fun p hp ↦ ?_⟩
  exact ⟨hfb (Set.mem_image_of_mem b hp), hfa (Set.mem_image_of_mem a hp)⟩

private def signedOperator (A : ℝ → ℝ) (x : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] ℝ :=
  ∑ p ∈ splitPrimes ⌊4*x⌋₊, (2 * Real.log p) •
    ((2 * A (p/x)) • BoundedContinuousFunction.evalCLM ℝ (p/x) -
      A (p/(2*x)) • BoundedContinuousFunction.evalCLM ℝ (p/(2*x)))

private theorem signedOperator_apply (A : ℝ → ℝ) (x : ℝ) (f : ℝ →ᵇ ℝ) :
    signedOperator A x f = ∑ p ∈ splitPrimes ⌊4*x⌋₊,
      primeWeight (fun t ↦ A t * f t) x p := by
  simp only [signedOperator, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, BoundedContinuousFunction.evalCLM_apply, smul_eq_mul, primeWeight]
  apply sum_congr rfl
  intro p _
  ring

private theorem exists_unbounded_multiplier (A : ℝ → ℝ) (hA : Continuous A)
    (hpos : ∀ t, 0 ≤ A t) (h1 : 0 < A 1) (hhalf : A (1/2) = 0) :
    ∃ f : ℝ →ᵇ ℝ, ¬ ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x →
      |signedOperator A x f| ≤ C * Real.sqrt x := by
  by_contra! hpoint
  let L := fun x : Set.Ici (4 : ℝ) ↦ (Real.sqrt (x:ℝ))⁻¹ • signedOperator A x
  obtain ⟨C,hC⟩ := banach_steinhaus (g := L) (fun f ↦ by
    obtain ⟨C,hC⟩ := hpoint f
    refine ⟨C,fun x ↦ ?_⟩
    have hx : 0 < (x : ℝ) := (by norm_num : (0:ℝ) < 4).trans_le x.property
    have hs := Real.sqrt_pos.mpr hx
    simpa [L, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hs, ← div_eq_inv_mul,
      div_le_iff₀ hs] using (hC x x.property))
  apply split_prime_variation_not_sqrt A hA h1 hhalf
  refine ⟨C, fun x hx4 ↦ ?_⟩
  have hx : 0 < x := by linarith
  have hs := Real.sqrt_pos.mpr hx
  obtain ⟨f,hf,hgrid⟩ := exists_split_grid_multiplier ⌊4*x⌋₊ hx
  have hop := hC ⟨x,hx4⟩
  have hle := (L ⟨x,hx4⟩).le_opNorm f
  have hnorm : ‖L ⟨x,hx4⟩ f‖ ≤ C :=
    hle.trans ((mul_le_mul_of_nonneg_left hf (norm_nonneg _)).trans (by simpa using hop))
  have hvalue : |signedOperator A x f| ≤ C * Real.sqrt x := by
    simpa [L, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hs,
      ← div_eq_inv_mul, div_le_iff₀ hs] using hnorm
  refine le_trans ?_ ((le_abs_self _).trans hvalue)
  rw [signedOperator_apply]
  apply sum_le_sum
  intro p hp
  obtain ⟨hg₁,hg₂⟩ := hgrid p hp
  simp only [primeWeight, hg₁, hg₂, mul_one, mul_neg_one, sub_neg_eq_add, abs_mul,
    abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.log_natCast_nonneg p))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact abs_sub_le_iff.mpr ⟨by linarith [hpos (p/(2*x))], by linarith [hpos (p/x)]⟩

/-- There is a *single* continuous nonnegative weight supported on
[3/4,5/4], bounded by one, whose completed signed split-prime sum has
no uniform square-root bound. -/
theorem exists_continuous_split_window_not_sqrt :
    ∃ W : ℝ → ℝ, Continuous W ∧ 0 < W 1 ∧ (∀ t, W t ∈ Set.Icc (0:ℝ) 1) ∧
      Function.support W ⊆ Set.Icc (3/4) (5/4) ∧
      ¬ ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x →
        |∑ p ∈ splitPrimes ⌊4*x⌋₊, primeWeight W x p| ≤ C * Real.sqrt x := by
  let A := fun t : ℝ ↦ max 0 (1 - 4 * |t-1|)
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hpos (t : ℝ) : 0 ≤ A t := le_max_left _ _
  have hle (t : ℝ) : A t ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg (t-1)])
  have hsupp : Function.support A ⊆ Set.Icc (3/4) (5/4) := by
    intro t ht
    have ht' : 0 < 1-4*|t-1| := lt_of_not_ge (fun h ↦ ht (max_eq_left h))
    constructor <;> linarith [le_abs_self (t-1), neg_le_abs (t-1)]
  obtain ⟨f,hf⟩ := exists_unbounded_multiplier A hA hpos (by norm_num [A]) (by norm_num [A])
  by_contra! hall
  let M := 4*‖f‖+4
  have hM : 0 < M := by dsimp [M]; positivity
  let v := BoundedContinuousFunction.const ℝ ((‖f‖+1) / M)
  let u := M⁻¹ • f + v
  have hv (t : ℝ) : 0 < v t ∧ v t ≤ 1 := by
    change 0 < (‖f‖+1)/M ∧ (‖f‖+1)/M ≤ 1
    exact ⟨by positivity, (div_le_one hM).mpr (by dsimp [M]; linarith [norm_nonneg f])⟩
  have hu (t : ℝ) : 0 < u t ∧ u t ≤ 1 := by
    change 0 < M⁻¹ * f t + (‖f‖+1)/M ∧ M⁻¹ * f t + (‖f‖+1)/M ≤ 1
    rw [← div_eq_inv_mul, ← add_div]
    have habs : |f t| ≤ ‖f‖ := f.norm_coe_le_norm t
    exact ⟨div_pos (by linarith [(abs_le.mp habs).1]) hM,
      (div_le_one hM).mpr (by dsimp [M]; linarith [(abs_le.mp habs).2])⟩
  have hbounded (z : ℝ →ᵇ ℝ) (hz : ∀ t, 0 < z t ∧ z t ≤ 1) :
      ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → |signedOperator A x z| ≤ C * Real.sqrt x := by
    have hs : Function.support (fun t ↦ A t*z t) ⊆ Set.Icc (3/4) (5/4) := by
      intro t ht
      exact hsupp (fun h ↦ ht (by change A t*z t = 0; rw [h,zero_mul]))
    obtain ⟨C,hC⟩ := hall (fun t ↦ A t*z t) (hA.mul z.continuous)
      (mul_pos (by norm_num [A] : 0 < A 1) (hz 1).1)
      (fun t ↦ ⟨mul_nonneg (hpos t) (hz t).1.le,
        (mul_le_mul_of_nonneg_left (hz t).2 (hpos t)).trans (by simpa using hle t)⟩) hs
    exact ⟨C,fun x hx ↦ (signedOperator_apply A x z) ▸ hC x hx⟩
  obtain ⟨C₁,h₁⟩ := hbounded u hu
  obtain ⟨C₂,h₂⟩ := hbounded v hv
  apply hf
  refine ⟨M*(C₁+C₂),fun x hx ↦ ?_⟩
  have he : f = M • (u-v) := by
    dsimp only [u]
    rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
  rw [he, map_smul, map_sub, smul_eq_mul, abs_mul, abs_of_pos hM]
  have hdiff := (abs_sub _ _).trans (add_le_add (h₁ x hx) (h₂ x hx))
  calc
    _ ≤ M * (C₁ * Real.sqrt x + C₂ * Real.sqrt x) := mul_le_mul_of_nonneg_left hdiff hM.le
    _ = _ := by ring

/-- The violations occur at arbitrarily large scales for the same window. -/
theorem exists_continuous_split_window_unbounded_atTop :
    ∃ W : ℝ → ℝ, Continuous W ∧ 0 < W 1 ∧ (∀ t, W t ∈ Set.Icc (0:ℝ) 1) ∧
      Function.support W ⊆ Set.Icc (3/4) (5/4) ∧
      ∀ C Y : ℝ, ∃ x : ℝ, 4 ≤ x ∧ Y ≤ x ∧
        C * Real.sqrt x < |∑ p ∈ splitPrimes ⌊4*x⌋₊, primeWeight W x p| := by
  obtain ⟨W,hW,h1,hamp,hs,hno⟩ := exists_continuous_split_window_not_sqrt
  refine ⟨W,hW,h1,hamp,hs,fun C Y ↦ ?_⟩
  by_contra! htail
  let K := ∑ p ∈ splitPrimes ⌊4*Y⌋₊, 6 * Real.log p
  have hK : 0 ≤ K := sum_nonneg (fun p _ ↦ by positivity)
  apply hno
  refine ⟨max C K,fun x hx ↦ ?_⟩
  by_cases hY : Y ≤ x
  · exact (htail x hx hY).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hsub : splitPrimes ⌊4*x⌋₊ ⊆ splitPrimes ⌊4*Y⌋₊ := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    obtain ⟨hp0,hpi⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp0, hpi.trans (Nat.floor_mono (by linarith))⟩,hp⟩
  have hterm (p : ℕ) : |primeWeight W x p| ≤ 6 * Real.log p := by
    rw [primeWeight, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p))]
    have h : |2*W (p/x)-W (p/(2*x))| ≤ 3 := abs_le.mpr
      ⟨by linarith [(hamp (p/x)).1, (hamp (p/(2*x))).2],
       by linarith [(hamp (p/x)).2, (hamp (p/(2*x))).1]⟩
    nlinarith [mul_nonneg (Real.log_natCast_nonneg p) (sub_nonneg.mpr h)]
  have hsqrt : 1 ≤ Real.sqrt x := by
    simpa using Real.sqrt_le_sqrt (by linarith : (1:ℝ) ≤ x)
  calc
    _ ≤ ∑ p ∈ splitPrimes ⌊4*x⌋₊, |primeWeight W x p| := abs_sum_le_sum_abs ..
    _ ≤ ∑ p ∈ splitPrimes ⌊4*x⌋₊, 6 * Real.log p := sum_le_sum fun p _ ↦ hterm p
    _ ≤ K := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ by positivity)
    _ ≤ K * Real.sqrt x := le_mul_of_one_le_right hK hsqrt
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg x)

end CompactDualSpectrum.PrimeTorus

namespace CompactDualSpectrum.FloorIteration

/-- The same fixed continuous window has arbitrarily late excursions in the
signed ordinary split primes and simultaneously in every completed Euler
cutoff at that scale. -/
theorem exists_continuous_window_unbounded_completed_cutoff :
    ∃ W : ℝ → ℝ, Continuous W ∧ 0 < W 1 ∧ (∀ t, W t ∈ Set.Icc (0:ℝ) 1) ∧
      Function.support W ⊆ Set.Icc (3/4) (5/4) ∧
      ∀ C Y : ℝ, ∃ x : ℝ, max 4 Y < x ∧ C * Real.sqrt x < |splitDifference W x| ∧
        ∀ N : ℕ, 2*x < (N : ℝ) → C * Real.sqrt x < ‖completedEulerCutoff W x N‖ := by
  obtain ⟨W,hcont,h1,hamp,hs,hbig⟩ := PrimeTorus.exists_continuous_split_window_unbounded_atTop
  refine ⟨W,hcont,h1,hamp,hs,fun C Y ↦ ?_⟩
  have hs' : Function.support W ⊆ Set.Ioc (1/2) 2 := by
    intro t ht
    obtain ⟨ha,hb⟩ := hs ht
    constructor <;> linarith
  obtain ⟨x,hx,hY,hxlarge⟩ := hbig (C+112) (max 4 Y+1)
  have heq : splitDifference W x =
      ∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊, PrimeTorus.primeWeight W x p := by
    simp only [splitDifference, PrimeTorus.primeSum, PrimeTorus.primeWeight,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl (fun p _ ↦ by ring)
  rw [←heq,add_mul] at hxlarge
  refine ⟨x,by linarith,by linarith [Real.sqrt_nonneg x],fun N hN ↦ ?_⟩
  have herr := gaussian_sub_split_norm_le_sqrt W (by norm_num : (0:ℝ) ≤ 1) hamp hs' hx
  have hnorm := norm_le_norm_sub_add (splitDifference W x : ℂ)
    (gaussianDifference (fun t ↦ (W t : ℂ)) x)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at hnorm
  rw [completedEulerCutoff, ← gaussian_difference_eq_finite_euler_window
    (fun t ht ↦ Set.Ioc_subset_Icc_self (hs' ht)) (show 2 < x by linarith) N hN]
  linarith only [herr,hnorm,hxlarge]

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.PrimeTorus.exists_split_grid_multiplier
#print axioms CompactDualSpectrum.PrimeTorus.exists_continuous_split_window_not_sqrt
#print axioms CompactDualSpectrum.PrimeTorus.exists_continuous_split_window_unbounded_atTop
#print axioms CompactDualSpectrum.FloorIteration.exists_continuous_window_unbounded_completed_cutoff
