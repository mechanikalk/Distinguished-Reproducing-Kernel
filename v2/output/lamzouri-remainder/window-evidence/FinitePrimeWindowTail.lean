import GaussianPrimeWindowMellin
import RamificationMultiplier

open Filter Set
open scoped Topology

noncomputable section
namespace CompactDualSpectrum

/-- The Dirichlet coefficients retained through norm N. -/
def primeNormPrefix (c : ℕ → ℂ) (N : ℕ) (n : ℕ) : ℂ :=
  if n ≤ N then c n else 0

private theorem prefix_term_zero (c : ℕ → ℂ) (N : ℕ) (s : ℂ) {n : ℕ} (hn : N < n) :
    LSeries.term (primeNormPrefix c N) s n = 0 := by
  simp [LSeries.term_of_ne_zero (Nat.ne_of_gt (Nat.zero_le N |>.trans_lt hn)),
    primeNormPrefix, hn.not_ge]

private theorem prefix_hasSum (c : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    HasSum (LSeries.term (primeNormPrefix c N) s)
      (∑ n ∈ Finset.range (N+1), LSeries.term (primeNormPrefix c N) s n) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  exact prefix_term_zero c N s (by simpa using hn)

/-- The removed finite Dirichlet polynomial is entire in the Mellin parameter. -/
theorem differentiable_primeNormPrefix (c : ℕ → ℂ) (N : ℕ) :
    Differentiable ℂ (LSeries (primeNormPrefix c N)) := by
  have h : LSeries (primeNormPrefix c N) =
      fun s ↦ ∑ n ∈ Finset.range (N+1), LSeries.term (primeNormPrefix c N) s n :=
    funext fun s ↦ (prefix_hasSum c N s).tsum_eq
  rw [h]
  apply Differentiable.fun_sum
  intro n _
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [LSeries.term_of_ne_zero hn]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    fun_prop (disch := simp [hn'])

/-- At a scale whose support ends at norm N, discarded coefficients contribute zero. -/
theorem normWindowSum_after_cutoff_eq_zero (c : ℕ → ℂ) (N : ℕ) {W : ℝ → ℂ}
    {a b x : ℝ} (hsupp : Function.support W ⊆ Icc a b)
    (hx : 0 < x) (hcut : b*x ≤ N) :
    normWindowSum (c - primeNormPrefix c N) W x = 0 := by
  unfold normWindowSum
  suffices h : ∀ n : ℕ, (c - primeNormPrefix c N) n * W (n/x) = 0 by simp_rw [h, tsum_zero]
  intro n
  by_cases hn : n ≤ N
  · simp [primeNormPrefix, hn]
  · have hW : W (n/x) = 0 := by
      by_contra h
      have hbx := (div_le_iff₀ hx).mp (hsupp h).2
      exact hn (by exact_mod_cast hbx.trans hcut)
    rw [hW, mul_zero]

/-- The full signed tail vanishes on the entire observed interval, including its
dyadic translates, whenever the upper support endpoint is at most b. -/
theorem dyadic_tail_zero_on_finite_window (c : ℕ → ℂ) (N : ℕ) {W : ℝ → ℂ}
    {a b X : ℝ} (hsupp : Function.support W ⊆ Icc a b) (hb : 0 ≤ b)
    (hcut : b * (2*X) ≤ N) {x : ℝ} (hx : 0 < x) (hxX : x ≤ X) :
    let S := normWindowSum (c - primeNormPrefix c N) W
    2 * S x - S (2*x) = 0 := by
  dsimp only
  rw [normWindowSum_after_cutoff_eq_zero c N hsupp hx
      ((mul_le_mul_of_nonneg_left (by linarith : x ≤ 2*X) hb).trans hcut),
    normWindowSum_after_cutoff_eq_zero c N hsupp (by positivity : 0 < 2*x)
      ((mul_le_mul_of_nonneg_left (by linarith : 2*x ≤ 2*X) hb).trans hcut)]
  ring

abbrev gaussianWindowCoeff (n : ℕ) : ℂ := (gaussianMangoldt n : ℂ)
abbrev gaussianWindowZeta (s : ℂ) : ℂ :=
  riemannZeta s * DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s

/-- A packet supported on a compact positive annulus has an entire Mellin transform. -/
theorem differentiable_mellin_of_compact_annulus {W : ℝ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hW : ContinuousOn W (Icc a b)) (hsupp : Function.support W ⊆ Icc a b) :
    Differentiable ℂ (mellin W) := by
  have hi : MeasureTheory.Integrable W :=
    (MeasureTheory.integrableOn_iff_integrable_of_support_subset hsupp).mp hW.integrableOn_Icc
  intro s
  apply mellin_differentiableAt_of_isBigO_rpow (hi.locallyIntegrable.locallyIntegrableOn _)
    (a := s.re+1) (b := s.re-1)
  · apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [eventually_gt_atTop b] with t ht
    have hz : W t = 0 := by_contra fun h ↦ ht.not_ge (hsupp h).2
    simp [hz]
  · linarith
  · apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    have hz : W t = 0 := by_contra fun h ↦ ht.2.not_ge (hsupp h).1
    simp [hz]
  · linarith

/-- The same discarded arithmetic tail still contains the Gaussian logarithmic
derivative. This equality holds on the half-plane of absolute convergence. -/
theorem gaussian_tail_dyadic_mellin (N : ℕ) (W : ℝ → ℂ) {a b : ℝ} (ha : 0 < a)
    (hW : ContinuousOn W (Icc a b)) (hsupp : Function.support W ⊆ Icc a b)
    {s : ℂ} (hs : 1 < s.re) :
    let S := normWindowSum (gaussianWindowCoeff - primeNormPrefix gaussianWindowCoeff N) W
    mellin (fun x ↦ 2*S x - S (2*x)) (-s) =
      (2-(2:ℂ)^s) * mellin W s *
        (-deriv gaussianWindowZeta s / gaussianWindowZeta s - LSeries (primeNormPrefix gaussianWindowCoeff N) s) := by
  have hP := (prefix_hasSum gaussianWindowCoeff N s).summable
  have hL := gaussianMangoldt_LSeriesSummable hs
  dsimp only
  rw [mellin_dyadic_normWindowSum _ (by simp [primeNormPrefix]) W ha hW hsupp s (hL.sub hP),
    LSeries_sub hL hP, gaussianMangoldt_LSeries_eq_neg_logDeriv hs]

/-- At every actual Riemann zero detected by a continuous nonzero packet multiplier,
discarding *all* coefficients visible on a finite scale interval leaves the same
nonzero residue, for every choice of cutoff N. -/
theorem gaussian_tail_residue_at_zeta_zero (N : ℕ) {ρ : ℂ} (hρ : riemannZeta ρ = 0)
    {W : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hW : ContinuousOn W (Icc a b))
    (hsupp : Function.support W ⊆ Icc a b) (hne : mellin W ρ ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ analyticOrderAt gaussianWindowZeta ρ = k ∧
      Tendsto (fun s ↦ (s-ρ) * ((2-(2:ℂ)^s)*mellin W s*
        (-deriv gaussianWindowZeta s / gaussianWindowZeta s - LSeries (primeNormPrefix gaussianWindowCoeff N) s)))
        (𝓝[≠] ρ) (𝓝 (-(k:ℂ)*(2-(2:ℂ)^ρ)*mellin W ρ)) ∧
      -(k:ℂ)*(2-(2:ℂ)^ρ)*mellin W ρ ≠ 0 := by
  have hA := (differentiable_mellin_of_compact_annulus ha hW hsupp).continuous.continuousAt (x := ρ)
  obtain ⟨k, hk, hord, hres, hnon⟩ := riemannZeta_zero_dyadic_packet_residue hρ (mellin W) hA hne
  refine ⟨k, hk, hord, ?_, hnon⟩
  have hB : ContinuousAt (fun s : ℂ ↦
      (2-(2:ℂ)^s)*mellin W s*LSeries (primeNormPrefix gaussianWindowCoeff N) s) ρ := by
    apply ContinuousAt.mul _ (differentiable_primeNormPrefix gaussianWindowCoeff N).continuous.continuousAt
    apply ContinuousAt.mul _ hA
    fun_prop (disch := norm_num)
  have hzero : Tendsto (fun s : ℂ ↦ (s-ρ) *
      ((2-(2:ℂ)^s)*mellin W s*LSeries (primeNormPrefix gaussianWindowCoeff N) s)) (𝓝[≠] ρ) (𝓝 0) := by
    have hsub : ContinuousAt (fun s : ℂ ↦ s - ρ) ρ :=
      continuousAt_id.sub continuousAt_const
    simpa only [Pi.mul_apply, sub_self, zero_mul] using
      ((hsub.mul hB).tendsto.mono_left (nhdsWithin_le_nhds (s := {ρ}ᶜ)))
  convert hres.sub hzero using 1
  · ext s
    dsimp [gaussianWindowZeta]
    ring
  · simp

end CompactDualSpectrum

#print axioms CompactDualSpectrum.differentiable_primeNormPrefix
#print axioms CompactDualSpectrum.dyadic_tail_zero_on_finite_window
#print axioms CompactDualSpectrum.gaussian_tail_dyadic_mellin
#print axioms CompactDualSpectrum.gaussian_tail_residue_at_zeta_zero
