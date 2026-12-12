import ManuscriptCompactRecurrent
import FloorSplitDetection

noncomputable section
open Filter Set CompactDualHeight
open scoped Topology
namespace CompactDualSpectrum.FloorIteration

private theorem rounded_signed_error :
    Tendsto (fun x : ℝ ↦ manuscriptCompactPrimeSum ((⌈Real.sqrt x⌉₊:ℝ)^2) -
      ((splitDifference manuscriptWindow x / Real.sqrt x : ℝ):ℂ)) atTop (𝓝 0) := by
  have h := manuscript_compact_ceiling_square_error.add tendsto_manuscriptCompactPrimeSum_sub_normalized
  simp only [zero_add] at h
  exact h.congr fun _ ↦ by ring

/-- Every Gaussian strip zero to the right of the critical line forces
arbitrarily late polynomial-size excursions of the actual finite compact
Fourier sum at integer squares. -/
theorem manuscript_gaussian_zero_forces_square_power_excursion {ρ : ℂ} (hρ : GaussianStripZero ρ)
    {δ : ℝ} (hδ : 0 < δ) (hδρ : δ < 2*ρ.re - 1) (B : ℝ) (N : ℕ) :
    ∃ n : ℕ, max 2 N ≤ n ∧ B < ‖manuscriptCompactPrimeSum ((n:ℝ)^2)‖ / (n:ℝ)^δ := by
  let α := (1+δ)/2
  let M := max B 0 * (2:ℝ)^δ
  have hnlim := tendsto_nat_ceil_atTop.comp Real.tendsto_sqrt_atTop
  have hround := rounded_signed_error.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < (1:ℝ) by norm_num))
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hround.and (hnlim.eventually_ge_atTop (max 2 N)))
  have hne : mellin (fun t ↦ (manuscriptWindow t : ℂ)) ρ ≠ 0 := by
    apply manuscriptWindow_mellin_ne_zero
    have hh := hρ.2.1
    norm_num [Complex.sub_re, abs_le]
    constructor <;> linarith
  obtain ⟨C,hC,hw⟩ := manuscriptWindow_bounded
  obtain ⟨x,hx,hexc⟩ := gaussian_zero_forces_late_split_excursion manuscriptWindow_continuous hC hw
    manuscriptWindow_support hρ (α := α) (by dsimp [α]; linarith) (by dsimp [α]; linarith) hne (M+1) X
  have hx4 := (le_max_left 4 X).trans_lt hx
  have hx0 : 0 < x := by linarith
  have hs := Real.sqrt_pos.mpr hx0
  have hs1 : 1 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  let n := ⌈Real.sqrt x⌉₊
  obtain ⟨herr, hn⟩ := hX x ((le_max_right 4 X).trans hx.le)
  change ‖manuscriptCompactPrimeSum ((n:ℝ)^2) -
    ((splitDifference manuscriptWindow x / Real.sqrt x : ℝ):ℂ)‖ < 1 at herr
  have hnp : 0 < (n:ℝ) := hs.trans_le (Nat.le_ceil _)
  refine ⟨n,hn,(lt_div_iff₀ (Real.rpow_pos_of_pos hnp _)).mpr ?_⟩
  have hpow : (Real.sqrt x)^δ * Real.sqrt x = x^α := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx0.le,← Real.rpow_add hx0]
    congr 1
    dsimp [α]
    ring
  have hlarge : (M+1)*(Real.sqrt x)^δ < |splitDifference manuscriptWindow x| / Real.sqrt x := by
    rw [lt_div_iff₀ hs,mul_assoc,hpow]
    exact hexc
  have hnorm := norm_le_norm_sub_add ((splitDifference manuscriptWindow x / Real.sqrt x : ℝ):ℂ)
    (manuscriptCompactPrimeSum ((n:ℝ)^2))
  rw [norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hs] at hnorm
  have hnear : (n:ℝ) ≤ 2*Real.sqrt x := by
    have h := Nat.ceil_lt_add_one hs.le
    change (⌈Real.sqrt x⌉₊:ℝ) ≤ 2*Real.sqrt x
    linarith
  calc
    _ ≤ max B 0 * (2*Real.sqrt x)^δ := mul_le_mul (le_max_left ..)
      (Real.rpow_le_rpow hnp.le hnear hδ.le) (Real.rpow_nonneg hnp.le _) (le_max_right ..)
    _ = M*(Real.sqrt x)^δ := by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hs.le]; ring
    _ < _ := by linarith [Real.one_le_rpow hs1 hδ.le]

/-- Subpolynomial growth of the sampled compact sums excludes the entire
right half of the open critical strip for actual Gaussian zeros. -/
theorem manuscript_gaussian_re_le_half_of_square_subpolynomial
    (h : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖manuscriptCompactPrimeSum ((n:ℝ)^2)‖ ≤ B*(n:ℝ)^δ)
    {ρ : ℂ} (hρ : GaussianStripZero ρ) : ρ.re ≤ 1/2 := by
  by_contra! hoff
  let δ := ρ.re-1/2
  have hδ : 0 < δ := sub_pos.mpr hoff
  obtain ⟨B,hB⟩ := h δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hB
  obtain ⟨n,hn,hlarge⟩ := manuscript_gaussian_zero_forces_square_power_excursion hρ hδ
    (show δ < 2*ρ.re-1 by dsimp [δ]; linarith) B N
  have hh : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := (le_max_left 2 N).trans hn; omega)
  exact (not_lt_of_ge ((div_le_iff₀ (Real.rpow_pos_of_pos hh _)).mpr
    (hN n ((le_max_right 2 N).trans hn)))) hlarge

/-- Mathlib's Riemann hypothesis follows already from a subpolynomial
arithmetic bound on the square samples of this one fixed compact sum. -/
theorem riemannHypothesis_of_manuscript_square_subpolynomial
    (h : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖manuscriptCompactPrimeSum ((n:ℝ)^2)‖ ≤ B*(n:ℝ)^δ) : RiemannHypothesis := by
  have upper (s : ℂ) (h₀ : 0 < s.re) (h₁ : s.re < 1) (hz : riemannZeta s = 0) : s.re ≤ 1/2 :=
    manuscript_gaussian_re_le_half_of_square_subpolynomial h ⟨h₀,h₁,by rw [hz,zero_mul]⟩
  apply riemannHypothesis_of_strip_critical_line
  intro s h₀ h₁ hz
  have hn (n : ℕ) : s ≠ -(n:ℂ) := by
    intro he
    rw [he] at h₀
    simp at h₀
    exact (not_lt_of_ge (Nat.cast_nonneg n)) h₀
  have hne : s ≠ 1 := by rintro rfl; norm_num at h₁
  have hleft := upper (1-s) (by simp; linarith) (by simp; linarith)
    (by rw [riemannZeta_one_sub hn hne,hz,mul_zero])
  have hright := upper s h₀ h₁ hz
  simp only [Complex.sub_re,Complex.one_re] at hleft
  linarith

end CompactDualSpectrum.FloorIteration
#print axioms CompactDualSpectrum.FloorIteration.manuscript_gaussian_zero_forces_square_power_excursion
#print axioms CompactDualSpectrum.FloorIteration.manuscript_gaussian_re_le_half_of_square_subpolynomial
#print axioms CompactDualSpectrum.FloorIteration.riemannHypothesis_of_manuscript_square_subpolynomial
