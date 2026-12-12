import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

noncomputable section
namespace CompactDualSpectrum

/-- Balance a logarithmic zero-free region against the squared logarithmic
Fourier decay of the packet. The scale is L=h³ and the frequency variable u
is strictly positive. -/
theorem logarithmic_zero_free_balance {c d u h : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 < u) (hh : 0 ≤ h) :
    min c d * h^2 ≤ (c / u) * h^3 + d * u^2 := by
  rcases le_total u h with he | he
  · have hpow : u*h^2 ≤ h^3 := by
      calc u*h^2 ≤ h*h^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
           _ = h^3 := by ring
    have hcu : 0 ≤ c/u := div_nonneg hc hu.le
    have hb : c*h^2 ≤ (c/u)*h^3 := by
      calc c*h^2 = (c/u)*(u*h^2) := by field_simp
           _ ≤ (c/u)*h^3 := mul_le_mul_of_nonneg_left hpow hcu
    exact (mul_le_mul_of_nonneg_right (min_le_left c d) (sq_nonneg _)).trans
      (hb.trans <| le_add_of_nonneg_right <| mul_nonneg hd (sq_nonneg _))
  · have hpow : h^2 ≤ u^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right (min_le_right c d) (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hpow hd).trans (le_add_of_nonneg_left (by positivity)))

/-- Explicit decay of the normalized packet sum at L=h³. Re(z_i) may
approach the right boundary b, at the prescribed logarithmic rate. The
coefficient hypothesis leaves a summable majorant after some packet decay
is spent. Indexing by occurrences permits arbitrary zero multiplicities. -/
theorem weighted_resonance_sum_decay {ι : Type*} (a z : ι → ℂ) (u : ι → ℝ)
    {c d b : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : ∀ i, 0 < u i)
    (hz : ∀ i, (z i).re ≤ b - c / u i)
    (hs : Summable (fun i ↦ ‖a i‖ * Real.exp (d * (u i)^2))) {h : ℝ} (hh : 0 ≤ h) :
    ‖∑' i, a i * Complex.exp ((z i - (b : ℂ)) * ((h^3 : ℝ) : ℂ))‖ ≤
      Real.exp (-(min c d) * h^2) * ∑' i, ‖a i‖ * Real.exp (d * (u i)^2) := by
  let F := fun i ↦ a i * Complex.exp ((z i - (b : ℂ)) * ((h^3 : ℝ) : ℂ))
  let B := fun i ↦ ‖a i‖ * Real.exp (d * (u i)^2)
  let K := Real.exp (-(min c d) * h^2)
  have hb (i : ι) : ‖F i‖ ≤ K * B i := by
    have hz' : ((z i).re-b)*h^3 ≤ -(c/u i)*h^3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [hz i]
    have he : ((z i).re-b)*h^3 ≤ -(min c d)*h^2 + d * (u i)^2 := by
      linarith [logarithmic_zero_free_balance hc hd (hu i) hh]
    dsimp only [F, K, B]
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, mul_zero, sub_zero]
    calc
      _ ≤ ‖a i‖ * Real.exp (-(min c d)*h^2 + d * (u i)^2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (norm_nonneg _)
      _ = _ := by rw [Real.exp_add]; ring
  have hKB : Summable (fun i ↦ K*B i) := hs.mul_left K
  have hF : Summable (fun i ↦ ‖F i‖) :=
    Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) hb hKB
  calc
    _ ≤ ∑' i, ‖F i‖ := norm_tsum_le_tsum_norm hF
    _ ≤ ∑' i, K * B i := hF.tsum_le_tsum hb hKB
    _ = _ := tsum_mul_left

/-- Split the actual exponential sum at a frequency floor U. Low roots
already confined to the critical line have square-root size. Above U a
second portion e of the coefficient decay is available uniformly. -/
theorem resonance_sum_decay_with_floor {ι : Type*} (a z : ι → ℂ) (u : ι → ℝ)
    {c d e U h : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hU : 0 ≤ U) (hh : 0 ≤ h)
    (hlo : ∀ i, u i < U → (z i).re ≤ 1/2)
    (hhi : ∀ i, U ≤ u i → 0 < u i ∧ (z i).re ≤ 1 - c/u i)
    (hslo : Summable (fun i ↦ if u i < U then ‖a i‖ else 0))
    (hshi : Summable (fun i ↦ if u i < U then 0 else
        ‖a i‖ * Real.exp ((d+e)*(u i)^2))) :
    ‖∑' i, a i * Complex.exp ((z i - 1) * ((h^3 : ℝ) : ℂ))‖ ≤
      Real.exp (-(h^3)/2) * (∑' i, if u i < U then ‖a i‖ else 0) +
      Real.exp (-(min c d)*h^2-e*U^2) *
      (∑' i, if u i < U then 0 else ‖a i‖ * Real.exp ((d+e)*(u i)^2)) := by
  let F := fun i ↦ a i * Complex.exp ((z i - 1) * ((h^3 : ℝ) : ℂ))
  let A := fun i ↦ if u i < U then ‖a i‖ else 0
  let B := fun i ↦ if u i < U then 0 else ‖a i‖ * Real.exp ((d+e)*(u i)^2)
  let K := Real.exp (-(h^3)/2)
  let J := Real.exp (-(min c d)*h^2-e*U^2)
  have hnorm (i : ι) : ‖F i‖ = ‖a i‖ * Real.exp (((z i).re - 1)*h^3) := by
    change ‖a i * Complex.exp ((z i - 1) * ((h^3 : ℝ) : ℂ))‖ = _
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.one_re, mul_zero, sub_zero]
  have hmaj (i : ι) : ‖F i‖ ≤ K*A i + J*B i := by
    rw [hnorm]
    by_cases hi : u i < U
    · simp only [A, B, hi, ↓reduceIte, mul_zero, add_zero, K]
      have hr : (z i).re - 1 ≤ -(1/2) := by linarith [hlo i hi]
      have hb := mul_le_mul_of_nonneg_right hr (show 0 ≤ h^3 by positivity)
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
    · simp only [A, B, hi, ↓reduceIte, mul_zero, zero_add, J]
      obtain ⟨hu, hz⟩ := hhi i (le_of_not_gt hi)
      have hz' : ((z i).re-1)*h^3 ≤ -(c/u i)*h^3 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      have hfloor : e*U^2 ≤ e*(u i)^2 := by
        apply mul_le_mul_of_nonneg_left _ he
        nlinarith [le_of_not_gt hi]
      have hopt := logarithmic_zero_free_balance hc hd hu hh
      have hb : ((z i).re-1)*h^3 ≤
          (-(min c d)*h^2-e*U^2) + (d+e)*(u i)^2 := by linarith
      calc
        _ ≤ ‖a i‖ * Real.exp ((-(min c d)*h^2-e*U^2) + (d+e)*(u i)^2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (norm_nonneg _)
        _ = _ := by rw [Real.exp_add]; ring
  have hKA : Summable (fun i ↦ K*A i) := hslo.mul_left K
  have hJB : Summable (fun i ↦ J*B i) := hshi.mul_left J
  have htot := hKA.add hJB
  have hF : Summable (fun i ↦ ‖F i‖) :=
    Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) hmaj htot
  calc
    _ ≤ ∑' i, ‖F i‖ := norm_tsum_le_tsum_norm hF
    _ ≤ ∑' i, (K*A i + J*B i) := hF.tsum_le_tsum hmaj htot
    _ = _ := by rw [hKA.tsum_add hJB, tsum_mul_left, tsum_mul_left]

/-- On the scales for which the floor supplies the remaining exponential
budget, the normalized error has the claimed square-root-plus-epsilon rate. -/
theorem floor_decay_sqrt_window {A B R c d e U h ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (hb : R ≤ Real.exp (-(h^3)/2)*A + Real.exp (-(min c d)*h^2-e*U^2)*B)
    (hbudget : (1/2-ε)*h^3 ≤ min c d*h^2 + e*U^2) :
    R ≤ Real.exp (-(1/2-ε)*h^3) * (A+B) := by
  rw [mul_add]
  refine hb.trans (add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hA)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hB))
  · nlinarith [mul_nonneg hε (show 0 ≤ h^3 by positivity)]
  · linarith

/-- Past the crossover set by the zero-free region, the finite-range criterion
needs a squared frequency floor proportional to L. -/
theorem floor_budget_dichotomy {k m e U h : ℝ} (hk : 0 < k)
    (hbudget : k*h^3 ≤ m*h^2 + e*U^2) :
    h ≤ 2*m/k ∨ k*h^3 ≤ 2*e*U^2 := by
  by_cases hfirst : h ≤ 2*m/k
  · exact Or.inl hfirst
  · right
    have hm : 2*m ≤ h*k := ((div_lt_iff₀ hk).mp (lt_of_not_ge hfirst)).le
    nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg h)]

/-- Finite-scale assembly for the smoothed Gaussian prime error. The low and
high zero estimates apply to disjoint occurrences and share one total weight.
The explicit formula and its archimedean error are supplied separately. -/
theorem explicit_floor_finite_scale {ι : Type*} (low : ι → Prop)
    (term : ι → ℂ) (w : ι → ℝ) (D gamma : ℂ) (x : ℝ)
    (hx : 4 ≤ x) (hmax : x ≤ (2:ℝ)^1424)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (hmass : ∑' i, w i ≤ 5/2)
    (hlo : ∀ i, low i → ‖term i‖ ≤ 4*1028 * Real.sqrt x * w i)
    (hhi : ∀ i, ¬ low i → ‖term i‖ ≤
      4 * 2 * ((2:ℝ)^712)⁻¹ * x * (5*w i))
    (hformula : D = (∑' i, term i) + gamma) (hgamma : ‖gamma‖ ≤ 15/x) :
    ‖D‖ ≤ 10282 * Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  have hp : 0 < (2:ℝ)^712 := pow_pos (by norm_num) _
  have hroot : Real.sqrt x ≤ (2:ℝ)^712 := by
    apply (Real.sqrt_le_left hp.le).mpr
    rwa [← pow_mul]
  have hxratio : x / (2:ℝ)^712 ≤ Real.sqrt x := by
    apply (div_le_iff₀ hp).mpr
    calc
      x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hxpos.le).symm
      _ ≤ Real.sqrt x * (2:ℝ)^712 := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)
  have hmaj (i : ι) : ‖term i‖ ≤ (4112 * Real.sqrt x) * w i := by
    have hwi := hw i
    by_cases hi : low i
    · exact_mod_cast hlo i hi
    · calc
        _ ≤ 4 * 2 * ((2:ℝ)^712)⁻¹ * x * (5*w i) := hhi i hi
        _ = (40 * (x / (2:ℝ)^712)) * w i := by
          generalize (2:ℝ)^712 = p
          ring
        _ ≤ (40 * Real.sqrt x) * w i := by gcongr
        _ ≤ (4112 * Real.sqrt x) * w i := by gcongr; norm_num
  have hmajS := hs.mul_left (4112*Real.sqrt x)
  have htermS : Summable (fun i ↦ ‖term i‖) :=
    Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) hmaj hmajS
  have hsum : ‖∑' i, term i‖ ≤ 10280*Real.sqrt x := calc
    _ ≤ ∑' i, ‖term i‖ := norm_tsum_le_tsum_norm htermS
    _ ≤ ∑' i, (4112*Real.sqrt x)*w i := htermS.tsum_le_tsum hmaj hmajS
    _ = (4112 * Real.sqrt x) * ∑' i, w i := tsum_mul_left
    _ ≤ (4112 * Real.sqrt x) * (5/2) := by gcongr
    _ = _ := by ring
  have hrootLower : 2 ≤ Real.sqrt x := by
    have hh := Real.sqrt_le_sqrt hx
    norm_num at hh
    exact hh
  have herr : 15/x ≤ 2 * Real.sqrt x := by
    have hsmall : 15/x ≤ 4 := (div_le_iff₀ hxpos).mpr (by linarith)
    linarith
  rw [hformula]
  calc
    _ ≤ ‖∑' i, term i‖ + ‖gamma‖ := norm_add_le _ _
    _ ≤ 10280 * Real.sqrt x + 2 * Real.sqrt x := add_le_add hsum (hgamma.trans herr)
    _ = _ := by ring

end CompactDualSpectrum
#print axioms CompactDualSpectrum.logarithmic_zero_free_balance
#print axioms CompactDualSpectrum.weighted_resonance_sum_decay
#print axioms CompactDualSpectrum.resonance_sum_decay_with_floor
#print axioms CompactDualSpectrum.floor_decay_sqrt_window
#print axioms CompactDualSpectrum.floor_budget_dichotomy
#print axioms CompactDualSpectrum.explicit_floor_finite_scale
