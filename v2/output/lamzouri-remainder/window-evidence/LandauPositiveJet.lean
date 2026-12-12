import Mathlib.Analysis.Complex.Positivity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

open Set Filter
open scoped ComplexOrder Topology
noncomputable section
namespace CompactDualSpectrum

/-- A holomorphic germ with nonnegative real Taylor coefficients preserves
the positivity of its entire derivative sequence a short distance to the right. -/
private theorem nonneg_derivatives_on_disk {F : ℂ → ℂ} {a b d : ℝ}
    (hF : ∀ z ∈ Metric.ball (a : ℂ) d, AnalyticAt ℂ F z)
    (hpos : ∀ n, 0 ≤ iteratedDeriv n F (a : ℂ)) (hab : a ≤ b) (hstep : b-a < d)
    (n : ℕ) : 0 ≤ iteratedDeriv n F (b : ℂ) := by
  have hD : DifferentiableOn ℂ (iteratedDeriv n F) (Metric.ball (a : ℂ) d) := by
    intro z hz
    rw [iteratedDeriv_eq_iterate]
    exact ((hF z hz).iterated_deriv n).differentiableAt.differentiableWithinAt
  apply hD.nonneg_of_iteratedDeriv_nonneg _ (by exact_mod_cast hab)
  · rw [Metric.mem_ball,Complex.dist_eq, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hstep
  · intro k
    simpa only [iteratedDeriv_eq_iterate,Function.iterate_add_apply] using hpos (k+n)

/-- Positivity of every derivative at the left endpoint propagates over a
real segment wherever the continuation is holomorphic, with no convergence
hypothesis on the original Mellin integral along that segment. -/
theorem nonneg_iteratedDeriv_of_analyticAt_segment {F : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, AnalyticAt ℂ F (x : ℂ))
    (hpos : ∀ n, 0 ≤ iteratedDeriv n F (a : ℂ)) (n : ℕ) :
    0 ≤ iteratedDeriv n F (b : ℂ) := by
  let K := Complex.ofReal '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKU : K ⊆ {z | AnalyticAt ℂ F z} := by
    rintro _ ⟨x,hx,rfl⟩
    exact hF x hx
  obtain ⟨d,hd,hU⟩ := hK.exists_thickening_subset_open (isOpen_analyticAt ℂ F) hKU
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 ((b-a)/d))
  have hN0 : (0:ℝ) < N := (le_max_left _ _).trans_lt hN
  let u := (b-a)/N
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hab) hN0.le
  have huN : (N : ℝ)*u = b-a := by dsimp [u]; field_simp
  have hud : u < d := by
    apply (div_lt_iff₀ hN0).mpr
    have he := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hN)
    linarith
  let x := fun j : ℕ ↦ a + (j:ℝ)*u
  have hend : x N = b := by dsimp [x]; rw [huN]; ring
  have hx (j : ℕ) (hj : j ≤ N) : x j ∈ Icc a b := by
    dsimp [x]
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · have hmul := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ N by exact_mod_cast hj) hu
      linarith
  have hjet (j : ℕ) (hj : j ≤ N) : ∀ k, 0 ≤ iteratedDeriv k F (x j : ℂ) := by
    induction j with
    | zero => simpa only [x,Nat.cast_zero,zero_mul,add_zero] using hpos
    | succ j ih =>
      have hj' : j ≤ N := Nat.le_of_succ_le hj
      have hstep : x (j+1) - x j = u := by dsimp [x]; push_cast; ring
      apply nonneg_derivatives_on_disk (a := x j) (d := d) _ (ih hj') (by linarith) (hstep ▸ hud)
      intro z hz
      exact hU (Metric.mem_thickening_iff.mpr ⟨(x j : ℂ), ⟨x j,hx j hj',rfl⟩, hz⟩)
  simpa only [hend] using hjet N le_rfl n

/-- A Mellin continuation with a nonnegative derivative sequence at -2 stays
nonnegative on the reflected interval before -1/2. -/
theorem nonneg_mellin_continuation_to_neg_half {F : ℂ → ℂ}
    (hF : ∀ x ∈ Ico (-2 : ℝ) (-(1/2)), AnalyticAt ℂ F (x : ℂ))
    (hpos : ∀ n, 0 ≤ iteratedDeriv n F (-2)) {r : ℝ} (hr : r ∈ Ico (-2 : ℝ) (-(1/2))) :
    0 ≤ F r := by
  have h₀ : ∀ n, 0 ≤ iteratedDeriv n F ((-2:ℝ):ℂ) := by simpa using hpos
  exact (iteratedDeriv_zero (f := F) ▸ nonneg_iteratedDeriv_of_analyticAt_segment hr.1
    (fun x hx ↦ hF x ⟨hx.1,hx.2.trans_lt hr.2⟩) h₀ 0)

/-- A nonnegative initial derivative sequence prevents a negative one-sided
residue of the reflected Mellin transform. -/
theorem nonneg_mellin_left_residue {F : ℂ → ℂ} {R : ℝ} {a b : ℝ} (hab : a < b)
    (hF : ∀ x ∈ Ico a b, AnalyticAt ℂ F (x : ℂ))
    (hpos : ∀ n, 0 ≤ iteratedDeriv n F (a : ℂ))
    (hlim : Tendsto (fun r : ℝ ↦ (b-r)*(F (r:ℂ)).re) (𝓝[<] b) (𝓝 R)) : 0 ≤ R := by
  apply ge_of_tendsto hlim
  filter_upwards [Ico_mem_nhdsLT hab] with r hr
  have hf : 0 ≤ F (r:ℂ) := iteratedDeriv_zero (f := F) ▸
    nonneg_iteratedDeriv_of_analyticAt_segment hr.1 (fun x hx ↦ hF x ⟨hx.1,hx.2.trans_lt hr.2⟩) hpos 0
  exact mul_nonneg (sub_nonneg.mpr hr.2.le) (Complex.le_def.mp hf).1

end CompactDualSpectrum

#print axioms CompactDualSpectrum.nonneg_iteratedDeriv_of_analyticAt_segment
#print axioms CompactDualSpectrum.nonneg_mellin_continuation_to_neg_half

#print axioms CompactDualSpectrum.nonneg_mellin_left_residue
