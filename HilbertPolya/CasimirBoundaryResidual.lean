import HilbertPolya.ResponseJet

/-!
Exact finite coefficient sums and truncation residuals for the native radial
Casimir. These calculations do not identify a residual with an arithmetic
function. In particular the untruncated formal response solves its Casimir
equation for every complex parameter.
-/

noncomputable section
namespace HilbertPolya.CasimirBoundaryResidual
open PowerSeries HilbertPolya.ResponseJet

def residual (mu : ℂ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  bandCasimir f - mu • f

theorem coeff_residual (mu : ℂ) (f : PowerSeries ℂ) (n : ℕ) :
    coeff n (residual mu f) =
      (n : ℂ) * (n + 2) * coeff n f -
        (n + 1) * (n + 2) * coeff (n + 1) f - mu * coeff n f := by
  simp [residual, coeff_bandCasimir]

theorem coefficient_sum (mu : ℂ) (f : PowerSeries ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), coeff n (residual mu f) =
      (∑ n ∈ Finset.range (N + 1), ((n : ℂ) - mu) * coeff n f) -
        (N + 1) * (N + 2) * coeff (N + 1) f := by
  induction N with
  | zero => simp [coeff_residual]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => arg 1; rw [Finset.sum_range_succ]
    rw [coeff_residual]
    push_cast
    ring

private theorem add_two_ne_zero (n : ℕ) : (n : ℂ) + 2 ≠ 0 := by
  exact_mod_cast (show n + 2 ≠ 0 by omega)

theorem weighted_coefficient (mu : ℂ) (f : PowerSeries ℂ) (n : ℕ) :
    coeff n (residual mu f) / (n + 2) =
      (n : ℂ) * coeff n f - (n + 1) * coeff (n + 1) f -
        mu * (coeff n f / (n + 2)) := by
  rw [coeff_residual]
  field_simp [add_two_ne_zero n]

theorem weighted_coefficient_sum (mu : ℂ) (f : PowerSeries ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), coeff n (residual mu f) / (n + 2) =
      -mu * (∑ n ∈ Finset.range (N + 1), coeff n f / (n + 2)) -
        (N + 1) * coeff (N + 1) f := by
  induction N with
  | zero => simp [weighted_coefficient]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => arg 1; arg 2; rw [Finset.sum_range_succ]
    rw [weighted_coefficient]
    push_cast
    ring

theorem radial_residual_zero (s : ℂ) :
    residual (casimir s) (radialResponse s) = 0 := by
  simp [residual, radialResponse_casimir]

theorem radial_coefficient_sum_zero (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
      coeff n (residual (casimir s) (radialResponse s)) = 0 := by
  simp [radial_residual_zero]

theorem radial_weighted_coefficient_sum_zero (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
      coeff n (residual (casimir s) (radialResponse s)) / (n + 2) = 0 := by
  simp [radial_residual_zero]

/-- Truncate the recurrence at degree `N`, retaining its normalization at zero. -/
def truncated (mu : ℂ) (N : ℕ) : PowerSeries ℂ :=
  mk (fun n => if n ≤ N then radialCoefficient mu n else 0)

def residualAmplitude (mu : ℂ) (N : ℕ) : ℂ :=
  (N + 1) * (N + 2) * radialCoefficient mu (N + 1)

theorem residualAmplitude_recurrence (mu : ℂ) (N : ℕ) :
    residualAmplitude mu N =
      ((N : ℂ) * (N + 2) - mu) * radialCoefficient mu N := by
  exact radialCoefficient_recurrence mu N

/-- All truncation error is concentrated in the highest retained coefficient. -/
theorem truncated_residual_coeff (mu : ℂ) (N n : ℕ) :
    coeff n (residual mu (truncated mu N)) =
      if n = N then residualAmplitude mu N else 0 := by
  rw [coeff_residual]
  simp only [truncated, coeff_mk]
  by_cases hn : n = N
  · subst n
    simp only [le_refl, if_true, show ¬N + 1 ≤ N by omega, if_false, mul_zero,
      sub_zero]
    rw [residualAmplitude_recurrence]
    ring
  · by_cases hlt : n < N
    · simp only [show n ≤ N by omega, show n + 1 ≤ N by omega, if_true, hn,
        if_false]
      rw [radialCoefficient_recurrence]
      ring
    · simp [show ¬n ≤ N by omega, show ¬n + 1 ≤ N by omega, hn]

theorem truncated_residual_zero_iff (mu : ℂ) (N : ℕ) :
    residual mu (truncated mu N) = 0 ↔ residualAmplitude mu N = 0 := by
  constructor
  · intro h
    have hh := congrArg (coeff N) h
    simpa [truncated_residual_coeff] using hh
  · intro h
    ext n
    simp [truncated_residual_coeff, h]

theorem residualAmplitude_zero (mu : ℂ) : residualAmplitude mu 0 = -mu := by
  simp [residualAmplitude_recurrence, radialCoefficient]

theorem residualAmplitude_one (mu : ℂ) :
    residualAmplitude mu 1 = mu * (mu - 3) / 2 := by
  norm_num [residualAmplitude_recurrence, radialCoefficient]
  ring

theorem residualAmplitude_two (mu : ℂ) :
    residualAmplitude mu 2 = -mu * (mu - 3) * (mu - 8) / 12 := by
  norm_num [residualAmplitude_recurrence, radialCoefficient]
  ring

theorem residualAmplitude_one_roots (mu : ℂ) :
    residualAmplitude mu 1 = 0 ↔ mu = 0 ∨ mu = 3 := by
  rw [residualAmplitude_one]
  simp [div_eq_zero_iff, mul_eq_zero, sub_eq_zero]

theorem residualAmplitude_two_roots (mu : ℂ) :
    residualAmplitude mu 2 = 0 ↔ mu = 0 ∨ mu = 3 ∨ mu = 8 := by
  rw [residualAmplitude_two]
  simp [div_eq_zero_iff, mul_eq_zero, sub_eq_zero, or_assoc]

theorem compact_coefficient_terminates (k : ℕ) :
    radialCoefficient ((k : ℂ) * (k + 2)) (k + 1) = 0 := by
  simp [radialCoefficient]

theorem compact_coefficients_vanish (k n : ℕ) (hkn : k < n) :
    radialCoefficient ((k : ℂ) * (k + 2)) n = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ n by omega)
  clear hkn
  induction d with
  | zero => simpa using compact_coefficient_terminates k
  | succ d ih =>
    rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega, radialCoefficient, ih]
    simp

theorem compact_truncated_exact (k : ℕ) :
    residual ((k : ℂ) * (k + 2)) (truncated ((k : ℂ) * (k + 2)) k) = 0 := by
  rw [truncated_residual_zero_iff, residualAmplitude_recurrence]
  simp

/-- The only zeros of a finite recurrence coefficient are its preceding
compact Casimir values. This statement is valid for every truncation degree. -/
theorem radialCoefficient_zero_iff (mu : ℂ) (n : ℕ) :
    radialCoefficient mu n = 0 ↔
      ∃ k : ℕ, k < n ∧ mu = (k : ℂ) * (k + 2) := by
  induction n with
  | zero => simp [radialCoefficient]
  | succ n ih =>
    have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hden : ((n : ℂ) + 1) * (n + 2) ≠ 0 :=
      mul_ne_zero h1 (add_two_ne_zero n)
    rw [radialCoefficient, div_eq_zero_iff]
    simp only [hden, or_false, mul_eq_zero, sub_eq_zero, ih]
    constructor
    · rintro (h | ⟨k, hk, hmu⟩)
      · exact ⟨n, Nat.lt_succ_self n, h.symm⟩
      · exact ⟨k, by omega, hmu⟩
    · rintro ⟨k, hk, hmu⟩
      by_cases hkn : k = n
      · left
        simpa [hkn] using hmu.symm
      · exact Or.inr ⟨k, by omega, hmu⟩

theorem residualAmplitude_zero_iff_compact (mu : ℂ) (N : ℕ) :
    residualAmplitude mu N = 0 ↔
      ∃ k : ℕ, k ≤ N ∧ mu = (k : ℂ) * (k + 2) := by
  have h1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
  simp only [residualAmplitude, mul_eq_zero, h1, add_two_ne_zero, false_or,
    radialCoefficient_zero_iff]
  constructor <;> rintro ⟨k, hk, hmu⟩ <;> exact ⟨k, by omega, hmu⟩

theorem truncated_exact_iff_compact (mu : ℂ) (N : ℕ) :
    residual mu (truncated mu N) = 0 ↔
      ∃ k : ℕ, k ≤ N ∧ mu = (k : ℂ) * (k + 2) := by
  rw [truncated_residual_zero_iff, residualAmplitude_zero_iff_compact]

theorem normalized_boundary_recurrence (mu : ℂ) (N : ℕ) :
    ((N : ℂ) + 2) * radialCoefficient mu (N + 2) =
      (((N : ℂ) + 1) * radialCoefficient mu (N + 1)) *
        (1 - mu / (((N : ℂ) + 1) * (N + 3))) := by
  have h1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
  have h3 : (N : ℂ) + 3 ≠ 0 := by
    exact_mod_cast (show N + 3 ≠ 0 by omega)
  have hr := radialCoefficient_recurrence mu (N + 1)
  push_cast at hr
  field_simp [h1, h3]
  linear_combination hr

/-- The exact finite boundary product furnished by the native recurrence.
No infinite product or arithmetic identification is used here. -/
theorem normalized_boundary_product (mu : ℂ) (N : ℕ) :
    ((N : ℂ) + 1) * radialCoefficient mu (N + 1) =
      (-mu / 2) * ∏ k ∈ Finset.range N,
        (1 - mu / (((k : ℂ) + 1) * (k + 3))) := by
  induction N with
  | zero => norm_num [radialCoefficient]
  | succ N ih =>
    rw [Finset.prod_range_succ]
    have hh := normalized_boundary_recurrence mu N
    rw [ih] at hh
    convert hh using 1 <;> push_cast <;> ring

/-- No finite native truncation has zero Casimir residual on the critical
line. This concerns the finite boundary defect, not the full formal response. -/
theorem critical_line_truncated_residual_ne_zero (s : ℂ) (N : ℕ)
    (hs : s.re = 1 / 2) :
    residual (casimir s) (truncated (casimir s) N) ≠ 0 := by
  intro h
  obtain ⟨k, _, hk⟩ := (truncated_exact_iff_compact (casimir s) N).mp h
  have hr := congrArg Complex.re hk
  simp [casimir, Complex.mul_re, Complex.mul_im, hs] at hr
  have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith [sq_nonneg s.im, sq_nonneg (k : ℝ)]

end HilbertPolya.CasimirBoundaryResidual
