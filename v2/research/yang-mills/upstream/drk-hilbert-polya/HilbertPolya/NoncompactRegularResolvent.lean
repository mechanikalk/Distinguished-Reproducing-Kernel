import HilbertPolya.NoncompactMomentResolvent

/-!
The finite constant-forcing response with its removable zero-parameter
singularity cancelled before evaluation. The adjacent response differences
factor by `μ`, so a finite sum gives a formula with only the endpoint
polynomial in the denominator. Its recurrence and pairing therefore hold at
`μ = 0` as well as away from zero. No infinite spectral limit is used.
-/

noncomputable section
namespace HilbertPolya.NoncompactRegularResolvent

open Finset
open HilbertPolya.NoncompactProjectorQuadratic
open HilbertPolya.NoncompactBoundaryZeros
open HilbertPolya.NoncompactChristoffelDarboux
open HilbertPolya.NoncompactMomentResolvent

/-- The adjacent response difference after cancelling its factor `μ`. -/
def responseStepQuotient (μ : ℂ) (m : ℕ) : ℂ :=
  projectorMomentSum m (projectorResponse μ) / edgeWeight m

theorem edgeWeight_ne_zero (m : ℕ) : edgeWeight m ≠ 0 := by
  unfold edgeWeight
  apply mul_ne_zero (mul_ne_zero _ _)
  · exact_mod_cast (by omega : m + 1 ≠ 0)
  · exact_mod_cast (by omega : m + 2 ≠ 0)
  · exact_mod_cast (by omega : m + 3 ≠ 0)

/-- This factorization is valid also at zero parameter. -/
theorem projectorResponse_sub_eq_mu_mul_stepQuotient (μ : ℂ) (m : ℕ) :
    projectorResponse μ (m + 1) - projectorResponse μ m =
      μ * responseStepQuotient μ m := by
  unfold responseStepQuotient
  have hm := mu_mul_projectorMomentSum m μ
  change μ * projectorMomentSum m (projectorResponse μ) =
    edgeWeight m * (projectorResponse μ (m + 1) - projectorResponse μ m) at hm
  rw [← mul_div_assoc, hm, mul_div_cancel_left₀ _ (edgeWeight_ne_zero m)]

/-- Telescoping the cancelled adjacent differences. -/
theorem projectorResponse_endpoint_sub_eq_mu_mul_sum (N d : ℕ) (hd : d ≤ N + 1) (μ : ℂ) :
    projectorResponse μ (N + 1) - projectorResponse μ d =
      μ * ∑ m ∈ Ico d (N + 1), responseStepQuotient μ m := by
  have htel (k : ℕ) (hk : d ≤ k) :
      projectorResponse μ k - projectorResponse μ d =
        μ * ∑ m ∈ Ico d k, responseStepQuotient μ m := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk, mul_add, ← ih,
        ← projectorResponse_sub_eq_mu_mul_stepQuotient]
      ring
  exact htel (N + 1) hd

/-- The forced response with no division by the spectral parameter. -/
def regularForcedResponse (N : ℕ) (μ : ℂ) (d : ℕ) : ℂ :=
  (∑ m ∈ Ico d (N + 1), responseStepQuotient μ m) /
    projectorResponse μ (N + 1)

@[simp] theorem regularForcedResponse_endpoint (N : ℕ) (μ : ℂ) :
    regularForcedResponse N μ (N + 1) = 0 := by
  simp [regularForcedResponse]

theorem mu_mul_regularForcedResponse (N d : ℕ) (hd : d ≤ N + 1) (μ : ℂ)
    (he : projectorResponse μ (N + 1) ≠ 0) :
    μ * regularForcedResponse N μ d =
      1 - projectorResponse μ d / projectorResponse μ (N + 1) := by
  unfold regularForcedResponse
  rw [← mul_div_assoc, ← projectorResponse_endpoint_sub_eq_mu_mul_sum N d hd μ,
    sub_div, div_self he]

/-- On its finite index interval, this extends the original response. -/
theorem regularForcedResponse_eq_forcedResponse (N d : ℕ) (hd : d ≤ N + 1)
    (μ : ℂ) (hμ : μ ≠ 0) (he : projectorResponse μ (N + 1) ≠ 0) :
    regularForcedResponse N μ d = forcedResponse N μ d := by
  apply (eq_div_iff hμ).mpr
  rw [mul_comm, mu_mul_regularForcedResponse N d hd μ he]

/-- The endpoint truncation is retained in this adjacent-difference identity. -/
theorem regularForcedResponse_sub_succ (N d : ℕ) (hd : d ≤ N) (μ : ℂ) :
    regularForcedResponse N μ d - regularForcedResponse N μ (d + 1) =
      responseStepQuotient μ d / projectorResponse μ (N + 1) := by
  unfold regularForcedResponse
  rw [sum_eq_sum_Ico_succ_bot (by omega : d < N + 1), add_div]
  ring

@[simp] theorem responseStepQuotient_zero_index (μ : ℂ) :
    responseStepQuotient μ 0 = 1 / 6 := by
  norm_num [responseStepQuotient, projectorMomentSum, edgeWeight]

/-- The coefficients reflect the successor index: the forward factor is
`(d + 3)(d + 4)`, while the previous factor is `(d + 1)(d + 3)`. -/
theorem responseStepQuotient_successor_balance (μ : ℂ) (d : ℕ) :
    ((d : ℂ) + 3) * (d + 4) * responseStepQuotient μ (d + 1) -
      ((d : ℂ) + 1) * (d + 3) * responseStepQuotient μ d =
      projectorResponse μ (d + 1) := by
  have hm : projectorMomentSum (d + 1) (projectorResponse μ) =
      projectorMomentSum d (projectorResponse μ) +
        ((d : ℂ) + 2) * projectorResponse μ (d + 1) := by
    simp only [projectorMomentSum, sum_range_succ, Nat.cast_add, Nat.cast_one]
    ring
  have h0 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have h1 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
  have h2 : (d : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : d + 3 ≠ 0)
  have h3 : (d : ℂ) + 4 ≠ 0 := by exact_mod_cast (by omega : d + 4 ≠ 0)
  simp only [responseStepQuotient, hm, edgeWeight, Nat.cast_add, Nat.cast_one]
  norm_num only [add_assoc]
  field_simp [h0, h1, h2, h3]
  ring

/-- The full forced recurrence, including at `μ = 0`. -/
theorem regularForcedResponse_equation (N d : ℕ) (hd : d ≤ N) (μ : ℂ)
    (he : projectorResponse μ (N + 1) ≠ 0) :
    μ * regularForcedResponse N μ d -
      coefficient (regularForcedResponse N μ) d = 1 := by
  rw [mu_mul_regularForcedResponse N d (by omega) μ he]
  cases d with
  | zero =>
    have h := regularForcedResponse_sub_succ N 0 hd μ
    simp only [responseStepQuotient_zero_index] at h
    simp only [coefficient, Nat.cast_zero, zero_mul, zero_add, mul_zero,
      zero_sub, projectorResponse_zero]
    linear_combination 6 * h
  | succ d =>
    have hprev := regularForcedResponse_sub_succ N d (by omega) μ
    have hnext := regularForcedResponse_sub_succ N (d + 1) hd μ
    have hbal := responseStepQuotient_successor_balance μ d
    simp only [coefficient, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [he] at hprev hnext ⊢
    linear_combination
      -((d : ℂ) + 1) * (d + 3) * hprev +
      ((d : ℂ) + 3) * (d + 4) * hnext + hbal

/-- The finite pairing holds with no nonzero-parameter hypothesis. -/
theorem momentQuotient_eq_regularForcedResponse_pairing
    (N : ℕ) (μ : ℂ) (he : projectorResponse μ (N + 1) ≠ 0) :
    momentQuotient N μ =
      projectorMomentSum N (fun _ => 1) -
        μ * projectorMomentSum N (regularForcedResponse N μ) := by
  unfold momentQuotient projectorMomentSum
  rw [sum_div, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have hd_le : d ≤ N + 1 := by
    have := mem_range.mp hd
    omega
  rw [← mul_assoc, mul_comm μ ((d : ℂ) + 1), mul_assoc,
    mu_mul_regularForcedResponse N d hd_le μ he]
  ring

/-- Closed form for the rank sum on the constant zero-parameter response. -/
theorem zero_parameter_moment (m : ℕ) :
    projectorMomentSum m (projectorResponse 0) = ((m : ℂ) + 1) * (m + 2) / 2 := by
  induction m with
  | zero => norm_num [projectorMomentSum]
  | succ m ih =>
    simp only [projectorMomentSum, sum_range_succ, projectorResponse_zero_parameter,
      mul_one, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [ih]
    ring

@[simp] theorem responseStepQuotient_zero_parameter (m : ℕ) :
    responseStepQuotient 0 m = 1 / (2 * ((m : ℂ) + 3)) := by
  rw [responseStepQuotient, zero_parameter_moment]
  have h0 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  have h1 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have h2 : (m : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : m + 3 ≠ 0)
  unfold edgeWeight
  field_simp

/-- At the formerly singular parameter, the response is a finite harmonic sum. -/
@[simp] theorem regularForcedResponse_zero_parameter (N d : ℕ) :
    regularForcedResponse N 0 d =
      ∑ m ∈ Ico d (N + 1), 1 / (2 * ((m : ℂ) + 3)) := by
  simp [regularForcedResponse]

@[fun_prop] theorem responseStepQuotient_differentiable (m : ℕ) :
    Differentiable ℂ (fun μ : ℂ => responseStepQuotient μ m) := by
  unfold responseStepQuotient
  fun_prop

/-- The endpoint polynomial is the only possible pole of the regular formula. -/
theorem regularForcedResponse_differentiableAt (N d : ℕ) (μ : ℂ)
    (he : projectorResponse μ (N + 1) ≠ 0) :
    DifferentiableAt ℂ (fun z : ℂ => regularForcedResponse N z d) μ := by
  unfold regularForcedResponse
  fun_prop (disch := assumption)

/-- In particular, the zero-parameter extension is complex differentiable. -/
theorem regularForcedResponse_differentiableAt_zero (N d : ℕ) :
    DifferentiableAt ℂ (fun z : ℂ => regularForcedResponse N z d) 0 := by
  apply regularForcedResponse_differentiableAt
  simp

end HilbertPolya.NoncompactRegularResolvent
