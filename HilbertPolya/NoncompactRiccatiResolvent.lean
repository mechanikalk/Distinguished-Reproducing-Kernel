import HilbertPolya.DeformedProjectorHardy

/-!
Finite Riccati identities for the stiffness-deformed response. Response ratios
and scaled pivots are calculated on their stated regular domains. These are
finite continued-fraction identities; no infinite convergence, arithmetic
readout matching, or identification of an infinite resolvent is asserted.

The telescoped moment also reconstructs stiffness from any nonzero adjacent
response difference. The reconstructed value must be independent of the
spectral parameter, a necessary compatibility test for a proposed response.
-/

noncomputable section
namespace HilbertPolya.NoncompactRiccatiResolvent

open Finset
open HilbertPolya.DeformedProjectorHardy
open HilbertPolya.NoncompactBoundaryZeros

/-- Ratio of consecutive normalized response coefficients. -/
def responseRatio (s : ℕ → ℝ) (μ : ℂ) (d : ℕ) : ℂ :=
  deformedResponse s μ (d + 1) / deformedResponse s μ d

/-- Leading-principal Jacobi pivot, including the forward recurrence weight. -/
def responsePivot (s : ℕ → ℝ) (μ : ℂ) (d : ℕ) : ℂ :=
  ((d : ℂ) + 2) * (s d : ℂ) * responseRatio s μ d

/-- Reciprocal pivot used in the finite continued fraction. -/
def inversePivot (s : ℕ → ℝ) (μ : ℂ) (d : ℕ) : ℂ :=
  1 / responsePivot s μ d

theorem responseRatio_zero (s : ℕ → ℝ) (μ : ℂ) :
    responseRatio s μ 0 = (2 * (s 0 : ℂ) + μ) / (2 * (s 0 : ℂ)) := by
  simp [responseRatio, deformedResponse_one]

theorem responsePivot_zero (s : ℕ → ℝ) (μ : ℂ) (h0 : s 0 ≠ 0) :
    responsePivot s μ 0 = μ + 2 * (s 0 : ℂ) := by
  rw [responsePivot, responseRatio_zero]
  have h0c : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
  norm_num
  field_simp
  ring

/-- Riccati evolution of the response ratio at two nonvanishing consecutive
coefficients. The following coefficient is allowed to vanish. -/
theorem responseRatio_succ (s : ℕ → ℝ) (hs : ∀ d, 0 < s d)
    (μ : ℂ) (d : ℕ) (_hd : deformedResponse s μ d ≠ 0)
    (hd1 : deformedResponse s μ (d + 1) ≠ 0) :
    responseRatio s μ (d + 1) =
      (μ + ((d : ℂ) + 1) * (s d : ℂ) + ((d : ℂ) + 3) * (s (d + 1) : ℂ) -
        ((d : ℂ) + 1) * (s d : ℂ) / responseRatio s μ d) /
        (((d : ℂ) + 3) * (s (d + 1) : ℂ)) := by
  unfold responseRatio
  rw [show d + 1 + 1 = d + 2 by omega, deformedResponse_succ_succ]
  have h3 : (d : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : d + 3 ≠ 0)
  have hs1 : (s (d + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (hs (d + 1)))
  field_simp
  ring

/-- Finite Jacobi pivot recurrence. Its reciprocal is the continued fraction
with numerator `(d+1)(d+2) * s_d^2`. -/
theorem responsePivot_succ (s : ℕ → ℝ) (hs : ∀ d, 0 < s d)
    (μ : ℂ) (d : ℕ) (hd : deformedResponse s μ d ≠ 0)
    (hd1 : deformedResponse s μ (d + 1) ≠ 0) :
    responsePivot s μ (d + 1) =
      μ + ((d : ℂ) + 1) * (s d : ℂ) + ((d : ℂ) + 3) * (s (d + 1) : ℂ) -
        ((d : ℂ) + 1) * ((d : ℂ) + 2) * (s d : ℂ) ^ 2 /
          responsePivot s μ d := by
  unfold responsePivot
  rw [responseRatio_succ s hs μ d hd hd1]
  unfold responseRatio
  have h2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
  have h3 : (d : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : d + 3 ≠ 0)
  have hs0 : (s d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hs d))
  have hs1 : (s (d + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (hs (d + 1)))
  push_cast
  field_simp
  ring

theorem inversePivot_zero (s : ℕ → ℝ) (μ : ℂ) (h0 : s 0 ≠ 0) :
    inversePivot s μ 0 = 1 / (μ + 2 * (s 0 : ℂ)) := by
  rw [inversePivot, responsePivot_zero s μ h0]

theorem inversePivot_succ (s : ℕ → ℝ) (hs : ∀ d, 0 < s d)
    (μ : ℂ) (d : ℕ) (hd : deformedResponse s μ d ≠ 0)
    (hd1 : deformedResponse s μ (d + 1) ≠ 0) :
    inversePivot s μ (d + 1) =
      1 / (μ + ((d : ℂ) + 1) * (s d : ℂ) + ((d : ℂ) + 3) * (s (d + 1) : ℂ) -
        ((d : ℂ) + 1) * ((d : ℂ) + 2) * (s d : ℂ) ^ 2 *
          inversePivot s μ d) := by
  rw [inversePivot, responsePivot_succ s hs μ d hd hd1]
  simp only [inversePivot, div_eq_mul_inv, one_mul]

/-- A regular response pivot vanishes precisely at the next endpoint root. -/
theorem responsePivot_zero_iff (s : ℕ → ℝ) (hs : ∀ d, 0 < s d)
    (μ : ℂ) (d : ℕ) (hd : deformedResponse s μ d ≠ 0) :
    responsePivot s μ d = 0 ↔ deformedResponse s μ (d + 1) = 0 := by
  have h2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
  have hs0 : (s d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hs d))
  simp [responsePivot, responseRatio, mul_eq_zero, div_eq_zero_iff, h2, hs0, hd]

/-- Native specialization preserves the original response quotient exactly. -/
theorem responsePivot_native (μ : ℂ) (d : ℕ) :
    responsePivot (fun k => (k : ℝ) + 3) μ d =
      ((d : ℂ) + 2) * ((d : ℂ) + 3) *
        (projectorResponse μ (d + 1) / projectorResponse μ d) := by
  simp [responsePivot, responseRatio, deformedResponse_native]

/-- Any sequence satisfying the recurrence has the exact endpoint flux;
normalization and positivity are not needed for this algebraic implication. -/
theorem moment_flux_of_recurrence (s : ℕ → ℝ) (μ : ℂ) (v : ℕ → ℂ)
    (hrec : ∀ d, deformedCoefficient s v d = μ * v d) (d : ℕ) :
    μ * projectorMomentSum d v =
      ((d : ℂ) + 1) * ((d : ℂ) + 2) * (s d : ℂ) * (v (d + 1) - v d) := by
  rw [← weighted_deformedCoefficient_telescopes]
  unfold projectorMomentSum
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [hrec k]
  ring

/-- The full family of moment-flux identities is equivalent to the original
recurrence, so every coefficient of a proposed target is constrained. -/
theorem moment_flux_iff_recurrence (s : ℕ → ℝ) (μ : ℂ) (v : ℕ → ℂ) :
    (∀ d, μ * projectorMomentSum d v =
      ((d : ℂ) + 1) * ((d : ℂ) + 2) * (s d : ℂ) * (v (d + 1) - v d)) ↔
      ∀ d, deformedCoefficient s v d = μ * v d := by
  constructor
  · intro h d
    have hsums (N : ℕ) :
        (∑ k ∈ range (N + 1), ((k : ℂ) + 1) * deformedCoefficient s v k) =
          μ * projectorMomentSum N v := by
      rw [weighted_deformedCoefficient_telescopes, ← h N]
    cases d with
    | zero =>
      simpa [projectorMomentSum] using hsums 0
    | succ d =>
      have hnext := hsums (d + 1)
      have hprev := hsums d
      rw [sum_range_succ] at hnext
      unfold projectorMomentSum at hnext hprev
      conv_rhs at hnext => rw [sum_range_succ]
      have hcoef : ((d : ℂ) + 2) * deformedCoefficient s v (d + 1) =
          ((d : ℂ) + 2) * (μ * v (d + 1)) := by
        push_cast at hnext
        linear_combination hnext - hprev
      have hd : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
      exact mul_left_cancel₀ hd hcoef
  · intro h d
    exact moment_flux_of_recurrence s μ v h d

/-- Telescoping the deformed recurrence retains its exact endpoint flux. -/
theorem deformed_moment_flux (s : ℕ → ℝ) (hs : ∀ d, 0 < s d)
    (μ : ℂ) (d : ℕ) :
    μ * projectorMomentSum d (deformedResponse s μ) =
      ((d : ℂ) + 1) * ((d : ℂ) + 2) * (s d : ℂ) *
        (deformedResponse s μ (d + 1) - deformedResponse s μ d) := by
  exact moment_flux_of_recurrence s μ (deformedResponse s μ)
    (deformedResponse_recurrence s hs μ) d

/-- Candidate stiffness extracted directly from a sequence and its moment. -/
def reconstructedStiffness (v : ℕ → ℂ) (μ : ℂ) (d : ℕ) : ℂ :=
  μ * projectorMomentSum d v /
    (((d : ℂ) + 1) * ((d : ℂ) + 2) * (v (d + 1) - v d))

/-- Nonzero adjacent difference makes the reconstructed stiffness uniquely
equal to the profile used in the recurrence. -/
theorem reconstructedStiffness_eq (s : ℕ → ℝ) (hs : ∀ d, 0 < s d)
    (μ : ℂ) (d : ℕ)
    (hΔ : deformedResponse s μ (d + 1) - deformedResponse s μ d ≠ 0) :
    reconstructedStiffness (deformedResponse s μ) μ d = (s d : ℂ) := by
  unfold reconstructedStiffness
  rw [deformed_moment_flux s hs μ d]
  have h1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have h2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
  field_simp

/-- A single stiffness model imposes parameter independence on the recovered
ratios, wherever both adjacent differences are nonzero. -/
theorem reconstructedStiffness_parameter_independent (s : ℕ → ℝ)
    (hs : ∀ d, 0 < s d) (μ ν : ℂ) (d : ℕ)
    (hμ : deformedResponse s μ (d + 1) - deformedResponse s μ d ≠ 0)
    (hν : deformedResponse s ν (d + 1) - deformedResponse s ν d ≠ 0) :
    reconstructedStiffness (deformedResponse s μ) μ d =
      reconstructedStiffness (deformedResponse s ν) ν d := by
  rw [reconstructedStiffness_eq s hs μ d hμ, reconstructedStiffness_eq s hs ν d hν]

end HilbertPolya.NoncompactRiccatiResolvent
