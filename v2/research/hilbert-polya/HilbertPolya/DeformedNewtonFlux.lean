import HilbertPolya.NoncompactRiccatiResolvent

/-!
The exact triangular Newton-coefficient form of the deformed recurrence.
The weighted binomial moment is `(k+1) * choose (N+2) (k+2)`; it has no
subtracted term. These finite identities apply to arbitrary complex
coefficient sequences. The complete flux equations characterize the
recurrence, and nonzero stiffness makes their next coefficient unique.
-/

noncomputable section
namespace HilbertPolya.DeformedNewtonFlux

open Finset
open HilbertPolya.DualFaceBinomialBridge
open HilbertPolya.DualFaceBinomialInversion
open HilbertPolya.NoncompactBoundaryZeros
open HilbertPolya.DeformedProjectorHardy
open HilbertPolya.NoncompactRiccatiResolvent

/-- Weighted hockey-stick identity, including binomial coefficients outside
the finite triangular support. -/
theorem weighted_choose_sum (N k : ℕ) :
    (∑ d ∈ range (N + 1), ((d : ℂ) + 1) * (d.choose k : ℂ)) =
      ((k : ℂ) + 1) * ((N + 2).choose (k + 2) : ℂ) := by
  induction N with
  | zero =>
    cases k with
    | zero => norm_num
    | succ k =>
      simp [Nat.choose_eq_zero_of_lt (show 2 < k + 1 + 2 by omega)]
  | succ N ih =>
    rw [sum_range_succ, ih]
    have hc : ((N : ℂ) + 2) * ((N + 1).choose k : ℂ) =
        ((N + 2).choose (k + 1) : ℂ) * ((k : ℂ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (N + 1) k
    have hp : ((N + 3).choose (k + 2) : ℂ) =
        ((N + 2).choose (k + 1) : ℂ) + ((N + 2).choose (k + 2) : ℂ) := by
      exact_mod_cast Nat.choose_succ_succ' (N + 2) (k + 1)
    push_cast
    rw [hp]
    linear_combination hc

/-- Rank-weighted moment written directly in Newton coordinates. -/
def newtonMoment (b : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ range (N + 1), ((k : ℂ) + 1) * ((N + 2).choose (k + 2) : ℂ) * b k

/-- The adjacent response difference written in Newton coordinates. -/
def newtonDifference (b : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ range (N + 1), (N.choose k : ℂ) * b (k + 1)

/-- Taking one forward difference shifts the Newton coefficients by one. -/
theorem binomialTransform_difference (b : ℕ → ℂ) (N : ℕ) :
    binomialTransform b (N + 1) - binomialTransform b N =
      newtonDifference b N := by
  rw [binomialTransform_eq_sum b N (N + 1) (by omega)]
  unfold binomialTransform
  calc
    _ = ∑ k ∈ range (N + 2),
        (((N + 1).choose k : ℂ) - (N.choose k : ℂ)) * b k := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      ring
    _ = newtonDifference b N := by
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, sub_self, zero_mul, add_zero]
      unfold newtonDifference
      apply sum_congr rfl
      intro k _
      have hp : ((N + 1).choose (k + 1) : ℂ) =
          (N.choose k : ℂ) + (N.choose (k + 1) : ℂ) := by
        exact_mod_cast Nat.choose_succ_succ' N k
      rw [hp]
      ring

/-- The complete weighted response moment equals its finite Newton moment. -/
theorem projectorMomentSum_binomialTransform (b : ℕ → ℂ) (N : ℕ) :
    projectorMomentSum N (binomialTransform b) = newtonMoment b N := by
  unfold projectorMomentSum
  calc
    _ = ∑ d ∈ range (N + 1), ∑ k ∈ range (N + 1),
        ((d : ℂ) + 1) * (d.choose k : ℂ) * b k := by
      apply sum_congr rfl
      intro d hd
      rw [binomialTransform_eq_sum b d N (by have := mem_range.mp hd; omega), mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = ∑ k ∈ range (N + 1), ∑ d ∈ range (N + 1),
        ((d : ℂ) + 1) * (d.choose k : ℂ) * b k := sum_comm
    _ = newtonMoment b N := by
      unfold newtonMoment
      apply sum_congr rfl
      intro k _
      rw [← sum_mul, weighted_choose_sum]

/-- Full triangular equations, with a fixed stiffness sequence shared by
all levels. The arithmetic interpretation of a target is a separate question. -/
def NewtonFlux (s : ℕ → ℝ) (μ : ℂ) (b : ℕ → ℂ) : Prop :=
  ∀ N : ℕ, ((N : ℂ) + 1) * ((N : ℂ) + 2) * (s N : ℂ) * newtonDifference b N =
    μ * newtonMoment b N

/-- The all-degree triangular Newton law is exactly the deformed recurrence
of the binomial response. No positivity or normalization is needed. -/
theorem newtonFlux_iff_recurrence (s : ℕ → ℝ) (μ : ℂ) (b : ℕ → ℂ) :
    NewtonFlux s μ b ↔
      ∀ d, deformedCoefficient s (binomialTransform b) d = μ * binomialTransform b d := by
  rw [← moment_flux_iff_recurrence]
  unfold NewtonFlux
  constructor
  · intro h N
    rw [projectorMomentSum_binomialTransform, binomialTransform_difference]
    exact (h N).symm
  · intro h N
    have hN := h N
    rw [projectorMomentSum_binomialTransform, binomialTransform_difference] at hN
    exact hN.symm

/-- The actual deformed Newton coefficients satisfy the corrected triangular
system at every finite index. -/
theorem deformedNewtonCoeff_flux (s : ℕ → ℝ) (hs : ∀ d, 0 < s d) (μ : ℂ) :
    NewtonFlux s μ (deformedNewtonCoeff s μ) := by
  apply (newtonFlux_iff_recurrence s μ _).mpr
  have hseq : binomialTransform (deformedNewtonCoeff s μ) = deformedResponse s μ := by
    funext d
    exact (deformedResponse_eq_binomialTransform s μ d).symm
  rw [hseq]
  exact deformedResponse_recurrence s hs μ

/-- The newest Newton coefficient enters the adjacent difference with
coefficient one. -/
theorem newtonDifference_split (b : ℕ → ℂ) (N : ℕ) :
    newtonDifference b N =
      (∑ k ∈ range N, (N.choose k : ℂ) * b (k + 1)) + b (N + 1) := by
  simp [newtonDifference, sum_range_succ]

/-- One flux equation determines the next Newton coefficient when its
stiffness is nonzero. -/
theorem next_coefficient_of_flux (s : ℕ → ℝ) (μ : ℂ) (b : ℕ → ℂ) (N : ℕ)
    (hs : s N ≠ 0)
    (hflux : ((N : ℂ) + 1) * ((N : ℂ) + 2) * (s N : ℂ) * newtonDifference b N =
      μ * newtonMoment b N) :
    b (N + 1) =
      μ * newtonMoment b N / (((N : ℂ) + 1) * ((N : ℂ) + 2) * (s N : ℂ)) -
        ∑ k ∈ range N, (N.choose k : ℂ) * b (k + 1) := by
  have h1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : N + 1 ≠ 0)
  have h2 : (N : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : N + 2 ≠ 0)
  have hsC : (s N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  rw [newtonDifference_split] at hflux
  field_simp
  linear_combination hflux

/-- Nonzero stiffness and the initial coefficient determine the entire
sequence satisfying the triangular system. -/
theorem newtonFlux_unique (s : ℕ → ℝ) (hs : ∀ d, s d ≠ 0) (μ : ℂ)
    (b c : ℕ → ℂ) (h0 : b 0 = c 0) (hb : NewtonFlux s μ b) (hc : NewtonFlux s μ c) :
    b = c := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ N =>
      have hM : newtonMoment b N = newtonMoment c N := by
        unfold newtonMoment
        apply sum_congr rfl
        intro k hk
        rw [ih k (by have := mem_range.mp hk; omega)]
      have hD : (∑ k ∈ range N, (N.choose k : ℂ) * b (k + 1)) =
          ∑ k ∈ range N, (N.choose k : ℂ) * c (k + 1) := by
        apply sum_congr rfl
        intro k hk
        rw [ih (k + 1) (by have := mem_range.mp hk; omega)]
      rw [next_coefficient_of_flux s μ b N (hs N) (hb N),
        next_coefficient_of_flux s μ c N (hs N) (hc N), hM, hD]

/-- A normalized target satisfying every triangular equation is exactly the
constructed response's Newton coefficient sequence. -/
theorem normalized_flux_iff_actual_coefficients (s : ℕ → ℝ)
    (hs : ∀ d, 0 < s d) (μ : ℂ) (b : ℕ → ℂ) (h0 : b 0 = 1) :
    NewtonFlux s μ b ↔ b = deformedNewtonCoeff s μ := by
  constructor
  · intro h
    apply newtonFlux_unique s (fun d => ne_of_gt (hs d)) μ b _ _ h
      (deformedNewtonCoeff_flux s hs μ)
    exact h0
  · intro h
    rw [h]
    exact deformedNewtonCoeff_flux s hs μ

/-- Inverse reconstruction in Newton coordinates, with the necessary
nonvanishing difference stated explicitly. -/
theorem stiffness_of_newtonFlux (s : ℕ → ℝ) (μ : ℂ) (b : ℕ → ℂ)
    (h : NewtonFlux s μ b) (N : ℕ) (hD : newtonDifference b N ≠ 0) :
    (s N : ℂ) = μ * newtonMoment b N /
      (((N : ℂ) + 1) * ((N : ℂ) + 2) * newtonDifference b N) := by
  have h1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : N + 1 ≠ 0)
  have h2 : (N : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : N + 2 ≠ 0)
  have hh := h N
  field_simp
  linear_combination hh

end HilbertPolya.DeformedNewtonFlux
