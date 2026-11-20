import HilbertPolya.NoncompactRadialIdentification
import HilbertPolya.BergmanMomentProduct

/-!
The exact finite binomial transform between the formal radial coefficients and
the noncompact projector response. These identities hold for every complex
Casimir parameter. They identify finite native boundary polynomials, without
identifying those polynomials with an arithmetic function.
-/

noncomputable section
namespace HilbertPolya.DualFaceBinomialBridge

open Finset
open HilbertPolya.ResponseJet
open HilbertPolya.NoncompactProjectorQuadratic
open HilbertPolya.NoncompactBoundaryZeros
open HilbertPolya.NoncompactRadialIdentification

def scaledRadialCoeff (μ : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ)^k * radialCoefficient μ k / projectorWeight k

@[simp] theorem scaledRadialCoeff_zero (μ : ℂ) :
    scaledRadialCoeff μ 0 = 1 := by
  simp [scaledRadialCoeff, radialCoefficient, projectorWeight]

theorem scaledRadialCoeff_recurrence (μ : ℂ) (k : ℕ) :
    ((k : ℂ)+2)*(k+3)*scaledRadialCoeff μ (k+1) =
      (μ-(k : ℂ)*(k+2))*scaledRadialCoeff μ k := by
  have h1 : (k : ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
  have h2 : (k : ℂ)+2 ≠ 0 := by exact_mod_cast (show k+2 ≠ 0 by omega)
  have h3 : (k : ℂ)+3 ≠ 0 := by exact_mod_cast (show k+3 ≠ 0 by omega)
  have hr := radialCoefficient_recurrence μ k
  have hc : projectorWeight (k+1) = ((k : ℂ)+2)*(k+3)/2 := by
    unfold projectorWeight
    push_cast
    ring
  unfold scaledRadialCoeff
  rw [hc, pow_succ]
  unfold projectorWeight
  field_simp [h1, h2, h3]
  linear_combination -hr

/-- The finite Newton/binomial transform of a sequence. -/
def binomialTransform (b : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ k ∈ range (d+1), (d.choose k : ℂ)*b k

theorem binomialTransform_eq_sum (b : ℕ → ℂ) (d N : ℕ) (h : d ≤ N) :
    binomialTransform b d = ∑ k ∈ range (N+1), (d.choose k : ℂ)*b k := by
  unfold binomialTransform
  apply sum_subset (range_mono (by omega))
  intro k hk hkd
  have hd : d < k := by simpa only [mem_range, not_lt] using hkd
  simp [Nat.choose_eq_zero_of_lt hd]

/-- The positive second term is essential in the binomial operator identity. -/
theorem choose_three_term_identity (d k : ℕ) :
    ((d : ℂ)+2)*(d+3)*((d+1).choose (k+1) : ℂ) -
      (2*(d : ℂ)+3)*(d+2)*(d.choose (k+1) : ℂ) +
      (d : ℂ)*(d+2)*((d-1).choose (k+1) : ℂ) =
      ((k : ℂ)+2)*(k+3)*(d.choose k : ℂ) +
        ((k : ℂ)+1)*(k+3)*(d.choose (k+1) : ℂ) := by
  cases d with
  | zero =>
    cases k with
    | zero => norm_num
    | succ k => simp [Nat.choose_eq_zero_of_lt (show 1 < k+1+1 by omega)]
  | succ d =>
    have h₁ : ((d : ℂ)+1)*(d.choose k : ℂ) =
        ((d+1).choose (k+1) : ℂ)*((k : ℂ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq d k
    have h₂ : ((d : ℂ)+2)*((d+1).choose k : ℂ) =
        ((d+2).choose (k+1) : ℂ)*((k : ℂ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (d+1) k
    have hp : ((d+1).choose (k+1) : ℂ) =
        (d.choose k : ℂ)+(d.choose (k+1) : ℂ) := by
      exact_mod_cast Nat.choose_succ_succ' d k
    have hq : ((d+2).choose (k+1) : ℂ) =
        ((d+1).choose k : ℂ)+((d+1).choose (k+1) : ℂ) := by
      exact_mod_cast Nat.choose_succ_succ' (d+1) k
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [hq] at h₂ ⊢
    linear_combination
      ((d : ℂ)+(k : ℂ)+6)*h₂ - ((d : ℂ)+3)*h₁ +
        - (((d : ℂ)+1)*((d : ℂ)+3))*hp

/-- Conjugating the noncompact three-term operator by the binomial transform
gives a two-term coefficient operator. -/
theorem coefficient_binomialTransform (b : ℕ → ℂ) (d : ℕ) :
    coefficient (binomialTransform b) d =
      binomialTransform (fun k => (k : ℂ)*(k+2)*b k +
        ((k : ℂ)+2)*(k+3)*b (k+1)) d := by
  have hprev := binomialTransform_eq_sum b (d-1) (d+1) (by omega)
  have hcur := binomialTransform_eq_sum b d (d+1) (by omega)
  unfold coefficient
  rw [hprev, hcur]
  unfold binomialTransform
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  rw [sum_range_succ']
  have hz : (d : ℂ)*(d+2)*((d-1).choose 0 : ℂ)*b 0 -
      (2*(d : ℂ)+3)*(d+2)*(d.choose 0 : ℂ)*b 0 +
      ((d : ℂ)+2)*(d+3)*((d+1).choose 0 : ℂ)*b 0 = 0 := by
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring
  simp only [mul_assoc] at hz ⊢
  rw [hz, add_zero]
  have hshift :
      (∑ k ∈ range (d+1), ((k : ℂ)+1)*(k+3)*(d.choose (k+1) : ℂ)*b (k+1)) =
      ∑ k ∈ range (d+1), (k : ℂ)*(k+2)*(d.choose k : ℂ)*b k := by
    have hh := sum_range_succ' (fun k => (k : ℂ)*(k+2)*(d.choose k : ℂ)*b k) (d+1)
    rw [sum_range_succ] at hh
    simp only [Nat.choose_eq_zero_of_lt (show d < d+1 by omega),
      Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one] at hh
    convert hh.symm using 1
    congr 1
    ext k
    ring
  calc
    _ = (∑ k ∈ range (d+1), ((k : ℂ)+2)*(k+3)*(d.choose k : ℂ)*b (k+1)) +
        ∑ k ∈ range (d+1), ((k : ℂ)+1)*(k+3)*(d.choose (k+1) : ℂ)*b (k+1) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      have hh := choose_three_term_identity d k
      linear_combination b (k+1) * hh
    _ = _ := by
      rw [hshift, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      ring

def binomialProjectorSum (μ : ℂ) : ℕ → ℂ :=
  binomialTransform (scaledRadialCoeff μ)

@[simp] theorem binomialProjectorSum_zero (μ : ℂ) :
    binomialProjectorSum μ 0 = 1 := by
  simp [binomialProjectorSum, binomialTransform]

theorem binomialProjectorSum_recurrence (μ : ℂ) (d : ℕ) :
    coefficient (binomialProjectorSum μ) d = μ*binomialProjectorSum μ d := by
  rw [binomialProjectorSum, coefficient_binomialTransform]
  unfold binomialTransform
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  dsimp only
  rw [scaledRadialCoeff_recurrence]
  ring

theorem projectorResponse_eq_binomial_sum (μ : ℂ) (d : ℕ) :
    projectorResponse μ d =
      ∑ k ∈ range (d+1), (d.choose k : ℂ)*scaledRadialCoeff μ k := by
  have hh := projectorResponse_unique μ (binomialProjectorSum μ)
    (binomialProjectorSum_zero μ) (binomialProjectorSum_recurrence μ)
  exact (congrFun hh d).symm

theorem projectorResponse_eq_radialCoefficient_sum (μ : ℂ) (d : ℕ) :
    projectorResponse μ d = ∑ k ∈ range (d+1),
      (-1 : ℂ)^k*(d.choose k : ℂ)*radialCoefficient μ k/projectorWeight k := by
  rw [projectorResponse_eq_binomial_sum]
  apply sum_congr rfl
  intro k _
  unfold scaledRadialCoeff
  ring

open HilbertPolya.BergmanMomentProduct
open HilbertPolya.CriticalLineEnergyNecessity
open HilbertPolya.CasimirFrameBalance
open HilbertPolya.AntipodalMetricTransfer
open HilbertPolya.ConjugateAntipodalTransfer

/-- The compact finite product supplies each positive-index Newton coefficient. -/
theorem scaledRadialCoeff_succ_eq_momentProduct (μ : ℂ) (k : ℕ) :
    scaledRadialCoeff μ (k + 1) =
      (-1 : ℂ)^k * (μ / (((k : ℂ)+1)*(k+2)*(k+3))) *
        casimirMomentProduct μ k := by
  have h1 : (k : ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
  have h2 : (k : ℂ)+2 ≠ 0 := by exact_mod_cast (show k+2 ≠ 0 by omega)
  have h3 : (k : ℂ)+3 ≠ 0 := by exact_mod_cast (show k+3 ≠ 0 by omega)
  have hp := CasimirBoundaryResidual.normalized_boundary_product μ k
  change ((k : ℂ)+1)*radialCoefficient μ (k+1) =
    (-μ/2)*casimirMomentProduct μ k at hp
  have ha : radialCoefficient μ (k+1) =
      ((-μ/2)*casimirMomentProduct μ k)/((k : ℂ)+1) := by
    apply (eq_div_iff h1).mpr
    simpa only [mul_comm] using hp
  have hw : projectorWeight (k+1) = ((k : ℂ)+2)*(k+3)/2 := by
    unfold projectorWeight
    push_cast
    ring
  unfold scaledRadialCoeff
  rw [ha, pow_succ, hw]
  field_simp [h1, h2, h3]

/-- Equivalent expression using the already-calculated compact radial moment. -/
theorem scaledRadialCoeff_succ_eq_moment (μ : ℂ) (k : ℕ) :
    scaledRadialCoeff μ (k+1) =
      (-1 : ℂ)^k * (2*μ / (((k : ℂ)+1)*(k+2)*(k+3))) *
        bergmanMomentSum μ k := by
  rw [scaledRadialCoeff_succ_eq_momentProduct, bergmanMomentSum_eq_half_product]
  ring

/-- Exact finite product expansion of the normalized noncompact endpoint. -/
theorem projectorResponse_succ_eq_momentProduct_sum (μ : ℂ) (N : ℕ) :
    projectorResponse μ (N+1) =
      1 + ∑ k ∈ range (N+1),
        (-1 : ℂ)^k * ((N+1).choose (k+1) : ℂ) *
          (μ / (((k : ℂ)+1)*(k+2)*(k+3))) * casimirMomentProduct μ k := by
  rw [projectorResponse_eq_binomial_sum, sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, scaledRadialCoeff_zero, one_mul]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [scaledRadialCoeff_succ_eq_momentProduct]
  ring

/-- The moment expansion retains its constant term and all normalization factors. -/
theorem projectorResponse_succ_eq_moment_sum (μ : ℂ) (N : ℕ) :
    projectorResponse μ (N+1) =
      1 + ∑ k ∈ range (N+1),
        (-1 : ℂ)^k * ((N+1).choose (k+1) : ℂ) *
          (2*μ / (((k : ℂ)+1)*(k+2)*(k+3))) * bergmanMomentSum μ k := by
  rw [projectorResponse_succ_eq_momentProduct_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [bergmanMomentSum_eq_half_product]
  ring

/-- The critical-line result applies to this particular finite product sum
because it equals the native endpoint response. -/
theorem critical_line_of_momentProduct_binomial_zero
    (compact : Bool) (N : ℕ) (s : ℂ)
    (hzero : 1 + ∑ k ∈ range (N+1),
        (-1 : ℂ)^k * ((N+1).choose (k+1) : ℂ) *
          (casimir s / (((k : ℂ)+1)*(k+2)*(k+3))) *
          casimirMomentProduct (casimir s) k = 0) :
    s.re = 1/2 ∧ s.im ≠ 0 ∧
      AdmitsPositiveEnergy (casimir s) ∧
      nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0 ∧
      parameterFrame (partnerParam s) = parameterFrame s ∧
      antipodalSwap * conjMatrix (parameterFrame s) =
        parameterFrame s * antipodalSwap := by
  rw [← projectorResponse_succ_eq_momentProduct_sum] at hzero
  exact critical_line_of_projectorResponse_zero compact N s hzero

end HilbertPolya.DualFaceBinomialBridge
