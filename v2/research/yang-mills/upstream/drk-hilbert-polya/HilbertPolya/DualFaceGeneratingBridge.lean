import HilbertPolya.DualFaceBinomialInversion

/-!
The cubic normalized noncompact symbol and the compact radial coefficients
are related by an exact, invertible coefficient transform. All identities
are finite coefficient identities in formal power series; no analytic limit
or arithmetic zero identification is used.
-/

noncomputable section
namespace HilbertPolya.DualFaceGeneratingBridge

open Finset PowerSeries
open HilbertPolya.ResponseJet
open HilbertPolya.CasimirBoundaryResidual
open HilbertPolya.BergmanMomentProduct
open HilbertPolya.NoncompactBoundaryZeros
open HilbertPolya.NoncompactRadialIdentification
open HilbertPolya.DualFaceBinomialBridge
open HilbertPolya.DualFaceBinomialInversion

theorem projectorWeight_mul_choose (d k : ℕ) :
    projectorWeight d * (d.choose k : ℂ) =
      projectorWeight k * ((d + 2).choose (k + 2) : ℂ) := by
  have h1 : (d + 1) * d.choose k = (d + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq d k
  have h2 : (d + 2) * (d + 1).choose (k + 1) =
      (d + 2).choose (k + 2) * (k + 2) :=
    Nat.add_one_mul_choose_eq (d + 1) (k + 1)
  have hprod : (d + 2) * ((d + 1) * d.choose k) =
      (d + 2).choose (k + 2) * ((k + 1) * (k + 2)) := by
    rw [h1]
    calc
      _ = ((d + 2) * (d + 1).choose (k + 1)) * (k + 1) := by ring
      _ = _ := by rw [h2]; ring
  have hC : ((d : ℂ) + 2) * (((d : ℂ) + 1) * (d.choose k : ℂ)) =
      ((d + 2).choose (k + 2) : ℂ) * (((k : ℂ) + 1) * ((k : ℂ) + 2)) := by
    exact_mod_cast hprod
  unfold projectorWeight
  linear_combination (1 / 2 : ℂ) * hC

/-- The projector weights cancel from the radial-coefficient sum. -/
theorem weighted_projectorResponse_eq_choose_sum (μ : ℂ) (d : ℕ) :
    projectorWeight d * projectorResponse μ d =
      ∑ k ∈ range (d + 1),
        (-1 : ℂ) ^ k * ((d + 2).choose (k + 2) : ℂ) * radialCoefficient μ k := by
  rw [projectorResponse_eq_binomial_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  unfold scaledRadialCoeff
  have habs := projectorWeight_mul_choose d k
  have hne := projectorWeight_ne_zero k
  calc
    _ = (projectorWeight d * (d.choose k : ℂ)) *
        ((-1 : ℂ) ^ k * radialCoefficient μ k / projectorWeight k) := by ring
    _ = (projectorWeight k * ((d + 2).choose (k + 2) : ℂ)) *
        ((-1 : ℂ) ^ k * radialCoefficient μ k / projectorWeight k) := by rw [habs]
    _ = _ := by field_simp [hne]

/-- Compact eigenvalues truncate the Newton expansion at index `m`.
This statement by itself asserts truncation, not an exact polynomial degree. -/
theorem projectorResponse_compact_truncates (m d : ℕ) :
    projectorResponse ((m : ℂ) * (m + 2)) d =
      ∑ k ∈ range (m + 1),
        (d.choose k : ℂ) * scaledRadialCoeff ((m : ℂ) * (m + 2)) k := by
  rw [projectorResponse_eq_binomial_sum]
  by_cases hdm : d ≤ m
  · exact binomialTransform_eq_sum (scaledRadialCoeff ((m : ℂ) * (m + 2))) d m hdm
  · symm
    apply sum_subset (range_mono (by omega))
    intro k _ hkm
    have hgt : m < k := by simp only [mem_range] at hkm; omega
    unfold scaledRadialCoeff
    rw [compact_coefficients_vanish m k hgt]
    simp

/-- The last retained Newton coefficient is nonzero at every compact mode. -/
theorem scaledRadialCoeff_compact_top_ne_zero (m : ℕ) :
    scaledRadialCoeff ((m : ℂ) * (m + 2)) m ≠ 0 := by
  intro h
  unfold scaledRadialCoeff at h
  have ha : radialCoefficient ((m : ℂ) * (m + 2)) m = 0 := by
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right
      (projectorWeight_ne_zero m))).resolve_left (pow_ne_zero m (by norm_num))
  obtain ⟨k, hkm, heq⟩ := (radialCoefficient_zero_iff _ _).mp ha
  have hn : m * (m + 2) = k * (k + 2) := by exact_mod_cast heq
  nlinarith

/-- Exact Newton degree: the order-`m` forward difference at zero survives. -/
theorem compact_forwardDifference_top_ne_zero (m : ℕ) :
    (fwdDiff (1 : ℕ))^[m] (projectorResponse ((m : ℂ) * (m + 2))) 0 ≠ 0 := by
  rw [← scaledRadialCoeff_eq_forwardDifference]
  exact scaledRadialCoeff_compact_top_ne_zero m

/-- Every higher Newton coefficient vanishes at the compact mode. -/
theorem compact_forwardDifference_vanishes (m k : ℕ) (hmk : m < k) :
    (fwdDiff (1 : ℕ))^[k] (projectorResponse ((m : ℂ) * (m + 2))) 0 = 0 := by
  rw [← scaledRadialCoeff_eq_forwardDifference]
  simp only [scaledRadialCoeff, compact_coefficients_vanish m k hmk,
    mul_zero, zero_div]

/-- Shifted binomial columns, before each of the three normalization differences. -/
def shiftedBinomialSum (r : ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range (n + 1), ((n + r).choose (k + r) : ℂ) * b k

@[simp] theorem shiftedBinomialSum_zero (r : ℕ) (b : ℕ → ℂ) :
    shiftedBinomialSum r b 0 = b 0 := by simp [shiftedBinomialSum]

theorem shiftedBinomialSum_difference (r : ℕ) (b : ℕ → ℂ) (n : ℕ) :
    shiftedBinomialSum (r + 1) b (n + 1) - shiftedBinomialSum (r + 1) b n =
      shiftedBinomialSum r b (n + 1) := by
  unfold shiftedBinomialSum
  rw [sum_range_succ (fun k =>
    ((n + 1 + (r + 1)).choose (k + (r + 1)) : ℂ) * b k) (n + 1),
    sum_range_succ (fun k => ((n + 1 + r).choose (k + r) : ℂ) * b k) (n + 1)]
  simp only [Nat.choose_self, Nat.cast_one, one_mul]
  have hsum :
      (∑ k ∈ range (n + 1), (((n + 1 + (r + 1)).choose (k + (r + 1)) : ℂ) * b k)) =
        (∑ k ∈ range (n + 1), (((n + (r + 1)).choose (k + (r + 1)) : ℂ) * b k)) +
        ∑ k ∈ range (n + 1), (((n + 1 + r).choose (k + r) : ℂ) * b k) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    have hp : ((n + r + 2).choose (k + r + 1) : ℂ) =
        ((n + r + 1).choose (k + r) : ℂ) +
          ((n + r + 1).choose (k + r + 1) : ℂ) := by
      exact_mod_cast Nat.choose_succ_succ' (n + r + 1) (k + r)
    convert congrArg (fun z : ℂ => z * b k) hp using 1 <;> ring_nf
  rw [hsum]
  ring

theorem normalization_factor_shiftedBinomialSum (r : ℕ) (b : ℕ → ℂ) :
    (1 - X) * mk (shiftedBinomialSum (r + 1) b) =
      mk (shiftedBinomialSum r b) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [sub_mul, one_mul]
    simpa only [map_sub, coeff_mk, coeff_succ_X_mul] using
      shiftedBinomialSum_difference r b n

theorem binomialTransform_difference (b : ℕ → ℂ) (n : ℕ) :
    binomialTransform b (n + 1) - binomialTransform b n =
      binomialTransform (fun k => b (k + 1)) n := by
  unfold binomialTransform
  rw [sum_range_succ' (fun k => ((n + 1).choose k : ℂ) * b k) (n + 1),
    sum_range_succ' (fun k => (n.choose k : ℂ) * b k) n]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hs :
      (∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℂ) * b (k + 1)) =
        (∑ k ∈ range n, (n.choose (k + 1) : ℂ) * b (k + 1)) +
          ∑ k ∈ range (n + 1), (n.choose k : ℂ) * b (k + 1) := by
    have hpad : (∑ k ∈ range n, (n.choose (k + 1) : ℂ) * b (k + 1)) =
        ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℂ) * b (k + 1) := by
      rw [sum_range_succ]
      simp
    rw [hpad, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [Nat.choose_succ_succ']
    push_cast
    ring
  rw [hs]
  ring

theorem coeff_normalization_mul_succ (f : PowerSeries ℂ) (n : ℕ) :
    coeff (n + 1) (normalization * f) =
      coeff (n + 1) f - 3 * coeff n f +
        3 * (if 1 ≤ n then coeff (n - 1) f else 0) -
        (if 2 ≤ n then coeff (n - 2) f else 0) := by
  have hnorm : normalization * f =
      f - (3 : ℂ) • (X * f) + (3 : ℂ) • (X ^ 2 * f) - X ^ 3 * f := by
    unfold normalization
    simp only [Algebra.smul_def, map_ofNat]
    ring
  rw [hnorm]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, coeff_succ_X_mul]
  cases n with
  | zero =>
    have h2 : coeff 1 (X ^ 2 * f) = 0 := by
      rw [sq, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul]
    have h3 : coeff 1 (X ^ 3 * f) = 0 := by
      rw [show (X : PowerSeries ℂ) ^ 3 = X * (X ^ 2) by ring,
        mul_assoc, coeff_succ_X_mul, sq, mul_assoc, coeff_zero_X_mul]
    simp [h2, h3]
  | succ n =>
    have h2 : coeff (n + 1 + 1) (X ^ 2 * f) = coeff n f := by
      rw [sq, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul]
    simp only [h2, show 1 ≤ n + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
    cases n with
    | zero =>
      have h3 : coeff 2 (X ^ 3 * f) = 0 := by
        rw [show (X : PowerSeries ℂ) ^ 3 = X * (X * X) by ring,
          mul_assoc, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul]
      simp [h3]
    | succ n =>
      have h3 : coeff (n + 1 + 1 + 1) (X ^ 3 * f) = coeff n f := by
        rw [show (X : PowerSeries ℂ) ^ 3 = X * (X * X) by ring,
          mul_assoc, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul]
      simp [h3, show 2 ≤ n + 1 + 1 by omega]

/-- The weighted response is the second shifted binomial series. -/
theorem weightedSeries_projectorResponse (μ : ℂ) :
    weightedSeries (projectorResponse μ) =
      mk (shiftedBinomialSum 2 (fun k => (-1 : ℂ)^k * radialCoefficient μ k)) := by
  ext d
  simp only [weightedSeries, coeff_mk]
  rw [weighted_projectorResponse_eq_choose_sum]
  unfold shiftedBinomialSum
  apply sum_congr rfl
  intro k _
  ring

/-- Cubic normalization removes two shifted binomial columns and leaves
the first difference of the ordinary binomial series. -/
theorem normalizedResponse_eq_binomial_series (μ : ℂ) :
    normalizedResponse μ = (1-X) *
      mk (binomialTransform (fun k => (-1 : ℂ)^k * radialCoefficient μ k)) := by
  unfold normalizedResponse projectorSymbol
  rw [weightedSeries_projectorResponse]
  have h2 := normalization_factor_shiftedBinomialSum 1
    (fun k => (-1 : ℂ)^k * radialCoefficient μ k)
  have h1 := normalization_factor_shiftedBinomialSum 0
    (fun k => (-1 : ℂ)^k * radialCoefficient μ k)
  change (1-X)^3 * _ = _
  rw [show (1-X : PowerSeries ℂ)^3 = (1-X)*((1-X)*(1-X)) by ring]
  rw [mul_assoc, mul_assoc, h2, h1]
  rfl

/-- Exact all-degree coefficient form of the signed compact/noncompact
coordinate substitution. -/
theorem coeff_normalizedResponse_succ (μ : ℂ) (n : ℕ) :
    coeff (n+1) (normalizedResponse μ) =
      binomialTransform (fun k => (-1 : ℂ)^(k+1) * radialCoefficient μ (k+1)) n := by
  rw [normalizedResponse_eq_binomial_series, sub_mul, one_mul]
  simp only [map_sub, coeff_mk, coeff_succ_X_mul]
  exact binomialTransform_difference _ n

/-- The compact coefficients are recovered from the normalized symbol
by the inverse finite binomial transform. -/
theorem radialCoefficient_succ_from_normalizedResponse (μ : ℂ) (k : ℕ) :
    (-1 : ℂ)^(k+1) * radialCoefficient μ (k+1) =
      ∑ n ∈ range (k+1), (-1 : ℂ)^(k-n) * (k.choose n : ℂ) *
        coeff (n+1) (normalizedResponse μ) := by
  simpa only [coeff_normalizedResponse_succ] using
    inverse_binomialTransform (fun n => (-1 : ℂ)^(n+1) * radialCoefficient μ (n+1)) k

theorem radialCoefficient_succ_recovered (μ : ℂ) (k : ℕ) :
    radialCoefficient μ (k+1) = (-1 : ℂ)^(k+1) *
      ∑ n ∈ range (k+1), (-1 : ℂ)^(k-n) * (k.choose n : ℂ) *
        coeff (n+1) (normalizedResponse μ) := by
  rw [← radialCoefficient_succ_from_normalizedResponse, ← mul_assoc, ← pow_add,
    show k + 1 + (k + 1) = 2 * (k + 1) by omega, pow_mul]
  norm_num

/-- Division-free recovery of the parameter times the compact finite product.
At `μ = 0`, the product itself is separately fixed to one. -/
theorem mu_momentProduct_from_normalizedResponse (μ : ℂ) (k : ℕ) :
    μ * casimirMomentProduct μ k = -2 * ((k : ℂ)+1) * (-1 : ℂ)^(k+1) *
      ∑ n ∈ range (k+1), (-1 : ℂ)^(k-n) * (k.choose n : ℂ) *
        coeff (n+1) (normalizedResponse μ) := by
  have hp := normalized_boundary_product μ k
  change ((k : ℂ)+1)*radialCoefficient μ (k+1) =
    (-μ/2)*casimirMomentProduct μ k at hp
  rw [radialCoefficient_succ_recovered] at hp
  linear_combination 2 * hp

/-- The same normalized coefficients recover the compact moment after
retaining the Casimir factor, without division by the parameter. -/
theorem mu_moment_from_normalizedResponse (μ : ℂ) (k : ℕ) :
    μ * bergmanMomentSum μ k = -((k : ℂ)+1) * (-1 : ℂ)^(k+1) *
      ∑ n ∈ range (k+1), (-1 : ℂ)^(k-n) * (k.choose n : ℂ) *
        coeff (n+1) (normalizedResponse μ) := by
  rw [bergmanMomentSum_eq_half_product]
  linear_combination (1 / 2 : ℂ) * mu_momentProduct_from_normalizedResponse μ k

end HilbertPolya.DualFaceGeneratingBridge
