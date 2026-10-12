import Drk.Papers.NoFreeParameters.PolynomialReturnAudit
import Drk.Papers.NoFreeParameters.KernelSectionTransport
import Drk.Papers.NoFreeParameters.GlobalReturnSuccessor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
An exact Cayley parametrization of the previously audited finite rotation block.
The parameter is a rational coordinate on the active circle, not an assumed
physical time. All block assumptions remain explicit; no DRK necessity or
determinant-one claim for a general skew-Hermitian matrix is made.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CayleyPairReturn

open PolynomialReturnAudit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The active scalar coefficient in Cayley coordinates. -/
-- Review role: SUPPORT | CayleyPairReturn.cayleyA
def cayleyA (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)

/-- The active generator coefficient in Cayley coordinates. -/
-- Review role: SUPPORT | CayleyPairReturn.cayleyB
def cayleyB (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)

/-- The denominator of the Cayley transform on the same finite carrier. -/
-- Review role: SUPPORT | CayleyPairReturn.cayleyDenominator
def cayleyDenominator (Q : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  1 - (t : ℂ) • Q

/-- The explicit inverse polynomial; its scalar denominator never vanishes for real `t`. -/
-- Review role: SUPPORT | CayleyPairReturn.denominatorInverse
def denominatorInverse (Q : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  polynomialReturn Q 1 (t / (1 + t ^ 2)) (t ^ 2 / (1 + t ^ 2))

/-- The same three-term return in rational Cayley coordinates. -/
-- Review role: SUPPORT | CayleyPairReturn.cayleyReturn
def cayleyReturn (Q : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  polynomialReturn Q 1 (2 * t / (1 + t ^ 2)) (2 * t ^ 2 / (1 + t ^ 2))

private theorem one_add_sq_ne_zero (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity

omit [Fintype n] in
private theorem denominator_eq_sector (Q P : Matrix n n ℂ) (t : ℝ) :
    cayleyDenominator Q t = sectorReturn Q P 1 (-t) 1 := by
  simp only [cayleyDenominator, sectorReturn]
  push_cast
  module

omit [Fintype n] in
private theorem numerator_eq_sector (Q P : Matrix n n ℂ) (t : ℝ) :
    1 + (t : ℂ) • Q = sectorReturn Q P 1 t 1 := by
  simp only [sectorReturn]
  push_cast
  module

private theorem inverse_eq_sector (Q P : Matrix n n ℂ) (h : RotationBlock Q P) (t : ℝ) :
    denominatorInverse Q t = sectorReturn Q P (1 / (1 + t ^ 2)) (t / (1 + t ^ 2)) 1 := by
  rw [sectorReturn_eq_polynomial Q P h]
  unfold denominatorInverse
  congr 1
  field_simp [one_add_sq_ne_zero t]
  ring

/-- Both inverse equations hold for every real Cayley parameter. -/
-- Review role: BRIDGE | CayleyPairReturn.denominator_inverse
theorem denominator_inverse (Q P : Matrix n n ℂ) (h : RotationBlock Q P) (t : ℝ) :
    denominatorInverse Q t * cayleyDenominator Q t = 1 ∧
      cayleyDenominator Q t * denominatorInverse Q t = 1 := by
  have hleft : denominatorInverse Q t * cayleyDenominator Q t = 1 := by
    rw [inverse_eq_sector Q P h, denominator_eq_sector Q P, sectorReturn_mul Q P h]
    have ha : 1 / (1 + t ^ 2) * 1 - t / (1 + t ^ 2) * (-t) = 1 := by
      field_simp [one_add_sq_ne_zero t]
      ring
    have hb : 1 / (1 + t ^ 2) * (-t) + t / (1 + t ^ 2) * 1 = 0 := by ring
    rw [ha, hb]
    simp [sectorReturn]
  exact ⟨hleft, mul_eq_one_comm.mp hleft⟩

/-- The rational coefficients give the same active/complement block formula. -/
-- Review role: BRIDGE | CayleyPairReturn.cayley_eq_sector
theorem cayley_eq_sector (Q P : Matrix n n ℂ) (h : RotationBlock Q P) (t : ℝ) :
    cayleyReturn Q t = sectorReturn Q P (cayleyA t) (cayleyB t) 1 := by
  rw [sectorReturn_eq_polynomial Q P h]
  unfold cayleyReturn cayleyA cayleyB
  congr 1
  field_simp [one_add_sq_ne_zero t]
  ring

/-- This polynomial is the actual matrix Cayley quotient, with the inverse
already supplied explicitly rather than assumed to exist. -/
-- Review role: BRIDGE | CayleyPairReturn.cayley_inverse_representation
theorem cayley_inverse_representation (Q P : Matrix n n ℂ)
    (h : RotationBlock Q P) (t : ℝ) :
    cayleyReturn Q t = (1 + (t : ℂ) • Q) * (cayleyDenominator Q t)⁻¹ := by
  rw [Matrix.inv_eq_left_inv (denominator_inverse Q P h t).1,
    numerator_eq_sector Q P, inverse_eq_sector Q P h,
    sectorReturn_mul Q P h, cayley_eq_sector Q P h]
  congr 1
  · unfold cayleyA
    ring
  · unfold cayleyB
    ring
  · norm_num

/-- The defining Cayley equation holds on the complete finite carrier. -/
-- Review role: BRIDGE | CayleyPairReturn.cayley_equation
theorem cayley_equation (Q P : Matrix n n ℂ) (h : RotationBlock Q P) (t : ℝ) :
    cayleyReturn Q t * cayleyDenominator Q t = 1 + (t : ℂ) • Q := by
  rw [cayley_inverse_representation Q P h,
    Matrix.inv_eq_left_inv (denominator_inverse Q P h t).1, mul_assoc,
    (denominator_inverse Q P h t).1, mul_one]

private theorem cayley_circle (t : ℝ) : cayleyA t ^ 2 + cayleyB t ^ 2 = 1 := by
  unfold cayleyA cayleyB
  field_simp [one_add_sq_ne_zero t]
  ring

/-- Exact Gram preservation follows from the audited circle law. -/
-- Review role: BRIDGE | CayleyPairReturn.cayley_unitary
theorem cayley_unitary (Q P : Matrix n n ℂ) (h : RotationBlock Q P) (t : ℝ) :
    (cayleyReturn Q t).conjTranspose * cayleyReturn Q t = 1 := by
  rw [cayley_eq_sector Q P h]
  exact sectorReturn_unitary Q P h _ _ 1 (cayley_circle t) (by norm_num)

/-- The same maintained kernel is preserved for either sign and every degree. -/
-- Review role: BRIDGE | CayleyPairReturn.cayley_kernel_return
theorem cayley_kernel_return (Q P : Matrix n n ℂ) (h : RotationBlock Q P) (t : ℝ)
    (compact : Bool) (p : ℕ) (z w : n → ℂ) :
    KernelJetCarrier.kernel compact p ((cayleyReturn Q t).mulVec z)
      ((cayleyReturn Q t).mulVec w) = KernelJetCarrier.kernel compact p z w :=
  KernelSectionTransport.kernel_unitary_invariant compact p _ (cayley_unitary Q P h t) z w

-- Review role: BRIDGE | CayleyPairReturn.cayley_zero
theorem cayley_zero (Q : Matrix n n ℂ) : cayleyReturn Q 0 = 1 := by
  simp [cayleyReturn, polynomialReturn]

/-- Parameter one gives the quarter-turn on the active block and fixes its complement. -/
-- Review role: BRIDGE | CayleyPairReturn.cayley_one
theorem cayley_one (Q P : Matrix n n ℂ) (h : RotationBlock Q P) :
    cayleyReturn Q 1 = Q + (1 - P) := by
  rw [cayley_eq_sector Q P h]
  norm_num [cayleyA, cayleyB, sectorReturn]

private theorem cayley_coefficients_mul (s t : ℝ) (hst : 1 - s * t ≠ 0) :
    cayleyA s * cayleyA t - cayleyB s * cayleyB t = cayleyA ((s + t) / (1 - s * t)) ∧
      cayleyA s * cayleyB t + cayleyB s * cayleyA t = cayleyB ((s + t) / (1 - s * t)) := by
  constructor <;> unfold cayleyA cayleyB <;>
    field_simp [one_add_sq_ne_zero, hst] <;> ring

/-- Cayley coordinates compose rationally, rather than add as physical time would. -/
-- Review role: BRIDGE | CayleyPairReturn.cayley_mul
theorem cayley_mul (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (s t : ℝ) (hst : 1 - s * t ≠ 0) :
    cayleyReturn Q s * cayleyReturn Q t = cayleyReturn Q ((s + t) / (1 - s * t)) := by
  obtain ⟨ha, hb⟩ := cayley_coefficients_mul s t hst
  rw [cayley_eq_sector Q P h s, cayley_eq_sector Q P h t,
    sectorReturn_mul Q P h, ha, hb, one_mul, ← cayley_eq_sector Q P h]

/-- Opposite parameters are two-sided inverse returns. -/
-- Review role: BRIDGE | CayleyPairReturn.cayley_inverse
theorem cayley_inverse (Q P : Matrix n n ℂ) (h : RotationBlock Q P) (t : ℝ) :
    cayleyReturn Q t * cayleyReturn Q (-t) = 1 ∧
      cayleyReturn Q (-t) * cayleyReturn Q t = 1 := by
  have ht : 1 - t * (-t) ≠ 0 := by nlinarith [sq_nonneg t]
  have hl := cayley_mul Q P h t (-t) ht
  simp only [add_neg_cancel, zero_div, cayley_zero] at hl
  exact ⟨hl, mul_eq_one_comm.mp hl⟩

/-- The missing finite composition parameter is a regular matrix half-turn. -/
-- Review role: BRIDGE | CayleyPairReturn.cayley_mul_boundary
theorem cayley_mul_boundary (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (s t : ℝ) (hst : s * t = 1) :
    cayleyReturn Q s * cayleyReturn Q t = 1 - (2 : ℂ) • P := by
  have hs2t : s ^ 2 * t = s := by nlinarith [congrArg (fun x => s * x) hst]
  have hst2 : s * t ^ 2 = t := by nlinarith [congrArg (fun x => t * x) hst]
  have hs2t2 : s ^ 2 * t ^ 2 = 1 := by nlinarith [congrArg (fun x : ℝ => x ^ 2) hst]
  have ha : cayleyA s * cayleyA t - cayleyB s * cayleyB t = -1 := by
    unfold cayleyA cayleyB
    field_simp [one_add_sq_ne_zero]
    nlinarith
  have hb : cayleyA s * cayleyB t + cayleyB s * cayleyA t = 0 := by
    unfold cayleyA cayleyB
    field_simp [one_add_sq_ne_zero]
    nlinarith
  rw [cayley_eq_sector Q P h s, cayley_eq_sector Q P h t,
    sectorReturn_mul Q P h, ha, hb]
  norm_num [sectorReturn]
  module

/-- Every polynomial return commutes with its fixed generator, without a block assumption. -/
-- Review role: BRIDGE | CayleyPairReturn.cayley_commutes_generator
theorem cayley_commutes_generator (Q : Matrix n n ℂ) (t : ℝ) :
    cayleyReturn Q t * Q = Q * cayleyReturn Q t := by
  simp only [cayleyReturn, polynomialReturn, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]

/-- Conjugating the fixed generator by its Cayley return regenerates it exactly. -/
-- Review role: BRIDGE | CayleyPairReturn.cayley_regenerates_generator
theorem cayley_regenerates_generator (Q P : Matrix n n ℂ) (h : RotationBlock Q P) (t : ℝ) :
    cayleyReturn Q t * Q * (cayleyReturn Q t).conjTranspose = Q := by
  rw [cayley_commutes_generator, mul_assoc,
    mul_eq_one_comm.mp (cayley_unitary Q P h t), mul_one]

/-- Changing a unitary carrier frame transports the same polynomial return.
This is covariance of the specified finite construction, not a DRK selection theorem. -/
-- Review role: BRIDGE | CayleyPairReturn.cayley_unitary_covariance
theorem cayley_unitary_covariance (Q U : Matrix n n ℂ)
    (hU : U.conjTranspose * U = 1) (t : ℝ) :
    cayleyReturn (U * Q * U.conjTranspose) t = U * cayleyReturn Q t * U.conjTranspose := by
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  have hs : (U * Q * U.conjTranspose) * (U * Q * U.conjTranspose) =
      U * (Q * Q) * U.conjTranspose := by
    calc
      _ = U * Q * (U.conjTranspose * U) * Q * U.conjTranspose := by noncomm_ring
      _ = _ := by rw [hU, mul_one]; noncomm_ring
  simp only [cayleyReturn, polynomialReturn, hs, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm, mul_one, hU']

/-- The previously calculated carried return supplies the full active block.
Its hypotheses are precisely the established seed normalization conditions. -/
-- Review role: BRIDGE | CayleyPairReturn.sharedReturn_rotationBlock
theorem sharedReturn_rotationBlock (δ : ℂ) (ν : Fin 2 → ℂ)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1) :
    RotationBlock (GlobalReturnSuccessor.sharedReturn δ ν) 1 where
  skew := KernelJetGenerator.tangentGenerator_skew _ _
  hermitian := Matrix.conjTranspose_one
  square := CarriedAnchorFrame.tangentGenerator_square hδ hν
  projection := one_mul _
  left := one_mul _
  right := mul_one _

/-- Parameter one recovers the same carried quarter return, rather than a new
independently selected operator. -/
-- Review role: BRIDGE | CayleyPairReturn.cayley_sharedReturn_one
theorem cayley_sharedReturn_one (δ : ℂ) (ν : Fin 2 → ℂ)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1) :
    cayleyReturn (GlobalReturnSuccessor.sharedReturn δ ν) 1 =
      GlobalReturnSuccessor.sharedReturn δ ν := by
  simpa using cayley_one _ 1 (sharedReturn_rotationBlock δ ν hδ hν)

end Drk.FPL.CayleyPairReturn
