import Drk.Papers.NoFreeParameters.BackwardReturnSelection
import Mathlib.Tactic

/-!
A finite matrix audit beyond real two-term returns.

The hypotheses describe a skew-Hermitian complex structure on the image of
an orthogonal projection, extended by zero on its complement. They are
explicit assumptions about this subfamily, not consequences asserted from
the DRK closure. The resulting Gram law both admits exact three-term returns
and excludes nonzero first- and second-order Taylor truncations.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.PolynomialReturnAudit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Explicit finite identities defining the subfamily under audit. -/
-- Review role: SUPPORT | PolynomialReturnAudit.RotationBlock
structure RotationBlock (Q P : Matrix n n ℂ) : Prop where
  skew : Q.conjTranspose = -Q
  hermitian : P.conjTranspose = P
  square : Q * Q = -P
  projection : P * P = P
  left : P * Q = Q
  right : Q * P = Q

/-- A skew matrix satisfying the cubic supplies its own active projection. -/
-- Review role: BRIDGE | PolynomialReturnAudit.rotationBlock_of_cubic
theorem rotationBlock_of_cubic (Q : Matrix n n ℂ)
    (hQ : Q.conjTranspose = -Q) (hcube : Q ^ 3 = -Q) :
    RotationBlock Q (-(Q * Q)) := by
  have h3 : Q * Q * Q = -Q := by
    simpa only [pow_succ, pow_zero, one_mul] using hcube
  refine ⟨hQ, ?_, by simp, ?_, ?_, ?_⟩
  · simp [Matrix.conjTranspose_mul, hQ]
  · calc
      (-(Q * Q)) * (-(Q * Q)) = (Q * Q * Q) * Q := by noncomm_ring
      _ = -(Q * Q) := by rw [h3, neg_mul]
  · rw [neg_mul, h3, neg_neg]
  · rw [mul_neg, ← mul_assoc, h3, neg_neg]

/-- A polynomial of degree at most two in the same generator. -/
-- Review role: SUPPORT | PolynomialReturnAudit.polynomialReturn
def polynomialReturn (Q : Matrix n n ℂ) (a b c : ℝ) : Matrix n n ℂ :=
  (a : ℂ) • 1 + (b : ℂ) • Q + (c : ℂ) • (Q * Q)

/-- Separate real coefficients on the active block and its complement. -/
-- Review role: SUPPORT | PolynomialReturnAudit.sectorReturn
def sectorReturn (Q P : Matrix n n ℂ) (α β γ : ℝ) : Matrix n n ℂ :=
  (α : ℂ) • P + (β : ℂ) • Q + (γ : ℂ) • (1 - P)

/-- The block formula is still a polynomial in the original generator. -/
-- Review role: BRIDGE | PolynomialReturnAudit.sectorReturn_eq_polynomial
theorem sectorReturn_eq_polynomial (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (α β γ : ℝ) :
    sectorReturn Q P α β γ = polynomialReturn Q γ β (γ - α) := by
  simp only [sectorReturn, polynomialReturn, h.square]
  push_cast
  module

private theorem complementary_products (Q P : Matrix n n ℂ) (h : RotationBlock Q P) :
    P * (1 - P) = 0 ∧ (1 - P) * P = 0 ∧
      Q * (1 - P) = 0 ∧ (1 - P) * Q = 0 ∧ (1 - P) * (1 - P) = 1 - P := by
  simp [mul_sub, sub_mul, h.projection, h.left, h.right]

/-- The three coefficients close under multiplication on the same carrier. -/
-- Review role: BRIDGE | PolynomialReturnAudit.sectorReturn_mul
theorem sectorReturn_mul (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (α β γ δ ε ζ : ℝ) :
    sectorReturn Q P α β γ * sectorReturn Q P δ ε ζ =
      sectorReturn Q P (α * δ - β * ε) (α * ε + β * δ) (γ * ζ) := by
  obtain ⟨hpc, hcp, hqc, hcq, hcc⟩ := complementary_products Q P h
  simp only [sectorReturn, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    h.projection, h.left, h.right, h.square, hpc, hcp, hqc, hcq, hcc, smul_zero]
  push_cast
  module

private theorem sectorReturn_adjoint (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (α β γ : ℝ) :
    (sectorReturn Q P α β γ).conjTranspose = sectorReturn Q P α (-β) γ := by
  simp only [sectorReturn, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal, h.hermitian, h.skew]
  push_cast
  module

/-- The complete Gram matrix of the enlarged return family. -/
-- Review role: BRIDGE | PolynomialReturnAudit.sectorReturn_gram
theorem sectorReturn_gram (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (α β γ : ℝ) :
    (sectorReturn Q P α β γ).conjTranspose * sectorReturn Q P α β γ =
      ((α ^ 2 + β ^ 2 : ℝ) : ℂ) • P + ((γ ^ 2 : ℝ) : ℂ) • (1 - P) := by
  rw [sectorReturn_adjoint Q P h, sectorReturn_mul Q P h]
  unfold sectorReturn
  push_cast
  module

/-- Exact Gram preservation survives when the active coefficients lie on a
circle and the complement coefficient has square one. -/
-- Review role: BRIDGE | PolynomialReturnAudit.sectorReturn_unitary
theorem sectorReturn_unitary (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (α β γ : ℝ) (hcircle : α ^ 2 + β ^ 2 = 1) (hcomplement : γ ^ 2 = 1) :
    (sectorReturn Q P α β γ).conjTranspose * sectorReturn Q P α β γ = 1 := by
  rw [sectorReturn_gram Q P h, hcircle, hcomplement]
  norm_num

/-- With both subspaces nonzero, the two scalar conditions are also necessary. -/
-- Review role: BRIDGE | PolynomialReturnAudit.sectorReturn_unitary_iff
theorem sectorReturn_unitary_iff (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (hP : P ≠ 0) (hC : (1 : Matrix n n ℂ) - P ≠ 0) (α β γ : ℝ) :
    (sectorReturn Q P α β γ).conjTranspose * sectorReturn Q P α β γ = 1 ↔
      α ^ 2 + β ^ 2 = 1 ∧ γ ^ 2 = 1 := by
  constructor
  · intro hR
    rw [sectorReturn_gram Q P h] at hR
    obtain ⟨hpc, hcp, _, _, hcc⟩ := complementary_products Q P h
    have hp := congrArg (fun M : Matrix n n ℂ => M * P) hR
    have hc := congrArg (fun M : Matrix n n ℂ => M * (1 - P)) hR
    simp only [add_mul, smul_mul_assoc, h.projection, hcp, smul_zero, add_zero,
      one_mul] at hp
    simp only [add_mul, smul_mul_assoc, hpc, hcc, smul_zero, zero_add, one_mul] at hc
    have hp' : ((α ^ 2 + β ^ 2 : ℝ) : ℂ) = 1 :=
      smul_left_injective ℂ hP (by simpa only [one_smul] using hp)
    have hc' : ((γ ^ 2 : ℝ) : ℂ) = 1 :=
      smul_left_injective ℂ hC (by simpa only [one_smul] using hc)
    constructor
    · exact_mod_cast hp'
    · exact_mod_cast hc'
  · rintro ⟨ha, hg⟩
    exact sectorReturn_unitary Q P h α β γ ha hg

/-- Every power reduces to the same three polynomial coefficients. -/
-- Review role: BRIDGE | PolynomialReturnAudit.powers_reduce
theorem powers_reduce (Q : Matrix n n ℂ) (hcube : Q ^ 3 = -Q) (k : ℕ) :
    ∃ a b c : ℝ, Q ^ k = polynomialReturn Q a b c := by
  have h3 : Q * Q * Q = -Q := by
    simpa only [pow_succ, pow_zero, one_mul] using hcube
  induction k with
  | zero => exact ⟨1, 0, 0, by simp [polynomialReturn]⟩
  | succ k ih =>
      obtain ⟨a, b, c, hk⟩ := ih
      refine ⟨0, a - c, b, ?_⟩
      rw [pow_succ, hk]
      simp only [polynomialReturn, add_mul, smul_mul_assoc, one_mul, h3]
      push_cast
      module

/-- The first-order Taylor return on the full carrier. -/
-- Review role: SUPPORT | PolynomialReturnAudit.linearTaylor
def linearTaylor (Q : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ := polynomialReturn Q 1 t 0

/-- The second-order Taylor return on the full carrier. -/
-- Review role: SUPPORT | PolynomialReturnAudit.quadraticTaylor
def quadraticTaylor (Q : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  polynomialReturn Q 1 t (t ^ 2 / 2)

/-- The first-order truncation leaves the positive quadratic Gram defect. -/
-- Review role: BRIDGE | PolynomialReturnAudit.linearTaylor_gram
theorem linearTaylor_gram (Q P : Matrix n n ℂ) (h : RotationBlock Q P) (t : ℝ) :
    (linearTaylor Q t).conjTranspose * linearTaylor Q t =
      1 + ((t ^ 2 : ℝ) : ℂ) • P := by
  have he : linearTaylor Q t = BackwardReturnSelection.twoTerm Q 1 t := by
    simp [linearTaylor, polynomialReturn, BackwardReturnSelection.twoTerm]
  rw [he, BackwardReturnSelection.gram_identity Q h.skew, h.square]
  simp

/-- A nonzero Taylor step fails exact Gram return whenever the active block is nonzero. -/
-- Review role: BRIDGE | PolynomialReturnAudit.linearTaylor_not_unitary
theorem linearTaylor_not_unitary (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (hP : P ≠ 0) (t : ℝ) (ht : t ≠ 0) :
    (linearTaylor Q t).conjTranspose * linearTaylor Q t ≠ 1 := by
  intro hR
  rw [linearTaylor_gram Q P h] at hR
  have hz : ((t ^ 2 : ℝ) : ℂ) • P = 0 := add_eq_left.mp hR
  have hcoef : ((t ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 ht
  exact hP ((smul_eq_zero.mp hz).resolve_left hcoef)

/-- The second-order truncation cancels the quadratic defect but leaves a quartic one. -/
-- Review role: BRIDGE | PolynomialReturnAudit.quadraticTaylor_gram
theorem quadraticTaylor_gram (Q P : Matrix n n ℂ) (h : RotationBlock Q P) (t : ℝ) :
    (quadraticTaylor Q t).conjTranspose * quadraticTaylor Q t =
      1 + ((t ^ 4 / 4 : ℝ) : ℂ) • P := by
  have he : quadraticTaylor Q t = sectorReturn Q P (1 - t ^ 2 / 2) t 1 := by
    rw [sectorReturn_eq_polynomial Q P h]
    unfold quadraticTaylor
    congr 1
    ring
  rw [he, sectorReturn_gram Q P h]
  push_cast
  module

/-- Second-order Taylor still fails exact return at every nonzero real step. -/
-- Review role: BRIDGE | PolynomialReturnAudit.quadraticTaylor_not_unitary
theorem quadraticTaylor_not_unitary (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (hP : P ≠ 0) (t : ℝ) (ht : t ≠ 0) :
    (quadraticTaylor Q t).conjTranspose * quadraticTaylor Q t ≠ 1 := by
  intro hR
  rw [quadraticTaylor_gram Q P h] at hR
  have hz : ((t ^ 4 / 4 : ℝ) : ℂ) • P = 0 := add_eq_left.mp hR
  have hcoef : ((t ^ 4 / 4 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero (pow_ne_zero 4 ht) (by norm_num : (4 : ℝ) ≠ 0)
  exact hP ((smul_eq_zero.mp hz).resolve_left hcoef)

/-- The derived Gram conditions preserve the same explicit compact or
noncompact kernel, in every degree. This does not identify a DRK proposal. -/
-- Review role: BRIDGE | PolynomialReturnAudit.kernel_return_of_coefficients
theorem kernel_return_of_coefficients (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (α β γ : ℝ) (hcircle : α ^ 2 + β ^ 2 = 1) (hcomplement : γ ^ 2 = 1)
    (compact : Bool) (p : ℕ) (z w : n → ℂ) :
    KernelJetCarrier.kernel compact p ((sectorReturn Q P α β γ).mulVec z)
      ((sectorReturn Q P α β γ).mulVec w) = KernelJetCarrier.kernel compact p z w :=
  KernelSectionTransport.kernel_unitary_invariant compact p _
    (sectorReturn_unitary Q P h α β γ hcircle hcomplement) z w

end Drk.FPL.PolynomialReturnAudit
