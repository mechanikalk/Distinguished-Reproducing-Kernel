import NativeCompactSectionPairing

/-! Positive definiteness of the kernel-derived inverse-weight pairing. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCompactSectionPositive
open NativeCompactSectionCore NativeCompactSectionPairing
open NativeGaussianRational (Scalar ofRat norm)
open NativeGaussianScalarAlgebra (star)

def rationalWeights : Fin 10 → Rat := vec10 1 3 3 1 3 6 3 3 3 1

theorem weights_real : ∀ i, weights i = ofRat (rationalWeights i) := by decide
theorem rationalWeights_nonzero : ∀ i, rationalWeights i ≠ 0 := by decide

theorem weights_inverse_real (i : Fin 10) : (weights i)⁻¹ = ofRat ((rationalWeights i)⁻¹) := by
  symm
  apply NativeGaussianRational.inverse_unique
  change weights i * ofRat ((rationalWeights i)⁻¹) = 1
  rw [weights_real, ← NativeGaussianRational.ofRat_mul,
    Rat.mul_inv_cancel _ (rationalWeights_nonzero i)]
  rfl

def ratSum10 (v : Fin 10 → Rat) : Rat :=
  v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9

def energy (c : Vector) : Rat := ratSum10 (fun i => norm (c i) * (rationalWeights i)⁻¹)

theorem sum10_ofRat (v : Fin 10 → Rat) : sum10 (fun i => ofRat (v i)) = ofRat (ratSum10 v) := by
  simp only [sum10, ratSum10, NativeGaussianRational.ofRat_add]

theorem diagonal_term (c : Vector) (i : Fin 10) :
    star (c i) * c i / weights i = ofRat (norm (c i) * (rationalWeights i)⁻¹) := by
  have hs : star (c i) * c i = ofRat (norm (c i)) := NativeGaussianRational.star_mul_self (c i)
  change (star (c i) * c i) * (weights i)⁻¹ = _
  rw [hs, weights_inverse_real, ← NativeGaussianRational.ofRat_mul]

theorem diagonal_energy (c : Vector) : pairing c c = ofRat (energy c) := by
  unfold pairing energy
  rw [show (fun i => star (c i) * c i / weights i) =
    (fun i => ofRat (norm (c i) * (rationalWeights i)⁻¹)) from funext (diagonal_term c)]
  exact sum10_ofRat _

theorem energy_nonnegative (c : Vector) : 0 ≤ energy c := by
  have h0 := NativeGaussianRational.norm_nonneg (c 0)
  have h1 := NativeGaussianRational.norm_nonneg (c 1)
  have h2 := NativeGaussianRational.norm_nonneg (c 2)
  have h3 := NativeGaussianRational.norm_nonneg (c 3)
  have h4 := NativeGaussianRational.norm_nonneg (c 4)
  have h5 := NativeGaussianRational.norm_nonneg (c 5)
  have h6 := NativeGaussianRational.norm_nonneg (c 6)
  have h7 := NativeGaussianRational.norm_nonneg (c 7)
  have h8 := NativeGaussianRational.norm_nonneg (c 8)
  have h9 := NativeGaussianRational.norm_nonneg (c 9)
  simp only [energy, ratSum10, rationalWeights, vec10]
  grind

theorem energy_zero (c : Vector) (h : energy c = 0) : c = vectorZero := by
  have h0 := NativeGaussianRational.norm_nonneg (c 0)
  have h1 := NativeGaussianRational.norm_nonneg (c 1)
  have h2 := NativeGaussianRational.norm_nonneg (c 2)
  have h3 := NativeGaussianRational.norm_nonneg (c 3)
  have h4 := NativeGaussianRational.norm_nonneg (c 4)
  have h5 := NativeGaussianRational.norm_nonneg (c 5)
  have h6 := NativeGaussianRational.norm_nonneg (c 6)
  have h7 := NativeGaussianRational.norm_nonneg (c 7)
  have h8 := NativeGaussianRational.norm_nonneg (c 8)
  have h9 := NativeGaussianRational.norm_nonneg (c 9)
  simp only [energy, ratSum10, rationalWeights, vec10] at h
  have hz : norm (c 0) = 0 ∧ norm (c 1) = 0 ∧ norm (c 2) = 0 ∧ norm (c 3) = 0 ∧
      norm (c 4) = 0 ∧ norm (c 5) = 0 ∧ norm (c 6) = 0 ∧ norm (c 7) = 0 ∧
      norm (c 8) = 0 ∧ norm (c 9) = 0 := by grind
  funext i
  apply (NativeGaussianRational.norm_eq_zero_iff (c i)).mp
  have cases10 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
    have hi := i.isLt
    omega
  rcases cases10 with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;> subst i <;> grind

theorem pairing_positive_definite (c : Vector) (h : pairing c c = 0) : c = vectorZero := by
  apply energy_zero c
  rw [diagonal_energy] at h
  exact congrArg Scalar.re h

theorem pairing_nondegenerate (c : Vector) (h : ∀ d, pairing c d = 0) : c = vectorZero :=
  pairing_positive_definite c (h c)

end Concise.NativeCompactSectionPositive
