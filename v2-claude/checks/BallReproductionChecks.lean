import Drk.Papers.NoFreeParameters

/-! C4 on the ball: the integral reproduction of the kernel `(1 − ⟪w,z⟫)⁻³`
on `B² ⊂ ℂ²`, assembled from the disc moments (polar coordinates), the
radial Beta integral, Fubini on `ℂ × ℂ`, the binomial pairing moments, and
two dominated exchanges of series and integral. -/

noncomputable section
open MeasureTheory Set Real
open Drk.FPL.BallReproduction

example : (∫ θ in Ioo (-π) π, Complex.exp (((0 : ℤ) : ℂ) * θ * Complex.I)) = 2 * π := by
  rw [angular_integral]; simp
example : (∫ θ in Ioo (-π) π, Complex.exp (((3 : ℤ) : ℂ) * θ * Complex.I)) = 0 := by
  rw [angular_integral]; simp
example : (∫ ζ : ℂ, discWeight 1 ‖ζ‖ * (ζ ^ 2 * (starRingEnd ℂ ζ) ^ 2)) = ((π / 3 : ℝ) : ℂ) := by
  rw [disc_moment one_pos]; simp; norm_num
example : (∫ u in (0 : ℝ)..1, u ^ 1 * (1 - u) ^ 1) = 1 / 6 := by
  rw [beta_nat]; simp [Nat.factorial]
example : (∫ ζ in ball, ζ.1 ^ 1 * (starRingEnd ℂ ζ.1) ^ 1 * (ζ.2 ^ 0 * (starRingEnd ℂ ζ.2) ^ 0)) =
    ((π ^ 2 / 6 : ℝ) : ℂ) := by
  rw [ball_moment]; simp [Nat.factorial]
example : (∫ ζ in ball, ζ.1 ^ 1 * (starRingEnd ℂ ζ.1) ^ 0 * (ζ.2 ^ 0 * (starRingEnd ℂ ζ.2) ^ 1)) =
    0 := by
  rw [ball_moment]; simp
example (z w : ℂ × ℂ) : (∫ ζ in ball, pair z ζ ^ 1 * pair ζ w ^ 2) = 0 := by
  rw [pair_moment]; simp
example (z w : ℂ × ℂ) (hz : z ∈ ball) (hw : w ∈ ball) :
    (∫ ζ in ball, kernel z ζ * kernel ζ w) = ((π ^ 2 / 2 : ℝ) : ℂ) * kernel z w :=
  reproduction hz hw

#print axioms angular_integral
#print axioms integral_radial_monomial
#print axioms disc_moment
#print axioms beta_nat
#print axioms radial_beta
#print axioms ball_moment
#print axioms norm_pair_le
#print axioms pair_moment
#print axioms kernel_hasSum
#print axioms norm_kernel_le
#print axioms integral_pair_pow_kernel
#print axioms coeff_identity
#print axioms reproduction
