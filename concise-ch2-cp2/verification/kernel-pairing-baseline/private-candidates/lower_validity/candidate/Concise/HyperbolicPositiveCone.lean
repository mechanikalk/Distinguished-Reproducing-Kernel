import Concise.QuadranceSpread
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic

/-!
Scratch prerequisite for the noncompact metric readout, CDI 300–310.
The domain is the positive cone of the actual form diag(1,-1,-1).
No metric structure, distance law, or triangle inequality is assumed.
The ambient complex field, Euclidean Cauchy–Schwarz and Lean foundations
remain external to the finite certificate core.
-/
noncomputable section
namespace Concise.HyperbolicPositiveCone
open HermitianCycles QuadranceSpread
open scoped InnerProductSpace

def tailFeature (x : Homogeneous) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![x 1, x 2]

def tailPair (x y : Homogeneous) : ℂ :=
  x 1 * star (y 1) + x 2 * star (y 2)

def tailEnergy (x : Homogeneous) : ℝ :=
  Complex.normSq (x 1) + Complex.normSq (x 2)

def energy (x : Homogeneous) : ℝ := Complex.normSq (x 0) - tailEnergy x

def Positive (x : Homogeneous) : Prop := 0 < energy x

theorem tailPair_eq_inner (x y : Homogeneous) :
    tailPair x y = inner ℂ (tailFeature y) (tailFeature x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [tailPair, tailFeature, dotProduct, Fin.sum_univ_two]

theorem tailEnergy_eq_norm_sq (x : Homogeneous) :
    tailEnergy x = ‖tailFeature x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [tailEnergy, tailFeature, Fin.sum_univ_two, Complex.normSq_eq_norm_sq]

theorem tailEnergy_nonneg (x : Homogeneous) : 0 ≤ tailEnergy x :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem diagonal_eq_energy (x : Homogeneous) :
    signedHermitian false x x = (energy x : ℂ) := by
  simp [signedHermitian, energy, tailEnergy, ← Complex.mul_conj]
  ring

theorem positive_iff (x : Homogeneous) :
    Positive x ↔ 0 < (signedHermitian false x x).re := by
  rw [diagonal_eq_energy]
  rfl

theorem positive_time_ne_zero (x : Homogeneous) (hx : Positive x) : x 0 ≠ 0 := by
  apply Complex.normSq_pos.mp
  have hn := tailEnergy_nonneg x
  change 0 < Complex.normSq (x 0) - tailEnergy x at hx
  linarith

theorem positive_diagonal_ne_zero (x : Homogeneous) (hx : Positive x) :
    signedHermitian false x x ≠ 0 := by
  rw [diagonal_eq_energy]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)

theorem tail_cauchy (x y : Homogeneous) :
    Complex.normSq (tailPair x y) ≤ tailEnergy x * tailEnergy y := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (tailFeature y) (tailFeature x)
  rw [← tailPair_eq_inner] at h
  rw [Complex.normSq_eq_norm_sq, tailEnergy_eq_norm_sq, tailEnergy_eq_norm_sq]
  nlinarith [norm_nonneg (tailPair x y)]

theorem orthogonal_time_bound (v y : Homogeneous)
    (hvy : signedHermitian false v y = 0) :
    Complex.normSq (v 0) * Complex.normSq (y 0) ≤ tailEnergy v * tailEnergy y := by
  have he : v 0 * star (y 0) = tailPair v y := by
    change v 0 * star (y 0) + (-1 : ℂ) * tailPair v y = 0 at hvy
    linear_combination hvy
  have hn := congrArg Complex.normSq he
  simp only [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj] at hn
  rw [hn]
  exact tail_cauchy v y

/-- The orthogonal complement of a positive vector has no positive directions. -/
theorem orthogonal_energy_nonpos (v y : Homogeneous) (hy : Positive y)
    (hvy : signedHermitian false v y = 0) : energy v ≤ 0 := by
  have hb := orthogonal_time_bound v y hvy
  have hvn := tailEnergy_nonneg v
  have hyn := tailEnergy_nonneg y
  have ht : 0 < Complex.normSq (y 0) :=
    Complex.normSq_pos.mpr (positive_time_ne_zero y hy)
  change 0 < Complex.normSq (y 0) - tailEnergy y at hy
  unfold energy
  nlinarith

/-- The only null vector in that orthogonal complement is the zero vector. -/
theorem orthogonal_energy_eq_zero (v y : Homogeneous) (hy : Positive y)
    (hvy : signedHermitian false v y = 0) (hv : energy v = 0) : v = 0 := by
  have hb := orthogonal_time_bound v y hvy
  have hvn := tailEnergy_nonneg v
  change 0 < Complex.normSq (y 0) - tailEnergy y at hy
  have hz : tailEnergy v = 0 := by
    unfold energy at hv
    have ht : Complex.normSq (v 0) = tailEnergy v := sub_eq_zero.mp hv
    rw [ht] at hb
    have hd : 0 ≤ tailEnergy v * (Complex.normSq (y 0) - tailEnergy y) := mul_nonneg hvn hy.le
    have hzprod : tailEnergy v * (Complex.normSq (y 0) - tailEnergy y) = 0 := by nlinarith
    exact (mul_eq_zero.mp hzprod).resolve_right (ne_of_gt hy)
  have h0 : v 0 = 0 := Complex.normSq_eq_zero.mp (by simpa [energy, hz] using hv)
  have h1 : v 1 = 0 := Complex.normSq_eq_zero.mp (by
    have hn := Complex.normSq_nonneg (v 2)
    have hm := Complex.normSq_nonneg (v 1)
    unfold tailEnergy at hz
    linarith)
  have h2 : v 2 = 0 := Complex.normSq_eq_zero.mp (by
    simpa [tailEnergy, h1] using hz)
  ext i
  fin_cases i <;> simp_all

theorem orthogonal_energy_neg (v y : Homogeneous) (hy : Positive y)
    (hvy : signedHermitian false v y = 0) (hv : v ≠ 0) : energy v < 0 := by
  exact lt_of_le_of_ne (orthogonal_energy_nonpos v y hy hvy)
    (fun h => hv (orthogonal_energy_eq_zero v y hy hvy h))

/-- The real diagonal of the literal signed projection. -/
theorem projected_energy (x y : Homogeneous) (hy : Positive y) :
    energy (projected false x y) =
      energy x - Complex.normSq (signedHermitian false x y) / energy y := by
  have h := projected_norm false x y (positive_diagonal_ne_zero y hy)
  rw [diagonal_eq_energy, diagonal_eq_energy, diagonal_eq_energy] at h
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_sub, Complex.ofReal_div] using h)

/-- Reverse Cauchy–Schwarz for the actual source form; only the second vector
must be positive in this algebraic inequality. -/
theorem reverse_cauchy (x y : Homogeneous) (hy : Positive y) :
    energy x * energy y ≤ Complex.normSq (signedHermitian false x y) := by
  have hn := orthogonal_energy_nonpos (projected false x y) y hy
    (projection_incident false x y (positive_diagonal_ne_zero y hy))
  rw [projected_energy x y hy] at hn
  exact (le_div_iff₀ hy).mp (by linarith)

/-- Equality forces the explicit projection residual to vanish. -/
theorem reverse_cauchy_eq_iff_projected_zero (x y : Homogeneous) (hy : Positive y) :
    Complex.normSq (signedHermitian false x y) = energy x * energy y ↔
      projected false x y = 0 := by
  constructor
  · intro h
    apply orthogonal_energy_eq_zero (projected false x y) y hy
      (projection_incident false x y (positive_diagonal_ne_zero y hy))
    rw [projected_energy x y hy, h, mul_div_cancel_right₀ _ (ne_of_gt hy), sub_self]
  · intro h
    have he := projected_energy x y hy
    rw [h] at he
    have hz : energy (0 : Homogeneous) = 0 := by simp [energy, tailEnergy]
    rw [hz] at he
    exact (div_eq_iff (ne_of_gt hy)).mp (by linarith)

/-- The same equality case identifies the actual scalar multiple, rather than
assuming projective separation. -/
theorem reverse_cauchy_eq_iff_proportional (x y : Homogeneous) (hy : Positive y) :
    Complex.normSq (signedHermitian false x y) = energy x * energy y ↔
      x = (signedHermitian false x y / signedHermitian false y y) • y := by
  rw [reverse_cauchy_eq_iff_projected_zero x y hy]
  exact sub_eq_zero

/-- The actual affine lift is positive exactly on the source CH² ball. -/
theorem positive_affineLift_iff (z : Affine) :
    Positive (affineLift z) ↔ Complex.normSq (z 0) + Complex.normSq (z 1) < 1 := by
  change 0 < Complex.normSq 1 - (Complex.normSq (z 0) + Complex.normSq (z 1)) ↔ _
  rw [Complex.normSq_one]
  exact sub_pos

def realPair (x y : Homogeneous) : ℝ :=
  Complex.normSq (signedHermitian false x y) / (energy x * energy y)

theorem pairEta_eq_realPair (x y : Homogeneous) :
    GramTriangle.pairEta false x y = (realPair x y : ℂ) := by
  simp only [GramTriangle.pairEta, diagonal_eq_energy, realPair,
    Complex.ofReal_div, Complex.ofReal_mul]

/-- This establishes the required arcosh domain, not a metric triangle law. -/
theorem realPair_ge_one (x y : Homogeneous) (hx : Positive x) (hy : Positive y) :
    1 ≤ realPair x y := by
  exact (le_div_iff₀ (mul_pos hx hy)).mpr (by simpa using reverse_cauchy x y hy)

theorem realPair_eq_one_iff_proportional (x y : Homogeneous)
    (hx : Positive x) (hy : Positive y) :
    realPair x y = 1 ↔
      x = (signedHermitian false x y / signedHermitian false y y) • y := by
  rw [realPair, div_eq_one_iff_eq (ne_of_gt (mul_pos hx hy))]
  exact reverse_cauchy_eq_iff_proportional x y hy

end Concise.HyperbolicPositiveCone
