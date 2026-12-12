import Drk.Papers.NoFreeParameters.QuaternionicCubicPositivity
import Drk.Papers.NoFreeParameters.KernelJetCarrier
import Mathlib.Analysis.Quaternion

/-!
Test the enlarged four-complex-dimensional value representation obtained by
the third symmetric power of the standard quaternion matrix. The compact
highest-coordinate coefficient is calculated from homogeneous cubic
substitution and is exactly the existing compact complex cubic under H=C².
The proposed noncompact partner instead substitutes the FULL quaternionic
inverse (1-q*star r)⁻¹ into that same representation.

Nine strictly interior probes and one fixed highest-coordinate value vector
give negative real Gram energy for this noncompact partner. Selecting one
fixed vector is a necessary positivity test for the whole operator-valued
kernel; no assertion says its line is invariant under the representation.
The compact test has energy zero with the identical labels and coefficients.
This rejects this particular enlarged-fiber dual formula, not every H/O
realization or every possible value representation of the full DRK datum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicSymmetricCubeDualAudit

open Quaternion QuaternionicGeneratorContraction
open scoped RealInnerProductSpace

/-- The standard faithful complex matrix convention for quaternion products. -/
-- Review role: SUPPORT | QuaternionicSymmetricCubeDualAudit.fundamental
def fundamental (q : ℍ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩;
    ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

-- Review role: BRIDGE | QuaternionicSymmetricCubeDualAudit.fundamental_mul
theorem fundamental_mul (q r : ℍ) : fundamental (q * r) = fundamental q * fundamental r := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [fundamental, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

-- Review role: BRIDGE | QuaternionicSymmetricCubeDualAudit.fundamental_star
theorem fundamental_star (q : ℍ) : fundamental (star q) = (fundamental q).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [fundamental, Matrix.conjTranspose_apply]

/-- Normalized homogeneous cubic coordinates. The first coordinate is the
unit highest pure tensor; the middle coordinates carry the sqrt(3) factors. -/
-- Review role: SUPPORT | QuaternionicSymmetricCubeDualAudit.cubicPolynomial
def cubicPolynomial (c : Fin 4 → ℂ) (z : Fin 2 → ℂ) : ℂ :=
  c 0 * z 0 ^ 3 + (Real.sqrt 3 : ℂ) * c 1 * z 0 ^ 2 * z 1 +
    (Real.sqrt 3 : ℂ) * c 2 * z 0 * z 1 ^ 2 + c 3 * z 1 ^ 3

/-- The actual homogeneous polynomial substitution underlying the symmetric
cube. Reading at e0 extracts the first coefficient of the transformed cubic. -/
-- Review role: SUPPORT | QuaternionicSymmetricCubeDualAudit.cubicAction
def cubicAction (A : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 4 → ℂ)
    (z : Fin 2 → ℂ) : ℂ := cubicPolynomial c (A.mulVec z)

-- Review role: SUPPORT | QuaternionicSymmetricCubeDualAudit.cubicCoefficient
def cubicCoefficient (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  cubicAction A ![1, 0, 0, 0] ![1, 0]

/-- The corner coefficient is derived from cubic substitution, rather than
postulated as a scalar kernel independently of the enlarged value action. -/
-- Review role: MAIN | QuaternionicSymmetricCubeDualAudit.cubic_coefficient
theorem cubic_coefficient (A : Matrix (Fin 2) (Fin 2) ℂ) :
    cubicCoefficient A = A 0 0 ^ 3 := by
  simp [cubicCoefficient, cubicAction, cubicPolynomial, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- The same representation is evaluated at the compact quaternionic pair
or the proposed noncompact inverse pair. -/
-- Review role: SUPPORT | QuaternionicSymmetricCubeDualAudit.readout
def readout (compact : Bool) (q r : ℍ) : ℂ :=
  cubicCoefficient (fundamental
    (if compact then 1 + q * star r else (1 - q * star r)⁻¹))

-- Review role: SUPPORT | QuaternionicSymmetricCubeDualAudit.complexCoordinates
def complexCoordinates (q : ℍ) : Fin 2 → ℂ :=
  ![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩]

/-- This compact corner is precisely the existing complex cubic. This
identity is not asserted for the quaternionic inverse in the other branch. -/
-- Review role: MAIN | QuaternionicSymmetricCubeDualAudit.compact_readout_eq_canonical
theorem compact_readout_eq_canonical (q r : ℍ) :
    readout true q r = KernelJetCarrier.kernel true 3 (complexCoordinates q)
      (complexCoordinates r) := by
  rw [readout, cubic_coefficient]
  simp only [↓reduceIte, fundamental, KernelJetCarrier.kernel]
  congr 1
  apply Complex.ext <;>
    simp [KernelJetCarrier.overlap, complexCoordinates, Fin.sum_univ_two] <;> ring

-- Review role: SUPPORT | QuaternionicSymmetricCubeDualAudit.probe
def probe : Fin 9 → ℍ :=
  ![0, ⟨1 / 2, 0, 0, 0⟩, ⟨-1 / 2, 0, 0, 0⟩,
    (1 / 2 : ℝ) • iUnit, (-1 / 2 : ℝ) • iUnit,
    (1 / 2 : ℝ) • jUnit, (-1 / 2 : ℝ) • jUnit,
    (1 / 2 : ℝ) • kUnit, (-1 / 2 : ℝ) • kUnit]

-- Review role: SUPPORT | QuaternionicSymmetricCubeDualAudit.coefficient
def coefficient : Fin 9 → ℝ := ![-8, 1, 1, 1, 1, 1, 1, 1, 1]

-- Review role: SUPPORT | QuaternionicSymmetricCubeDualAudit.energy
def energy (compact : Bool) : ℝ :=
  ∑ a, ∑ b, coefficient a * coefficient b * (readout compact (probe a) (probe b)).re

/-- Every label is strictly inside the noncompact unit ball. -/
-- Review role: BRIDGE | QuaternionicSymmetricCubeDualAudit.probes_inside
theorem probes_inside (a : Fin 9) : normSq (probe a) < 1 := by
  fin_cases a <;> norm_num [probe, iUnit, jUnit, kUnit, Quaternion.normSq_def']

/-- The same finite test is nonnegative on the compact polynomial action. -/
-- Review role: DIAGNOSTIC | QuaternionicSymmetricCubeDualAudit.compact_energy
theorem compact_energy : energy true = 0 := by
  simp only [energy, readout, cubic_coefficient]
  norm_num [fundamental, probe, coefficient, iUnit, jUnit, kUnit,
    Fin.sum_univ_succ, pow_succ]

set_option maxHeartbeats 1200000 in
/-- Exact rational negative energy of the full-inverse noncompact partner. -/
-- Review role: MAIN | QuaternionicSymmetricCubeDualAudit.noncompact_energy
theorem noncompact_energy : energy false = -(56778688 / 16581375 : ℝ) := by
  simp only [energy, readout, cubic_coefficient]
  norm_num [fundamental, probe, coefficient, iUnit, jUnit, kUnit,
    Fin.sum_univ_succ, Quaternion.inv_def, Quaternion.normSq_def', pow_succ]

/-- No Hilbert realization of the whole operator-valued kernel can have
these coefficients at one fixed value vector. Invariance of that vector's
line is neither assumed nor needed for this necessary Gram positivity test. -/
-- Review role: MAIN | QuaternionicSymmetricCubeDualAudit.no_noncompact_gram
theorem no_noncompact_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : Fin 9 → H)
    (hgram : ∀ a b, inner ℝ (v a) (v b) = (readout false (probe a) (probe b)).re) :
    False := by
  have hpos := real_inner_self_nonneg (x := ∑ a, coefficient a • v a)
  rw [sum_inner] at hpos
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hgram,
    ← mul_assoc] at hpos
  change 0 ≤ energy false at hpos
  rw [noncompact_energy] at hpos
  norm_num at hpos

end Drk.FPL.QuaternionicSymmetricCubeDualAudit
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
