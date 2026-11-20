import Drk.Papers.NoFreeParameters.QuaternionicHardyEndpoint
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
The full quaternion-valued mixed directional jet of the same literal endpoint
kernel used in `QuaternionicHardyEndpoint`. Both derivatives are ordinary
real-parameter derivatives of that explicit rational expression. No integral,
jet norm, positive realization, or limit differentiation is assumed.

This calculation identifies the metric and imaginary response of this specified
formula. It does not identify an arbitrary quaternionic reproductive candidate.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicHardyMixedJet

open Quaternion
open QuaternionicHardyEndpoint (kernel)

/-- The two multiplication orders are retained: their real parts agree, but
these quaternion-valued products need not agree. -/
-- Review role: SUPPORT | QuaternionicHardyMixedJet.mixedForm
def mixedForm (u v : ℍ) : ℍ :=
  ((4 * (star v * u).re : ℝ) : ℍ) - star u * v

-- Review role: SUPPORT | QuaternionicHardyMixedJet.directionalDenominator
def directionalDenominator (u v : ℍ) (t : ℝ) : ℝ :=
  1 - 2 * t * (star v * u).re + t ^ 2 * normSq u * normSq v

private theorem scalar_sub_normSq (c : ℝ) (q : ℍ) :
    normSq ((c : ℍ) - q) = c ^ 2 - 2 * c * q.re + normSq q := by
  simp [normSq_def']
  ring

/-- Exact second-label restriction of the literal kernel, before taking a jet. -/
-- Review role: BRIDGE | QuaternionicHardyMixedJet.directional_formula
theorem directional_formula (u v : ℍ) (t : ℝ) :
    kernel u (t • v) =
      (directionalDenominator u v t ^ 2)⁻¹ • (1 - t • (star u * v)) := by
  have hden : normSq (1 - star (t • v) * u) =
      directionalDenominator u v t := by
    rw [Quaternion.star_smul, smul_mul_assoc]
    change normSq (((1 : ℝ) : ℍ) - t • (star v * u)) = _
    rw [scalar_sub_normSq]
    simp only [normSq_smul, map_mul, normSq_star, Quaternion.re_smul, smul_eq_mul]
    dsimp [directionalDenominator]
    ring
  rw [QuaternionicHardyEndpoint.kernel, hden]
  simp [Quaternion.star_smul]

/-- The first variation is calculated for arbitrary quaternionic directions,
not just for the four selected unit axes. -/
-- Review role: MAIN | QuaternionicHardyMixedJet.first_directional_derivative
theorem first_directional_derivative (u v : ℍ) :
    HasDerivAt (fun t : ℝ => kernel u (t • v)) (mixedForm u v) 0 := by
  have hden : HasDerivAt (directionalDenominator u v)
      (-2 * (star v * u).re) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul
      (2 * (star v * u).re)).const_sub 1).add
      ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (normSq u)).mul_const (normSq v))
    convert h using 1
    · funext t
      dsimp [directionalDenominator]
      ring
    · norm_num
  have hscalar := (hden.pow 2).inv (by norm_num [directionalDenominator])
  have hnum := ((hasDerivAt_id (0 : ℝ)).smul_const (star u * v)).const_sub 1
  have h := hscalar.smul hnum
  convert h using 1
  · funext t
    exact directional_formula u v t
  · ext <;> simp [directionalDenominator, mixedForm]
    ring

-- Review role: BRIDGE | QuaternionicHardyMixedJet.first_directional_deriv
theorem first_directional_deriv (u v : ℍ) :
    deriv (fun t : ℝ => kernel u (t • v)) 0 = mixedForm u v :=
  (first_directional_derivative u v).deriv

/-- This arbitrary-direction derivative recovers the same finite-axis response
whose section differences were calculated in the endpoint module. -/
-- Review role: BRIDGE | QuaternionicHardyMixedJet.mixed_axis
theorem mixed_axis (q : ℍ) (a : Fin 4) :
    mixedForm q (QuaternionicHardyEndpoint.axis a) =
      QuaternionicHardyEndpoint.firstSection a q := by
  fin_cases a <;> ext <;>
    simp [mixedForm, QuaternionicHardyEndpoint.firstSection,
      QuaternionicHardyEndpoint.axis, QuaternionicHardyEndpoint.coordinate,
      QuaternionicGeneratorContraction.basisVector,
      QuaternionicGeneratorContraction.iUnit, QuaternionicGeneratorContraction.jUnit,
      QuaternionicGeneratorContraction.kUnit]

private theorem mixedForm_smul_left (u v : ℍ) (s : ℝ) :
    mixedForm (s • u) v = s • mixedForm u v := by
  simp only [mixedForm, mul_smul_comm, Quaternion.star_smul, smul_mul_assoc,
    Quaternion.re_smul, smul_eq_mul, smul_sub, Quaternion.smul_coe]
  congr 1
  ring

/-- The actual iterated derivative of the kernel at the origin. -/
-- Review role: MAIN | QuaternionicHardyMixedJet.mixed_jet
theorem mixed_jet (u v : ℍ) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => kernel (s • u) (t • v)) 0)
      (mixedForm u v) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).smul_const (mixedForm u v)
  convert h using 1
  · funext s
    rw [first_directional_deriv, mixedForm_smul_left]
    rfl
  · simp

-- Review role: BRIDGE | QuaternionicHardyMixedJet.mixed_deriv
theorem mixed_deriv (u v : ℍ) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => kernel (s • u) (t • v)) 0) 0 =
      mixedForm u v :=
  (mixed_jet u v).deriv

/-- The same full quaternion-valued jet has scalar diagonal coefficient three. -/
-- Review role: MAIN | QuaternionicHardyMixedJet.mixed_diagonal
theorem mixed_diagonal (u : ℍ) :
    mixedForm u u = ((3 * normSq u : ℝ) : ℍ) := by
  simp only [mixedForm, star_mul_self, Quaternion.re_coe]
  norm_cast
  ring

-- Review role: BRIDGE | QuaternionicHardyMixedJet.mixed_hermitian
theorem mixed_hermitian (u v : ℍ) :
    star (mixedForm u v) = mixedForm v u := by
  ext <;> simp [mixedForm]
  ring

/-- Symmetric part: three times the real quaternionic pairing. -/
-- Review role: MAIN | QuaternionicHardyMixedJet.mixed_symmetric
theorem mixed_symmetric (u v : ℍ) :
    mixedForm u v + mixedForm v u = ((6 * (star v * u).re : ℝ) : ℍ) := by
  ext <;> simp [mixedForm] <;> ring

/-- Antisymmetric part: the full imaginary quaternionic response remains. -/
-- Review role: MAIN | QuaternionicHardyMixedJet.mixed_antisymmetric
theorem mixed_antisymmetric (u v : ℍ) :
    mixedForm u v - mixedForm v u = star v * u - star u * v := by
  ext <;> simp [mixedForm] <;> ring

end Drk.FPL.QuaternionicHardyMixedJet
