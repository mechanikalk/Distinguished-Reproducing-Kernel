import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp

/-! The algebra exponential formula used by the actual return Hamiltonian.
This copied slice retains the original normalized-generator proof; independent
response, C7, and recursive-exhaustion constructions are outside this package. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ConjunctiveReturn

local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Normalize the generator, without changing the kernel or its measure. -/
-- Review role: SUPPORT | ConjunctiveReturn.normalized
def normalized (Q : A) (w : ℝ) : A := w⁻¹ • Q

-- Review role: SUPPORT | ConjunctiveReturn.normalized_mul
theorem normalized_mul (Q : A) {w : ℝ} (hw : 0 < w)
    (hquad : Q * Q = (-(w ^ 2)) • (1 : A)) :
    normalized Q w * normalized Q w = -1 := by
  simp only [normalized, smul_mul_smul_comm, hquad, smul_smul]
  have hc : w⁻¹ * w⁻¹ * -(w ^ 2) = -1 := by field_simp
  rw [hc, neg_one_smul]

/-- The complex scalar algebra is constructed inside the given operator algebra. -/
-- Review role: SUPPORT | ConjunctiveReturn.scalarMap
def scalarMap (Q : A) {w : ℝ} (hw : 0 < w)
    (hquad : Q * Q = (-(w ^ 2)) • (1 : A)) : ℂ →ₐ[ℝ] A :=
  Complex.liftAux (normalized Q w) (normalized_mul Q hw hquad)

-- Review role: SUPPORT | ConjunctiveReturn.scalarMap_generator
theorem scalarMap_generator (Q : A) {w : ℝ} (hw : 0 < w)
    (hquad : Q * Q = (-(w ^ 2)) • (1 : A)) :
    scalarMap Q hw hquad ((w : ℂ) * Complex.I) = Q := by
  change Complex.liftAux _ _ _ = Q
  rw [Complex.liftAux_apply]
  simp [normalized, smul_smul, hw.ne']

/-- The actual algebra exponential is the image of the complex exponential. -/
-- Review role: MAIN | ConjunctiveReturn.exponential_formula
theorem exponential_formula (Q : A) {w : ℝ} (hw : 0 < w)
    (hquad : Q * Q = (-(w ^ 2)) • (1 : A)) (t : ℝ) :
    NormedSpace.exp (t • Q) =
      Real.cos (t * w) • (1 : A) + Real.sin (t * w) • normalized Q w := by
  let f := scalarMap Q hw hquad
  have hm := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f
    f.toLinearMap.continuous_of_finiteDimensional
    (t • ((w : ℂ) * Complex.I)) (by simp [NormedSpace.expSeries_radius_eq_top])
  rw [map_smul, scalarMap_generator Q hw hquad] at hm
  rw [← hm, ← Complex.exp_eq_exp_ℂ]
  have ht : t • ((w : ℂ) * Complex.I) = ((t * w : ℝ) : ℂ) * Complex.I := by
    simp [Complex.real_smul, mul_assoc]
  rw [ht, Complex.exp_mul_I]
  change Complex.liftAux _ _ _ = _
  rw [Complex.liftAux_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_add, add_zero, sub_zero, mul_one,
    Algebra.algebraMap_eq_smul_one]

end Drk.FPL.ConjunctiveReturn
