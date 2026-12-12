import Drk.Papers.NoFreeParameters.QuaternionicSymmetricCubeDualAudit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
The phase of the SAME normalized homogeneous cubic substitution already used
by `QuaternionicSymmetricCubeDualAudit`. Its full value space is C⁴ (real
dimension eight). The actual unit quaternion circle has derivative weights
3,1,-1,-3 on that space; the square of this derivative is not scalar. The
actual quarter-circle element nevertheless squares to -I and has determinant
one. Thus a finite return identity cannot identify the continuous value-phase
generator by itself.

These are calculations of an input phase representation, not an identification
with the intrinsic reproductive tangent generator or a full DRK candidate.
The real radial derivative is separately calculated from the same cubic action.
No value-rank selection, whole-kernel realization, or universal dual formula
is inferred here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicCubicValuePhase

open Quaternion QuaternionicSymmetricCubeDualAudit QuaternionicGeneratorContraction

-- Review role: SUPPORT | QuaternionicCubicValuePhase.phase
def phase (t : ℝ) : ℍ := ⟨Real.cos t, Real.sin t, 0, 0⟩

-- Review role: SUPPORT | QuaternionicCubicValuePhase.phaseMatrix
def phaseMatrix (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a : ℂ := (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I
  let b : ℂ := (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I
  Matrix.diagonal ![a ^ 3, a ^ 2 * b, a * b ^ 2, b ^ 3]

-- Review role: SUPPORT | QuaternionicCubicValuePhase.phaseGenerator
def phaseGenerator : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![3 * Complex.I, Complex.I, -Complex.I, -3 * Complex.I]

-- Review role: SUPPORT | QuaternionicCubicValuePhase.quarterMatrix
def quarterMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![-Complex.I, Complex.I, -Complex.I, Complex.I]

private theorem diagonal_action (a b : ℂ) (c : Fin 4 → ℂ) (z : Fin 2 → ℂ) :
    cubicAction (Matrix.diagonal ![a, b]) c z =
      cubicPolynomial (Matrix.diagonal ![a ^ 3, a ^ 2 * b, a * b ^ 2, b ^ 3] |>.mulVec c) z := by
  simp [cubicAction, cubicPolynomial, Matrix.mulVec_diagonal]
  ring

private theorem fundamental_phase (t : ℝ) :
    fundamental (phase t) = Matrix.diagonal
      ![(Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I,
        (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I] := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [fundamental, phase, Matrix.diagonal, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- All four coefficient weights are obtained from the actual polynomial
substitution, without selecting only its highest coordinate. -/
-- Review role: MAIN | QuaternionicCubicValuePhase.phase_action
theorem phase_action (t : ℝ) (c : Fin 4 → ℂ) (z : Fin 2 → ℂ) :
    cubicAction (fundamental (phase t)) c z =
      cubicPolynomial ((phaseMatrix t).mulVec c) z := by
  rw [fundamental_phase]
  exact diagonal_action _ _ _ _

private theorem diagonal_derivative {a b : ℝ → ℂ} {da db : ℂ}
    (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (ha0 : a 0 = 1) (hb0 : b 0 = 1) (c : Fin 4 → ℂ) (z : Fin 2 → ℂ) :
    HasDerivAt (fun t => cubicAction (Matrix.diagonal ![a t, b t]) c z)
      (cubicPolynomial
        ![(3 * da) * c 0, (2 * da + db) * c 1,
          (da + 2 * db) * c 2, (3 * db) * c 3] z) 0 := by
  have h := ((((ha.pow 3).mul_const (c 0 * z 0 ^ 3)).add
      (((ha.pow 2).mul hb).mul_const
        ((Real.sqrt 3 : ℂ) * c 1 * z 0 ^ 2 * z 1))).add
      ((ha.mul (hb.pow 2)).mul_const
        ((Real.sqrt 3 : ℂ) * c 2 * z 0 * z 1 ^ 2))).add
      ((hb.pow 3).mul_const (c 3 * z 1 ^ 3))
  convert h using 1
  · funext t
    simp [cubicAction, cubicPolynomial, Matrix.mulVec_diagonal]
    ring
  · simp [ha0, hb0, cubicPolynomial]
    ring

/-- The derivative is along the actual unit quaternion circle. -/
-- Review role: MAIN | QuaternionicCubicValuePhase.phase_derivative
theorem phase_derivative (c : Fin 4 → ℂ) (z : Fin 2 → ℂ) :
    HasDerivAt (fun t : ℝ => cubicAction (fundamental (phase t)) c z)
      (cubicPolynomial (phaseGenerator.mulVec c) z) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  have hs : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  have ha := hc.add (hs.mul_const Complex.I)
  have hb := hc.sub (hs.mul_const Complex.I)
  have h := diagonal_derivative ha hb (by simp) (by simp) c z
  convert h using 1
  · funext t
    rw [fundamental_phase]
    rfl
  · simp [phaseGenerator, Matrix.mulVec_diagonal, cubicPolynomial]
    ring

/-- The real radial coefficient is three on every value coordinate of the
same action; this is separate from its nonuniform phase weights. -/
-- Review role: BRIDGE | QuaternionicCubicValuePhase.radial_derivative
theorem radial_derivative (c : Fin 4 → ℂ) (z : Fin 2 → ℂ) :
    HasDerivAt (fun t : ℝ => cubicAction (fundamental ((1 + t : ℝ) : ℍ)) c z)
      (3 * cubicPolynomial c z) 0 := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt
  have h := diagonal_derivative (ht.const_add 1) (ht.const_add 1)
    (by simp) (by simp) c z
  convert h using 1
  · funext t
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      simp [fundamental, Matrix.diagonal]
  · simp [cubicPolynomial]
    ring

/-- Skew adjointness and trace balance hold on the full value carrier. -/
-- Review role: BRIDGE | QuaternionicCubicValuePhase.generator_skew_trace
theorem generator_skew_trace :
    phaseGenerator.conjTranspose = -phaseGenerator ∧ phaseGenerator.trace = 0 := by
  constructor
  · ext a b
    fin_cases a <;> fin_cases b <;> norm_num [phaseGenerator, Matrix.conjTranspose_apply]
  · norm_num [phaseGenerator, Matrix.trace, Fin.sum_univ_succ]

/-- The two different frequencies remain visible in the generator square. -/
-- Review role: MAIN | QuaternionicCubicValuePhase.generator_square
theorem generator_square :
    phaseGenerator * phaseGenerator = Matrix.diagonal ![-9, -1, -1, -9] := by
  rw [phaseGenerator, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  fin_cases a <;> apply Complex.ext <;> norm_num

-- Review role: MAIN | QuaternionicCubicValuePhase.generator_not_scalar_square
theorem generator_not_scalar_square :
    ¬ ∃ κ : ℂ, phaseGenerator * phaseGenerator = κ • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rintro ⟨κ, h⟩
  rw [generator_square] at h
  have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h
  have h1 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 1 1) h
  norm_num at h0 h1
  have hbad : (-9 : ℂ) = -1 := h0.trans h1.symm
  norm_num at hbad

/-- This is the actual cubic action of quaternion i, not an exponential
identified with the reproductive successor. -/
-- Review role: BRIDGE | QuaternionicCubicValuePhase.quarter_action
theorem quarter_action (c : Fin 4 → ℂ) (z : Fin 2 → ℂ) :
    cubicAction (fundamental iUnit) c z =
      cubicPolynomial (quarterMatrix.mulVec c) z := by
  have h : fundamental iUnit = Matrix.diagonal ![Complex.I, -Complex.I] := by
    ext a b
    fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      simp [fundamental, iUnit, Matrix.diagonal]
  rw [h, diagonal_action]
  congr 2
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;> norm_num [quarterMatrix, pow_succ]

/-- A valid finite quarter return coexists with the nonscalar generator
square; determinant one and a discrete quadratic do not equate them. -/
-- Review role: DIAGNOSTIC | QuaternionicCubicValuePhase.quarter_properties
theorem quarter_properties :
    quarterMatrix * quarterMatrix = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    quarterMatrix.conjTranspose * quarterMatrix = 1 ∧ quarterMatrix.det = 1 := by
  constructor
  · rw [quarterMatrix, Matrix.diagonal_mul_diagonal]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal]
  constructor
  · rw [quarterMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal]
  · rw [quarterMatrix, Matrix.det_diagonal]
    norm_num [Fin.prod_univ_succ]

end Drk.FPL.QuaternionicCubicValuePhase
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
