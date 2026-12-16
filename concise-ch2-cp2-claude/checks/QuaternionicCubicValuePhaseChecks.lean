import Drk.Papers.NoFreeParameters.QuaternionicCubicValuePhase

/-! Full cubic value-action checks. The phase generator and its finite
quarter-circle action remain different objects; neither is silently
identified with the reproductive tangent return. -/

noncomputable section
open Quaternion Drk.FPL QuaternionicSymmetricCubeDualAudit
open QuaternionicCubicValuePhase QuaternionicGeneratorContraction

-- The derivative is along a genuine unit circle, whose quarter point is i.
example (t : ℝ) : normSq (phase t) = 1 ∧ phase (Real.pi / 2) = iUnit := by
  constructor
  · simp [phase, Quaternion.normSq_def', Real.cos_sq_add_sin_sq]
  · ext <;> simp [phase, iUnit]

-- The whole continuous circle, not only the quarter point, has determinant1.
example (t : ℝ) : (phaseMatrix t).det = 1 := by
  let a : ℂ := (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I
  let b : ℂ := (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I
  have hab : a * b = 1 := by
    apply Complex.ext <;>
      norm_num [a, b, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  rw [phaseMatrix, Matrix.det_diagonal]
  change (∏ i : Fin 4, ![a ^ 3, a ^ 2 * b, a * b ^ 2, b ^ 3] i) = 1
  calc
    _ = (a * b) ^ 6 := by simp [Fin.prod_univ_succ]; ring
    _ = 1 := by rw [hab]; norm_num

-- The actual highest cubic coordinate has frequency3.
example : HasDerivAt (fun t : ℝ =>
    cubicAction (fundamental (phase t)) ![1, 0, 0, 0] ![1, 1])
    (3 * Complex.I) 0 := by
  simpa [phaseGenerator, Matrix.mulVec_diagonal, cubicPolynomial] using
    phase_derivative ![1, 0, 0, 0] ![1, 1]

-- The two mixed coordinates have opposite unit frequencies; their sqrt3
-- normalization is retained rather than silently rescaling a basis vector.
example :
    HasDerivAt (fun t : ℝ =>
      cubicAction (fundamental (phase t)) ![0, 1, 0, 0] ![1, 1])
      ((Real.sqrt 3 : ℂ) * Complex.I) 0 ∧
    HasDerivAt (fun t : ℝ =>
      cubicAction (fundamental (phase t)) ![0, 0, 1, 0] ![1, 1])
      (-((Real.sqrt 3 : ℂ) * Complex.I)) 0 := by
  constructor
  · simpa [phaseGenerator, Matrix.mulVec_diagonal, cubicPolynomial] using
      phase_derivative ![0, 1, 0, 0] ![1, 1]
  · simpa [phaseGenerator, Matrix.mulVec_diagonal, cubicPolynomial] using
      phase_derivative ![0, 0, 1, 0] ![1, 1]

-- The same mixed coordinate has radial degree3, not radial degree1.
example : HasDerivAt (fun t : ℝ =>
    cubicAction (fundamental ((1 + t : ℝ) : ℍ)) ![0, 1, 0, 0] ![1, 1])
    (3 * (Real.sqrt 3 : ℂ)) 0 := by
  simpa [cubicPolynomial] using radial_derivative ![0, 1, 0, 0] ![1, 1]

-- Two actual diagonal entries of the generator square disagree.
example : (phaseGenerator * phaseGenerator) 0 0 = (-9 : ℂ) ∧
    (phaseGenerator * phaseGenerator) 1 1 = (-1 : ℂ) := by
  rw [generator_square]
  norm_num

-- The finite return remains unitary/determinant1 with scalar square while
-- its continuous generator does not admit ANY scalar square.
example : quarterMatrix * quarterMatrix = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    quarterMatrix.det = 1 ∧
    ¬ ∃ κ : ℂ, phaseGenerator * phaseGenerator = κ • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
  ⟨quarter_properties.1, quarter_properties.2.2, generator_not_scalar_square⟩

-- Zero input has zero derivative; nonzero response is not postulated for
-- every vector in the representation.
example (z : Fin 2 → ℂ) : HasDerivAt
    (fun t : ℝ => cubicAction (fundamental (phase t)) 0 z) 0 0 := by
  simpa [cubicPolynomial] using phase_derivative 0 z

#print axioms Drk.FPL.QuaternionicCubicValuePhase.phase_action
#print axioms Drk.FPL.QuaternionicCubicValuePhase.phase_derivative
#print axioms Drk.FPL.QuaternionicCubicValuePhase.radial_derivative
#print axioms Drk.FPL.QuaternionicCubicValuePhase.generator_skew_trace
#print axioms Drk.FPL.QuaternionicCubicValuePhase.generator_square
#print axioms Drk.FPL.QuaternionicCubicValuePhase.generator_not_scalar_square
#print axioms Drk.FPL.QuaternionicCubicValuePhase.quarter_action
#print axioms Drk.FPL.QuaternionicCubicValuePhase.quarter_properties
