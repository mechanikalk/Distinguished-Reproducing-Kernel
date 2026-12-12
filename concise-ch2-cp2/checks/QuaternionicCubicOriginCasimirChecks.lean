import Drk.Papers.NoFreeParameters.QuaternionicCubicOriginCasimir

/-! Checks of the actual polynomial generators, all cubic bidegrees, and
the same-value intertwining obstruction. They do not classify arbitrary
compact carriers or supply an arbitrary candidate's noncompact cocycle. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL QuaternionicCubicOriginCasimir
open QuaternionicSymmetricCubeDualAudit (fundamental)

-- A non-diagonal actual quaternionic generator moves the pure cubic.
example : HasDerivAt (fun t : ℝ =>
    action 3 (fundamental (1 + t • unit 1)) ![1, 0, 0, 0] ![1, 1]) 3 0 := by
  convert generator_derivative 3 (by omega) 1 ![1, 0, 0, 0] ![1, 1] using 1
  norm_num [polynomial, generator, generatorMatrix, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.succ]

-- This unnormalized cubic basis is exactly the old normalized cubic after
-- retaining its sqrt3 middle-coordinate factors.
example (c : Fin 4 → ℂ) (z : Fin 2 → ℂ) :
    polynomial 3 ![c 0, (Real.sqrt 3 : ℂ) * c 1,
      (Real.sqrt 3 : ℂ) * c 2, c 3] z =
      QuaternionicSymmetricCubeDualAudit.cubicPolynomial c z := by
  simp [polynomial, QuaternionicSymmetricCubeDualAudit.cubicPolynomial,
    Fin.sum_univ_succ, Fin.succ]
  ring

-- Both pure sectors have weight15, including the one supported on the
-- second factor. Neither factor was discarded before the calculation.
example (c : Cubic) : cubicCasimir c 0 = (15 : ℝ) • c 0 ∧
    cubicCasimir c 3 = (15 : ℝ) • c 3 := by
  constructor
  · have h := cubic_casimir c 0
    norm_num [weight] at h
    exact h
  · have h := cubic_casimir c 3
    norm_num [weight] at h
    exact h

-- The mixed sectors share a different weight11 and remain incompatible
-- with the degree-one weight3.
example (c : Cubic) : cubicCasimir c 1 = (11 : ℝ) • c 1 ∧
    cubicCasimir c 2 = (11 : ℝ) • c 2 := by
  constructor
  · have h := cubic_casimir c 1
    norm_num [weight] at h
    exact h
  · have h := cubic_casimir c 2
    norm_num [weight] at h
    exact h

-- The full literal two-block substitution has the calculated derivative.
example (c : Cubic) (z w : Fin 2 → ℂ) :
    HasDerivAt (fun t : ℝ =>
      cubicPolynomial c z ((fundamental (1 + t • unit 2)).mulVec w))
      (cubicPolynomial (cubicGenerator 1 2 c) z w) 0 := by
  simpa using cubic_generator_derivative 1 2 c z w

-- Nonzero degree-one identity transport is a positive control: the
-- obstruction is the calculated mismatch, not real-linearity itself.
example (active : Fin 2) :
    (LinearMap.id : Spin 1 →ₗ[ℝ] Spin 1) ≠ 0 ∧
    (∀ f a v, (LinearMap.id : Spin 1 →ₗ[ℝ] Spin 1)
      (targetGenerator 1 active f a v) =
        targetGenerator 1 active f a ((LinearMap.id : Spin 1 →ₗ[ℝ] Spin 1) v)) ∧
    -(∑ f, ∑ a, targetGenerator 1 active f a
      (targetGenerator 1 active f a ![1, 0])) = (3 : ℝ) • (![1, 0] : Spin 1) := by
  refine ⟨?_, by intros; rfl, target_casimir active _⟩
  intro h
  have hh := congrArg (fun T : Spin 1 →ₗ[ℝ] Spin 1 => T ![1, 0] 0) h
  norm_num at hh

-- An actual nonzero origin evaluation is impossible under these explicitly
-- identified source/target actions, without assuming complex linearity.
example (active : Fin 2) (T : Cubic →ₗ[ℝ] Spin 1) (hT0 : T ≠ 0)
    (hT : ∀ f a c, T (cubicGenerator f a c) = targetGenerator 1 active f a (T c)) :
    False := hT0 (intertwiner_eq_zero active T hT)

-- The literal noncompact bundle multiplier supplies degree1 before the
-- representation comparison; the same candidate-identification scope stays.
example (l : ℕ) (active : Fin 2) (T : Cubic →ₗ[ℝ] Spin l)
    (hdiag : QuaternionicDiscreteSeriesDiagonal.bundleWeight l (Real.sqrt (1 / 2)) ^ 2 = 8)
    (hT : ∀ f a c, T (cubicGenerator f a c) = targetGenerator l active f a (T c))
    (hT0 : T ≠ 0) : False :=
  hT0 (evaluation_eq_zero_of_cubic_diagonal l active hdiag T hT)

#print axioms Drk.FPL.QuaternionicCubicOriginCasimir.generator_derivative
#print axioms Drk.FPL.QuaternionicCubicOriginCasimir.spin_casimir
#print axioms Drk.FPL.QuaternionicCubicOriginCasimir.cubic_generator_derivative
#print axioms Drk.FPL.QuaternionicCubicOriginCasimir.cubic_casimir
#print axioms Drk.FPL.QuaternionicCubicOriginCasimir.target_casimir
#print axioms Drk.FPL.QuaternionicCubicOriginCasimir.intertwiner_eq_zero
#print axioms Drk.FPL.QuaternionicCubicOriginCasimir.evaluation_eq_zero_of_cubic_diagonal
