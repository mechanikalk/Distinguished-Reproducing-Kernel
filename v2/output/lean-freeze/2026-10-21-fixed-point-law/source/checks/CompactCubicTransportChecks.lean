import Drk.Papers.NoFreeParameters.CompactCubicTransport

noncomputable section
open Drk.FPL CompactCubicSections CompactCubicTransport
open KernelSectionTransport ActualPhaseCharacter
open QuaternionicPhaseEmbedding (iCircle)

-- Intrinsic traces on the full carrier differ, even though the coefficient
-- determinant is real and alone would not distinguish an inverse.
example :
    LinearMap.trace ℂ sectionSpace quarterInput.toLinearMap = 2 - 2 * Complex.I ∧
      LinearMap.trace ℂ sectionSpace quarterInput.symm.toLinearMap = 2 + 2 * Complex.I ∧
      (LinearMap.toMatrix (Pi.basisFun ℂ (Fin 10)) (Pi.basisFun ℂ (Fin 10))
        coefficientQuarter.toLinearMap).det = -1 := by
  exact ⟨quarterInput_trace, quarterInput_inverse_trace, coefficientQuarter_matrix_det⟩

-- All ten monomials participate in this polynomial. The actual existing
-- compact section transport evaluates to the calculated coefficient response.
example :
    ((GlobalReturnSuccessor.sectionTransport true
      (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ)
      (actualCarrierEquiv (coordinateEquiv ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10]))) : Vec → ℂ)
        ![1, 1] = -7 - 8 * Complex.I := by
  change (pullback (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ)
    (synthesis ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) ![1, 1] = _
  rw [pullback_synthesis]
  norm_num [synthesis_apply, coefficientQuarter, monomial, firstDegree, secondDegree,
    Fin.sum_univ_succ, pow_succ]
  ring

-- The cubic z1^3 and the first-degree z1 receive OPPOSITE phases. The
-- computed representation therefore retains information beyond first jets.
example :
    pullback (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) (monomial 9) =
      Complex.I • monomial 9 ∧
    pullback (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) (monomial 4) =
      (-Complex.I) • monomial 4 := by
  rw [pullback_monomial, pullback_monomial]
  have h9 : secondDegree 9 = 3 := rfl
  have h4 : secondDegree 4 = 1 := rfl
  rw [h9, h4]
  norm_num [pow_succ]

-- Forward followed by inverse restores every section in the ACTUAL compact
-- carrier, not merely a chosen marker or a coordinate label.
example (f : GlobalReturnSuccessor.sectionSpan true) :
    GlobalReturnSuccessor.sectionTransport true
      (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose
      (GlobalReturnSuccessor.sectionTransport true
        (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) f) = f := by
  obtain ⟨g, rfl⟩ := actualCarrierEquiv.surjective f
  rw [← quarterInput_eq_sectionTransport, ← quarterInput_inverse_eq_sectionTransport,
    LinearEquiv.symm_apply_apply]

-- The natural intertwining formulation also contradicts the trace:
-- no candidate complex-linear equivalence of this full carrier can invert
-- the specified actual quarter input.
example (J : sectionSpace ≃ₗ[ℂ] sectionSpace)
    (h : ∀ f, J (quarterInput f) = quarterInput.symm (J f)) : False := by
  apply no_inverting_conjugator J
  apply LinearMap.ext
  intro f
  simpa only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using h (J.symm f)

-- The endpoint needs no coefficient map or coordinate identification as an
-- extra premise: it applies directly to the constructor's existing carrier.
example
    (J : GlobalReturnSuccessor.sectionSpan true ≃ₗ[ℂ]
      GlobalReturnSuccessor.sectionSpan true)
    (h : ∀ f, J (GlobalReturnSuccessor.sectionTransport true
        (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) f) =
      GlobalReturnSuccessor.sectionTransport true
        (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose (J f)) :
    False := no_actual_sectionTransport_inverter J h

-- A balanced order-four LABEL action is different: its full cubic pullback
-- has trace zero. This is not the actual weight-one phase-input transport.
private def balancedCoefficients : (Fin 10 → ℂ) →ₗ[ℂ] (Fin 10 → ℂ) where
  toFun c i := ((-Complex.I) ^ firstDegree i * Complex.I ^ secondDegree i) * c i
  map_add' c d := by ext i; exact mul_add _ _ _
  map_smul' a c := by
    ext i
    change _ * (a * c i) = a * (_ * c i)
    ring

private theorem balanced_pullback (c : Fin 10 → ℂ) :
    pullback (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
      (synthesis c) = synthesis (balancedCoefficients c) := by
  ext z
  change (∑ i, c i * monomial i
      ((!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose.mulVec z)) = _
  rw [synthesis_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [monomial, balancedCoefficients, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, mul_pow]
  ring

example :
    LinearMap.trace ℂ (Fin 10 → ℂ) balancedCoefficients = 0 ∧
      ∀ c, pullback (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        (synthesis c) = synthesis (balancedCoefficients c) := by
  refine ⟨?_, balanced_pullback⟩
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 10))]
  norm_num [Matrix.trace, LinearMap.toMatrix_apply, balancedCoefficients,
    Fin.sum_univ_succ, firstDegree, secondDegree, Pi.basisFun_apply, pow_succ]

#print axioms pullback_monomial
#print axioms pullback_synthesis
#print axioms quarterInput_eq_pullback
#print axioms quarterInput_eq_sectionTransport
#print axioms quarterInput_inverse_eq_pullback
#print axioms quarterInput_inverse_eq_sectionTransport
#print axioms coefficientQuarter_matrix
#print axioms coefficientQuarter_matrix_det
#print axioms coefficientQuarter_trace
#print axioms coefficientQuarter_inverse_trace
#print axioms quarterInput_trace
#print axioms quarterInput_inverse_trace
#print axioms no_inverting_conjugator
#print axioms no_actual_sectionTransport_inverter
