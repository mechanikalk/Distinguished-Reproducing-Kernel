import Drk.Papers.NoFreeParameters.EvaluationQuotientIsotropy

/-! Tests use the SAME real evaluation metric. The concrete quaternionic
case is a degree-one component check, not a full DRK realization. -/

noncomputable section
open Drk.FPL EvaluationQuotientIsotropy RealEvaluationLoopAlgebra
open QuaternionicEvaluationPair Quaternion

private theorem normalized_origin :
    (evaluation 0).comp (evaluation 0).adjoint = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  simpa using evaluation_contraction 0 0 v

private theorem root_null (f : Carrier) :
    evaluation 0 f = 0 ↔ evaluation 0 (rootCarrier f) = 0 := by
  simpa only [map_zero] using root_zero_fiber 0 f

-- An unrestricted real Hilbert value space can be its own evaluation
-- quotient. The construction neither selects ℂ nor assumes finite rank.
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (U : V ≃ₗᵢ[ℝ] V) :
    quotientIsometry (fun _ : Unit => (1 : V →L[ℝ] V)) ()
      (by simp [ContinuousLinearMap.one_def]) U
      (fun v => by simp only [ContinuousLinearMap.one_apply]; exact U.map_eq_zero_iff.symm) = U := by
  ext v
  simp [quotientIsometry_apply, ContinuousLinearMap.one_def]

-- Actual compression recovers the FULL quaternionic value action on four
-- real directions, calculated from the same evaluator and carrier root.
example : quotientIsometry evaluation 0 normalized_origin rootCarrier root_null = rootValue := by
  apply LinearIsometryEquiv.ext
  intro v
  rw [quotientIsometry_apply]
  have h := root_evaluation 0 ((evaluation 0).adjoint v)
  simpa only [map_zero, evaluation_contraction, mul_zero, zero_mul, add_zero,
    one_mul] using h

private def secondTwist : Carrier ≃ₗᵢ[ℝ] Carrier :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i => if i = 0 then LinearIsometryEquiv.refl ℝ ℍ else rootValue)

private theorem secondTwist_null (f : Carrier) :
    evaluation 0 f = 0 ↔ evaluation 0 (secondTwist f) = 0 := by
  change f 0 + 0 * f 1 = 0 ↔
    (if (0 : Fin 2) = 0 then LinearIsometryEquiv.refl ℝ ℍ else rootValue) (f 0) +
      0 * (if (1 : Fin 2) = 0 then LinearIsometryEquiv.refl ℝ ℍ else rootValue) (f 1) = 0
  simp

-- The quotient action need not be faithful: a genuine action on the
-- second coefficient is invisible at the origin evaluation.
example : quotientIsometry evaluation 0 normalized_origin secondTwist secondTwist_null =
      LinearIsometryEquiv.refl ℝ ℍ ∧
    secondTwist (WithLp.toLp 2 ![0, QuaternionicGeneratorContraction.iUnit]) ≠
      WithLp.toLp 2 ![0, QuaternionicGeneratorContraction.iUnit] := by
  constructor
  · apply LinearIsometryEquiv.ext
    intro v
    rw [quotientIsometry_apply, evaluation_adjoint]
    change (if (0 : Fin 2) = 0 then LinearIsometryEquiv.refl ℝ ℍ else rootValue) v +
      0 * (if (1 : Fin 2) = 0 then LinearIsometryEquiv.refl ℝ ℍ else rootValue)
        (star (0 : ℍ) * v) = v
    simp
  · intro h
    have h1 := congrArg (fun v : Carrier => (v 1).imI) h
    norm_num [secondTwist, LinearIsometryEquiv.piLpCongrRight_apply,
      rootValue, QuaternionicBoundaryObstruction.conjugation,
      QuaternionicBoundaryObstruction.unitJ, QuaternionicGeneratorContraction.iUnit] at h1

private def coefficientSwap : Carrier ≃ₗᵢ[ℝ] Carrier :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℍ (Equiv.swap (0 : Fin 2) 1)

-- Orthogonal compression alone need not preserve products: coefficient
-- swapping has zero origin compression, while its square compresses to I.
-- This is exactly why zero-fiber preservation is required in the theorem.
example : valueAction evaluation 0 (coefficientSwap : Carrier →L[ℝ] Carrier) = 0 ∧
    valueAction evaluation 0 ((coefficientSwap : Carrier →L[ℝ] Carrier).comp
      (coefficientSwap : Carrier →L[ℝ] Carrier)) = 1 := by
  have heval (v : Carrier) : evaluation 0 v = v 0 := by
    change v 0 + 0 * v 1 = v 0
    simp
  have hinsert (v : ℍ) : (evaluation 0).adjoint v = WithLp.toLp 2 ![v, 0] := by
    rw [evaluation_adjoint]
    change WithLp.toLp 2 ![v, star (0 : ℍ) * v] = _
    simp
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    simp [valueAction, heval, hinsert, coefficientSwap,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  · apply ContinuousLinearMap.ext
    intro v
    simp [valueAction, heval, hinsert, coefficientSwap,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

-- The identity carrier representation is recovered as the same complete
-- orthogonal group action, verifying composition at the bundled level.
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] :
    quotientRepresentation (fun _ : Unit => (1 : V →L[ℝ] V)) ()
      (by simp [ContinuousLinearMap.one_def]) (MonoidHom.id (V ≃ₗᵢ[ℝ] V))
      (by
        intro g v
        change v = 0 ↔ g v = 0
        exact g.map_eq_zero_iff.symm) = MonoidHom.id (V ≃ₗᵢ[ℝ] V) := by
  ext g v
  simp [quotientRepresentation_apply, ContinuousLinearMap.one_def]

#print axioms origin_insertion
#print axioms valueAction_norm
#print axioms quotientIsometry
#print axioms quotientIsometry_apply
#print axioms valueAction_comp
#print axioms valueAction_adjoint
#print axioms quotientIsometry_inverse
#print axioms quotientRepresentation
#print axioms quotientRepresentation_apply
