import Drk.Papers.NoFreeParameters.RealGeneratedTransport

/-! Full real-valued finite-section controls. The quaternionic example
retains all four real values; it is not a full DRK realization. -/

noncomputable section
open Drk.FPL RealGeneratedTransport
open scoped InnerProductSpace

section IdentityEvaluation
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private def identityEvaluation (_ : Unit) : V →L[ℝ] V := 1
omit [CompleteSpace V] in
private theorem identity_separates (v : V)
    (h : ∀ x, identityEvaluation x v = 0) : v = 0 := h ()

private theorem moved_gram (U : V ≃ₗᵢ[ℝ] V) (a b : Unit × V) :
    ⟪U a.2, U b.2⟫_ℝ =
      ⟪adjointSection identityEvaluation a, adjointSection identityEvaluation b⟫_ℝ := by
  simp [adjointSection, identityEvaluation, ContinuousLinearMap.one_def]

omit [CompleteSpace V] in
private theorem moved_dense (U : V ≃ₗᵢ[ℝ] V) :
    Dense (Submodule.span ℝ (Set.range (fun a : Unit × V => U a.2)) : Set V) := by
  have hr : Set.range (fun a : Unit × V => U a.2) = Set.univ := by
    ext v
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨w, rfl⟩ := U.surjective v
    exact ⟨((), w), rfl⟩
  rw [hr, Submodule.span_univ]
  exact dense_univ

private theorem moved_origin (U : V ≃ₗᵢ[ℝ] V) :
    Set.range (fun v => U v) = Set.range (identityEvaluation ()).adjoint := by
  simp only [identityEvaluation, ContinuousLinearMap.one_def,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.coe_id']
  exact U.surjective.range_eq.trans Function.surjective_id.range_eq.symm

-- No finite-dimensional source or value carrier is needed even in the
-- identity construction.
example : (transport identityEvaluation (identity_separates (V := V))
    (adjointSection identityEvaluation) (fun _ _ => rfl)
    (CompactKernelParseval.adjoint_sections_dense identityEvaluation identity_separates) :
      V →L[ℝ] V) = 1 :=
  transport_identity identityEvaluation identity_separates

-- Complete calculated section data recovers the actual real isometry,
-- rather than requiring a carrier map as an input to the construction.
example (U : V ≃ₗᵢ[ℝ] V) :
    (transport identityEvaluation identity_separates (fun a : Unit × V => U a.2)
      (moved_gram U) (moved_dense U) : V →L[ℝ] V) = U := by
  apply transport_unique
  intro x v
  simp [identityEvaluation, ContinuousLinearMap.one_def]

-- The recovered quotient is the same full real value action.
example (U : V ≃ₗᵢ[ℝ] V) :
    originQuotient identityEvaluation identity_separates (fun a : Unit × V => U a.2)
      (moved_gram U) (moved_dense U) ()
      (by simp [identityEvaluation, ContinuousLinearMap.one_def]) (moved_origin U) = U := by
  ext v
  simp [originQuotient_apply, identityEvaluation]

-- This is a full quaternionic value action with a nontrivial root; no
-- complex-linear value category or real rank two was inserted.
example (v : Quaternion ℝ) :
    originQuotient identityEvaluation identity_separates
      (fun a : Unit × Quaternion ℝ => QuaternionicEvaluationPair.rootValue a.2)
      (moved_gram QuaternionicEvaluationPair.rootValue)
      (moved_dense QuaternionicEvaluationPair.rootValue) ()
      (by simp [identityEvaluation, ContinuousLinearMap.one_def])
      (moved_origin QuaternionicEvaluationPair.rootValue) v =
      QuaternionicEvaluationPair.rootValue v := by
  simp [originQuotient_apply, identityEvaluation]
end IdentityEvaluation

-- Additivity of each full-value image is derived from Gram data and the
-- finite-section construction; it is not assumed as another ψ axiom.
example {X H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (E : X → H →L[ℝ] V)
    (hsep : ∀ u, (∀ x, E x u = 0) → u = 0)
    (ψ : X × V → H)
    (hGram : ∀ a b, ⟪ψ a, ψ b⟫_ℝ = ⟪adjointSection E a, adjointSection E b⟫_ℝ)
    (hDense : Dense (Submodule.span ℝ (Set.range ψ) : Set H))
    (x : X) (v w : V) : ψ (x,v+w) = ψ (x,v) + ψ (x,w) := by
  rw [← transport_section E hsep ψ hGram hDense x (v+w), map_add, map_add,
    transport_section, transport_section]

private def coefficientSwap : QuaternionicEvaluationPair.Carrier ≃ₗᵢ[ℝ]
    QuaternionicEvaluationPair.Carrier :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ (Quaternion ℝ) (Equiv.swap (0 : Fin 2) 1)

-- An isometry and hence full Gram preservation alone does not preserve
-- the origin insertion range. This concrete coefficient swap moves it.
example : Set.range (fun v => coefficientSwap
      ((QuaternionicEvaluationPair.evaluation 0).adjoint v)) ≠
    Set.range (QuaternionicEvaluationPair.evaluation 0).adjoint := by
  intro h
  have hmem : coefficientSwap ((QuaternionicEvaluationPair.evaluation 0).adjoint 1) ∈
      Set.range (QuaternionicEvaluationPair.evaluation 0).adjoint := by
    rw [← h]
    exact Set.mem_range_self 1
  obtain ⟨w, hw⟩ := hmem
  have h1 := congrArg (fun z : QuaternionicEvaluationPair.Carrier => z 1) hw
  rw [QuaternionicEvaluationPair.evaluation_adjoint] at h1
  change (star (0 : Quaternion ℝ) * w) =
    (WithLp.toLp 2 ![(1 : Quaternion ℝ), star (0 : Quaternion ℝ) * 1] :
      QuaternionicEvaluationPair.Carrier)
      ((Equiv.swap (0 : Fin 2) 1).symm 1) at h1
  simp at h1

#print axioms transport_finite_expansion
#print axioms transport_section
#print axioms transport_unique
#print axioms transport_identity
#print axioms origin_zero_fiber
#print axioms originQuotient_apply
