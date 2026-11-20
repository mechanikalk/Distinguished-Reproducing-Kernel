import Drk.Papers.NoFreeParameters.EvaluationNullspaceTransport
import Drk.Papers.NoFreeParameters.RealEvaluationLoopAlgebra

/-!
Recover the isotropy action on an evaluation quotient from the SAME real
Hilbert evaluation and carrier action. A normalized origin coisometry and
preservation of its zero fiber make the compression E_o U E_o* a surjective
real isometry. Compression then respects products and adjoints, and an
actual carrier representation induces a genuine value-space representation.

The value Hilbert space is arbitrary; no complex category, finite dimension,
faithful value action, or scalar kernel invariance is assumed or inferred.
The carrier representation and its zero-fiber preservation remain explicit
construction obligations. Origin normalization alone does not provide them.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.EvaluationQuotientIsotropy

open RealEvaluationLoopAlgebra
open scoped RealInnerProductSpace

variable {X H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

variable (E : X → H →L[ℝ] V) (o : X)
    (hE : (E o).comp (E o).adjoint = 1)

include hE

private theorem origin_apply (c : V) : E o ((E o).adjoint c) = c :=
  congrArg (fun A : V →L[ℝ] V => A c) hE

private theorem insertion_norm (c : V) : ‖(E o).adjoint c‖ = ‖c‖ := by
  apply (LinearMap.norm_map_iff_inner_map_map (E o).adjoint).mpr
  intro a b
  rw [ContinuousLinearMap.adjoint_inner_left, origin_apply E o hE]

/-- The normalized zero fiber pins the adjoint insertion space. No action
on the value fiber has been postulated. -/
-- Review role: MAIN | EvaluationQuotientIsotropy.origin_insertion
theorem origin_insertion (U : H ≃ₗᵢ[ℝ] H)
    (hnull : ∀ f, E o f = 0 ↔ E o (U f) = 0) (c : V) :
    U ((E o).adjoint c) = (E o).adjoint (valueAction E o (U : H →L[ℝ] H) c) := by
  have hco : (E o).comp (E o).adjoint =
      (1 : ℝ) • ContinuousLinearMap.id ℝ V := by
    simpa [ContinuousLinearMap.one_def] using hE
  have h := EvaluationNullspaceTransport.energy_transport_of_nullspace
    (E o) (E o) U 1 1 one_ne_zero one_ne_zero hco hco hnull ((E o).adjoint c)
  simp only [one_div_one, one_smul, ReproductiveAdjointCovariance.gram,
    ContinuousLinearMap.comp_apply] at h
  rw [origin_apply E o hE] at h
  exact h

/-- The quotient action uses the original real norm; no new fiber metric or
finite-dimensional surjectivity argument is introduced. -/
-- Review role: MAIN | EvaluationQuotientIsotropy.valueAction_norm
theorem valueAction_norm (U : H ≃ₗᵢ[ℝ] H)
    (hnull : ∀ f, E o f = 0 ↔ E o (U f) = 0) (c : V) :
    ‖valueAction E o (U : H →L[ℝ] H) c‖ = ‖c‖ := by
  have h := congrArg norm (origin_insertion E o hE U hnull c)
  rw [U.norm_map, insertion_norm E o hE, insertion_norm E o hE] at h
  exact h.symm

omit hE [CompleteSpace H] [CompleteSpace V] in
private theorem inverse_null (U : H ≃ₗᵢ[ℝ] H)
    (hnull : ∀ f, E o f = 0 ↔ E o (U f) = 0) :
    ∀ f, E o f = 0 ↔ E o (U.symm f) = 0 := by
  intro f
  simpa only [U.apply_symm_apply] using (hnull (U.symm f)).symm

private theorem valueAction_surjective (U : H ≃ₗᵢ[ℝ] H)
    (hnull : ∀ f, E o f = 0 ↔ E o (U f) = 0) :
    Function.Surjective (valueAction E o (U : H →L[ℝ] H)) := by
  intro c
  refine ⟨valueAction E o (U.symm : H →L[ℝ] H) c, ?_⟩
  change E o (U ((E o).adjoint (valueAction E o (U.symm : H →L[ℝ] H) c))) = c
  rw [← origin_insertion E o hE U.symm (inverse_null E o U hnull), U.apply_symm_apply]
  exact origin_apply E o hE c

/-- The compression is an onto isometry even for an infinite-dimensional
value space. Its inverse is obtained from the actual inverse carrier action. -/
-- Review role: SUPPORT | EvaluationQuotientIsotropy.quotientIsometry
def quotientIsometry (U : H ≃ₗᵢ[ℝ] H)
    (hnull : ∀ f, E o f = 0 ↔ E o (U f) = 0) : V ≃ₗᵢ[ℝ] V :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (valueAction E o (U : H →L[ℝ] H)).toLinearMap
      norm_map' := valueAction_norm E o hE U hnull }
    (valueAction_surjective E o hE U hnull)

-- Review role: BRIDGE | EvaluationQuotientIsotropy.quotientIsometry_apply
theorem quotientIsometry_apply (U : H ≃ₗᵢ[ℝ] H)
    (hnull : ∀ f, E o f = 0 ↔ E o (U f) = 0) (c : V) :
    quotientIsometry E o hE U hnull c = E o (U ((E o).adjoint c)) := rfl

/-- Composition follows because the right carrier factor preserves the
actual insertion space. Generic orthogonal compression need not be multiplicative. -/
-- Review role: MAIN | EvaluationQuotientIsotropy.valueAction_comp
theorem valueAction_comp (T : H →L[ℝ] H) (U : H ≃ₗᵢ[ℝ] H)
    (hnull : ∀ f, E o f = 0 ↔ E o (U f) = 0) :
    valueAction E o (T.comp (U : H →L[ℝ] H)) =
      (valueAction E o T).comp (valueAction E o (U : H →L[ℝ] H)) := by
  apply ContinuousLinearMap.ext
  intro c
  change E o (T (U ((E o).adjoint c))) =
    E o (T ((E o).adjoint (valueAction E o (U : H →L[ℝ] H) c)))
  rw [origin_insertion E o hE U hnull]

omit hE in
/-- Adjoint compatibility uses the same evaluation and its Hilbert adjoint. -/
-- Review role: MAIN | EvaluationQuotientIsotropy.valueAction_adjoint
theorem valueAction_adjoint (T : H →L[ℝ] H) :
    (valueAction E o T).adjoint = valueAction E o T.adjoint := by
  simp [valueAction, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

/-- No inverse action on the value space is separately chosen. -/
-- Review role: BRIDGE | EvaluationQuotientIsotropy.quotientIsometry_inverse
theorem quotientIsometry_inverse (U : H ≃ₗᵢ[ℝ] H)
    (hnull : ∀ f, E o f = 0 ↔ E o (U f) = 0) :
    (quotientIsometry E o hE U hnull).symm =
      quotientIsometry E o hE U.symm (inverse_null E o U hnull) := by
  apply LinearIsometryEquiv.ext
  intro c
  apply (quotientIsometry E o hE U hnull).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change c = E o (U ((E o).adjoint (valueAction E o (U.symm : H →L[ℝ] H) c)))
  rw [← origin_insertion E o hE U.symm (inverse_null E o U hnull), U.apply_symm_apply]
  exact (origin_apply E o hE c).symm

/-- A supplied carrier representation preserving the origin radical yields
an actual orthogonal representation on the evaluation quotient. It need not
be faithful, and no dimension or scalar field has been selected. -/
-- Review role: SUPPORT | EvaluationQuotientIsotropy.quotientRepresentation
def quotientRepresentation {G : Type*} [Monoid G]
    (ρ : G →* H ≃ₗᵢ[ℝ] H)
    (hnull : ∀ g f, E o f = 0 ↔ E o (ρ g f) = 0) : G →* V ≃ₗᵢ[ℝ] V where
  toFun g := quotientIsometry E o hE (ρ g) (hnull g)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro c
    change E o (ρ 1 ((E o).adjoint c)) = c
    rw [map_one]
    exact origin_apply E o hE c
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro c
    change E o (ρ (g*h) ((E o).adjoint c)) =
      E o (ρ g ((E o).adjoint (valueAction E o (ρ h : H →L[ℝ] H) c)))
    rw [map_mul]
    change E o (ρ g (ρ h ((E o).adjoint c))) = _
    rw [origin_insertion E o hE (ρ h) (hnull h)]

-- Review role: BRIDGE | EvaluationQuotientIsotropy.quotientRepresentation_apply
theorem quotientRepresentation_apply {G : Type*} [Monoid G]
    (ρ : G →* H ≃ₗᵢ[ℝ] H)
    (hnull : ∀ g f, E o f = 0 ↔ E o (ρ g f) = 0) (g : G) (c : V) :
    quotientRepresentation E o hE ρ hnull g c = E o (ρ g ((E o).adjoint c)) := rfl

end Drk.FPL.EvaluationQuotientIsotropy
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
