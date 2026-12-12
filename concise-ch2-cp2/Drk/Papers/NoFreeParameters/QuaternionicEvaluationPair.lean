import Drk.Papers.NoFreeParameters.CanonicalKernelPairMetric
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
The real adjoint of the concrete quaternion-valued evaluation
E_q(a,b)=a+q*b. Its two-point contraction retains the FULL quaternion
1+q*star(r), with no projection onto a chosen complex plane. All norms and
adjoints below use the same standard real Hilbert metric on H squared and H.
The genuine inverter root transports this evaluation and its value fiber.

This is a finite evaluation/adjoint diagnostic, not a reproductive closure,
an H/O realization of the full DRK datum, or a replacement for its maintained
kernel or metric. In particular it does not assert the compact cubic kernel.
It calculates the precise distinction left open by a real-metric slice alone.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicEvaluationPair

open Quaternion
open scoped RealInnerProductSpace

/-- The two coefficient vectors have the sum inner product, not the product
maximum norm. -/
-- Review role: SUPPORT | QuaternionicEvaluationPair.Carrier
abbrev Carrier := PiLp 2 (fun _ : Fin 2 => ℍ)

private def evaluationLinear (q : ℍ) : Carrier →ₗ[ℝ] ℍ where
  toFun v := v 0 + q * v 1
  map_add' v w := by simp [mul_add]; abel
  map_smul' a v := by simp

/-- The evaluated polynomial has quaternionic coefficients throughout. -/
-- Review role: SUPPORT | QuaternionicEvaluationPair.evaluation
def evaluation (q : ℍ) : Carrier →L[ℝ] ℍ :=
  ⟨evaluationLinear q, (evaluationLinear q).continuous_of_finiteDimensional⟩

private def insertionLinear (q : ℍ) : ℍ →ₗ[ℝ] Carrier where
  toFun v := WithLp.toLp 2 ![v, star q * v]
  map_add' v w := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [mul_add]
  map_smul' a v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp

/-- The adjoint insertion is derived below with the real Hilbert metric. -/
-- Review role: SUPPORT | QuaternionicEvaluationPair.insertion
def insertion (q : ℍ) : ℍ →L[ℝ] Carrier :=
  ⟨insertionLinear q, (insertionLinear q).continuous_of_finiteDimensional⟩

private theorem evaluation_apply (q : ℍ) (v : Carrier) :
    evaluation q v = v 0 + q * v 1 := rfl

private theorem insertion_apply (q v : ℍ) :
    insertion q v = WithLp.toLp 2 ![v, star q * v] := rfl

private theorem inner_mul_left (q v w : ℍ) :
    inner ℝ (star q * v) w = inner ℝ v (q * w) := by
  simp [Quaternion.inner_def]
  ring

/-- The real adjoint uses the complete quaternionic value, with no scalar
compression or independently chosen pairing. -/
-- Review role: MAIN | QuaternionicEvaluationPair.evaluation_adjoint
theorem evaluation_adjoint (q : ℍ) : (evaluation q).adjoint = insertion q := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v w
  change inner ℝ (insertion q v) w = inner ℝ v (evaluation q w)
  rw [PiLp.inner_apply, Fin.sum_univ_two, insertion_apply, evaluation_apply, inner_add_right]
  exact congrArg (fun a : ℝ => inner ℝ v (w 0) + a) (inner_mul_left q v (w 1))

/-- The actual evaluated two-point kernel is left multiplication by the full
quaternion 1+q*star(r). -/
-- Review role: MAIN | QuaternionicEvaluationPair.evaluation_contraction
theorem evaluation_contraction (q r v : ℍ) :
    evaluation q ((evaluation r).adjoint v) = (1 + q * star r) * v := by
  rw [evaluation_adjoint, evaluation_apply, insertion_apply]
  change v + q * (star r * v) = _
  noncomm_ring

/-- Its diagonal is the scalar coisometry identity for this same real metric. -/
-- Review role: MAIN | QuaternionicEvaluationPair.evaluation_diagonal
theorem evaluation_diagonal (q v : ℍ) :
    evaluation q ((evaluation q).adjoint v) = (1 + normSq q) • v := by
  rw [evaluation_contraction, self_mul_star]
  simp only [← Quaternion.coe_one, ← Quaternion.coe_add, Quaternion.coe_mul_eq_smul]

/-- Constant coefficient vectors make evaluation onto all four real value
directions. -/
-- Review role: BRIDGE | QuaternionicEvaluationPair.evaluation_surjective
theorem evaluation_surjective (q : ℍ) : Function.Surjective (evaluation q) := by
  intro v
  refine ⟨WithLp.toLp 2 ![v, 0], ?_⟩
  simp [evaluation_apply]

/-- The quotient rank is calculated from the actual evaluation, not specified
as a rank assumption or selected as a phase plane. -/
-- Review role: MAIN | QuaternionicEvaluationPair.evaluation_fiber_finrank
theorem evaluation_fiber_finrank (q : ℍ) :
    Module.finrank ℝ (Carrier ⧸ (evaluation q).ker) = 4 := by
  rw [((evaluation q).toLinearMap.quotKerEquivOfSurjective
    (evaluation_surjective q)).finrank_eq]
  exact Quaternion.finrank_eq_four

/-- The full matrix-valued finite Gram contraction is exactly one norm
square in the same coefficient carrier. The test coefficients remain
quaternionic, rather than a prescribed scalar slice. -/
-- Review role: MAIN | QuaternionicEvaluationPair.finite_gram_identity
theorem finite_gram_identity {ι : Type*} [Fintype ι] (q v : ι → ℍ) :
    (∑ i, ∑ j, inner ℝ (v i)
      (evaluation (q i) ((evaluation (q j)).adjoint (v j)))) =
        ‖∑ i, (evaluation (q i)).adjoint (v i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_comm

/-- Positivity is supplied by the calculated evaluation/adjoint pair itself. -/
-- Review role: MAIN | QuaternionicEvaluationPair.finite_gram_nonnegative
theorem finite_gram_nonnegative {ι : Type*} [Fintype ι] (q v : ι → ℍ) :
    0 ≤ ∑ i, ∑ j, inner ℝ (v i)
      ((1 + q i * star (q j)) * v j) := by
  simp_rw [← evaluation_contraction]
  rw [finite_gram_identity]
  positivity

/-- The value transport is the SAME genuine inner automorphism as the
existing inverter root. It is a real isometry on all four value directions. -/
-- Review role: SUPPORT | QuaternionicEvaluationPair.rootValue
def rootValue : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun := QuaternionicBoundaryObstruction.conjugation
    QuaternionicBoundaryObstruction.unitJ
  invFun := QuaternionicBoundaryObstruction.conjugation
    (star QuaternionicBoundaryObstruction.unitJ)
  left_inv := QuaternionicBoundaryObstruction.conjugation_star_inverse _
    QuaternionicBoundaryObstruction.unitJ_normSq
  right_inv v := by
    simpa only [star_star] using
      QuaternionicBoundaryObstruction.conjugation_star_inverse
        (star QuaternionicBoundaryObstruction.unitJ)
        (by simpa using QuaternionicBoundaryObstruction.unitJ_normSq) v
  map_add' v w := map_add _ v w
  map_smul' a v := map_smul _ a v
  norm_map' v := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
      Quaternion.inner_self, Quaternion.inner_self]
    change Real.sqrt (normSq (QuaternionicBoundaryObstruction.conjugation
      QuaternionicBoundaryObstruction.unitJ v)) = Real.sqrt (normSq v)
    rw [QuaternionicBoundaryObstruction.conjugation_preserves_normSq _
      QuaternionicBoundaryObstruction.unitJ_normSq]

/-- The actual root acts on both coefficient quaternions by the same value
isometry; this is not a separately selected section norm. -/
-- Review role: SUPPORT | QuaternionicEvaluationPair.rootCarrier
def rootCarrier : Carrier ≃ₗᵢ[ℝ] Carrier :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => rootValue)

/-- Direct multiplication calculates evaluation naturality under the
genuine inverter root, including the nontrivial value-side transport. -/
-- Review role: MAIN | QuaternionicEvaluationPair.root_evaluation
theorem root_evaluation (q : ℍ) (v : Carrier) :
    evaluation (rootValue q) (rootCarrier v) = rootValue (evaluation q v) := by
  change rootValue (v 0) + rootValue q * rootValue (v 1) =
    rootValue (v 0 + q * v 1)
  rw [map_add]
  exact congrArg (fun a : ℍ => rootValue (v 0) + a)
    (QuaternionicInverterSquare.root_product q (v 1)).symm

/-- The same root carries the complete evaluation zero fiber in both
directions. No scalar multiplier or complex-linear lift has been assumed. -/
-- Review role: MAIN | QuaternionicEvaluationPair.root_zero_fiber
theorem root_zero_fiber (q : ℍ) (v : Carrier) :
    evaluation q v = 0 ↔ evaluation (rootValue q) (rootCarrier v) = 0 := by
  rw [root_evaluation]
  exact ⟨fun h => by rw [h, map_zero], fun h => rootValue.injective (by simpa using h)⟩

end Drk.FPL.QuaternionicEvaluationPair
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
