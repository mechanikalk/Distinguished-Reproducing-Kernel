import Drk.Papers.NoFreeParameters.EvaluationIsotropyParity

/-!
The antisymmetric mixed first jet of the SAME real evaluation is the
compression of the actual horizontal carrier commutator. This supplies an
infinitesimal origin-value action from evaluated derivatives, rather than
choosing a complex value character or a representation of the value fiber.

The raw identity applies to derivatives E A and E B. The horizontal version
uses the explicitly calculated vanishing of their vertical contractions;
it does not discard a connection term. The quaternionic degree-one evaluator
is a concrete test with its original real Hilbert metric and adjoint. It is
not the compact cubic construction or an H/O solution of the full datum.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.EvaluationJetCommutator

open Filter Topology
open scoped RealInnerProductSpace

section General
variable {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Both mixed contractions retain the full value operator and the same
adjoint. The minus sign is fixed by skew-adjointness of the carrier actions. -/
-- Review role: MAIN | EvaluationJetCommutator.mixed_commutator
theorem mixed_commutator (E : H →L[ℝ] V) (A B : H →L[ℝ] H)
    (hA : A.adjoint = -A) (hB : B.adjoint = -B) :
    (E.comp A).comp (E.comp B).adjoint -
      (E.comp B).comp (E.comp A).adjoint =
        -(E.comp (A.comp B - B.comp A)).comp E.adjoint := by
  simp [ContinuousLinearMap.adjoint_comp, hA, hB,
    ContinuousLinearMap.comp_assoc, sub_eq_add_neg, add_comm]

/-- Identify the jets by ordinary derivative uniqueness first. This never
interchanges a derivative with a presentation limit. -/
-- Review role: MAIN | EvaluationJetCommutator.of_evaluated_derivatives
theorem of_evaluated_derivatives (E : H →L[ℝ] V)
    (F G : ℝ → H →L[ℝ] H) (A B : H →L[ℝ] H)
    (J K : H →L[ℝ] V)
    (hF : HasDerivAt F A 0) (hG : HasDerivAt G B 0)
    (hJ : HasDerivAt (fun t => E.comp (F t)) J 0)
    (hK : HasDerivAt (fun t => E.comp (G t)) K 0)
    (hA : A.adjoint = -A) (hB : B.adjoint = -B) :
    J.comp K.adjoint - K.comp J.adjoint =
      -(E.comp (A.comp B - B.comp A)).comp E.adjoint := by
  have hj : J = E.comp A := by
    simpa using hJ.unique ((hasDerivAt_const (0 : ℝ) E).clm_comp hF)
  have hk : K = E.comp B := by
    simpa using hK.unique ((hasDerivAt_const (0 : ℝ) E).clm_comp hG)
  rw [hj, hk]
  exact mixed_commutator E A B hA hB

/-- Parity may supply these two vertical-zero identities. Without them the
horizontal contraction includes a connection correction and cannot simply
be replaced by the raw commutator compression. -/
-- Review role: BRIDGE | EvaluationJetCommutator.horizontal_commutator
theorem horizontal_commutator (E : H →L[ℝ] V) (A B : H →L[ℝ] H)
    (hA : A.adjoint = -A) (hB : B.adjoint = -B)
    (hVA : (E.comp A).comp E.adjoint = 0)
    (hVB : (E.comp B).comp E.adjoint = 0) :
    (EvaluationHorizontalJet.horizontalJet E (E.comp A)).comp
        (EvaluationHorizontalJet.horizontalJet E (E.comp B)).adjoint -
      (EvaluationHorizontalJet.horizontalJet E (E.comp B)).comp
        (EvaluationHorizontalJet.horizontalJet E (E.comp A)).adjoint =
      -(E.comp (A.comp B - B.comp A)).comp E.adjoint := by
  rw [EvaluationIsotropyParity.horizontal_eq_of_vertical_zero E _ hVA,
    EvaluationIsotropyParity.horizontal_eq_of_vertical_zero E _ hVB]
  exact mixed_commutator E A B hA hB
end General

private theorem affine_derivative {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v w : W) : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
  simpa only [zero_add, one_smul, Pi.add_apply] using (hasDerivAt_const (0 : ℝ) v).add
    ((hasDerivAt_id (0 : ℝ)).smul_const w)

section Quaternionic
open Quaternion QuaternionicEvaluationPair QuaternionicCompactIsotropy

/-- The derivative is constructed from the literal degree-one evaluator. -/
-- Review role: SUPPORT | EvaluationJetCommutator.quaternionicJet
def quaternionicJet (x : ℍ) : Carrier →L[ℝ] ℍ := evaluation x - evaluation 0

private theorem jet_apply (x : ℍ) (v : Carrier) : quaternionicJet x v = x * v 1 := by
  change (v 0 + x * v 1) - (v 0 + 0 * v 1) = _
  simp

/-- This is an operator-norm derivative of the evaluated sections, not a
separately specified jet on the labels. -/
-- Review role: MAIN | EvaluationJetCommutator.quaternionic_evaluation_derivative
theorem quaternionic_evaluation_derivative (x : ℍ) :
    HasDerivAt (fun t : ℝ => evaluation (t • x)) (quaternionicJet x) 0 := by
  have he : (fun t : ℝ => evaluation (t • x)) =
      (fun t : ℝ => evaluation 0 + t • quaternionicJet x) := by
    funext t
    apply ContinuousLinearMap.ext
    intro v
    change v 0 + (t • x) * v 1 = (v 0 + 0 * v 1) + t • quaternionicJet x v
    rw [jet_apply]
    simp
  rw [he]
  exact affine_derivative (evaluation 0) (quaternionicJet x)

/-- The full quaternionic mixed first jet retains x star(y), including its
antisymmetric imaginary part. -/
-- Review role: MAIN | EvaluationJetCommutator.quaternionic_mixed_jet
theorem quaternionic_mixed_jet (x y v : ℍ) :
    quaternionicJet x ((quaternionicJet y).adjoint v) = (x * star y) * v := by
  simp only [quaternionicJet, map_sub, ContinuousLinearMap.sub_apply]
  simp_rw [evaluation_contraction]
  simp only [star_zero, mul_zero, add_zero, one_mul]
  noncomm_ring

/-- The label direction -star(x) matches the horizontal matrix convention
already used by the compact carrier. The bracket is compressed using the
calculated evaluation adjoint, with no chosen value representation. -/
-- Review role: MAIN | EvaluationJetCommutator.quaternionic_bracket_compression
theorem quaternionic_bracket_compression (x y v : ℍ) :
    quaternionicJet (-star x) ((quaternionicJet (-star y)).adjoint v) -
      quaternionicJet (-star y) ((quaternionicJet (-star x)).adjoint v) =
    -evaluation 0 (WithLp.toLp 2 ((blockBracket x y).mulVec
      (WithLp.ofLp ((evaluation 0).adjoint v)))) := by
  rw [quaternionic_mixed_jet, quaternionic_mixed_jet, bracket_formula,
    evaluation_adjoint]
  have he (c : Carrier) : evaluation 0 c = c 0 := by
    change c 0 + 0 * c 1 = c 0
    simp
  rw [he]
  change _ = -(!![star y * x - star x * y, 0; 0, y * star x - x * star y].mulVec
    (![v, star 0 * v])) 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  noncomm_ring

/-- The actual first jet has no value-frame component at the origin. -/
-- Review role: MAIN | EvaluationJetCommutator.quaternionic_vertical_zero
theorem quaternionic_vertical_zero (x : ℍ) :
    (quaternionicJet x).comp (evaluation 0).adjoint = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, quaternionicJet,
    ContinuousLinearMap.sub_apply, evaluation_contraction, evaluation_contraction]
  simp
end Quaternionic
end Drk.FPL.EvaluationJetCommutator
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
