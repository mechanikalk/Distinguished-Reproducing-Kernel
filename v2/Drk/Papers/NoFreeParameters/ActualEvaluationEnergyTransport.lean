import Drk.Papers.NoFreeParameters.GlobalReturnRealization
import Drk.Papers.NoFreeParameters.KernelEvaluationCommutant

/-!
The SAME reproductive section operator transports the complete local
evaluation-adjoint family, with coefficient exactly one. The identity is
calculated from its already verified action on all kernel sections and all
section evaluations; no independent Hilbert transport or scalar action is
introduced. Its inverse transports the same family in reverse.

On the actual ball domain, both the label bijection and its coordinate action
come from the calculated shared return. Only the analytic realization of the
maintained canonical kernel is supplied. This connects that constructed return
to the full RKHS energy family, not an unspecified H/O symmetry family or a
two-term formula on the entire section representation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualEvaluationEnergyTransport

open GlobalReturnRealization GlobalReturnSuccessor KernelEvaluationCommutant

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    (compact : Bool) (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    (coord : X → Vec) (F : X ≃ X)
    (hcoord : ∀ x, coord (F x) = (sharedReturn δ ν).mulVec (coord x))
    (hK : ∀ z w, RKHS.kernel H z w 1 = KernelJetCarrier.kernel compact 3 (coord z) (coord w))

/-- Exact local energy covariance for the actual full section operator.
The label and vector actions are supplied by the same shared return. -/
-- Review role: MAIN | ActualEvaluationEnergyTransport.sectionOperator_energy
theorem sectionOperator_energy (x : X) (f : H) :
    sectionOperator compact δ ν hδ hν coord F hcoord hK (energy x f) =
      energy (F x) (sectionOperator compact δ ν hδ hν coord F hcoord hK f) := by
  rw [energy_apply, map_smul, sectionOperator_section, energy_apply,
    sectionOperator_apply, F.symm_apply_apply]

/-- The inverse of that SAME constructed operator supplies backward local
covariance. No second independently chosen transport is assumed. -/
-- Review role: BRIDGE | ActualEvaluationEnergyTransport.sectionOperator_inverse_energy
theorem sectionOperator_inverse_energy (x : X) (f : H) :
    (sectionOperator compact δ ν hδ hν coord F hcoord hK).symm (energy (F x) f) =
      energy x ((sectionOperator compact δ ν hδ hν coord F hcoord hK).symm f) := by
  apply (sectionOperator compact δ ν hδ hν coord F hcoord hK).injective
  rw [LinearIsometryEquiv.apply_symm_apply, sectionOperator_energy,
    LinearIsometryEquiv.apply_symm_apply]

/-- The finite return and its full section representation satisfy these
identities jointly. Q is skew and unitary, so its square is -I; T is its
section lift, and no scalar quadratic is imposed on that larger operator. -/
-- Review role: MAIN | ActualEvaluationEnergyTransport.joint_return_energy_certificate
theorem joint_return_energy_certificate :
    let Q := sharedReturn δ ν
    let T := sectionOperator compact δ ν hδ hν coord F hcoord hK
    Q.conjTranspose = -Q ∧ Q.conjTranspose * Q = 1 ∧
      Q * Q = -1 ∧ Q.det = 1 ∧
      (∀ z w, KernelJetCarrier.kernel compact 3 (Q.mulVec z) (Q.mulVec w) =
        KernelJetCarrier.kernel compact 3 z w) ∧
      (∀ x f, T (energy x f) = energy (F x) (T f)) := by
  dsimp only
  refine ⟨KernelJetGenerator.tangentGenerator_skew _ _,
    sharedReturn_unitary δ ν hδ hν, ?_, sharedReturn_det_one δ ν hδ hν, ?_,
    sectionOperator_energy compact δ ν hδ hν coord F hcoord hK⟩
  · exact CarriedAnchorFrame.tangentGenerator_square hδ hν
  · exact KernelSectionTransport.kernel_unitary_invariant compact 3 _
      (sharedReturn_unitary δ ν hδ hν)

section Ball

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H ChartBall ℂ]

/-- Both directions and full label coverage are calculated on the actual
ball. F, its inverse, and the scalar energy weight are not extra inputs. -/
-- Review role: MAIN | ActualEvaluationEnergyTransport.ball_energy_transport
theorem ball_energy_transport (compact : Bool) (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    (hK : ∀ z w : ChartBall, RKHS.kernel H z w 1 =
      KernelJetCarrier.kernel compact 3 z.val w.val) :
    let F := ballEquiv δ ν hδ hν
    let T := sectionOperator compact δ ν hδ hν Subtype.val F
      (ball_coordinates δ ν hδ hν) hK
    Function.Bijective F ∧
      (∀ x f, T (energy x f) = energy (F x) (T f)) ∧
      (∀ x f, T.symm (energy (F x) f) = energy x (T.symm f)) := by
  dsimp only
  exact ⟨(ballEquiv δ ν hδ hν).bijective,
    sectionOperator_energy compact δ ν hδ hν Subtype.val _ _ hK,
    sectionOperator_inverse_energy compact δ ν hδ hν Subtype.val _ _ hK⟩

end Ball

end Drk.FPL.ActualEvaluationEnergyTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
