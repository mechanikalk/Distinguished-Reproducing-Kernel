import Drk.Papers.DistinguishedReproducingKernel.WholeStateResponse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Content-chart tests of the action-to-response bridge. These proposals do not
claim intrinsic generation or furnish counterexamples to the full DRK datum.
-/

noncomputable section
open Drk.DRK Drk.DRK.WholeStateResponse Filter Topology

private def chartProposal {E : Type*} [Zero E] (f : E → E) : ClosureProposal ℝ E where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ s => s ≠ 0
  action := fun s => some (1, f s)

-- The response is actually computed from a nonlinear produced-state action.
example : response (chartProposal (fun x : ℝ => x ^ 2)) 2 1 = 4 := by
  rw [response_eq_of_local_action _ (Eventually.of_forall (fun _ => rfl))]
  change (fderiv ℝ ((id : ℝ → ℝ) ^ 2) 2) 1 = 4
  rw [((hasDerivAt_id (2 : ℝ)).pow 2).hasFDerivAt.fderiv]
  norm_num

-- The absent technical values on x ≤ 0 do not affect the derivative at x = 1.
private def partialProposal : ClosureProposal ℝ ℝ where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ s => s ≠ 0
  action := fun x => if 0 < x then some (1, x) else none

example : response partialProposal 1 = ContinuousLinearMap.id ℝ ℝ := by
  rw [response_eq_of_local_action partialProposal (f := id) (by
    filter_upwards [isOpen_Ioi.mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    change (if 0 < x then some ((1 : ℝ), x) else none) = some (1, x)
    exact if_pos hx)]
  exact fderiv_id

-- A nontrivial isometric update has a full two-dimensional response. Exact
-- first-component return and a canonical derivative do not shrink this chart.
private abbrev Two := ℝ × ℝ
private def flipProposal : ClosureProposal ℝ Two := chartProposal (fun x => -x)

private theorem flip_differentiable (s : Two) :
    DifferentiableAt ℝ (flipProposal.successor) s := by
  change DifferentiableAt ℝ (fun x : Two => -x) s
  fun_prop

private theorem flip_metric (s : Two) : ∀ᶠ x in 𝓝 s,
    ‖flipProposal.successor x - flipProposal.successor s‖ = ‖x - s‖ := by
  apply Eventually.of_forall
  intro x
  change ‖-x - -s‖ = ‖x - s‖
  rw [neg_sub_neg, norm_sub_rev]

example : Module.finrank ℝ (responseSpace flipProposal (1, 0) ⊤) = 2 := by
  rw [response_space_finrank flipProposal (flip_differentiable _) (flip_metric _)]
  simp [Two]

-- The derivative of the actual pair has zero kernel variation and nonzero
-- produced-state variation, rather than zero derivative of the entire action.
example : fderiv ℝ (realizedPair flipProposal) (1, 0) (1, 0) = (0, (-1, 0)) := by
  have hp := pair_response flipProposal (flip_differentiable (1, 0))
    (Eventually.of_forall (fun x => ⟨-x, rfl⟩))
  rw [hp.fderiv]
  have hr : response flipProposal (1, 0) = -ContinuousLinearMap.id ℝ Two := by
    apply response_unique
    change HasFDerivAt (fun x : Two => -x) (-ContinuousLinearMap.id ℝ Two) (1, 0)
    exact (hasFDerivAt_id (1, 0)).neg
  simp [hr]

-- C1 predecessor admission is used, not omitted, in the idempotent-action test.
private def identityProposal : ClosureProposal ℝ ℝ := chartProposal id

private def nonzeroDomain : identityProposal.AdmittedDomain where
  admitted := fun x => x ≠ 0
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun h => h
  prior := fun h => ⟨_, h, rfl⟩

example : identityProposal.successor 1 = 1 :=
  admitted_fixed_of_idempotent identityProposal nonzeroDomain (fun _ => rfl) one_ne_zero

example : response identityProposal 1 = ContinuousLinearMap.id ℝ ℝ := by
  apply response_identity_of_open_admission identityProposal nonzeroDomain (fun _ => rfl)
  exact isOpen_ne.mem_nhds one_ne_zero

#print axioms Drk.DRK.ClosureProposal.successor_of_output
#print axioms Drk.DRK.ClosureProposal.AdmittedDomain.successor_of_transition
#print axioms response_eq_of_local_action
#print axioms hasResponse_of_local_action
#print axioms response_unique
#print axioms response_eq_of_stable_presentations
#print axioms pair_response
#print axioms pair_response_of_branch
#print axioms derivative_norm_of_local_distance
#print axioms response_norm_preserved
#print axioms response_injective
#print axioms response_space_finrank
#print axioms derivative_mem_of_local_increments
#print axioms response_space_le_of_local_increments
#print axioms exhaustion_of_actual_action
#print axioms gram_return_of_transition
#print axioms response_of_gram_action
#print axioms response_metric_of_gram_action
#print axioms phase_survives_gram_action
#print axioms admitted_fixed_of_idempotent
#print axioms response_identity_of_open_admission
