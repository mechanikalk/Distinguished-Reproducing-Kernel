import Drk.Papers.NoFreeParameters.ResponseGap

/-! The jointly consistent response example is NOT a full DRK realization.
In particular these tests do not assert intrinsic generation or C4's integral.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.DRK.WholeStateResponse Drk.DRK.RecursiveResponse
open Drk.FPL.ResponseGap Drk.FPL.MetricReturn

-- The actual returned-kernel function has both zero derivative and zero
-- Hilbert gradient. The surviving state variation belongs to Σ′, not K.
example : HasFDerivAt (Drk.DRK.ReturnBalance.kernelReturn proposal)
    (0 : H →L[ℝ] ℝ) u := hasFDerivAt_const (1 : ℝ) u

example : HasGradientAt (Drk.DRK.ReturnBalance.kernelReturn proposal) (0 : H) u :=
  hasGradientAt_const u (1 : ℝ)

-- The extra direction changes only the produced-state component; it does not
-- change K or prevent the next state from being admitted in this example.
example : fderiv ℝ (realizedPair proposal) u extra = (0, -extra) ∧
    -extra ≠ 0 ∧ domain.admitted (proposal.successor u) := by
  refine ⟨actual_pair_response u extra, ?_, ?_⟩
  · apply neg_ne_zero.mpr
    intro h
    apply extra_not_cyclic
    exact ⟨0, by simp [h]⟩
  · exact neg_ne_zero.mpr u_ne_zero

-- The actual response used for the generator/phase balance is the derivative
-- of the SAME state action. Its intrinsic boundary interpretation is unproved.
example : response proposal u (-(Complex.I • u)) = Complex.I • u := by
  rw [response, (actual_derivative u).fderiv]
  simp

-- Initial and subsequent balances both have nonzero contributions, but their
-- signs reverse as the actual whole state is reproduced.
example : jointDerivative (-transport proposal 0 u extra, 0) = -1 ∧
    jointDerivative (0, phase (transport proposal 0 u extra)) = 1 := by
  simpa using extra_balances_forever 0

example : jointDerivative (-transport proposal 1 u extra, 0) = 1 ∧
    jointDerivative (0, phase (transport proposal 1 u extra)) = -1 := by
  simpa using extra_balances_forever 1

example : proposal.successor u ≠ u := by
  intro h
  have h0 := congrArg (fun v : H => (v 0).im) h
  norm_num [Drk.DRK.ClosureProposal.successor, proposal, u] at h0

example : proposal.successor (proposal.successor u) = u := by
  change -(-u) = u
  exact neg_neg u

example : ¬ Conclusions Complex.I u := not_joint_conclusions

-- Exercise the audited equivalence at this same example. The remaining
-- future-detection condition is false, rather than an unused theorem argument.
example : ¬ (∀ v : H, (¬ ∃ a : ℂ, a • u = v) →
    ∃ n, (0 : H →L[ℝ] ℝ) (transport proposal n u v) ≠ 0) := by
  have hi := Drk.FPL.RecursiveJoint.recursive_detection_iff_cyclicity (A := ℂ)
    proposal domain branch (fun s _ => (actual_derivative s).differentiableAt)
    (g := fun _ : H => (1 : ℝ)) (fun _ => (0 : H →L[ℝ] ℝ))
    (fun _ _ => rfl) (fun x _ => hasFDerivAt_const (1 : ℝ) x)
    u (LinearIsometry.id : H →ₗᵢ[ℝ] H) u all_variations
  intro h
  exact extra_not_cyclic ((hi.mp h) extra)

#print axioms Drk.FPL.RecursiveJoint.recursive_detection_iff_cyclicity
#print axioms u_ne_zero
#print axioms branch
#print axioms actual_derivative
#print axioms actual_pair_derivative
#print axioms actual_pair_response
#print axioms actual_metric
#print axioms all_variations
#print axioms return_formula
#print axioms joint_hasFDerivAt
#print axioms generator_contributions
#print axioms generator_response_ne_zero
#print axioms scalar_metric
#print axioms quadratic_euler_return
#print axioms dimensions_and_generation
#print axioms actual_update_is_euler_half_return
#print axioms actual_history
#print axioms transported_variation
#print axioms recursive_joint_balance
#print axioms extra_not_cyclic
#print axioms extra_outside_each_channel
#print axioms extra_balances_forever
#print axioms extra_survives_with_nonzero_balance
#print axioms not_joint_conclusions
