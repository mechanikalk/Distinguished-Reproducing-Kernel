import Drk.Papers.DistinguishedReproducingKernel.ReturnBalance
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Tests of the stationarity/balance implication and its converse. These are
calculus/interface examples, not claimed intrinsically generated DRK models.
-/

noncomputable section
open Drk.DRK Drk.DRK.ReturnBalance Filter Topology

private def identityProposal : ClosureProposal ℝ ℝ where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ _ => True
  action := fun s => some (1, s)

private def wholeChart : identityProposal.AdmittedDomain where
  admitted := fun _ => True
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun _ => trivial
  prior := fun _ => ⟨_, trivial, rfl⟩

-- A genuine zero-gradient statement, with the derivative witnessed rather
-- than mathlib's zero default at nondifferentiable points.
example (s : ℝ) : HasGradientAt (kernelReturn identityProposal) 0 s := by
  simpa using return_hasGradientAt_zero identityProposal (ContinuousLinearMap.id ℝ ℝ)
    (s := s) (Eventually.of_forall (fun x => ⟨x, rfl⟩))

-- Global stationarity and an exact anchor recover the reproductive branch
-- when well-definedness and renewed admission are already established.
private theorem recoveredBranch : wholeChart.ReproductiveBranch := by
  apply branch_of_stationary_return identityProposal wholeChart
    (show IsOpen {x : ℝ | True} from isOpen_univ)
    (show IsPreconnected {x : ℝ | True} from isPreconnected_univ)
    (fun _ _ => return_hasFDerivAt_zero _
      (Eventually.of_forall (fun x => ⟨x, rfl⟩)))
    (a := 0) trivial rfl
  intro x _
  trivial

-- Nonlinear internal terms have nonzero derivatives 4 and -4 at s=2,
-- although their combined actual kernel return stays exactly 1.
example :
    let dJoint : ℝ × ℝ →L[ℝ] ℝ :=
      ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
    dJoint (4, 0) + dJoint (0, -4) = 0 := by
  let dH : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ 4
  let dV : ℝ →L[ℝ] ℝ := -dH
  let dJoint : ℝ × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hH : HasFDerivAt (fun x : ℝ => x ^ 2) dH 2 := by
    have h := ((hasDerivAt_id (2 : ℝ)).pow 2).hasFDerivAt
    norm_num at h
    exact h
  have hV : HasFDerivAt (fun x : ℝ => 1 - x ^ 2) dV 2 := by
    simpa only [zero_sub] using (hasFDerivAt_const (1 : ℝ) (2 : ℝ)).sub hH
  have hJoint : HasFDerivAt (fun x : ℝ × ℝ => x.1 + x.2) dJoint (4, -3) :=
    dJoint.hasFDerivAt
  have hbalance := branch_balance identityProposal wholeChart recoveredBranch
    (s := 2) (Eventually.of_forall (fun _ => trivial))
    (horizontal := fun x : ℝ => x ^ 2) (phase := fun x => 1 - x ^ 2)
    (joint := fun x : ℝ × ℝ => x.1 + x.2)
    (Eventually.of_forall (fun x => by
      change (1 : ℝ) = x ^ 2 + (1 - x ^ 2)
      ring)) hH hV (by convert hJoint using 1; norm_num) (1 : ℝ)
  have hh : dH 1 = 4 := by simp [dH]
  have hv : dV 1 = -4 := by simp [dV, hh]
  rw [hh, hv] at hbalance
  exact hbalance

-- Stationarity alone leaves the constant value undetermined. A constant
-- wrong kernel has zero derivative but cannot furnish the exact anchor.
private def driftProposal : ClosureProposal ℝ ℝ where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ _ => True
  action := fun s => some (2, s)

example (s : ℝ) : HasFDerivAt (kernelReturn driftProposal) (0 : ℝ →L[ℝ] ℝ) s :=
  hasFDerivAt_const 2 s

example (s : ℝ) : kernelReturn driftProposal s ≠ driftProposal.kernel := by
  change (2 : ℝ) ≠ 1
  norm_num

-- A stationary point is weaker than stationarity throughout a chart.
example : HasDerivAt (fun x : ℝ => 1 + x ^ 2) 0 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1

example : (fun x : ℝ => 1 + x ^ 2) 1 ≠ 1 := by norm_num

#print axioms kernelReturn_of_output
#print axioms return_hasFDerivAt_zero
#print axioms return_hasFDerivAt_zero_of_branch
#print axioms return_hasGradientAt_zero
#print axioms stationary_balance
#print axioms branch_balance
#print axioms horizontal_nonzero_of_balance
#print axioms exact_return_of_stationary
#print axioms branch_of_stationary_return
