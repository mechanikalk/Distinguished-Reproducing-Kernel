import Drk.Papers.NoFreeParameters.BoundaryLineConnections

open Drk.DRK Drk.FPL.BoundaryInvariantLine Drk.FPL.BoundaryLineConnections
open Filter Topology

noncomputable section

-- A unique output may supply an invariant unoriented line even when the
-- symmetry reverses every nonzero vector in that line.
example : Invariant (fun _ : Unit => (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ))
    (⊤ : Submodule ℝ ℝ) := by
  exact readout_invariant_of_specification
    (fun _ : Unit => LinearEquiv.neg ℝ)
    (fun (_ : Unit) (y : Unit) => y = ())
    (fun hx hy => hx.trans hy.symm)
    (fun _ s => s) (fun _ y => y) (by intro g s y h; exact h)
    (s := ()) (y := ()) (fun _ => rfl) rfl
    (fun _ => ⊤) (fun _ _ _ _ => Submodule.mem_top)

private def constantPresentations : Analytic.Presentations ℝ (ℝ × ℝ) ℕ where
  presentation _ := Unit
  nonempty _ := inferInstance
  value _ _ _ := (1, 0)

private def constantProposal : ClosureProposal ℝ ℝ where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries _ _ := True
  action _ := some (1, 0)

private theorem constantRealizes :
    Analytic.Realizes constantPresentations atTop constantProposal := by
  intro s y
  constructor
  · intro h
    have heq : (1, 0) = y := Option.some.inj h
    intro p
    rw [← heq]
    exact tendsto_const_nhds
  · intro h
    have heq : (1, 0) = y := tendsto_nhds_unique tendsto_const_nhds (h ())
    change some (1, 0) = some y
    rw [heq]

-- A fully supplied, nonempty presentation family exercises the actual-output
-- bridge. It does not manufacture covariance or rank from Realizes alone.
example : Invariant (fun _ : Unit => (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ))
    (⊤ : Submodule ℝ ℝ) := by
  exact actual_readout_invariant
    (fun _ : Unit => LinearEquiv.neg ℝ)
    constantPresentations atTop constantProposal constantRealizes
    (fun _ => Equiv.refl ℝ) (fun _ => Homeomorph.refl (ℝ × ℝ))
    (fun _ _ => Equiv.refl Unit) (fun _ _ _ _ => rfl)
    (s := 0) (y := (1, 0)) (fun _ => rfl) rfl
    (fun _ => ⊤) (fun _ _ _ _ => Submodule.mem_top)

-- Here the line is constructed from an actual nonzero real scalar functional,
-- rather than supplied as an assumed one-dimensional readout.
example : HasInvariantLine (fun _ : Unit => LinearEquiv.refl ℝ ℝ) := by
  apply line_of_scalar_response (fun _ : Unit => LinearIsometryEquiv.refl ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ)
  · intro h
    have h1 := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) h
    norm_num at h1
  · intro _ _
    rfl

#print axioms readout_invariant_of_specification
#print axioms specified_rank_one_output_excluded
#print axioms actual_readout_invariant
#print axioms actual_rank_one_output_excluded
#print axioms line_of_scalar_response
#print axioms scalar_response_zero
