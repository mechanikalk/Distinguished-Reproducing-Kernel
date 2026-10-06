import Drk.Papers.NoFreeParameters.ClosureConnections

#print axioms Drk.FPL.ClosureConnections.action_of_presentation_limit
#print axioms Drk.FPL.ClosureConnections.future_action_of_presentation_limit
#print axioms Drk.FPL.ClosureConnections.future_presentation_defect_excludes_admission
#print axioms Drk.FPL.ClosureConnections.admitted_orbit_curve_of_presentation_limits
#print axioms Drk.FPL.ClosureConnections.transport_cocycle
#print axioms Drk.FPL.ClosureConnections.orbit_property_of_step
#print axioms Drk.FPL.ClosureConnections.admitted_orbit_curve_of_linear_action
#print axioms Drk.FPL.ClosureConnections.admitted_variation_iterate_of_linear_action
#print axioms Drk.FPL.ClosureConnections.transport_return_of_actual_gram
#print axioms Drk.FPL.ClosureConnections.local_geometry_of_actual_gram
#print axioms Drk.FPL.ClosureConnections.joint_recursive_consequences_of_local_action
#print axioms Drk.FPL.ClosureConnections.scalar_kernel_has_nonzero_value
#print axioms Drk.FPL.ClosureConnections.operator_kernel_has_nonzero_value
#print axioms Drk.FPL.ClosureConnections.generated_kernel_phase_from_datum

/-! Interface regression only: two independently specified presentations,
one with a different finite prefix, realize a changing whole-state action.
This is not offered as a geometric DRK construction or a dimension example. -/

namespace ClosureConnectionsChecks

open Drk.DRK Drk.DRK.RecursiveResponse Drk.FPL.ClosureConnections Filter Topology

private def proposal : ClosureProposal ℝ ℝ where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun k s => k = 1 ∧ s ≠ 0
  action := fun s => some (1, -s)

private def presentations : Analytic.Presentations ℝ (ℝ × ℝ) ℕ where
  presentation := fun _ => Bool
  nonempty := fun _ => ⟨false⟩
  value := fun s p n => if p && decide (n = 0) then (2, s) else (1, -s)

private theorem presentation_limit (s : ℝ) (p : Bool) :
    Tendsto (presentations.value s p) atTop (𝓝 (1, -s)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp [presentations, Nat.ne_of_gt hn]

private theorem realizes : Analytic.Realizes presentations atTop proposal := by
  intro s output
  constructor
  · intro hout
    have he : (1, -s) = output := Option.some.inj hout
    subst output
    exact presentation_limit s
  · intro hstable
    have he : output = (1, -s) :=
      tendsto_nhds_unique (hstable false) (presentation_limit s false)
    subst output
    rfl

private def domain : proposal.AdmittedDomain where
  admitted := fun s => s ≠ 0
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun hs => ⟨rfl, hs⟩
  prior := by
    intro s hs
    refine ⟨-s, neg_ne_zero.mpr hs, ?_⟩
    simp [ClosureProposal.ExactReturn, proposal]

private theorem branch : domain.ReproductiveBranch where
  nonempty := ⟨1, one_ne_zero⟩
  continues := by
    intro s hs
    exact ⟨-s, hs, rfl, neg_ne_zero.mpr hs⟩

-- A finite presentation prefix need not itself equal the maintained kernel.
example : presentations.value 3 true 0 = (2, 3) := rfl

-- Calculate only one allowed presentation: C4 identifies the whole output.
example : proposal.action 3 = some (1, -3) :=
  action_of_presentation_limit presentations atTop proposal realizes
    ⟨_, rfl⟩ true (presentation_limit 3 true)

-- Exact kernel return does not force equality of the produced whole state.
example : proposal.successor 3 ≠ 3 := by
  norm_num [ClosureProposal.successor, proposal]

-- A single future event suffices; the computed whole successor is arbitrary.
example (next : ℝ) (p : presentations.presentation (orbit proposal 3 3))
    (hcalc : Tendsto (presentations.value (orbit proposal 3 3) p) atTop
      (𝓝 (2, next))) : False := by
  have hnot := future_presentation_defect_excludes_admission
    presentations atTop proposal realizes domain branch id 3 p hcalc
    (by norm_num [proposal])
  exact hnot (by norm_num [domain])

end ClosureConnectionsChecks
