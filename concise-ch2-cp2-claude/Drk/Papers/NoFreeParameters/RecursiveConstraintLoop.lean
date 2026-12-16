import Drk.Papers.NoFreeParameters.ClosureConnections

/-!
Unfold the existing recursive constraint space across successive reproductions.
The response at the produced state is the one composed with the current
response. No new state, independently chosen transport, state periodicity,
two-term return, or scalar pair structure is introduced.

These are structural identities of the existing response iteration. The
existing admitted-variation theorem connects this constraint space to actual
admitted responses under its verified derivative hypotheses. Computing its
size, or proving regeneration of a particular test after two events, remains
a construction calculation; neither is inferred from this unfolding alone.
-/

noncomputable section
namespace Drk.FPL.RecursiveConstraintLoop

open Drk.DRK Drk.DRK.WholeStateResponse Drk.DRK.RecursiveResponse

variable {Kernel E G : Type*} [Zero Kernel]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem transport_from_successor (P : ClosureProposal Kernel E)
    (s : E) (n : ℕ) :
    transport P (n + 1) s =
      (transport P n (P.successor s)).comp (response P s) := by
  simpa [orbit, transport] using ClosureConnections.transport_cocycle P s n 1

omit [NormedSpace ℝ E] in
private theorem orbit_from_successor (P : ClosureProposal Kernel E)
    (s : E) (n : ℕ) : orbit P (n + 1) s = orbit P n (P.successor s) :=
  Function.iterate_succ_apply P.successor n s

/-- The entire recursive constraint family is recovered from its current
test and the same family's constraints at the actual produced state. -/
-- Review role: BRIDGE | RecursiveConstraintLoop.constraintSpace_step
theorem constraintSpace_step (P : ClosureProposal Kernel E)
    (C : E → E →L[ℝ] G) (s : E) :
    recursiveConstraintSpace P C s =
      LinearMap.ker (C s).toLinearMap ⊓
        (recursiveConstraintSpace P C (P.successor s)).comap
          (response P s).toLinearMap := by
  ext v
  simp only [recursiveConstraintSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Submodule.mem_inf,
    Submodule.mem_comap]
  constructor
  · intro h
    refine ⟨h 0, fun n => ?_⟩
    have hn := h (n + 1)
    rw [orbit_from_successor, transport_from_successor] at hn
    exact hn
  · rintro ⟨hzero, hnext⟩ n
    cases n with
    | zero => exact hzero
    | succ n =>
      rw [orbit_from_successor, transport_from_successor]
      exact hnext n

/-- Two coupled events: first test, transported second test, and the entire
renewed constraint family after both events. No whole-state two-cycle is used. -/
-- Review role: BRIDGE | RecursiveConstraintLoop.constraintSpace_two_steps
theorem constraintSpace_two_steps (P : ClosureProposal Kernel E)
    (C : E → E →L[ℝ] G) (s : E) :
    recursiveConstraintSpace P C s =
      LinearMap.ker (C s).toLinearMap ⊓
        (LinearMap.ker (C (P.successor s)).toLinearMap ⊓
          (recursiveConstraintSpace P C (P.successor (P.successor s))).comap
            (response P (P.successor s)).toLinearMap).comap
          (response P s).toLinearMap := by
  rw [constraintSpace_step P C s, constraintSpace_step P C (P.successor s)]

/-- Any family that obeys its current test and renews itself through the
actual response obeys every recursive test. The family need not be chosen at
an initial time; both clauses hold simultaneously at all states. -/
-- Review role: BRIDGE | RecursiveConstraintLoop.closed_family_le_constraintSpace
theorem closed_family_le_constraintSpace (P : ClosureProposal Kernel E)
    (C : E → E →L[ℝ] G) (V : E → Submodule ℝ E)
    (htest : ∀ s, V s ≤ LinearMap.ker (C s).toLinearMap)
    (hrenew : ∀ s, V s ≤ (V (P.successor s)).comap (response P s).toLinearMap)
    (s : E) : V s ≤ recursiveConstraintSpace P C s := by
  intro v hv
  have htransport : ∀ n, transport P n s v ∈ V (orbit P n s) := by
    intro n
    induction n with
    | zero => exact hv
    | succ n ih =>
      have h := hrenew (orbit P n s) ih
      simpa only [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
        transport, ContinuousLinearMap.comp_apply, orbit,
        Function.iterate_succ_apply'] using h
  simp only [recursiveConstraintSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  intro n
  exact htest (orbit P n s) (htransport n)

end Drk.FPL.RecursiveConstraintLoop
