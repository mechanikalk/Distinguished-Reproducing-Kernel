import Drk.Papers.NoFreeParameters.ReproductiveSpecificationSymmetry
import Drk.Papers.DistinguishedReproducingKernel.History

/-! The unique full history of the implemented reproductive specification.
The original proof includes both state history and returned-kernel history. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ConstructedUniqueness

open GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ReproductiveSpecificationSymmetry ActualSuccessorCovariance

/-- Any specified history has the maintained kernel at every event, and all
of its states remain admitted. Neither conclusion is an extra history input. -/
-- Review role: BRIDGE | ConstructedUniqueness.history_kernel_and_admission
theorem history_kernel_and_admission {compact : Bool} {Index : Type*}
    (history : ℕ → State compact Index) (returned : ℕ → Kernel)
    (hstep : ∀ n, Specification (history n) (returned n, history (n + 1))) (n : ℕ) :
    returned n = kernel compact 3 ∧ GluedAdmitted compact Index (history n) :=
  ⟨(exact_return_and_admission (hstep n)).1, (hstep n).1⟩

/-- Successive whole outputs, not merely kernel readouts, are forced by
recursion. The proposed returned-kernel sequence is allowed to be arbitrary. -/
-- Review role: MAIN | ConstructedUniqueness.history_eq_iterates
theorem history_eq_iterates {compact : Bool} {Index : Type*}
    {s : State compact Index} (history : ℕ → State compact Index)
    (returned : ℕ → Kernel) (hzero : history 0 = s)
    (hstep : ∀ n, Specification (history n) (returned n, history (n + 1)))
    (n : ℕ) : history n = ((gluedProposal compact Index).successor^[n]) s := by
  induction n with
  | zero => exact hzero
  | succ n ih =>
    have hout := congrArg Prod.snd
      (output_unique (hstep n) (actual_output_satisfies (hstep n).1))
    change history (n + 1) = _
    rw [Function.iterate_succ_apply', ← ih]
    exact hout

/-- Two specified histories with the same initial state agree in both the
entire state sequence and every returned kernel. -/
-- Review role: MAIN | ConstructedUniqueness.histories_unique
theorem histories_unique {compact : Bool} {Index : Type*}
    (history other : ℕ → State compact Index) (returned otherReturned : ℕ → Kernel)
    (hzero : history 0 = other 0)
    (hstep : ∀ n, Specification (history n) (returned n, history (n + 1)))
    (hother : ∀ n, Specification (other n) (otherReturned n, other (n + 1))) :
    history = other ∧ returned = otherReturned := by
  constructor
  · funext n
    exact (history_eq_iterates history returned hzero hstep n).trans
      (history_eq_iterates other otherReturned rfl hother n).symm
  · funext n
    exact (history_kernel_and_admission history returned hstep n).1.trans
      (history_kernel_and_admission other otherReturned hother n).1.symm

/-- The full recursive solution consists of its state history and returned
kernel history. There is exactly one such solution for each admitted input. -/
-- Review role: MAIN | ConstructedUniqueness.exists_unique_history
theorem exists_unique_history {compact : Bool} {Index : Type*}
    (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    ∃! h : (ℕ → State compact Index) × (ℕ → Kernel),
      h.1 0 = s ∧ ∀ n, Specification (h.1 n) (h.2 n, h.1 (n + 1)) := by
  let history := fun n => ((gluedProposal compact Index).successor^[n]) s
  have hstep : ∀ n, Specification (history n) (kernel compact 3, history (n + 1)) := by
    intro n
    apply (specification_iff_actual_output _ _).mpr
    exact ⟨DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs n,
      DRK.RecursiveResponse.orbit_output (gluedProposal compact Index)
        (gluedDomain compact Index) (glued_branch compact Index) hs n⟩
  refine ⟨(history, fun _ => kernel compact 3), ⟨rfl, hstep⟩, ?_⟩
  intro h hh
  have he := histories_unique h.1 history h.2 (fun _ => kernel compact 3) hh.1 hh.2 hstep
  exact Prod.ext he.1 he.2

end Drk.FPL.ConstructedUniqueness
