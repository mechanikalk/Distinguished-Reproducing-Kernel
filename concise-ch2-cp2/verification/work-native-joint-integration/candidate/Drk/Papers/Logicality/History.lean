import Drk.Papers.Logicality.DRKBridge
import Drk.Papers.NoFreeParameters.SuccessiveReturnEvaluation

/-! Whole-state histories of the same complete reproductive datum, including
all returned kernels and section content. The actual four-return theorem is a
positive no-growth check using the existing construction, not an identity toy. -/

noncomputable section
namespace Drk.Logicality.Datum

open Drk.FPL.IntrinsicPhaseSuccessor
variable (D : Datum)

def orbit (n : ℕ) (s : D.State) : D.State := (D.successor^[n]) s

def IsHistory (history : ℕ → D.State) (returned : ℕ → Basis) : Prop :=
  ∀ n, D.Output (history n) (returned n, history (n + 1))

theorem successor_event {s : D.State} (hs : D.Admissible s) :
    D.Event s (D.successor s) :=
  (D.event_iff_drk _ _).mpr
    (DRK.RecursiveResponse.produced_transition D.proposal D.drkDomain D.drk_branch
      ((D.admissible_iff_drk s).mp hs))

theorem orbit_admissible {s : D.State} (hs : D.Admissible s) (n : ℕ) :
    D.Admissible (D.orbit n s) :=
  (D.admissible_iff_drk _).mpr
    (DRK.RecursiveResponse.orbit_admitted D.proposal D.drkDomain D.drk_branch
      ((D.admissible_iff_drk s).mp hs) n)

theorem orbit_event {s : D.State} (hs : D.Admissible s) (n : ℕ) :
    D.Event (D.orbit n s) (D.orbit (n + 1) s) := by
  simpa only [orbit, Function.iterate_succ_apply'] using
    D.successor_event (D.orbit_admissible hs n)

/-- Both state history and returned-basis history are uniquely supplied. -/
-- Review role: BRIDGE | Logicality.Datum.exists_unique_history
theorem exists_unique_history {s : D.State} (hs : D.Admissible s) :
    ∃! h : (ℕ → D.State) × (ℕ → Basis),
      h.1 0 = s ∧ D.IsHistory h.1 h.2 :=
  Drk.FPL.ConstructedUniqueness.exists_unique_history s ((D.admissible_iff s).mp hs)

theorem history_identification {s : D.State}
    (history : ℕ → D.State) (returned : ℕ → Basis) (hzero : history 0 = s)
    (hstep : D.IsHistory history returned) :
    history = (fun n => D.orbit n s) ∧ returned = fun _ => D.basis := by
  have hs : D.Admissible s := hzero ▸ ⟨_, hstep 0⟩
  exact Drk.FPL.ConstructedUniqueness.histories_unique history
    (fun n => D.orbit n s) returned (fun _ => D.basis) hzero hstep
    (fun n => D.orbit_event hs n)

/-- A proved cycle of the SAME complete construction. There is no growth,
state-change, monotonic-content or artificially increasing history premise. -/
-- Review role: MAIN | Logicality.Datum.four_returns
theorem four_returns {s : D.State} (hs : D.Admissible s) : D.orbit 4 s = s := by
  have hg := (D.admissible_iff s).mp hs
  have hf := own_sector D.compact D.Index hg
  change ((gluedProposal D.compact D.Index).successor^[4]) s = s
  rw [glued_orbit_eq_fixed D.compact D.Index s.phase s.direction hg.2.1 hg.2.2 hf]
  simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using
    Drk.FPL.SuccessiveReturnEvaluation.actual_four_successors
      D.compact D.Index s.phase s.direction hf

end Drk.Logicality.Datum
