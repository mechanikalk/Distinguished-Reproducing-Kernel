import Drk.Papers.NoFreeParameters.GeneratedConstructionIdentification

/-!
Logicality over the complete CURRENT reproductive construction.
`Datum` selects only the compactness sign and the index type for section content.
There are no independent basis, action, domain or carriage fields. All are read
from the same evaluated construction and its complete reproductive specification.
This is the concrete realization already proved in the recent Lean, not a new
axiomatization of every possible LCD or an interpretation of logical authority.
No state-growth condition is imposed.
-/

noncomputable section
namespace Drk.Logicality

universe u

/-- Parameters of the existing complete construction, not independently chosen
pieces of a closure proposal. Both signs and all indexed content are retained. -/
-- Review role: MAIN | Logicality.Datum
structure Datum where
  compact : Bool
  Index : Type u

namespace Datum

open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.ReproductiveSpecificationSymmetry
open scoped Drk.FPL.ActualStateTopology

abbrev State (D : Datum) := Drk.FPL.GlobalReturnSuccessor.State D.compact D.Index
abbrev Basis := Drk.FPL.GlobalReturnSuccessor.Kernel

def construction (D : Datum) :=
  Drk.FPL.GeneratedConstructionIdentification.construction D.compact D.Index

def proposal (D : Datum) := gluedProposal D.compact D.Index

def basis (D : Datum) : Basis := D.proposal.kernel

def action (D : Datum) : D.State → Option (Basis × D.State) := D.proposal.action

def successor (D : Datum) : D.State → D.State := D.proposal.successor

/-- Full defining relation: companion equations, both kernel fields, phase,
direction and EVERY finite expansion of EVERY indexed section. -/
def Output (D : Datum) (s : D.State) (y : Basis × D.State) : Prop := Specification s y

/-- Domain is read from existence of a complete specified output. -/
def Admissible (D : Datum) (s : D.State) : Prop := ∃ y, D.Output s y

/-- Exact reproductive event retains the FULL specification. -/
def Event (D : Datum) (s t : D.State) : Prop := D.Output s (D.basis, t)

def Reproduces (D : Datum) (s : D.State) : Prop := ∃ t, D.Event s t

def AdmissionFailure (D : Datum) (s : D.State) : Prop := ¬ D.Admissible s

def ReproductionFailure (D : Datum) (s : D.State) : Prop :=
  D.Admissible s ∧ ¬ D.Reproduces s

variable (D : Datum)

/-- The proposal is the existing unique-limit evaluated construction on ALL
inputs. No identification hypothesis or admission filter is supplied by a caller. -/
-- Review role: BRIDGE | Logicality.Datum.proposal_eq_evaluated
theorem proposal_eq_evaluated : D.proposal = D.construction.proposal Filter.atTop :=
  (Drk.FPL.GeneratedConstructionIdentification.proposal_eq_actual D.compact D.Index).symm

theorem action_eq_evaluated : D.action =
    (D.construction.proposal Filter.atTop).action :=
  congrArg DRK.ClosureProposal.action D.proposal_eq_evaluated

theorem basis_ne_zero : D.basis ≠ 0 := D.proposal.kernel_ne_zero

theorem admissible_iff (s : D.State) :
    D.Admissible s ↔ GluedAdmitted D.compact D.Index s := by
  constructor
  · rintro ⟨y, hy⟩
    exact hy.1
  · intro hs
    exact ⟨_, actual_output_satisfies hs⟩

/-- Admission is exactly the existing carriage criterion, with no new filter. -/
theorem admissible_iff_carriage (s : D.State) :
    D.Admissible s ↔ D.proposal.properlyCarries D.basis s := D.admissible_iff s

/-- Identifies the graph with the same computed action; does not weaken Output. -/
theorem output_iff_action (s : D.State) (y : Basis × D.State) :
    D.Output s y ↔ D.Admissible s ∧ D.action s = some y := by
  rw [admissible_iff]
  exact specification_iff_actual_output s y

/-- The whole defining relation is linked to the existing common evaluation
limit, rather than replaced by an unrelated tuple-valued action. -/
theorem output_iff_evaluated_limit (s : D.State) (y : Basis × D.State) :
    D.Output s y ↔ D.Admissible s ∧
      D.construction.presentations.StableAt Filter.atTop s y := by
  change Specification s y ↔ D.Admissible s ∧
    (Drk.FPL.GeneratedConstructionIdentification.construction D.compact D.Index).presentations.StableAt
      Filter.atTop s y
  rw [admissible_iff, Drk.FPL.GeneratedConstructionIdentification.presentations_eq]
  exact specification_iff_presentation_limit s y

theorem output_basis {s : D.State} {y : Basis × D.State} (h : D.Output s y) :
    y.1 = D.basis := (exact_return_and_admission h).1

theorem output_admissible {s : D.State} {y : Basis × D.State} (h : D.Output s y) :
    D.Admissible y.2 := (D.admissible_iff _).mpr (exact_return_and_admission h).2

theorem output_unique {s : D.State} {x y : Basis × D.State}
    (hx : D.Output s x) (hy : D.Output s y) : x = y :=
  Drk.FPL.ReproductiveSpecificationSymmetry.output_unique hx hy

theorem exists_unique_output {s : D.State} (hs : D.Admissible s) :
    ∃! y, D.Output s y :=
  (recursive_specification D.compact D.Index).2.1 s ((D.admissible_iff s).mp hs)

theorem nonempty : ∃ s, D.Admissible s := by
  obtain ⟨s, hs⟩ := (recursive_specification D.compact D.Index).1
  exact ⟨s, (D.admissible_iff s).mpr hs⟩

/-- Both admission and continued reproduction are conclusions of the same
construction. No separately stipulated admissible set is accepted. -/
-- Review role: MAIN | Logicality.Datum.admissible_iff_reproduces
theorem admissible_iff_reproduces (s : D.State) : D.Admissible s ↔ D.Reproduces s := by
  constructor
  · rintro ⟨⟨k, t⟩, h⟩
    have hk : k = D.basis := D.output_basis h
    subst k
    exact ⟨t, h⟩
  · rintro ⟨t, h⟩
    exact ⟨_, h⟩

/-- Prior production supplies the reverse direction of the same domain. -/
theorem admissible_iff_prior_event (s : D.State) :
    D.Admissible s ↔ ∃ p, D.Event p s := by
  constructor
  · intro hs
    exact (recursive_specification D.compact D.Index).2.2.2 s
      ((D.admissible_iff s).mp hs)
  · rintro ⟨p, h⟩
    exact D.output_admissible h

theorem event_endpoints {s t : D.State} (h : D.Event s t) :
    D.Admissible s ∧ D.Admissible t := ⟨⟨_, h⟩, D.output_admissible h⟩

theorem event_iff_exact_action (s t : D.State) :
    D.Event s t ↔ D.Admissible s ∧ D.action s = some (D.basis, t) ∧ D.Admissible t := by
  constructor
  · intro h
    exact ⟨(D.event_endpoints h).1, ((D.output_iff_action s _).mp h).2,
      (D.event_endpoints h).2⟩
  · intro h
    exact (D.output_iff_action s _).mpr ⟨h.1, h.2.1⟩

theorem event_output_unique {s t r : D.State} (ht : D.Event s t) (hr : D.Event s r) :
    t = r := congrArg Prod.snd (D.output_unique ht hr)

theorem admitted_carries {s : D.State} (hs : D.Admissible s) :
    D.proposal.properlyCarries D.basis s :=
  (gluedDomain D.compact D.Index).carries ((D.admissible_iff s).mp hs)

theorem admitted_internal_basis {s : D.State} (hs : D.Admissible s) :
    s.kernelIn = D.basis := ((D.admissible_iff s).mp hs).1

/-- In a complete solution there is no admitted forward failure. Rejected
candidates must be tested against the same full requirements, not substituted. -/
theorem reproductionFailure_impossible (s : D.State) : ¬ D.ReproductionFailure s :=
  fun h => h.2 ((D.admissible_iff_reproduces s).mp h.1)

theorem admissionFailure_iff_not_reproduces (s : D.State) :
    D.AdmissionFailure s ↔ ¬ D.Reproduces s :=
  not_congr (D.admissible_iff_reproduces s)

end Datum
end Drk.Logicality
