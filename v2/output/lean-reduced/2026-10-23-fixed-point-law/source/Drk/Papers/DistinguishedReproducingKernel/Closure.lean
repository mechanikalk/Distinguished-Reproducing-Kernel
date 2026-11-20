-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Init

/-!
DRK proposed revision, September 11, 2026, §§3–4.

An abstract interface for testing the structural closure requirements.
`action s = none` means there is no realized technical value at `s`.
Proper carriage is a realization-specific relation, not set membership.

Supplying these fields does NOT establish that the kernel generates the action,
that an analytic realization exists, or that any geometry/dimension is selected.
There is no input-to-output strict-growth or one-channel assumption.
-/

namespace Drk.DRK

universe u v

-- Review role: MAIN | Closure.ClosureProposal
structure ClosureProposal (Kernel : Type u) (State : Type v) [Zero Kernel] where
  kernel : Kernel
  kernel_ne_zero : kernel ≠ 0
  properlyCarries : Kernel → State → Prop
  action : State → Option (Kernel × State)

variable {Kernel : Type u} {State : Type v} [Zero Kernel]

namespace ClosureProposal

/-- The successor is the second component of this datum's actual action.
The zero fallback only totalizes the function outside its defined domain. -/
-- Review role: SUPPORT | Closure.successor
def successor [Zero State] (P : ClosureProposal Kernel State) (state : State) : State :=
  ((P.action state).map Prod.snd).getD 0

-- Review role: SUPPORT | Closure.successor_of_output
theorem successor_of_output [Zero State] (P : ClosureProposal Kernel State)
    {state next : State} {k : Kernel} (hout : P.action state = some (k, next)) :
    P.successor state = next := by
  simp [successor, hout]

-- Review role: SUPPORT | Closure.WellDefined
def WellDefined (P : ClosureProposal Kernel State) (s : State) : Prop :=
  ∃ output, P.action s = some output

/-- One exact kernel return. Admission and recursive closure are separate.
The whole successor is not required to equal, or differ from, its input. -/
-- Review role: MAIN | Closure.ExactReturn
abbrev ExactReturn (P : ClosureProposal Kernel State) (s t : State) : Prop :=
  P.action s = some (P.kernel, t)

/-- Admission records prior production; it does not assert forward closure. -/
-- Review role: MAIN | Closure.AdmittedDomain
structure AdmittedDomain (P : ClosureProposal Kernel State) where
  admitted : State → Prop
  wellDefined : ∀ {s}, admitted s → P.WellDefined s
  carries : ∀ {s}, admitted s → P.properlyCarries P.kernel s
  prior : ∀ {s}, admitted s →
    ∃ p, admitted p ∧ P.ExactReturn p s

variable {P : ClosureProposal Kernel State}

namespace AdmittedDomain

-- Review role: MAIN | Closure.Transition
def Transition (D : P.AdmittedDomain) (s t : State) : Prop :=
  D.admitted s ∧ P.ExactReturn s t ∧ D.admitted t

-- Review role: MAIN | Closure.Reproduces
def Reproduces (D : P.AdmittedDomain) (s : State) : Prop :=
  ∃ t, D.Transition s t

-- Review role: SUPPORT | Closure.successor_of_transition
theorem successor_of_transition [Zero State] (D : P.AdmittedDomain)
    {state next : State} (h : D.Transition state next) : P.successor state = next :=
  P.successor_of_output h.2.1

/-- Existence is a hypothesis of the history theorems, never a global axiom. -/
-- Review role: MAIN | Closure.ReproductiveBranch
structure ReproductiveBranch (D : P.AdmittedDomain) : Prop where
  nonempty : ∃ s, D.admitted s
  continues : ∀ {s}, D.admitted s → D.Reproduces s

end AdmittedDomain
end ClosureProposal
end Drk.DRK
