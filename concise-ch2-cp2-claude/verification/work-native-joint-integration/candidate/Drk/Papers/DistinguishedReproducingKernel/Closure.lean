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

-- Review role: SUPPORT | Closure.exactReturn_wellDefined
theorem exactReturn_wellDefined (P : ClosureProposal Kernel State)
    {s t : State} (h : P.ExactReturn s t) : P.WellDefined s :=
  ⟨(P.kernel, t), h⟩

/-- Two outputs of one input agree; this does not identify input and output. -/
-- Review role: SUPPORT | Closure.exactReturn_output_unique
theorem exactReturn_output_unique (P : ClosureProposal Kernel State)
    {s t u : State} (ht : P.ExactReturn s t) (hu : P.ExactReturn s u) : t = u :=
  congrArg Prod.snd (Option.some.inj (ht.symm.trans hu))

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

/-- DRK §4: unequal first components cannot describe the same exact output. -/
-- Review role: MAIN | Closure.kernel_drift_excludes_transition
theorem kernel_drift_excludes_transition (D : P.AdmittedDomain)
    {s t u : State} {k : Kernel}
    (hout : P.action s = some (k, t)) (hne : k ≠ P.kernel) :
    ¬ D.Transition s u := by
  intro h
  have hp : (k, t) = (P.kernel, u) := Option.some.inj (hout.symm.trans h.2.1)
  exact hne (congrArg Prod.fst hp)

/-- DRK §4: exact kernel return still needs output admission. -/
-- Review role: SUPPORT | Closure.reproduces_iff_output_admitted
theorem reproduces_iff_output_admitted (D : P.AdmittedDomain)
    {s t : State} (hs : D.admitted s)
    (hout : P.action s = some (P.kernel, t)) :
    D.Reproduces s ↔ D.admitted t := by
  constructor
  · rintro ⟨u, hu⟩
    have htu : t = u := P.exactReturn_output_unique hout hu.2.1
    exact htu.symm ▸ hu.2.2
  · intro ht
    exact ⟨t, hs, hout, ht⟩

-- Review role: MAIN | Closure.transition_carries_both
theorem transition_carries_both (D : P.AdmittedDomain)
    {s t : State} (h : D.Transition s t) :
    P.properlyCarries P.kernel s ∧ P.properlyCarries P.kernel t :=
  ⟨D.carries h.1, D.carries h.2.2⟩

-- Review role: MAIN | Closure.output_without_proper_carriage_excludes_transition
theorem output_without_proper_carriage_excludes_transition (D : P.AdmittedDomain)
    {s t : State} (h : ¬ P.properlyCarries P.kernel t) :
    ¬ D.Transition s t := fun ht => h (D.carries ht.2.2)

-- Review role: SUPPORT | Closure.transition_output_unique
theorem transition_output_unique (D : P.AdmittedDomain)
    {s t u : State} (ht : D.Transition s t) (hu : D.Transition s u) : t = u :=
  P.exactReturn_output_unique ht.2.1 hu.2.1

end AdmittedDomain

/-- The closed-domain requirements, with exact return defined only once.
Well-definedness is derived from forward reproduction, not an additional input.
The equivalence preserves the weaker admitted-domain API used before a branch
has been established. It neither constructs an analytic realization nor adds
an axiom asserting that such a domain exists. -/
-- Review role: MAIN | Closure.recursiveClosure_iff
theorem recursiveClosure_iff (P : ClosureProposal Kernel State) (A : State → Prop) :
    (∃ D : P.AdmittedDomain, D.admitted = A ∧ D.ReproductiveBranch) ↔
      (∃ s, A s) ∧
      (∀ {s}, A s → P.properlyCarries P.kernel s) ∧
      (∀ {s}, A s → ∃ p, A p ∧ P.ExactReturn p s) ∧
      (∀ {s}, A s → ∃ t, P.ExactReturn s t ∧ A t) := by
  constructor
  · rintro ⟨D, rfl, B⟩
    refine ⟨B.nonempty, D.carries, D.prior, ?_⟩
    intro s hs
    obtain ⟨t, ht⟩ := B.continues hs
    exact ⟨t, ht.2⟩
  · rintro ⟨hne, hcarry, hprior, hnext⟩
    let D : P.AdmittedDomain := {
      admitted := A
      wellDefined := fun hs => by
        obtain ⟨t, ht, _⟩ := hnext hs
        exact P.exactReturn_wellDefined ht
      carries := hcarry
      prior := hprior }
    refine ⟨D, rfl, hne, ?_⟩
    intro s hs
    obtain ⟨t, hout, ht⟩ := hnext hs
    exact ⟨t, hs, hout, ht⟩

end ClosureProposal
end Drk.DRK
