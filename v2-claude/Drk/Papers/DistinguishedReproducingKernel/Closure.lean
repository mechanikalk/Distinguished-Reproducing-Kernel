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

structure ClosureProposal (Kernel : Type u) (State : Type v) [Zero Kernel] where
  kernel : Kernel
  kernel_ne_zero : kernel ≠ 0
  properlyCarries : Kernel → State → Prop
  action : State → Option (Kernel × State)

variable {Kernel : Type u} {State : Type v} [Zero Kernel]

namespace ClosureProposal

def WellDefined (P : ClosureProposal Kernel State) (s : State) : Prop :=
  ∃ output, P.action s = some output

/-- Admission records prior production; it does not assert forward closure. -/
structure AdmittedDomain (P : ClosureProposal Kernel State) where
  admitted : State → Prop
  wellDefined : ∀ {s}, admitted s → P.WellDefined s
  carries : ∀ {s}, admitted s → P.properlyCarries P.kernel s
  prior : ∀ {s}, admitted s →
    ∃ p, admitted p ∧ P.action p = some (P.kernel, s)

variable {P : ClosureProposal Kernel State}

namespace AdmittedDomain

def Transition (D : P.AdmittedDomain) (s t : State) : Prop :=
  D.admitted s ∧ P.action s = some (P.kernel, t) ∧ D.admitted t

def Reproduces (D : P.AdmittedDomain) (s : State) : Prop :=
  ∃ t, D.Transition s t

/-- Existence is a hypothesis of the history theorems, never a global axiom. -/
structure ReproductiveBranch (D : P.AdmittedDomain) : Prop where
  nonempty : ∃ s, D.admitted s
  continues : ∀ {s}, D.admitted s → D.Reproduces s

/-- DRK §4: unequal first components cannot describe the same exact output. -/
theorem kernel_drift_excludes_transition (D : P.AdmittedDomain)
    {s t u : State} {k : Kernel}
    (hout : P.action s = some (k, t)) (hne : k ≠ P.kernel) :
    ¬ D.Transition s u := by
  intro h
  have hp : (k, t) = (P.kernel, u) := Option.some.inj (hout.symm.trans h.2.1)
  exact hne (congrArg Prod.fst hp)

/-- DRK §4: exact kernel return still needs output admission. -/
theorem reproduces_iff_output_admitted (D : P.AdmittedDomain)
    {s t : State} (hs : D.admitted s)
    (hout : P.action s = some (P.kernel, t)) :
    D.Reproduces s ↔ D.admitted t := by
  constructor
  · rintro ⟨u, hu⟩
    have hp : (P.kernel, t) = (P.kernel, u) :=
      Option.some.inj (hout.symm.trans hu.2.1)
    have htu : t = u := congrArg Prod.snd hp
    exact htu.symm ▸ hu.2.2
  · intro ht
    exact ⟨t, hs, hout, ht⟩

theorem transition_carries_both (D : P.AdmittedDomain)
    {s t : State} (h : D.Transition s t) :
    P.properlyCarries P.kernel s ∧ P.properlyCarries P.kernel t :=
  ⟨D.carries h.1, D.carries h.2.2⟩

theorem output_without_proper_carriage_excludes_transition (D : P.AdmittedDomain)
    {s t : State} (h : ¬ P.properlyCarries P.kernel t) :
    ¬ D.Transition s t := fun ht => h (D.carries ht.2.2)

theorem transition_output_unique (D : P.AdmittedDomain)
    {s t u : State} (ht : D.Transition s t) (hu : D.Transition s u) : t = u :=
  congrArg Prod.snd (Option.some.inj (ht.2.1.symm.trans hu.2.1))

end AdmittedDomain
end ClosureProposal
end Drk.DRK
