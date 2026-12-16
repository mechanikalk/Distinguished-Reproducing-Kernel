import Drk.Papers.Logicality.Core
import Mathlib.Logic.Relation

/-! Event presentation of the complete datum. Domain and rules are derived;
there is no independently supplied domain/rule pair or compatibility surrogate.
This is a presentation of reproductive histories, not a new propositional logic
or an interpretation of the paper's internal logical-authority assertions. -/

namespace Drk.Logicality.Datum

variable (D : Datum)

/-- The rule relation is precisely the full reproductive specification. -/
def Rule (s t : D.State) : Prop := D.Event s t

def Derives (s t : D.State) : Prop := Relation.ReflTransGen D.Rule s t

def FormalClosure (s : D.State) : Prop := ∃ p, D.Admissible p ∧ D.Derives p s

theorem rule_endpoints {s t : D.State} (h : D.Rule s t) :
    D.Admissible s ∧ D.Admissible t := D.event_endpoints h

theorem rule_serial {s : D.State} (hs : D.Admissible s) : ∃ t, D.Rule s t :=
  (D.admissible_iff_reproduces s).mp hs

theorem rule_predecessor {s : D.State} (hs : D.Admissible s) : ∃ p, D.Rule p s :=
  (D.admissible_iff_prior_event s).mp hs

theorem rule_functional {s t r : D.State} (ht : D.Rule s t) (hr : D.Rule s r) :
    t = r := D.event_output_unique ht hr

theorem derivation_admissible {s t : D.State} (hs : D.Admissible s)
    (h : D.Derives s t) : D.Admissible t := by
  induction h with
  | refl => exact hs
  | tail _ hstep _ => exact (D.rule_endpoints hstep).2

/-- Zero-step and positive derivations both retain actual continuation. -/
theorem derivation_reproduces {s t : D.State} (hs : D.Admissible s)
    (h : D.Derives s t) : D.Reproduces t :=
  (D.admissible_iff_reproduces t).mp (D.derivation_admissible hs h)

theorem formalClosure_iff_admissible (s : D.State) :
    D.FormalClosure s ↔ D.Admissible s := by
  constructor
  · rintro ⟨p, hp, hps⟩
    exact D.derivation_admissible hp hps
  · intro hs
    exact ⟨s, hs, .refl⟩

end Drk.Logicality.Datum
