import Directions

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

variable {X : Type}

/-- Two points share a test. The proposed outputs share another
    test in that very direction. Only points are quantified. -/
def SharedContact (Q : X → X → Prop) (e a x u : X) :=
  Contact.A Q x u ∧ ∃ t s, Q e t ∧ Q x t ∧ Contact.A Q t s ∧ Q a s ∧ Q u s

/-- Compare at most two shared contacts, starting at e and a.
    Blanks have no such path and correspond to blanks. -/
def ContactPath (Q : X → X → Prop) (e a x u : X) :=
  (∀ k, Contact.A Q k x ↔ Contact.A Q k u) ∧
    (((∀ t, ¬ Q x t) ∧ (∀ t, ¬ Q u t)) ∨
      ∃ z b, SharedContact Q e a z b ∧ SharedContact Q z b x u)

#print axioms SharedContact
#print axioms ContactPath
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
