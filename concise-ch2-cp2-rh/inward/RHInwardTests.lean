import RHIncidencePath

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

variable {X : Type}

/-- Each slot has an answer. A contact must give a contact. -/
def SendsContacts (Q : X → X → Prop) (e a b : X) :=
  (∀ x, ∃ u v, ContactPath Q e a x u ∧ ContactPath Q e b x v) ∧
  ∀ x y u v, ContactPath Q e a x u → ContactPath Q e b y v → Q x y → Q u v

/-- Repeat the first comparison from the point being tested to
    the unit. No inverse, surjectivity or reflection test occurs. -/
def ReachesUnit (Q : X → X → Prop) (e x : X) :=
  (∀ t, ¬ Q x t) ∨
  ∃ a b u, SendsContacts Q e a b ∧ ContactPath Q e a x u ∧ ContactPath Q e a u e

#print axioms SendsContacts
#print axioms ReachesUnit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
