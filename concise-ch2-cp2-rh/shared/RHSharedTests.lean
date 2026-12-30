import RHIncidencePath

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

variable {X : Type}

/-- For two rows sharing t, their outputs share some s retaining
    each direction of t. The witness can depend on both rows and
    both outputs. No second path or simultaneous choice occurs. -/
def KeepsShared (Q : X → X → Prop) (e a : X) :=
  (∀ x, ∃ u, ContactPath Q e a x u) ∧
  ∀ x y t u v, Q x t → Q y t → ContactPath Q e a x u → ContactPath Q e a y v →
    ∃ s, (∀ k, Contact.A Q k t → Contact.A Q k s) ∧ Q u s ∧ Q v s

/-- Repeat one comparison. The input asks for no companion. -/
def SharedReturn (Q : X → X → Prop) (e x : X) :=
  (∀ t, ¬ Q x t) ∨
  ∃ a u, KeepsShared Q e a ∧ ContactPath Q e a x u ∧ ContactPath Q e a u e

#print axioms KeepsShared
#print axioms SharedReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
