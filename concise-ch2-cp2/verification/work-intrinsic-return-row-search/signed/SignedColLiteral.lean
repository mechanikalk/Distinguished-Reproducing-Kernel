import Init

set_option autoImplicit false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

variable {X : Type}

/-- A triple on one radial line, or three rows with a common contact.
    No direction or witness is part of a true entry. -/
def hs_col (Q : X → X → Prop) (x y z : X) :=
  let radial (a b : X) := (∀ t, Q a t ↔ Q b t) ∨ ¬ ∃ t, Q a t ∧ Q b t
  (radial x y ∧ radial x z ∧ radial y z) ∨
    ∃ t, Q x t ∧ Q y t ∧ Q z t

/-- Exact symmetry of this one ternary relation, allowing repeated names. -/
def hs_col_action (Q G : X → X → Prop) :=
  (∀ x, ∃ u, G x u) ∧ (∀ u, ∃ x, G x u) ∧
    ∀ {x y z a b c}, G x a → G y b → G z c → (hs_col Q x y z ↔ hs_col Q a b c)

#print axioms hs_col
#print axioms hs_col_action
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
