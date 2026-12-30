import RHIncidenceTests

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

variable {X : Type}

/-- Compare the cell in the opposite order with the marked cell. -/
def PathValue (Q : X → X → Prop) (e x y a : X) :=
  Contact.A Q e a ∧ PathMatch Q e y x e a

/-- A nonzero multiplier is the image of the reference. A blank
    multiplier returns a blank. This acts on arbitrary points. -/
def PathMul (Q : X → X → Prop) (e a x y : X) :=
  ((∀ t, ¬ Q a t) ∧ (∀ t, ¬ Q y t)) ∨
    (ContactPath Q e a e a ∧ ContactPath Q e a x y)

/-- Find a live perpendicular f with a unique common reading d.
    Read x, y and the proposed sum against every t. These must be
    the readings of e, f and d against a single point r. -/
def PathSum (Q : X → X → Prop) (e x y z : X) :=
  ∃ f d, (∃ t, Q f t) ∧
    (∀ t, Contact.A Q e t → ¬ Q f t) ∧ (∀ t, Contact.A Q f t → ¬ Q e t) ∧
    Contact.Agree Q e d e ∧ Contact.Agree Q f d f ∧
    (∀ m, Contact.Agree Q e m e → Contact.Agree Q f m f → Contact.Row Q m d) ∧
    ∀ t, ∃ r, PathMatch Q e t x r e ∧ PathMatch Q e t y r f ∧ PathMatch Q e t z r d

#print axioms PathValue
#print axioms PathMul
#print axioms PathSum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
