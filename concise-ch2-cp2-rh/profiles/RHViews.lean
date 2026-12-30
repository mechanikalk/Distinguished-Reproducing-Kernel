import Directions

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

variable {X : Type}

/-- Complete rows visible in direction k, computed in the table itself. -/
def VisibleRows (Q : X → X → Prop) (k : X) (p : X → Prop) : Prop :=
  ∃ x, Contact.A Q k x ∧ ∀ t, Q x t ↔ p t

/-- The sets of row and column readings agree in every direction. -/
def SameViews (Q R : X → X → Prop) : Prop :=
  (∀ k p, VisibleRows Q k p ↔ VisibleRows R k p) ∧
  (∀ k p, VisibleRows (fun a b => Q b a) k p ↔ VisibleRows (fun a b => R b a) k p)

/-- Joint projection uses a direction on which f is silent and k is not.
    There is no prescribed positive entry for the reading by k. -/
def ActiveLink (Q : X → X → Prop) (x y u v : X) : Prop :=
  ∀ B : X → X → Prop,
    (∀ e, Q e e → ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
      ∀ k r s a b, ¬ (∀ t, Contact.A Q e t → ¬ Q k t) → Contact.Agree Q f r s →
        Contact.A Q e a → Contact.A Q e b →
        Contact.Agree Q k r a → Contact.Agree Q k s b → (B r s ↔ B a b)) →
    (B x y ↔ B u v)

/-- Read R at x and look up the same complete row of Q in S.
    The match may have many names. The resulting entry is unambiguous. -/
def ReadThrough (Q R S : X → X → Prop) (x y : X) : Prop :=
  ∃ i, (∀ a, R x a ↔ Q i a) ∧ S i y

#print axioms VisibleRows
#print axioms SameViews
#print axioms ActiveLink
#print axioms ReadThrough
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
