import RHIncidencePath

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

variable {X : Type}

/-- Both positions in a comparison can be read before and after.
    The value of each comparison stays exactly the same. -/
def PathReturn (Q : X → X → Prop) (e a b : X) :=
  (∀ x, ∃ u v, ContactPath Q e a x u ∧ ContactPath Q e b x v) ∧
  (∀ x, ∃ u v, ContactPath Q e a u x ∧ ContactPath Q e b v x) ∧
  ∀ x y u v, ContactPath Q e a x u → ContactPath Q e b y v → (Q x y ↔ Q u v)

/-- Which direction is recovered by repeating the same comparison?
    All the variables here are points. -/
def PathAxis (Q : X → X → Prop) (e x : X) :=
  (∀ t, ¬ Q x t) ∨
  ∃ a b, PathReturn Q e a b ∧ ContactPath Q e a e a ∧ ContactPath Q e a a x

/-- Compare two cells using every possible image of the reference.
    No totality or preservation test is made inside this formula. -/
def PathMatch (Q : X → X → Prop) (e x y p q : X) :=
  ∀ a i j, ContactPath Q e a e a → ContactPath Q e a x i →
    ContactPath Q e a p j → (Q i y ↔ Q j q)

/-- Perpendicular comparison using the directions (4) and point paths. -/
def PathTurn (Q : X → X → Prop) (f e x u : X) :=
  (∀ t, Contact.A Q x t → ¬ Q u t) ∧
    ∀ p q, Q p f → Q q e → (∀ t, Contact.A Q p t → ¬ Q q t) → PathMatch Q e u q p x

#print axioms PathReturn
#print axioms PathAxis
#print axioms PathMatch
#print axioms PathTurn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
