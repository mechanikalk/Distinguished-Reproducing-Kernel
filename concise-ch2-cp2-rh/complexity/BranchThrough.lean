import RHPolarSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook

variable {X : Type} {Q R : X → X → Prop}

/-- Whole-row agreement fixes exactly one row of Q. Each of its names
    gives the same reading for every subsequent table with the same views. -/
theorem branch_row (r : SameViews Q R) (x : X) :
    ∃ y, (∀ a, R x a ↔ Q y a) ∧
      (∀ z, (∀ a, R x a ↔ Q z a) ↔ SameRow Q y z) ∧
      ∀ z, (∀ a, R x a ↔ Q z a) → ∀ S, SameViews Q S →
        ∀ t, ReadThrough Q R S x t ↔ S z t := by
  obtain ⟨y,xy⟩ := views_row (views_reverse r) x
  exact ⟨y,xy,fun _ => ⟨fun xz a => (xy a).symm.trans (xz a),
    fun yz a => (xy a).trans (yz a)⟩,fun _ xz _ s _ => views_through s xz⟩

/-- One inverse reverses all whole-row matches simultaneously. The
    description of the possible names and readings works in both directions. -/
theorem branch_through (sym : ∀ a b, Q a b → Q b a) (r : SameViews Q R) :
    (∀ S, SameViews Q S → SameViews Q (ReadThrough Q R S)) ∧
    ∃ T, SameViews Q T ∧
      (∀ x y, (∀ a, R x a ↔ Q y a) ↔ (∀ a, T y a ↔ Q x a)) ∧
      (∀ x, ∃ y, (∀ a, R x a ↔ Q y a) ∧
        (∀ z, (∀ a, R x a ↔ Q z a) ↔ SameRow Q y z) ∧
        ∀ z, (∀ a, R x a ↔ Q z a) → ∀ S, SameViews Q S →
          ∀ t, ReadThrough Q R S x t ↔ S z t) ∧
      (∀ y, ∃ x, (∀ a, T y a ↔ Q x a) ∧
        (∀ z, (∀ a, T y a ↔ Q z a) ↔ SameRow Q x z) ∧
        ∀ z, (∀ a, T y a ↔ Q z a) → ∀ S, SameViews Q S →
          ∀ t, ReadThrough Q T S y t ↔ S z t) := by
  obtain ⟨T,t,rt,tr⟩ := views_inverse sym r
  refine ⟨fun _ s => views_product sym r s,T,t,?_,branch_row r,branch_row t⟩
  intro x y
  exact ⟨fun xy a => (views_through t xy).symm.trans (rt x a),
    fun yx a => (views_through r yx).symm.trans (tr y a)⟩

#print axioms branch_row
#print axioms branch_through
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
