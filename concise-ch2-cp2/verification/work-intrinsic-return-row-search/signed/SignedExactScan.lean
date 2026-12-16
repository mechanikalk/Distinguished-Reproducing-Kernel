import Init

set_option autoImplicit false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-- Only one binary relation is given. A probe for a name on the
    reference line can be a contact or a direction. Each probe has
    to pick out that very name when all candidates are tested. -/
def hs_exact_scan {X : Type} (Q : X → X → Prop) (e o : X) :=
  let blank (x : X) := ∀ y, ¬ Q x y
  let along (x y : X) := ∃ z, (x=z ∨ ¬ ∃ t, Q x t ∧ Q z t) ∧ ∀ t, Q z t ↔ Q y t
  let triple (x y z : X) :=
    (along x y ∧ along x z ∧ along y z) ∨ ∃ t, Q x t ∧ Q y t ∧ Q z t
  let motion (H : X → X → Prop) :=
    (∀ x, ∃ y, H x y) ∧ (∀ y, ∃ x, H x y) ∧
    ∀ {x y}, H x y → ∀ k, along k x ↔ along k y
  let step (v x y : X) := ∃ H J, (motion H ∧ motion J ∧
    ∀ {a b c d}, H a c → J b d → Q a b → Q c d) ∧ H x y ∧ J v e
  (∀ x y, Q x y → Q y x) ∧ blank o ∧
  (∀ x, along e x →
    (∃ t, along e t ∧ ∀ y, along e y → (Q y t ↔ y=x)) ∨
    (∃ t, ∀ y, along e y → (along t y ↔ y=x))) ∧
  (∀ x, Q x e → ∃ (a : X) (V : X → X → Prop), V x a ∧ along e a ∧
    (∀ u, ∃ v, V u v) ∧ (∀ v, ∃ u, V u v) ∧
    ∀ {u v p q}, V u p → V v q → (Q u v ↔ Q p q)) ∧
  (∀ a b, along e a → along e b → blank a ∨ blank b ∨
    ∃ u v p q t, step v e u ∧ step v u a ∧ step q e p ∧ step q p b ∧
      step v p t ∧ step q u t) ∧
  ∃ G : X → X → Prop, G o e ∧ (∀ x, ∃ u, G x u) ∧ (∀ u, ∃ x, G x u) ∧
    ∀ {x y z a b c}, G x a → G y b → G z c → (triple x y z ↔ triple a b c)

#print axioms hs_exact_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
