import Init

set_option autoImplicit false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-- Compare the outputs of two movements in either order on the
    blank and the reference. Repetition is tested on one target at
    a time, with no prescribed common corner or scalar probes. -/
def hs_exact_exchange {X : Type} (Q : X → X → Prop) (e o : X) :=
  let blank (x : X) := ∀ y, ¬ Q x y
  let along (x y : X) := ∃ z, (x=z ∨ ¬ ∃ t, Q x t ∧ Q z t) ∧ ∀ t, Q z t ↔ Q y t
  let triple (x y z : X) :=
    (along x y ∧ along x z ∧ along y z) ∨ ∃ t, Q x t ∧ Q y t ∧ Q z t
  let motion (H : X → X → Prop) :=
    (∀ x, ∃ y, H x y) ∧ (∀ y, ∃ x, H x y) ∧
    ∀ {x y}, H x y → ∀ k, along k x ↔ along k y
  let pair (H J : X → X → Prop) := motion H ∧ motion J ∧
    ∀ {a b c d}, H a c → J b d → Q a b → Q c d
  (∀ x y, Q x y → Q y x) ∧ blank o ∧
  (∃ x y, along x y ∧ Q x y) ∧ (∃ b, ¬ along e b) ∧
  (∀ x, Q x e → ∃ (a : X) (V : X → X → Prop), V x a ∧ along e a ∧
    (∀ u, ∃ v, V u v) ∧ (∀ v, ∃ u, V u v) ∧
    ∀ {u v p q}, V u p → V v q → (Q u v ↔ Q p q)) ∧
  (∀ a, along e a → blank a ∨ ∃ H J u, pair H J ∧ H e u ∧ H u a) ∧
  (∀ H J A B, pair H J → pair A B → ∀ x u y v z, (x=e ∨ x=o) →
    H x u → A u y → A x v → H v z → z=y) ∧
  ∃ G : X → X → Prop, G o e ∧ (∀ x, ∃ u, G x u) ∧ (∀ u, ∃ x, G x u) ∧
    ∀ {x y z a b c}, G x a → G y b → G z c → (triple x y z ↔ triple a b c)

#print axioms hs_exact_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
