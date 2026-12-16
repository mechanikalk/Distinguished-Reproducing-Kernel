prelude
import Init.NotationExtra

/- Only the contacts between names are used. There is no equality
   of names and no test for unique representatives. -/
namespace Concise.ContactInput

def rows {X : Type} (Q : X → X → Prop) : Prop :=
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let along (x y : X) := row x y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ w, along k w → (Q x w ↔ Q y w)
  let motion (T : X → X → Prop) :=
    (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧ ∀ {x y}, T x y → ∀ k, along k x ↔ along k y
  let pair (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → Q x y → Q u v
  let turn (D : X → X → Prop) :=
    (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧ ∀ {x y u v}, D x u → D y v → (Q x y ↔ Q u v)
  let shift (M : X → X → Prop) :=
    (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧ ∀ {k x y u v}, ¬ (∀ w, ¬ Q k w) →
      M x u → M y v → same k x y → same k u v
  let twice (A : X → X → Prop) (x y : X) := ∃ z, A x z ∧ A z y
  ∃ e o f M D P, (∀ x y, Q x y → Q y x) ∧ shift M ∧ M o e ∧
    (∀ t, along e t → ¬ Q f t) ∧ turn D ∧ D f e ∧
    (∀ x u, M x u → (∃ t, along e t ∧ Q u t) ∨ Q x e ∧
      (along e x ∨ ∃ t a V, along f t ∧ Q u t ∧ turn V ∧ V x a ∧ along e a)) ∧
    (∃ T i j, pair P T ∧ P e i ∧ T j e ∧ ¬ row i j) ∧
    ∀ a, along e a → row a o ∨
      ∃ H J i u v, pair H J ∧ H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧
        (Q a e → twice H a e) ∧
        ∃ b c d z, twice J b e ∧ P b c ∧ twice H c z ∧ twice J d a ∧ P d z

#print axioms rows
end Concise.ContactInput
