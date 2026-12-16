prelude
import Init.NotationExtra

namespace Concise.ContactInput

/-- Read two tables in the same units using only contacts between names.
    The marks, comparison tests and entry names all live on X. -/
def observe {X : Type} (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let blank (x : X) := ∀ t, ¬ Q x t
  let along (x y : X) := row x y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ t, along k t → (Q x t ↔ Q y t)
  let quiet (k y : X) := ∀ t, along k t → ¬ Q y t
  let step (x y u : X) := ∀ k, quiet k y → same k x u
  let test (B : X → X → Prop) :=
    (∀ x y u, step x y u → B x y → B u y) ∧
    (∀ x y v, step y x v → B x y → B x v) ∧
    ∀ x y, B x x → B y y
  let link (x y u v : X) := ∀ B, test B → B x y → B u v
  let read (T : X → X → Prop) (x z : X) :=
    ∀ k u v, T x u → T k v → link z k u v
  let cycle (Z : X → X → X → X → Prop) (x t : X) :=
    ∃ k i u v, Q i k ∧ Q u k ∧ Z x k i u ∧ Z t k u v ∧ row v i
  let action (Z : X → X → X → X → Prop) (x y v z : X) :=
    ∃ u, Z x y v u ∧ read (Z x y) u z
  let inverse (T : X → X → Prop) (z : X) :=
    (blank z ∧ read T e z) ∨ read T z e
  let allowed (Z : X → X → X → X → Prop) :=
    ∀ o, blank o →
    ((∀ x y v, ∃ u, Z x y v u) ∧
     (∀ k x a y v u b, ¬ blank k → Z x y v u → Z a y v b →
       same k x a → same k u b) ∧
     (∀ y v u, Z o y v u → row u v) ∧
     (∀ x y v k u t, Z x y v u → Z y x k t → (Q u k ↔ Q v t))) ∧
     ∀ n z, cycle Z e n → Z n e e z → blank z
  ∃ Z, allowed Z ∧
    (∀ x y z, K x y z ↔ read (action Z x y) e z) ∧
    (∀ x y z, L x y z ↔ ∃ t, cycle Z x t ∧ inverse (action Z t y) z)

#print axioms observe
end Concise.ContactInput
