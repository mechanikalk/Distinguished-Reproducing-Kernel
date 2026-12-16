prelude
import Init.NotationExtra

/- A standalone condition on one binary relation. A single paired
   motion P serves the whole reference axis. -/
namespace Concise.ContactInput

def phase {X : Type} (Q : X → X → Prop) : Prop :=
  let axis (x y : X) := x=y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let same (k x y : X) := ∀ w, axis k w → (Q x w ↔ Q y w)
  let aligned (k y : X) := ∃ z, axis k z ∧ row z y
  let motion (T : X → X → Prop) :=
    (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧ ∀ {x y}, T x y → ∀ k, aligned k x ↔ aligned k y
  let pair (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → Q x y → Q u v
  let turn (D : X → X → Prop) :=
    (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧ ∀ {x y u v}, D x u → D y v → (Q x y ↔ Q u v)
  let seen (B : X → X → Prop) (x u : X) := ∀ t, B x t ↔ Q u t
  let twice (A : X → X → Prop) (x y : X) := ∃ z, A x z ∧ A z y
  ∃ e o B f D, (∀ x y, Q x y → Q y x) ∧
    ((∀ x, ∃ u, seen B x u) ∧ (∀ u, ∃ x, seen B x u) ∧
      ∀ {k x y t}, axis k t → same k x y → B x t → B y t) ∧ seen B o e ∧
    (∀ t, axis e t → ¬ Q f t) ∧ turn D ∧ D f e ∧
    (∀ x, (∃ t, axis e t ∧ B x t) ∨ Q x e ∧
      (axis e x ∨ ∃ t a V, axis f t ∧ B x t ∧ turn V ∧ V x a ∧ axis e a)) ∧
    ∃ P, (∀ x y t, aligned e x → aligned e y → Q x t → Q y t → x=y) ∧
      (∃ T i j, pair P T ∧ P e i ∧ T j e ∧ i≠j) ∧
      ∀ a, axis e a → a=o ∨
        ∃ H J i u v, pair H J ∧ H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧
          (Q a e → twice H a e) ∧
          ∃ b c d z, twice J b e ∧ P b c ∧ twice H c z ∧ twice J d a ∧ P d z

#print axioms phase
end Concise.ContactInput
