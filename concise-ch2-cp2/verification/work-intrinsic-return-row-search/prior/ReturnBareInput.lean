prelude
import Init.NotationExtra

/- A standalone condition on one binary relation. All motion
   witnesses are existential. Only names are tested universally. -/
namespace Concise.ContactInput

def squares {X : Type} (Q : X → X → Prop) : Prop :=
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
  let shift (M : X → X → Prop) :=
    (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧ ∀ {k x y u v}, ¬ (∀ w, ¬ Q k w) →
      M x u → M y v → same k x y → same k u v
  ∃ e o M f D, (∀ x y, Q x y → Q y x) ∧ shift M ∧ M o e ∧
    (∀ t, axis e t → ¬ Q f t) ∧ turn D ∧ D f e ∧
    (∀ x u, M x u → (∃ t, axis e t ∧ Q u t) ∨ Q x e ∧
      (axis e x ∨ ∃ t a V, axis f t ∧ Q u t ∧ turn V ∧ V x a ∧ axis e a)) ∧
    (∀ {x y}, axis e x → row y x → y=x) ∧
    ∀ a, axis e a → a=o ∨
      ∃ H J i u v, pair H J ∧ H e i ∧ H i a ∧
        D e u ∧ D i v ∧ H u v ∧
        (M a o → ∃ j, H a j ∧ H j e) ∧
        ∀ b, axis e b → b=o ∨
          ∃ P T c, pair P T ∧ P e b ∧ P i c ∧ H b c

#print axioms squares
end Concise.ContactInput
