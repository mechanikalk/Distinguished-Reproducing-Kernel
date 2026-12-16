prelude
import Init.NotationExtra

/- A self-contained statement of the input. All local abbreviations
   expand to relations on the original type. -/
namespace Concise.ContactInput

def datum {X : Type} (Q : X → X → Prop) : Prop :=
  let axis (x y : X) := x=y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ w, axis k w → (Q x w ↔ Q y w)
  let aligned (k y : X) := ∃ z, axis k z ∧ ∀ w, Q z w ↔ Q y w
  let quiet (k x : X) := ∀ t, axis k t → ¬ Q x t
  let motion (T : X → X → Prop) :=
    (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧
    ∀ {x y}, T x y → ∀ k, aligned k x ↔ aligned k y
  let pair (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → Q x y → Q u v
  let hit (H : X → X → Prop) (x y : X) := ∃ z, H x z ∧ Q z y
  let equal (x y u v : X) := ∀ H J, pair H J → (hit H x y ↔ hit H u v)
  let turn (D : X → X → Prop) :=
    (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
    ∀ {x y u v}, D x u → D y v → (Q x y ↔ Q u v)
  let shift (M : X → X → Prop) :=
    (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧
    ∀ {k x y u v}, ¬ (∀ w, ¬ Q k w) → M x u → M y v → same k x y → same k u v
  let returns (e : X) (D : X → X → Prop) :=
    ∀ x u v, D e u → D x v → equal e x u v
  let frame (e o : X) (M : X → X → Prop) :=
    (∀ x y, Q x y → Q y x) ∧ shift M ∧ M o e ∧
    (∀ a, axis e a → a=o ∨ ∃ H J x y, pair H J ∧ hit H e x ∧ J x y ∧
      ∀ z, aligned e z → Q z y → z=a) ∧
    ∃ f D, quiet e f ∧ turn D ∧ D f e ∧ returns e D ∧
      ∀ x u, M x u → (∃ t, axis e t ∧ Q u t) ∨ Q x e ∧
        ((axis e x ∧ equal e e x x) ∨
          ∃ t a V, axis f t ∧ Q u t ∧ turn V ∧ V x a ∧ axis e a)
  ∃ e o M, frame e o M ∧ ∀ D, pair D D → returns e D

#print axioms datum
end Concise.ContactInput
