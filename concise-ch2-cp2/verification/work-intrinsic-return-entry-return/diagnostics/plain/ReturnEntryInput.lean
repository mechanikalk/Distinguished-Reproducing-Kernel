prelude
import Init.NotationExtra

/- A self-contained statement of the input. All local abbreviations
   expand to relations on the original type. -/
namespace Concise.ReturnInput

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
  let turn (D : X → X → Prop) (x y : X) :=
    D x y ∧ (∀ a, ∃ b, D b a) ∧
    (∀ {a b c d}, D a c → D b d → Q a b → Q c d) ∧
    ∃ B : X → X → Prop, B y x ∧ (∀ a, ∃ b, B a b) ∧
      (∀ {a b c d}, B a c → B b d → Q a b → Q c d) ∧
      motion (fun a c => ∃ b, D a b ∧ B b c)
  let step (e o : X) (M : X → X → Prop) :=
    ((∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧
      ∀ {k x y u v}, ¬ (∀ w, ¬ Q k w) → M x u → M y v → same k x y → same k u v) ∧
    M o e ∧ ∀ x y, M x y → Q x e ∨ ∃ t, axis e t ∧ Q y t
  let frame (e o : X) (M : X → X → Prop) :=
    (∀ x y, Q x y → Q y x) ∧ step e o M ∧
    (∃ f D, quiet e f ∧ turn D f e ∧
      (∀ a, axis e a → a=o ∨ ∃ H J, pair H J ∧
        (∃ x y u v, D x u ∧ D y v ∧ hit H x y ∧ equal x y u v) ∧
        ∀ z, (∀ u v, hit H e u → J u v → Q z v) → z=a) ∧
      ∀ x u, M x u → Q x e → ∃ a V, turn V x a ∧ aligned e a ∧
        (quiet f u → ∀ y v, M y v → Q y e → quiet f v →
          ∃ b, turn V y b ∧ aligned e b)) ∧
    (∃ t, ¬ equal e t t e) ∧ (∃ G, pair G G ∧ hit G e e)
  ∃ e o M, frame e o M ∧
    ∀ D, pair D D → ∀ y u v, D e u → D y v → equal e y u v

#print axioms datum
end Concise.ReturnInput
