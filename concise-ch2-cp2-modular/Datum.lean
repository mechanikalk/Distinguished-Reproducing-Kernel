import Init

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
