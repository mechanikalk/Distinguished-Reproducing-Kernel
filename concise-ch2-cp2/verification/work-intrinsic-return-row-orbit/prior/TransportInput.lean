prelude
import Init.NotationExtra

namespace Concise.ContactInput

/-- The value carried by neutral, direction-preserving operations. -/
def shiftBy {X : Type} (Q : X → X → Prop) (x y z : X) :=
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let blank (x : X) := ∀ t, ¬ Q x t
  let along (x y : X) := row x y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ t, along k t → (Q x t ↔ Q y t)
  ∃ T : X → X → X → Prop,
    (∀ a b, ∃ c, T a b c) ∧
    (∀ o, blank o → ∀ a, T o a a ∧ T a o a) ∧
    (∀ k a b c d i j, ¬ blank k → same k a b → same k c d → T a c i → T b d j → same k i j) ∧
    T x y z

/-- Move all the labels in one column argument and preserve the entire row. -/
def translateAll {X : Type} (Q : X → X → Prop) (b x u : X) :=
  ∀ k j, shiftBy Q k b j → (Q x k ↔ Q u j)

/-- Compare two cells after each common paired motion. -/
def matched {X : Type} (Q : X → X → Prop) (x k y l : X) :=
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let along (x y : X) := row x y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let motion (T : X → X → Prop) :=
    (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧ ∀ {x y}, T x y → ∀ k, along k x ↔ along k y
  let pair (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → Q x y → Q u v
  ∀ H J, pair H J → ∀ i j, H k i → H l j → (Q x i ↔ Q y j)

/-- The scalar line at a unit mark, specified before arithmetic. -/
def complexRow {X : Type} (Q : X → X → Prop) (e x : X) :=
  (∀ t, Q e t ↔ Q x t) ∨ ¬ ∃ k, Q e k ∧ Q x k

/-- Real scalars are exactly those scalar rows unchanged by exchange
    of the two comparison cells with the unit. -/
def realRow {X : Type} (Q : X → X → Prop) (e x : X) :=
  complexRow Q e x ∧ matched Q x e e x

/-- Retain matched comparisons, subdivide translations, undo a change,
    and reflect the displacement and its base together. -/
def coherent {X : Type} (Q : X → X → Prop) (o : X) (R₀ : X → X → X → X → Prop) :=
  (∀ b x u v d k j l, translateAll Q b x u → R₀ b x v d →
    Q x k → shiftBy Q k b j → matched Q v j u l → matched Q d k x l) ∧
  (∀ b c a x u v d, shiftBy Q b c a → translateAll Q b x u →
    R₀ a x v d → ∃ z, R₀ c u v z ∧ R₀ b x z d) ∧
  (∀ b c x u v d z, shiftBy Q b c o → translateAll Q b x u →
    R₀ b x v d → R₀ c u d z → (∀ k, Q z k ↔ Q v k)) ∧
  ∀ b c x t v d, shiftBy Q b c o → shiftBy Q x t o →
    R₀ b x v d → R₀ c t v d

/-- Form the relation of all coherent answers on the finite charts.
    Missing chart images are represented by the blank row. -/
def variation {X : Type} (Q : X → X → Prop) (b x v d : X) :=
  let blank (i : X) := ∀ t, ¬ Q i t
  ((∃ u, translateAll Q b x u) ∧ ∃ n R, blank n ∧ coherent Q n R ∧ R b x v d) ∨
  ((¬ ∃ u, translateAll Q b x u) ∧ blank d)

/-- Hold a common mark. Compare two simultaneous variations at once,
    reading the opposite input backwards for the second table. -/
def readings {X : Type} (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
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
  let opposite (x t : X) := ∃ n, blank n ∧ shiftBy Q x t n
  let push (x y v d : X) :=
    ∃ b, ((Q e e ∧ row b y) ∨ (¬ Q e e ∧ opposite y b)) ∧ variation Q b x v d
  let back (T : X → X → Prop) (z : X) := (blank z ∧ read T e z) ∨ read T z e
  (∀ x y z, K x y z ↔ read (push x y) e z) ∧
  (∀ x y z, L x y z ↔ ∃ t, opposite x t ∧ back (push t y) z)

#print axioms shiftBy
#print axioms translateAll
#print axioms matched
#print axioms complexRow
#print axioms realRow
#print axioms coherent
#print axioms variation
#print axioms readings
end Concise.ContactInput
