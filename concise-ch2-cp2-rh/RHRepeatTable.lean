import Init

set_option autoImplicit false

namespace Contact

variable {X : Type} (K L : X → X → X → Prop)

/-- Read a single cell in the two orders on either face. -/
def Opposite (u v : X) :=
  ∃ p q, (K p q u ∧ K q p v) ∨ (L p q u ∧ L q p v)

/-- A relationship between two outputs reappears on opposite
    readings of one cell. The two original reports may use different
    orders. This is the earlier return test on emitted labels. -/
def Echo (x y u v : X) :=
  ∃ z, K x y z ∧ (K u v z ∨ K v u z)

def Return (K L : X → X → X → Prop) :=
  ∀ x y, (∃ a b, K a b x ∨ L a b x) → (∃ c d, K c d y ∨ L c d y) →
    ∃ u v, Opposite K L u v ∧ Echo K x y u v ∧ Echo L x y u v

/-- Keep the order fixed on both faces. Include every output of
    every such reproduction of an earlier comparison. -/
def Next (Y : X → Prop) (u : X) :=
  ∃ x y v, Y x ∧ Y y ∧ Opposite K L u v ∧
    (∃ r, K x y r ∧ K u v r) ∧ ∃ t, L x y t ∧ L u v t

/-- Start with all constant-row values and iterate only the table rule. -/
def Stage (n : Nat) : X → Prop :=
  Nat.rec (motive := fun _ => X → Prop) (fun z => ∃ x, ∀ y, K x y z)
    (fun _ Y => Next K L Y) n

#print axioms Opposite
#print axioms Echo
#print axioms Return
#print axioms Next
#print axioms Stage
end Contact
