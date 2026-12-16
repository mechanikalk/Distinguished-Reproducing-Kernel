prelude
import TransportInput

namespace Concise.ContactInput

/-- One pair of readings in the same column with opposite inputs.
    The blank row and the sum are recognized from contacts. -/
def oppositeTotal {X : Type} (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) (c : X) :=
  ∃ x n o a b, complexRow Q e x ∧ (∀ k, ¬ Q o k) ∧ shiftBy Q x n o ∧
    K x e a ∧ K n e b ∧ shiftBy Q a b c

/-- Test whether each such total can be returned as a single reading. -/
def singleReturn {X : Type} (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ c, oppositeTotal Q e K c → ∃ y, K y e c

/-- Move an output label by the first half of a paired motion of the
    contacts. Does the result still occur in the original unit column? -/
def stableColumn {X : Type} (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  let along (x y : X) := (∀ t, Q x t ↔ Q y t) ∨ ¬ ∃ z, Q x z ∧ Q y z
  let motion (T : X → X → Prop) :=
    (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧ ∀ {x y}, T x y → ∀ k, along k x ↔ along k y
  ∀ H J : X → X → Prop, motion H → motion J →
    (∀ {x y u v}, H x u → J y v → Q x y → Q u v) →
    ∀ x a b, K x e a → H a b → ∃ y, K y e b

#print axioms oppositeTotal
#print axioms singleReturn
#print axioms stableColumn
end Concise.ContactInput
