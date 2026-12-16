import SixOrbit

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms
variable {F X : Type} [Fld F]

/-- Keep the two comparison values exactly, either in the original
    order or with both inputs reversed throughout the state. -/
def StableAt (K L : X → X → X) (x y : X) : Prop :=
  ∀ g : X → X, (∀ z, ∃ w, g w = z) → g x = x →
    ((∀ a b, K (g a) (g b) = K a b ∧ L (g a) (g b) = L a b) ∨
     (∀ a b, K (g a) (g b) = K b a ∧ L (g a) (g b) = L b a)) → g y = y

def negPoint (x y : Pt F) : Pt F := (chartInv (kkMinus (up x) (up y)),𝟘)

/-- A diagonal can be returned across the signs with a representative
    fixed by all the same comparison symmetries fixing the input. -/
def StableReturn (K L : X → X → X) : Prop :=
  ∀ x, ∃ y, L y y = K x x ∧ StableAt K L x y

#print axioms StableAt
#print axioms negPoint
#print axioms StableReturn
end Concise.FieldModel.PhaseGrowth
