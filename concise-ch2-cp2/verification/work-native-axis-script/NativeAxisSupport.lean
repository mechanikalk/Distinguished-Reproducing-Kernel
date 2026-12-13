import NativeAxisMachine

/-! The unbounded support problem from a single point containing the
initial rule table. A new output must have the reverse ordered list
of all earlier addresses as its inputs. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}

def Prefix (Q : X → X → Prop) (e f b a : X) :=
  ∀ P : X → X → Prop,
    (∀ o, Origin Q o → P o o) →
    (∀ j k u v, P j u → Plus Q e f j e k → Cell Q e f j u v → P k v) → P b a

def Entry (Q : X → X → Prop) (e f t a b : X) :=
  ∃ r, Hit Q e f r t ∧ Cell Q e f a b r

def RuleAt (Q : X → X → Prop) (e f t a b : X) :=
  Entry Q e f t a b ∨ (¬ ∃ u, Entry Q e f t u b) ∧ Prefix Q e f b a

def Support (Q : X → X → Prop) (e f t : X) (V : X → Prop) :=
  ∀ b, V b ↔ ∃ a, RuleAt Q e f t a b ∧ Holds Q e f V a

end Concise.NativeIncidenceDiagram.LocalBook.Axis
