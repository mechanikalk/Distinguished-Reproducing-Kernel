import NativeIncidenceDiagram

/-! Direction, opposite, normalization and rotation expressed with
incidence and equality. An auxiliary parallelogram reflects a nonzero
point through the origin before any unit has been chosen. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Radial Grid Opposite)
variable {X : Type} (Q : X → X → Prop)

def Plane := Fork Q ∧ ¬ Box Q

def Normal (d k : X) := ∀ z, Radial Q d z → ¬ Q z k

def Parallel (d x y : X) := ∀ k, Normal Q d k → (Q x k ↔ Q y k)

def Reflect (x y : X) := Radial Q x y ∧ ∃ z w, ¬ Radial Q x z ∧
  Parallel Q z x w ∧ Parallel Q x z w ∧ Parallel Q w y z

def UnitPoint (x : X) := ∃ y, Reflect Q x y ∧ Q x y

def Frame (e f : X) := UnitPoint Q e ∧ UnitPoint Q f ∧ Normal Q e f

def Turn (e f x y : X) :=
  ∃ a b c, Grid Q e f a b x ∧ Opposite Q e f a c ∧ Grid Q e f b c y

def Presents (e f : X) (g : X → X) :=
  Frame Q e f ∧ ∀ x y, Turn Q e f x y ↔ y=g x

#print axioms Frame
#print axioms Turn
end Concise.NativeIncidenceDiagram
