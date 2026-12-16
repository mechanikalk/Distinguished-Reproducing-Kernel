import NativePointState

/-! A kernel value is a point, so the kernel can be applied to it.
These predicates have no externally specified zero, mark or incidence. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
variable {X : Type}

def ConstantRow (k : X → X → X) (o : X) := ∀ z w, k o z=k o w

def Recovered (k : X → X → X) (x y : X) := ConstantRow k (k x y)

def Axis (k : X → X → X) (e : X) := ∃ o, ConstantRow k o ∧ k o o=e

def OtherAxis (k j : X → X → X) (f : X) :=
  ∃ a, Axis j a ∧ Reflect (Recovered k) a f

def Motion (k j : X → X → X) (x y : X) :=
  ∃ e f, Axis k e ∧ OtherAxis k j f ∧ Turn (Recovered k) e f x y

def Output (k j : X → X → X) (sign : Bool) (x y z : X) :=
  ∃ e f, Axis k e ∧ OtherAxis k j f ∧ SignedVolume (Recovered k) e f sign x y z

#print axioms Recovered
#print axioms Motion
#print axioms Output
end Concise.NativeIncidenceDiagram
