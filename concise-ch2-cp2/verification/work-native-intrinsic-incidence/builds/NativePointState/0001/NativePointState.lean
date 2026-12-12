import NativeDiagramReport
import NativeIncidenceVolume

/-! A state and a signed step with points alone. Every register stores
a function on points. Its arguments and values are carried by the same
turn. No numerical kernel, scalar carrier or prescribed motion occurs. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
variable {X I : Type} {Q : X → X → Prop}

structure PointState (X I : Type) where
  e : X
  f : X
  cell : I → X → X

def Step (Q : X → X → Prop) (sign : Bool) (s : PointState X I)
    (k : X → X → X) (t : PointState X I) :=
  Frame Q s.e s.f ∧
  (∀ x y, SignedVolume Q s.e s.f sign x y (k x y)) ∧
  Turn Q s.e s.f s.e t.e ∧ Turn Q s.e s.f s.f t.f ∧
  ∀ i x y, Turn Q s.e s.f x y → Turn Q s.e s.f (s.cell i x) (t.cell i y)

def Rotation (Q : X → X → Prop) (e f : X) (r : Relabel Q Q) :=
  Presents Q e f r.send ∧
  (∀ x, r.send (r.send (r.send (r.send x)))=x) ∧
  r.send (r.send e)≠e

def Readout (Q : X → X → Prop) (e f : X) (sign : Bool) (k : X → X → X) :=
  (∀ x y z, SignedVolume Q e f sign x y z ↔ z=k x y) ∧
    (sign=true → ∀ x y, NativeIncidencePlane.Origin Q (k x y) ↔ Q x y)

#print axioms PointState
#print axioms Step
#print axioms Rotation
#print axioms Readout
end Concise.NativeIncidenceDiagram
