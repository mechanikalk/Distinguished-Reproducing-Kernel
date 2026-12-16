import NativePolarSolution

/-! A signed point output can be tested on the first radial. The two
orders of a chord centered at the polar intercept have opposite values.
The finite triangle uses a unit vertical edge at its far endpoint.
Its projective image has vertical height given by the same denominator
as that endpoint. None of these tests requires coordinates as input. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Radial Same Origin Opposite Plus Times Difference Inverse)
variable {X : Type}

/-- Changing either point without changing its incidence tests on the
other radial leaves the value fixed. At the origin every move is allowed. -/
def Slides (Q : X → X → Prop) (k : X → X → X) :=
  ∀ d x y, Origin Q d ∨ Same Q d x y → k x d=k y d ∧ k d x=k d y

def PolarChord (Q : X → X → Prop) (e f x p : X) :=
  Radial Q e p ∧ ∃ m u, Radial Q e m ∧ Q m e ∧ Plus Q e f m m u ∧ Plus Q e f x p u

/-- Project an axis point and a unit vertical edge above it. A genuine
inverse is required, so projection is undefined at the intercept. -/
def ProjectEdge (Q : X → X → Prop) (e f x u h : X) :=
  ∃ b, Plus Q e f e x b ∧ Inverse Q e f b h ∧ Times Q e f x h u

/-- The oriented area before projection is the signed chord length.
After projection it is the projected chord length times the new height. -/
def SecantTriangle (Q : X → X → Prop) (e f : X) (sign : Bool) (x p z : X) :=
  ∃ u h v j w d a, ProjectEdge Q e f x u h ∧ ProjectEdge Q e f p v j ∧
    Difference Q e f p x w ∧ Difference Q e f v u d ∧ Times Q e f d j a ∧
    (if sign then Times Q e f a z w else Times Q e f w z a)

def SampleAt (Q : X → X → Prop) (e f : X) (sign : Bool) (t x : X) :=
  if sign then x=t else Opposite Q e f t x

/-- Only one of the two possible orientations of each nontrivial chord
needs to be tested. Even a collapsed chord obeys the opposite rule. -/
def AxisSecants (Q : X → X → Prop) (e f : X) (sign : Bool) (k : X → X → X) :=
  ∀ t, Radial Q e t → ∃ p x y, PolarChord Q e f t p ∧
    SampleAt Q e f sign t x ∧ SampleAt Q e f sign p y ∧
    Opposite Q e f (k x e) (k y e) ∧
    (t≠p → SecantTriangle Q e f sign t p (k x e) ∨ SecantTriangle Q e f sign p t (k y e))

def SecantReadout (Q : X → X → Prop) (e f : X) (sign : Bool) (k : X → X → X) :=
  Slides Q k ∧ AxisSecants Q e f sign k

#print axioms Slides
#print axioms PolarChord
#print axioms ProjectEdge
#print axioms SecantTriangle
#print axioms AxisSecants
#print axioms SecantReadout
end Concise.NativeIncidenceDiagram
