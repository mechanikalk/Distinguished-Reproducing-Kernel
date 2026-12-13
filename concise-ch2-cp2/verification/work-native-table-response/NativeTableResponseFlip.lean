import NativeTableResponseBase

/-! Invert each nonzero output label and retain a zero output. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Plus Times)
open Projective (Mark)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z w t : X}

def Flipped (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) (x y z : X) :=
  ∃ w, K x y w ∧ ((Origin Q w ∧ Origin Q z) ∨ Projective.inverse Q e w z)

#print axioms Flipped
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
