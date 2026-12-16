import AngularOrder

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F]

/-- Read the first coordinate ratio in the frame before chart transport. -/
def sliceRatio (x : Pt F) : F :=
  let v := Design.rotate (up x)
  Fld.inv v.1 * v.2.1

/-- A cubic factor makes its squared norm cancel the chart weight.
    It vanishes whenever either coordinate is zero. -/
def sliceWeight (x : Pt F) : F :=
  let v := Design.rotate (up x)
  v.1*v.1*v.2.1

/-- Apply the original chart functional to the weighted reading. -/
def slice (A : (Pt F → F) → F) (f : F → F) : F :=
  two*six * A (fun x => sliceWeight x * (sliceWeight x)† * f (sliceRatio x))

#print axioms sliceRatio
#print axioms sliceWeight
#print axioms slice
end Concise.FieldModel.AngularRead
