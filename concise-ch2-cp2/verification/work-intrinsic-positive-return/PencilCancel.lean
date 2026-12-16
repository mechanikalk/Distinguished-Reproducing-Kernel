import PencilPath
import SliceSix

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {A : (Pt F → F) → F} {B : (P3 F → F) → F}

theorem across_neg (z : F) : across (-z) = across z := by
  rw [across_eq,across_eq,show -z * -z = z*z by xring]

theorem across_reverse (u : z*z† = 𝟙) : across z† = -(across z) := by
  have v : z†*z†† = 𝟙 := by rw [cjJ,mulC,u]
  rw [across_unit v,across_unit u]
  xring [cu]

/-- At the same opposed marks even the extra *scalar* cancellation
    survives on the six-phase chart. -/
theorem slice_cancel {z r s : F} (unit : z*z† = 𝟙)
    (mass : r*r† + (s*s† + s*s†) = two) :
    slice (SixPhase.average z r s) across = 𝟘 := by
  rw [slice_six unit mass]
  unfold avg
  rw [across_neg,across_neg,across_neg,across_reverse unit,
    (across_iff (𝟙 : F)).mpr (by xring)]
  xring

#print axioms across_neg
#print axioms across_reverse
#print axioms slice_cancel
end Concise.FieldModel.AngularRead
