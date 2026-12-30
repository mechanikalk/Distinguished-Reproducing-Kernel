import RHFrameShift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- A valid frame names precisely the unique blank row. -/
theorem frame_origin_iff (fr : sgl_frame Q e o M) (x : X) : Origin Q x ↔ x = o :=
  (cf_empty (cf_unmarked (frame_context fr)).2.2.2).2 x

/-- At the marked destination the displacement has a unique input
    even when other rows have repeated names. -/
theorem frame_incoming_iff (fr : sgl_frame Q e o M) (x : X) : M x e ↔ x = o := by
  constructor
  · intro xe
    obtain ⟨_,zero,_,seed⟩ := cf_unmarked (frame_context fr)
    apply (frame_origin_iff fr x).mp
    intro t xt
    have live : ¬ Origin Q t := fun z => z _ (fr.1 _ _ xt)
    have same := (seed.2.1.1.compare live xe fr.2.2.1).mpr ident
    exact zero t ((same t (.inl rfl)).mp xt)
  rintro rfl
  exact fr.2.2.1

theorem frame_origin_shift (fr : sgl_frame Q e o M) (x : X) :
    FrameShift Q e x e ↔ x = o :=
  frame_incoming_iff (frame_shift fr) x

/-- Even frames with different marks agree on the literal origin. -/
theorem frame_origin_unique (fr : sgl_frame Q e o M) (other : sgl_frame Q f a D) : a = o :=
  (frame_origin_iff fr a).mp ((frame_origin_iff other a).mpr rfl)

#print axioms frame_origin_iff
#print axioms frame_incoming_iff
#print axioms frame_origin_shift
#print axioms frame_origin_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
