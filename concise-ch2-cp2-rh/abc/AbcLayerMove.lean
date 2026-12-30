import AbcFirstBranch

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d j y : X}

/-- Keep the summands, product and radical fixed while changing the
    height representative. The zero gap transports any proposed bound. -/
theorem abc_layer_point_move (w : rw_marked Q e o f M D P)
    (hit : AbcFirstPoint Q e o d j a b c) (hy : rc_count Q e o y)
    (cy : SameRow Q c y) : AbcFirstPoint Q e o d j a b y := by
  obtain ⟨even,n,r,⟨ha,hb,na,nb,cop,sum,⟨t,ab,tc⟩,rad⟩,miss⟩ := hit
  have le : Within Q e o c y := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr cy⟩
  exact ⟨even,n,r,⟨ha,hb,na,nb,cop,(ag_rows w am_refl am_refl cy).mp sum,
    ⟨t,ab,am_move w tc am_refl cy am_refl⟩,rad⟩,
    fun bound => miss (abc_estimate_lower w (count_add w ha hb sum) hy le bound)⟩

#print axioms abc_layer_point_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
