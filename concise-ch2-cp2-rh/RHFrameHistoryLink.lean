import RHZonalOrbit
import RHFrameProbe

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

/-- Recover the complete marking with the original unit, origin and shift. -/
theorem frame_history_mark (fr : sgl_frame Q e o M) (check : FrameProbe Q e) :
    DistinctAxis Q e ∧ ∃ f D P, rw_marked Q e o f M D P := by
  have rows := (frame_row_iff fr).mpr check
  obtain ⟨sym,m,oe,axis,f,D,quiet,d,fe,row,step⟩ := fr
  have fixed : ls_marked Q e o f M D :=
    ls_fixed.mpr ⟨sym,m,oe,axis,quiet,d,fe,row,step,rows⟩
  obtain ⟨pin,P,w⟩ := rw_fixed.mp fixed
  exact ⟨pin,f,D,P,w⟩

/-- At this very mark the compact table and its recovered dual carry
    the shared history and the zonal object at the given origin. -/
theorem frame_history_link (fr : sgl_frame Q e o M) (check : FrameProbe Q e) :
    ∃ K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧ hs_shared Q e K L ∧
      Origin Q o ∧ L = hs_dual K ∧ ∃ f, hs_member K L (ZonalObject Q e o f K) := by
  obtain ⟨pin,f,D,P,w⟩ := frame_history_mark fr check
  have base : rax_solution Q e (ac_compact Q e o) (ac_partner Q e o) :=
    rax_solution_iff.mpr (au_build w)
  have dual := (hs_group_duality base).1
  have sol : rax_solution Q e (ac_compact Q e o) (hs_dual (ac_compact Q e o)) :=
    hs_replace_tables base (fun _ _ _ => Iff.rfl) dual
  have shared := hs_at_pair sol pin
  exact ⟨_,_,sol,pin,shared,ra_origin w,rfl,f,(hs_member_rule sol _).mp
    ⟨shared,ra_origin w,zonal_restart sol pin w (fun _ _ _ => Iff.rfl) dual,
      zonal_orbit w pin (fun _ _ _ => Iff.rfl) dual,zonal_geometry w pin,
      zonal_bands w pin (fun _ _ _ => Iff.rfl) dual⟩⟩

#print axioms frame_history_mark
#print axioms frame_history_link
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
