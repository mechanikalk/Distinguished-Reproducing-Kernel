import AbcRightLift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d n r : X}

/-- Every count is a multiple of two or one step beyond a multiple.
    If both summands take the extra step, their sum is a multiple. -/
theorem abc_two_hits (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d) :
    CountDvd Q e o d n := by
  have hd := rc_succ (count_one w) two
  have dd := cd_self w hd
  have parity : ∀ x, rc_count Q e o x → CountDvd Q e o d x ∨
      ∃ t, CountDvd Q e o d t ∧ IntrinsicSum Q t e x := by
    intro x hx
    refine rc_induct hx (fun y => CountDvd Q e o d y ∨
      ∃ t, CountDvd Q e o d t ∧ IntrinsicSum Q t e y) ?_ ?_
    · exact fun _ yo => .inl (cd_zero w hd yo)
    intro y z _ ih ye
    rcases ih with dy|⟨t,dt,te⟩
    · exact .inr ⟨y,dy,ye⟩
    exact .inl (cd_add w dt dd (az_rotate w te two ye))
  obtain ⟨ha,hb,_,_,_,sum,⟨t,ab,tc⟩,_⟩ := point
  have tn : CountDvd Q e o t n := ⟨c,count_add w ha hb sum,tc⟩
  rcases parity a ha with da|⟨x,dx,xe⟩
  · exact cd_trans w (cd_trans w da ⟨b,hb,ab⟩) tn
  rcases parity b hb with db|⟨y,dy,ye⟩
  · exact cd_trans w (cd_trans w db ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩) tn
  obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  have dc := cd_add w (cd_add w dx dy xy) dd (raq_medial w xe ye xy two sum)
  exact cd_trans w dc ⟨t,count_mul w ha hb ab,aq_comm w tc (cd_axis w (count_add w ha hb sum))⟩

#print axioms abc_two_hits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
