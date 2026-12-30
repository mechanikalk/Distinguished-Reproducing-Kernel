import AbcLiftCube

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h l m p b c n r x y z N s q R u g A B v V : X}

/-- The gap from 7² to 8² is 7+8. The same gap takes 3² to
    3·8, so cancellation in the cubic comparison forces q = 7². -/
theorem abc_lift_forty_nine (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) (three : IntrinsicSum Q h e l)
    (six : IntrinsicSum Q l l m) (seven : IntrinsicSum Q m e p)
    (eight : IntrinsicSum Q p e b) (point : AbcPoint Q e o l b c n r)
    (data : AbcRaisedData Q e o l b c r h l x y z N s q R u g A B v V) :
    am_mul Q e o p p q := by
  obtain ⟨U,Y,W,T,ll,bb,lb,UY,qW⟩ := abc_lift_cube w point two three data
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  have hp := rc_succ (count_add w point.1 point.1 six) seven
  have mh := az_rotate w seven two eight
  have ml := ad_right w group three ((ri_double w two).mpr six) am_one_left ll
  have be := (rc_add_step w three mh).mp ml
  obtain ⟨D',dbl⟩ := plus b b
  have Up := an_swap w (az_rotate w eight (an_swap w be) dbl)
  have Db := ad_right w group three ((ri_double w two).mpr dbl) am_one_left lb
  obtain ⟨L,pb⟩ := plus p b
  have UL := az_rotate w Up pb Db
  obtain ⟨S,_,pp⟩ := cd_mul w hp hp
  have SL := abc_square_difference w hp point.2.1 eight pb pp bb am_one_left
  have SW := az_rotate w SL (an_swap w UL) (an_swap w UY)
  exact am_move w pp am_refl am_refl (group.cancel (an_swap w SW) (an_swap w qW) am_refl)

#print axioms abc_lift_forty_nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
