import BEScanStride
import BEScanAdd

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F G : X → X → Prop}
variable {e o f n p a x y z t : X}

/-- The divisor pass commutes with both occurrences of the fixed
    spacing. No primality or sign condition enters the comparison. -/
theorem be_pass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ha : Whole Q e o a)
    (rel : BEFilter Q e o p a F G) :
    BEFilter Q e o p a (BODiv Q e o F) (BODiv Q e o G) := by
  intro n x y z t hn nn l first second r
  have f1 := bk_stride w data hp np
  have f2 := bk_stride w f1 hp np
  obtain ⟨i,j,k,fi,fj,gk,eq⟩ :=
    be_scan (F:=F) w f1 f2 out (cd_axis w hp) (am_star_axis w (whole_real w ha)) rel l
  have once := be_scan_stride w data hp np
  have iy := once n i y hn nn fi first
  obtain ⟨s,mid⟩ := (bk_stride w (bo_repeat_data w f1) hp np).1 n hn nn
  have js := be_scan_stride w f1 hp np n j s hn nn fj mid
  have sz := be_scan_outer w (bk_stride w (bo_repeat_data w data) hp np)
    hp np once n s z hn nn mid second
  exact be_scan_move w eq am_refl iy (am_trans js sz)
    ((bo_repeat_data w out).2.2 n n k t hn nn am_refl gk r)

/-- Read every positive input twice in the two running sums.
    Both passes carry the same signed comparison to the endpoint. -/
theorem be_total (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ha : Whole Q e o a)
    (rel : BEFilter Q e o p a F G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (l : BOTotal Q e o F n x) (f1 : BKAt Q e o F n p y)
    (f2 : BKAt Q e o (BKStride Q e o F p) n p z) (r : BOTotal Q e o G n t) :
    BEEq Q e o p a x y z t := by
  have first := bk_stride w data hp np
  have second := bk_stride w first hp np
  have rp := cd_axis w hp
  have ra := am_star_axis w (whole_real w ha)
  exact be_scan_sum (F:=BOScan Q e o F o) w (bo_sum_data w first) (bo_sum_data w second)
    (bo_sum_data w out) rp ra
    (fun _ _ _ _ _ hi ni => be_scan_sum (F:=F) w first second out rp ra rel hi ni)
    hn nn l f1 f2 r

#print axioms be_pass
#print axioms be_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
