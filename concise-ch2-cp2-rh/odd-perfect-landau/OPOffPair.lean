import OPOffTransfer

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The old positive even input puts its norm above three. -/
theorem op_off_three (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p) (dx : CountDvd Q e o d x) :
    Smaller Q e o t p := by
  have one := count_one w
  have hd := rc_succ one two
  have low := divisor_within w hd nx dx
  obtain ⟨v,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨h,_,xd⟩ := cd_mul w hx hd
  have tv := (op_shift w three dd).mpr (show Within Q e o e d from ⟨e,one,two⟩)
  have va := op_target_bound w hd low ((ri_double w two).mpr dd) xd (op_within_mul w hx low xd xx)
  exact (op_bound w (rc_succ (count_mul w hx hx xx) ae) (rc_succ hd three)).resolve_left
    (fun pt => read_no_back w ⟨e,one,am_one_live w,ae⟩
      (within_trans w pt (within_trans w tv va)))

/-- Among two successive pairs of consecutive counts, an
    entire pair misses the old multiples image. -/
theorem op_off_pair (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hp : rc_count Q e o p) (tp : Smaller Q e o t p)
    (hg : rc_count Q e o g) (ge : IntrinsicSum Q g e h)
    (he : IntrinsicSum Q h e j) (je : IntrinsicSum Q j e m) :
    ((¬ CountDvd Q e o p g) ∧ ¬ CountDvd Q e o p h) ∨
    ((¬ CountDvd Q e o p j) ∧ ¬ CountDvd Q e o p m) := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have dt : Within Q e o d t := ⟨e,one,three⟩
  have pe : ¬ CountDvd Q e o p e := fun hit => read_no_back w tp
    (within_trans w (divisor_within w hp (am_one_live w) hit)
      (within_trans w ⟨e,one,two⟩ dt))
  have pd : ¬ CountDvd Q e o p d := fun hit => read_no_back w tp
    (within_trans w (divisor_within w hp (roc_live w one two) hit) dt)
  have pt : ¬ CountDvd Q e o p t := fun hit =>
    read_no_back w tp (divisor_within w hp (roc_live w hd three) hit)
  have gd := az_rotate w ge two he
  rcases cd_decide w hp hg with pg|ng
  · exact .inr ⟨fun pj => pd (cd_diff w hp hd pg pj gd),
      fun pm => pt (cd_diff w hp ht pg pm (az_rotate w gd three je))⟩
  rcases cd_decide w hp (rc_succ hg ge) with ph|nh
  · exact .inr ⟨fun pj => pe (cd_diff w hp one ph pj he),
      fun pm => pd (cd_diff w hp hd ph pm (az_rotate w he two je))⟩
  exact .inl ⟨ng,nh⟩

#print axioms op_off_three
#print axioms op_off_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
