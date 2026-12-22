import OPNineUnit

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

/-- At base three, equality v = 9A would leave a factor of
    three in the complement after removing its full power.
    The next multiple 10A is even. -/
theorem op_nine_more {F N U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ht : rc_count Q e o t) (hf : rc_count Q e o F)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (hy : rc_count Q e o y)
    (hv : rc_count Q e o v) (yv : am_mul Q e o y v m) (ax : am_mul Q e o a x m)
    (free : ¬ CountDvd Q e o t x) (ov : ¬ CountDvd Q e o d v)
    (av : CountDvd Q e o a v) (tt : am_mul Q e o t t N)
    (ne : IntrinsicSum Q N e i) (df : am_mul Q e o d F i)
    (eleven : IntrinsicSum Q N d U) (nc : am_mul Q e o N a c)
    (ub : am_mul Q e o U a b) (low : Within Q e o c v) : Within Q e o b v := by
  obtain ⟨g,hg,cg⟩ := low
  have hn := count_mul w ht ht tt
  have ng : ¬ SameRow Q g o := by
    intro go
    have nv := am_move w nc am_refl am_refl ((rc_add_zero w go).mp cg)
    obtain ⟨j,_,ty⟩ := cd_mul w ht hy
    obtain ⟨s,_,ny⟩ := cd_mul w hn hy
    have am := op_reassociate w (aq_comm w nv (cd_axis w ha)) ny (aq_comm w yv (cd_axis w hv))
    have nx := am_move w ny am_refl am_refl ((am_cancel w na am ax).mpr am_refl)
    exact free ⟨j,count_mul w ht hy ty,op_reassociate w tt ty nx⟩
  have ag := cd_diff w ha hg ⟨N,hn,aq_comm w nc (cd_axis w ha)⟩ av cg
  obtain ⟨q,_,da⟩ := cd_mul w (rc_succ (count_one w) two) ha
  refine (op_shift w (ad_right w (an_group w) eleven nc da ub) cg).mpr
    (op_twice w ha ng ag ?_ ((ri_double w two).mp da))
  intro ga
  obtain ⟨s,hs,fa⟩ := cd_mul w hf ha
  obtain ⟨z,_,iz⟩ := cd_mul w (rc_succ hn ne) ha
  have zv := (an_group w).single (ad_right w (an_group w) ne nc am_one_left iz)
    ((ag_rows w am_refl ga am_refl).mp cg)
  exact ov ⟨s,hs,op_reassociate w df fa (am_move w iz am_refl am_refl zv)⟩

#print axioms op_nine_more
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
