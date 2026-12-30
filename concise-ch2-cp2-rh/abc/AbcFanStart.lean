import AbcFanPower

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

variable {F : X}

/-- One outer step starts the induction from every selected height.
    Its first summand is divisible by four and by the old height.
    The new height is already a square. -/
theorem abc_fan_start (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d F)
    (kl : IntrinsicSum Q k e l) (lk : IntrinsicSum Q l k j)
    (hit : AbcEarlyHeight Q e o k c) :
    ∃ a b z, CountDvd Q e o c a ∧ CountDvd Q e o F a ∧ Within Q e o c z ∧
      AbcFirstPoint Q e o d j a b z ∧ (∃ y, rc_count Q e o y ∧ am_mul Q e o y y z) ∧
      (∃ y, rc_count Q e o y ∧ am_mul Q e o y y b) := by
  obtain ⟨a,b,n,r,m,x,y,point,km,ck,rm,yx⟩ := (abc_common_height w).mp hit
  have miss : ¬ AbcEstimate Q e o c r k e :=
    fun bound => read_no_back w yx (bound x y y ⟨ck,⟨m,km,rm⟩,am_one_left⟩)
  have ordered : ∃ i h, AbcPoint Q e o i h c n r ∧ ¬ CountDvd Q e o d h := by
    rcases abc_one_odd w point two with ob|oa
    · exact ⟨a,b,point,ob⟩
    exact ⟨b,a,abc_point_swap w point,oa⟩
  obtain ⟨i,h,start,odd⟩ := ordered
  obtain ⟨A,B,Z,u,v,_,plus,uu,cA,_,ic,dv,dd,hh,next⟩ := abc_first_outer w two kl lk start odd miss
  have hc := (abc_positive w start).1
  have hu := count_add w start.1 hc plus
  have cu : Within Q e o c u := ⟨i,start.1,an_swap w plus⟩
  exact ⟨A,B,Z,cA,⟨v,count_mul w start.1 hc ic,am_compose w four dv dd⟩,
    within_trans w cu (count_square_bound w hu uu),next,⟨u,hu,uu⟩,h,start.2.1,hh⟩

/-- Take the upper root exactly four times the lower root. -/
theorem abc_fan_room (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d F)
    (hc : rc_count Q e o c) (Fc : am_mul Q e o F c z) : AbcFirstRoom Q e o c z := by
  obtain ⟨i,_,dc⟩ := cd_mul w (rc_succ (count_one w) two) hc
  exact ⟨i,z,(ri_double w two).mp dc,(ri_double w two).mp (abc_fan_assoc w four dc Fc),
    abc_within_self w z⟩

#print axioms abc_fan_start
#print axioms abc_fan_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
