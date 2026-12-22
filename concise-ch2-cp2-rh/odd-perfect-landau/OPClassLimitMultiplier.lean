import OPClassLimitSteps

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The complementary readings exclude twenty-one and
    twenty-two. The next count is prime and its successor
    contains four. Thus the multiplier reaches twenty-five. -/
theorem op_class_multiplier {F J : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (ff : am_mul Q e o F F J)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (hv : rc_count Q e o v) (av : am_mul Q e o a v u) :
    Within Q e o J v := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨S,seven⟩ := plus t l
  have hs := count_add w ht hl seven
  obtain ⟨I,eleven⟩ := plus S l
  have hi := count_add w hs hl eleven
  obtain ⟨T,_,lf⟩ := cd_mul w hl (rc_succ hl five)
  obtain ⟨b,_,ts⟩ := cd_mul w ht hs
  obtain ⟨E,_,double⟩ := cd_mul w hd hi
  obtain ⟨i,ei⟩ := plus E e
  obtain ⟨tb,be,r,ir,lr,rj⟩ := op_class_steps w two three four five seven eleven ts double lf ff ei
  have prime := op_class_twenty_three w two three four five hs hi ts double ff be ei ir rj
  obtain ⟨x,hx,bx⟩ := op_oct_multiplier w two three four five lf tb read odd perfect hp pow pa
    base am free hv av
  have va := aq_comm w av (cd_axis w hv)
  have nx : ¬ SameRow Q x o := fun xo =>
    op_class_seven_exclude w two three four five seven ts read odd perfect hp pow pa base am free
      (am_move w va (am_rev ((rc_add_zero w xo).mp bx)) am_refl am_refl)
  obtain ⟨y,hy,ey⟩ := op_many_succ w (show Smaller Q e o b v from ⟨x,hx,nx,bx⟩) be
  have ny : ¬ SameRow Q y o := fun yo =>
    op_class_eleven_miss w two three four five seven eleven double read odd perfect hp pow pa base am free
      (am_move w va (am_rev ((rc_add_zero w yo).mp ey)) am_refl am_refl)
  obtain ⟨z,hz,iz⟩ := op_many_succ w (show Smaller Q e o E v from ⟨y,hy,ny,ey⟩) ei
  have nz : ¬ SameRow Q z o := fun zo =>
    op_span_not_prime w two three four five read odd perfect hp pow base am free
      (am_move w av am_refl (am_rev ((rc_add_zero w zo).mp iz)) am_refl) prime
  obtain ⟨g,hg,rg⟩ := op_many_succ w (show Smaller Q e o i v from ⟨z,hz,nz,iz⟩) ir
  have miss := (op_multiplier_five w two three four five read odd perfect hp pow base am free hv av).2
  refine op_many_succ w (show Smaller Q e o r v from ⟨g,hg,?_,rg⟩) rj
  intro go'
  exact miss (cd_move w lr am_refl ((rc_add_zero w go').mp rg))

#print axioms op_class_multiplier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
