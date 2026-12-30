import OPWidePrime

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

/-- In a return one unit above a square, any strict excess
    p > rx forces the complementary factor q to satisfy rq ≤ x. -/
theorem op_wide_ratio (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hr : rc_count Q e o r) (rx : am_mul Q e o r x u) (up : Smaller Q e o u p)
    (hq : rc_count Q e o q) (pq : am_mul Q e o p q n)
    (rq : am_mul Q e o r q v) : Within Q e o v x := by
  have nq : ¬ SameRow Q q o :=
    fun qo => roc_live w (count_mul w hx hx xx) ae ((am_zero w pq).mpr (.inr qo))
  obtain ⟨s,_,qu⟩ := cd_mul w hq (count_mul w hr hx rx)
  have sn := op_growth_three_scale w hq nq up qu (aq_comm w pq (cd_axis w hq))
  obtain ⟨t,ht,_,st⟩ := id sn
  have sa := (odd_upper w ae (show Within Q e o s n from ⟨t,ht,st⟩)).resolve_right
    (fun eq => read_no_back w sn ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
  exact op_limit_cancel w hx nx (count_mul w hr hq rq) hx
    (aq_comm w (am_compose w (aq_comm w rq (cd_axis w hq)) rx qu) (cd_axis w hx)) xx sa

/-- Transfer a strict comparison across a weak one by testing
    the opposite order on the endpoint. -/
theorem op_limit_strict (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hz : rc_count Q e o z)
    (xy : Within Q e o x y) (yz : Smaller Q e o y z) : Smaller Q e o x z :=
  (op_bound w hz hx).resolve_left fun zx => read_no_back w yz (within_trans w zx xy)

#print axioms op_wide_ratio
#print axioms op_limit_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
