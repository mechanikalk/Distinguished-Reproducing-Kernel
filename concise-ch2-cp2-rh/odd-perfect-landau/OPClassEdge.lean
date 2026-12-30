import OPClassChain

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

/-- At k = s², d = k²+k and t = ks, the interval has length one.
    Its upper end t² is strictly beyond d for every s above one. -/
theorem op_class_edge (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (se : ¬ SameRow Q s e)
    (ss : am_mul Q e o s s k) (kk : am_mul Q e o k k h)
    (sum : IntrinsicSum Q h k d) (ks : am_mul Q e o k s t)
    (tt : am_mul Q e o t t u) (de : IntrinsicSum Q d e r)
    (ge : IntrinsicSum Q g e k) (gr : am_mul Q e o g r y)
    (kd : am_mul Q e o k d l) :
    Smaller Q e o d u ∧ IntrinsicSum Q y e u ∧ IntrinsicSum Q u h l := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hk := count_mul w hs hs ss
  have nk := aq_live w ss ns ns
  have ne : ¬ SameRow Q k e := fun ke =>
    se (factor_one w hs hs (am_move w ss am_refl am_refl ke)).1
  have hh := count_mul w hk hk kk
  have nh := aq_live w kk nk nk
  have hd := count_add w hh hk sum
  have ht := count_mul w hk hs ks
  have hu := count_mul w ht ht tt
  have rk := cd_axis w hk
  have prod := aq_quad w ks ks kk ss tt
  have uh := ag_distrib w sum (aq_comm w prod rk) kk kd
  obtain ⟨v,_,kr⟩ := cd_mul w hk (rc_succ hd de)
  have lk := ag_distrib w de kd (am_one_right w rk) kr
  have ud := az_rotate w uh sum lk
  have yr := ad_right w law ge gr am_one_left kr
  obtain ⟨z,ye⟩ := plus y e
  have zd := bezout_translate w (an_swap w de) ye yr
  have zu := law.cancel (an_swap w zd) (an_swap w ud) am_refl
  refine ⟨?_,(ag_rows w am_refl am_refl zu).mp ye,uh⟩
  obtain ⟨i,hi,ie⟩ := (rc_cases hk).resolve_left nk
  have ni : ¬ SameRow Q i o := fun io => ne (am_rev ((rc_add_zero w io).mp (an_swap w ie)))
  have kh := op_growth_three_scale w hk nk (show Smaller Q e o e k from ⟨i,hi,ni,an_swap w ie⟩)
    (am_one_right w rk) kk
  obtain ⟨j,dbl⟩ := plus h h
  have nu := aq_live w prod nh nk
  have diff : ¬ SameRow Q u h := fun eq =>
    ne ((am_cancel w nh prod (am_one_right w (cd_axis w hh))).mpr eq)
  have ju := op_twice w hh nu ⟨k,hk,prod⟩ diff dbl
  exact (op_bound w hu hd).resolve_left
    (fun low => read_no_back w kh ((op_shift w dbl sum).mp (within_trans w ju low)))

#print axioms op_class_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
