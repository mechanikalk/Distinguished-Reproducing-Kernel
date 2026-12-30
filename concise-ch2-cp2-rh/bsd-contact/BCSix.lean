import BPThree
import BPSquare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b h j n q u x : X}

/-- Clearing a denominator d would express both d² + d² and three
    times that sum as Gaussian norms. The former is nonzero. -/
theorem bc_six (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qn : am_mul Q e o q n h) (ra : ZRational Q e o a)
    (aa : am_mul Q e o a a h) : False := by
  obtain ⟨d,m,hd,nd,hm,da⟩ := ra
  obtain ⟨s,hs,dd⟩ := cd_mul w hd hd
  obtain ⟨t,ht,ns⟩ := cd_mul w (rc_succ (count_one w) two) hs
  have nt := aq_live w ns (ri_two_live w two) (aq_live w dd nd nd)
  have st : SignedSquares Q e o t :=
    ⟨d,d,s,s,.inl hd,.inl hd,dd,dd,(ri_double w two).mp ns⟩
  obtain ⟨y,mm,_⟩ := am_total w (am_star_axis w (whole_real w hm)) m
  have sy : SignedSquares Q e o y :=
    ⟨m,o,y,o,hm,.inl (rc_null am_refl),mm,am_zero_left,
      (rc_add_zero w am_refl).mpr am_refl⟩
  have prod := aq_comm w (aq_quad w da da dd aa mm) (am_closed w aa (ad_axis w aa))
  obtain ⟨_,qt,_⟩ := am_total w (ad_axis w qn) t
  have qty := am_move w qt am_refl am_refl (am_rev (am_assoc w qn ns prod qt))
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨_,four⟩ := (an_group w).reversible.toProbeSum.total q e
  have three := an_swap w en
  exact bp_norm_descent w hi (count_prime_three w two three)
    (gaussian_prime_three w hi two three four) ht nt st qty sy

/-- Both signs of a square root of four fail the unit test. The positive
    choice requires a rational square root of six. The other makes a
    rational square sum with two to zero. -/
theorem bc_unit_test (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (rb : ZRational Q e o b) (bb : am_mul Q e o b b j)
    (eb : IntrinsicSum Q e b x) (xx : IntrinsicSum Q x x u)
    (ra : ZRational Q e o a) (aa : am_mul Q e o a a u) : False := by
  rcases rr_square_split w bb nn with bn|bn
  · have xq := (an_group w).single ((ag_rows w am_refl bn am_refl).mp eb) en
    have rx := zr_add w (zr_whole w (.inl (count_one w))) rb eb
    have xn := aq_comm w ((ri_double w two).mpr xx) (zr_axis w rx)
    exact bc_six w two en (am_move w xn xq am_refl am_refl) ra aa
  have xe := defect_assoc w (an_swap w eb) two bn
  have un := raq_neg_add w xe xe xx two
  have pos := ro_add w (ro_unit w).1 (ro_unit w).1 two
  exact ri_two_live w two (ro_proper w ⟨a,zr_real w ra,aa⟩ pos un).2

#print axioms bc_six
#print axioms bc_unit_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
