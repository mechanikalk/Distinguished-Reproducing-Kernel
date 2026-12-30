import AbcSmoothLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d t h j b c r x y z v : X}

/-- Factoring the difference of squares gives 9² = 1 + 8·10 = 1 + 5·16.
    Multiply by 9² and compare the resulting gap with 6⁴ = 16·9². -/
theorem abc_parcel_nine (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : am_mul Q e o d d h) (five : IntrinsicSum Q h e j)
    (eight : am_mul Q e o d h b) (nine : am_mul Q e o t t c)
    (six : am_mul Q e o d t r) (ck : rpow_at Q e o c h x)
    (rk : rpow_at Q e o r h y) (jy : am_mul Q e o j y z) (ry : am_mul Q e o r y v) :
    Smaller Q e o z x ∧ Within Q e o x v := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have nt := roc_live w hd three
  have hh := count_mul w hd hd four
  have hj := rc_succ hh five
  have hb := count_mul w hd hh eight
  have hc := count_mul w ht ht nine
  have nc := aq_live w nine nt nt
  obtain ⟨U,hU,db⟩ := cd_mul w hd hb
  obtain ⟨A,hA,cc⟩ := cd_mul w hc hc
  have nA := aq_live w cc nc nc
  have dd := (ri_double w two).mp four
  have dh := rpow_succ (rpow_one w (cd_axis w hd)) two four
  have tc := rpow_succ (rpow_one w (cd_axis w ht)) two nine
  have cA := rpow_succ (rpow_one w (cd_axis w hc)) two cc
  have dU := rpow_add w dh dh dd (am_compose w four eight db)
  have tA := rpow_add w tc tc dd cc
  have UA := (rpow_product w six dU tA).mp rk
  have AA := (rpow_add_iff w cA cA dd).mp ck
  obtain ⟨L,_,dj⟩ := cd_mul w hd hj
  obtain ⟨G,_,jU⟩ := cd_mul w hj hU
  have de := am_one_right w (cd_axis w hd)
  have eb := abc_odd_start w two three four eight nine
  have bd := ag_distrib w five eight de dj
  have ec := az_rotate w two eb (an_swap w bd)
  have Lb := am_compose w (aq_comm w dj (cd_axis w hj)) db jU
  have eG := abc_square_difference w (count_one w) hc eb ec am_one_left cc
    (aq_comm w Lb (cd_axis w hb))
  have zA := ad_right w (an_group w) (an_swap w eG) (am_compose w jU UA jy) am_one_left AA
  have hd' := ag_distrib w three four de six
  have ej := az_rotate w two (an_swap w five) (an_swap w hd')
  have zy := ad_right w (an_group w) (an_swap w ej) jy am_one_left ry
  have ny := abc_power_live w (count_mul w hd ht six) (aq_live w six nd nt) rk
  have Ay := divisor_within w hA ny ⟨U,hU,aq_comm w UA (cd_axis w hA)⟩
  exact ⟨⟨A,hA,nA,zA⟩,abc_slope_add w (abc_within_self w z) Ay zA zy⟩

#print axioms abc_parcel_nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
