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
variable {e o f d t h j b c r y z : X}

/-- From 9 = 8 + 1 ≤ 8 + 2 and 4 ≤ 5 we get 6² ≤ 2 · 5².
    After squaring, the gap from 4 · 5⁴ to 5⁵ is the positive count 5⁴. -/
theorem abc_parcel_five (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : am_mul Q e o d d h) (five : IntrinsicSum Q h e j)
    (eight : am_mul Q e o d h b) (nine : am_mul Q e o t t c)
    (six : am_mul Q e o d t r) (rk : rpow_at Q e o r h y)
    (jj : rpow_at Q e o j j z) : Smaller Q e o y z := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hh := count_mul w hd hd four
  have hj := rc_succ hh five
  have hr := count_mul w hd ht six
  obtain ⟨T,_,dT⟩ := cd_mul w hd hj
  have bT := ag_distrib w five eight (am_one_right w (cd_axis w hd)) dT
  have cT := abc_slope_add w (abc_within_self w b) ⟨e,count_one w,two⟩
    (an_swap w (abc_odd_start w two three four eight nine)) bT
  obtain ⟨R,hR,rr⟩ := cd_mul w hr hr
  obtain ⟨J,hJ,jJ⟩ := cd_mul w hj hj
  obtain ⟨A,hA,dA⟩ := cd_mul w hd hJ
  have ch := aq_comm w (aq_quad w six six four nine rr) (cd_axis w (count_mul w ht ht nine))
  have RA := abc_mul_mono w (count_mul w ht ht nine) hj cT ⟨e,count_one w,five⟩
    ch (am_compose w dT jJ dA)
  have sum := (ri_double w two).mp four
  have rR := rpow_succ (rpow_one w (cd_axis w hr)) two rr
  have Ry := (rpow_add_iff w rR rR sum).mp rk
  obtain ⟨L,hL,JL⟩ := cd_mul w hJ hJ
  have j2 := rpow_succ (rpow_one w (cd_axis w hj)) two jJ
  have j4 := rpow_add w j2 j2 sum JL
  obtain ⟨G,_,AA⟩ := cd_mul w hA hA
  have yG := abc_mul_mono w hR hA RA RA Ry AA
  have Gz := ad_right w (an_group w) five (aq_quad w dA dA four JL AA) am_one_left
    ((rpow_step w j4 five).mp jj)
  exact abc_smooth_above w (abc_power_count w hr rk) (abc_power_count w hj jj) yG
    ⟨L,hL,abc_power_live w hj (roc_live w hh five) j4,Gz⟩

#print axioms abc_parcel_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
