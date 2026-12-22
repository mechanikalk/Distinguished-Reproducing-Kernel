import AbcQuietLower
import AbcParcelNine

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d t h j b c r : X}

/-- The height of 1 + 8 = 9 is selected at index five. Since
    6² = 9·4, multiplying 4·6⁴ < 9⁴ by nine gives 6⁶ < 9⁵. -/
theorem abc_column_nine (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : am_mul Q e o d d h) (five : IntrinsicSum Q h e j)
    (eight : am_mul Q e o d h b) (nine : am_mul Q e o t t c)
    (six : am_mul Q e o d t r) : AbcEarlyHeight Q e o j c := by
  obtain ⟨n,point,_⟩ := abc_smooth_nine w two three four eight nine six
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  have hd := rc_succ (count_one w) two
  have hh := count_mul w hd hd four
  have add := ag_distrib w three four (am_one_right w (cd_axis w hd)) six
  have jr := (rc_add_step w two five).mp add
  obtain ⟨x,ck,hx,_⟩ := abc_power w hc nc hh
  obtain ⟨y,rk,hy,_⟩ := abc_power w hr nr hh
  obtain ⟨z,_,jy⟩ := cd_mul w (rc_succ hh five) hy
  obtain ⟨v,_,ry⟩ := cd_mul w hr hy
  have zx := (abc_parcel_nine w two three four five eight nine six ck rk jy ry).1
  obtain ⟨A,hA,hyA⟩ := cd_mul w hh hy
  have Ax := abc_smooth_above w hA hx
    ⟨y,hy,ad_right w (an_group w) five hyA am_one_left jy⟩ zx
  obtain ⟨M',_,rr⟩ := cd_mul w hr hr
  have ch := aq_comm w (aq_quad w six six four nine rr) (cd_axis w hc)
  obtain ⟨U,_,cA⟩ := cd_mul w hc hA
  obtain ⟨V,_,cx⟩ := cd_mul w hc hx
  have rd := rpow_succ (rpow_one w (cd_axis w hr)) two rr
  have rU := rpow_add w rd rk (an_swap w add) (am_compose w ch hyA cA)
  exact (abc_common_height w).mpr ⟨e,b,n,r,r,V,U,point,jr,rpow_succ ck five cx,rU,
    (abc_dilate w hA hx hc nc cA cx).mp Ax⟩

/-- Supply the height nine and its comparison at five directly.
    Examples using this starting point need no uniformity statement. -/
theorem abc_column_seed (w : rw_marked Q e o f M D P) :
    ∃ d t h j c, IntrinsicSum Q e e d ∧ IntrinsicSum Q d e t ∧ am_mul Q e o d d h ∧
      IntrinsicSum Q h e j ∧ am_mul Q e o t t c ∧ AbcEarlyHeight Q e o j c := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨t,three⟩ := plus d e
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  obtain ⟨h,hh,four⟩ := cd_mul w hd hd
  obtain ⟨j,five⟩ := plus h e
  obtain ⟨b,_,eight⟩ := cd_mul w hd hh
  obtain ⟨c,_,nine⟩ := cd_mul w ht ht
  obtain ⟨r,_,six⟩ := cd_mul w hd ht
  have pick := abc_column_nine w two three four five eight nine six
  exact ⟨d,t,h,j,c,two,three,four,five,nine,pick⟩

#print axioms abc_column_nine
#print axioms abc_column_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
