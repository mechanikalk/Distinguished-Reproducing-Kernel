import AbcSmooth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k m u b y a x z t v j l : X}

/-- At m = 2k the squared width is u^m b^m. It is at most
    y(a b^m), which is strictly below y². -/
theorem abc_smooth_price (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (kk : IntrinsicSum Q k k m)
    (hU : rc_count Q e o u) (nU : ¬ SameRow Q u o)
    (hB : rc_count Q e o b) (nB : ¬ SameRow Q b o)
    (hY : rc_count Q e o y) (nY : ¬ SameRow Q y o) (hA : rc_count Q e o a)
    (um : rpow_at Q e o u m x) (bm : rpow_at Q e o b m z)
    (ay : am_mul Q e o a y t) (az : am_mul Q e o a z v)
    (xt : Within Q e o x t) (vy : Smaller Q e o v y)
    (ub : am_mul Q e o u b j) (jk : rpow_at Q e o j k l) : Smaller Q e o l y := by
  obtain ⟨L,_,hL,_,unique⟩ := abc_power w (count_mul w hU hB ub) (aq_live w ub nU nB) hk
  have hl := count_move w hL (unique l jk)
  have hx := abc_power_count w hU um
  have hz := abc_power_count w hB bm
  have hv := count_mul w hA hz az
  obtain ⟨p,_,ll⟩ := cd_mul w hl hl
  obtain ⟨q,_,yv⟩ := cd_mul w hY hv
  obtain ⟨r,_,yy⟩ := cd_mul w hY hY
  have xz := (rpow_product w ub um bm).mp (rpow_add w jk jk kk ll)
  have tz := am_compose w (aq_comm w ay (cd_axis w hY)) az yv
  have pq := abc_mul_mono w hx hz xt (abc_within_self w z) xz tz
  have qr := (abc_dilate w hv hY hY nY yv yy).mp vy
  exact (abc_order w hY hl).resolve_left fun yl =>
    read_no_back w qr (within_trans w (abc_mul_mono w hY hl yl yl yy ll) pq)

#print axioms abc_smooth_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
