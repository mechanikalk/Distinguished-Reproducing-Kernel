import AbcMomentLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k m n p q r s u v x y z : X}

/-- The same gap occurs in ak + d = ic and jc + d = bk. Each
    shared divisor therefore divides d, and the coprimality of
    the first triple makes their product divide d. -/
theorem abc_slope_divisor (w : rw_marked Q e o f M D P)
    (left : AbcPoint Q e o a b c n r) (right : AbcPoint Q e o i j k m s)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (xa : CountDvd Q e o x a) (yb : CountDvd Q e o y b) (zc : CountDvd Q e o z c)
    (xi : CountDvd Q e o x i) (yj : CountDvd Q e o y j) (zk : CountDvd Q e o z k)
    (xy : am_mul Q e o x y p) (pz : am_mul Q e o p z q)
    (ak : am_mul Q e o a k u) (ic : am_mul Q e o i c v)
    (hd : rc_count Q e o d) (gap : IntrinsicSum Q u d v) : CountDvd Q e o q d := by
  obtain ⟨hc,nc,_⟩ := abc_positive w left
  obtain ⟨ha,hb,_,_,cop,sum,⟨t,ab,_⟩,_⟩ := left
  obtain ⟨hi,hj,_,_,_,add,_⟩ := right
  have hk := count_add w hi hj add
  have xd := cd_diff w hx hd (cd_trans w xa ⟨k,hk,ak⟩) (cd_trans w xi ⟨c,hc,ic⟩) gap
  have zd := cd_diff w hz hd (cd_trans w zk ⟨a,ha,aq_comm w ak (cd_axis w hk)⟩)
    (cd_trans w zc ⟨i,hi,aq_comm w ic (cd_axis w hc)⟩) gap
  obtain ⟨B,_,bk⟩ := cd_mul w hb hk
  obtain ⟨J,_,jc⟩ := cd_mul w hj hc
  obtain ⟨C,_,ck⟩ := cd_mul w hc hk
  have group := an_group w
  have uB := ad_right w group sum ak bk ck
  have vJ := ad_right w group add ic jc (aq_comm w ck (cd_axis w hk))
  obtain ⟨g,dJ⟩ := group.reversible.toProbeSum.total d J
  have gB := group.cancel (az_rotate w gap dJ vJ) uB am_refl
  have JB := an_swap w ((ag_rows w am_refl am_refl gB).mp dJ)
  have yd := cd_diff w hy hd (cd_trans w yj ⟨c,hc,jc⟩) (cd_trans w yb ⟨k,hk,bk⟩) JB
  have pd := crt_product_dvd w hx hy xy
    (fun h hh dx dy => cop h hh (cd_trans w dx xa) (cd_trans w dy yb)) xd yd
  have pt := abc_dvd_product w xa yb xy ab
  have tc := abc_split_coprime w ha hb nc cop sum ab
  exact crt_product_dvd w (count_mul w hx hy xy) hz pz
    (fun h hh dp dz => tc h hh (cd_trans w dp pt) (cd_trans w dz zc)) pd zd

#print axioms abc_slope_divisor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
