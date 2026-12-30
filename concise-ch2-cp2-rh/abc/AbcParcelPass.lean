import AbcParcelEntries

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

variable {A B C J : X}

/-- If j^(k+1)>s^k and j s^k<c^k then (jc)^k>(s²)^k.
    This uses both readings at k, without any radical comparison. -/
theorem abc_parcel_jump (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (hc : rc_count Q e o c)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l)
    (sk : rpow_at Q e o s k y) (ck : rpow_at Q e o c k x)
    (jy : am_mul Q e o j y t) (tx : Smaller Q e o t x)
    (jl : rpow_at Q e o j l z) (yz : Smaller Q e o y z)
    (ss : am_mul Q e o s s u) (jc : am_mul Q e o j c v) : Smaller Q e o u v := by
  have hy := abc_power_count w hs sk
  have hx := abc_power_count w hc ck
  have hz := abc_power_count w hj jl
  obtain ⟨J,jk,hJ,nJ,_⟩ := abc_power w hj nj hk
  obtain ⟨A,_,yy⟩ := cd_mul w hy hy
  obtain ⟨B,hB,zy⟩ := cd_mul w hz hy
  obtain ⟨C,_,Jx⟩ := cd_mul w hJ hx
  have Jj := aq_comm w ((rpow_step w jk kl).mp jl) (cd_axis w hJ)
  obtain ⟨q,_,Jt⟩ := cd_mul w hJ (count_mul w hj hy jy)
  have qB := am_congr w (am_compose w Jj jy Jt) zy am_refl am_refl
  have BC := (abc_dilate w (count_mul w hj hy jy) hx hJ nJ
    (am_move w Jt am_refl am_refl qB) Jx).mp tx
  obtain ⟨a,ha,_,ya⟩ := yz
  have AB := abc_mul_mono w hy hy ⟨a,ha,ya⟩ (abc_within_self w y) yy zy
  have uk := (rpow_product w ss sk sk).mpr yy
  have vk := (rpow_product w jc jk ck).mpr Jx
  exact (abc_order w (count_mul w hj hc jc) (count_mul w hs hs ss)).resolve_left fun vu =>
    read_no_back w BC (within_trans w (abc_power_mono w (count_mul w hj hc jc)
      (count_mul w hs hs ss) vu vk uk) AB)

/-- Multiplication by c makes the upper comparison fail one step
    later. The same parameter s occurs throughout. -/
theorem abc_parcel_pass (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l) (lm : IntrinsicSum Q l e m)
    (sk : rpow_at Q e o s k y) (ck : rpow_at Q e o c k x)
    (jy : am_mul Q e o j y t) (tx : Smaller Q e o t x)
    (jl : rpow_at Q e o j l z) (yz : Smaller Q e o y z)
    (sm : rpow_at Q e o s m A) (cl : rpow_at Q e o c l B) : Smaller Q e o A B := by
  have hy := abc_power_count w hs sk
  have hx := abc_power_count w hc ck
  obtain ⟨u,_,ss⟩ := cd_mul w hs hs
  obtain ⟨v,_,jc⟩ := cd_mul w hj hc
  obtain ⟨C,hC,ct⟩ := cd_mul w hc (count_mul w hj hy jy)
  have vy := am_compose w (aq_comm w jc (cd_axis w hc)) jy ct
  obtain ⟨g,hg,_,ug⟩ := abc_parcel_jump w hs hc hj nj hk kl sk ck jy tx jl yz ss jc
  obtain ⟨a,sl,_⟩ := abc_power w hs ns (rc_succ hk kl)
  have uy := am_compose w ss ((rpow_step w sk kl).mp sl) ((rpow_step w sl lm).mp sm)
  have AC := abc_mul_mono w (count_mul w hs hs ss) hy ⟨g,hg,ug⟩ (abc_within_self w y) uy vy
  have CB := (abc_dilate w (count_mul w hj hy jy) hx hc nc ct ((rpow_step w ck kl).mp cl)).mp tx
  exact abc_smooth_above w (abc_power_count w hs sm) (abc_power_count w hc cl) AC CB

#print axioms abc_parcel_jump
#print axioms abc_parcel_pass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
