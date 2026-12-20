import AbcFourth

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

/-- An estimate including every representative of the three outputs. -/
def AbcEstimate (Q : X → X → Prop) (e o c r k d : X) : Prop :=
  ∀ x y z, AbcReading Q e o c r k d x y z → Within Q e o x z

theorem abc_estimate_lower (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c) (ac : Within Q e o a c)
    (bound : AbcEstimate Q e o c r k d) : AbcEstimate Q e o a r k d := by
  rintro x y z ⟨ak,rl,dy⟩
  obtain ⟨u,_,ck,_⟩ := rpow_total w (cd_axis w hc) (rpow_count ak)
  exact within_trans w (abc_power_mono w ha hc ac ak ck) (bound u y z ⟨ck,rl,dy⟩)

/-- Suppose the height becomes c² and the new radical is at most rc.
    An estimate at j=(k+1)+k descends at the same multiplier.
    Both sides have the common positive factor (c^(k+1))². -/
theorem abc_square_descent (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hs : rc_count Q e o s) (cc : am_mul Q e o c c u)
    (rc : am_mul Q e o r c m) (sm : Within Q e o s m)
    (kl : IntrinsicSum Q k e l) (lk : IntrinsicSum Q l k j)
    (bound : AbcEstimate Q e o u s j d) : AbcEstimate Q e o c r k d := by
  rintro x y z ⟨ck,⟨i,ki,ri⟩,dy⟩
  have rl := rpow_move w ri am_refl ((an_group w).single ki kl) am_refl
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rl
  have hz := count_mul w hd hy dy
  have nz := aq_live w dy nd (abc_power_live w hr nr rl)
  obtain ⟨p,cl,hp,np,_⟩ := abc_power w hc nc (rpow_count rl)
  obtain ⟨q,hq,px⟩ := cd_mul w hp hx
  obtain ⟨t,ht,pz⟩ := cd_mul w hp hz
  have cj := rpow_add w cl ck lk px
  obtain ⟨A,_,qq⟩ := cd_mul w hq hq
  have uj := (rpow_product w cc cj cj).mpr qq
  obtain ⟨L,jL⟩ := (an_group w).reversible.toProbeSum.total j e
  have ll := az_rotate w lk kl jL
  obtain ⟨B,_,sL,_⟩ := rpow_total w (cd_axis w hs) (rc_succ (rpow_count cj) jL)
  obtain ⟨E,_,dB⟩ := cd_mul w hd (abc_power_count w hs sL)
  have AE := bound A B E ⟨uj,⟨L,jL,sL⟩,dB⟩
  obtain ⟨g,hg,yp⟩ := cd_mul w hy hp
  have ml := (rpow_product w rc rl cl).mpr yp
  obtain ⟨G,hG,gg⟩ := cd_mul w hg hg
  have BG := abc_power_mono w hs (count_mul w hr hc rc) sm sL (rpow_add w ml ml ll gg)
  have gd := am_compose w (aq_comm w yp (cd_axis w hp)) (aq_comm w dy (cd_axis w hy)) pz
  have dg := aq_comm w gd (cd_axis w hd)
  obtain ⟨D',_,dd⟩ := cd_mul w hd hd
  obtain ⟨T,_,tt⟩ := cd_mul w ht ht
  have ET := abc_mul_mono w hd hG (count_square_bound w hd dd) BG dB (aq_quad w dg dg dd gg tt)
  refine (abc_order w hx hz).resolve_right ?_
  intro zx
  have tq := (abc_dilate w hz hx hp np pz px).mp zx
  obtain ⟨b,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have TA := abc_power_strict w ht (aq_live w pz np nz)
    hq (aq_live w px np (abc_power_live w hc nc ck)) tq (roc_live w (count_one w) two)
    (rpow_succ (rpow_one w (cd_axis w ht)) two tt)
    (rpow_succ (rpow_one w (cd_axis w hq)) two qq)
  exact read_no_back w TA (within_trans w AE ET)

/-- Incorporate the fixed scale raised to k+1 in the multiplier. -/
theorem abc_estimate_scale (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hr : rc_count Q e o r) (hd : rc_count Q e o d)
    (kl : IntrinsicSum Q k e l) (ar : am_mul Q e o a r s)
    (al : rpow_at Q e o a l v) (dv : am_mul Q e o d v h)
    (bound : AbcEstimate Q e o c s k d) : AbcEstimate Q e o c r k h := by
  rintro x y z ⟨ck,⟨i,ki,ri⟩,hy⟩
  have rl := rpow_move w ri am_refl ((an_group w).single ki kl) am_refl
  obtain ⟨q,hq,vy⟩ := cd_mul w (abc_power_count w ha al) (abc_power_count w hr rl)
  obtain ⟨t,_,dq⟩ := cd_mul w hd hq
  exact bound x q z ⟨ck,⟨l,kl,(rpow_product w ar al rl).mpr vy⟩,
    am_move w dq am_refl am_refl (am_rev (am_assoc w dv vy hy dq))⟩

#print axioms AbcEstimate
#print axioms abc_estimate_lower
#print axioms abc_square_descent
#print axioms abc_estimate_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
