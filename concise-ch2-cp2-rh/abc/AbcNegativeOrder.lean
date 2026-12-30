import AbcChainLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a d i m p s u v x y z : X}

/-- Exchange the two counting indices. If the mth power of a has
    unit remainder, the mth power of a^u has unit remainder too. -/
theorem abc_unit_exponent (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a)
    (ax : rpow_at Q e o a u x) (az : rpow_at Q e o a m z)
    (unit : CongruentCount Q e o p z e) :
    ∃ t, rpow_at Q e o x m t ∧ CongruentCount Q e o p t e := by
  have hu := rpow_count ax
  have hm := rpow_count az
  obtain ⟨b,_,xb,_⟩ := rpow_total w (cd_axis w (abc_power_count w ha ax)) hm
  obtain ⟨t,_,zt,_⟩ := rpow_total w (cd_axis w (abc_power_count w ha az)) hu
  have bt := abc_swap_indices w hu hm ax az xb zt
  refine ⟨t,rpow_move w xb am_refl am_refl bt,?_⟩
  refine rpow_induct zt (fun _ r => CongruentCount Q e o p r e) ?_ ?_
  · intro _ r _ re
    exact residue_symm (residue_of_row w hp.1 hp.2.1 (count_one w) (am_rev re))
  intro _ _ _ _ _ ih _ mul
  exact residue_mul w hp.1 hp.2.1 unit ih mul am_one_left

/-- When p divides x + 1, the equality x² + (x + 1) = x(x + 1) + 1
    gives a common remainder for x² and the unit. -/
theorem abc_negative_square (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hx : rc_count Q e o x)
    (xe : IntrinsicSum Q x e y) (py : CountDvd Q e o p y)
    (xx : am_mul Q e o x x s) : CongruentCount Q e o p s e := by
  obtain ⟨t,_,xy⟩ := cd_mul w hx (rc_succ hx xe)
  have sx := ag_distrib w xe xx (am_one_right w (cd_axis w hx)) xy
  obtain ⟨l,te⟩ := (an_group w).reversible.toProbeSum.total t e
  obtain ⟨j,hj,pj⟩ := cd_trans w py ⟨x,hx,aq_comm w xy (cd_axis w (rc_succ hx xe))⟩
  obtain ⟨k,hk,pk⟩ := py
  exact residue_trans w hp.1
    (residue_add_multiple w (count_mul w hx hx xx) hp.1 hp.2.1 hk pk (az_rotate w sx xe te))
    (residue_symm (residue_add_multiple w (count_one w) hp.1 hp.2.1 hj pj (an_swap w te)))

/-- Powers of a negative unit alternate between the two signs.
    A return at the odd sign would make p divide two. -/
theorem abc_negative_even (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p)
    (odd : ¬ CountDvd Q e o p d) (ha : rc_count Q e o a)
    (ax : rpow_at Q e o a u x) (xe : IntrinsicSum Q x e y) (py : CountDvd Q e o p y)
    (az : rpow_at Q e o a m z) (unit : CongruentCount Q e o p z e) :
    CountDvd Q e o d m := by
  have hd := rc_succ (count_one w) two
  have hx := abc_power_count w ha ax
  obtain ⟨s,_,xx⟩ := cd_mul w hx hx
  have se := abc_negative_square w hp hx xe py xx
  obtain ⟨t,xt,te⟩ := abc_unit_exponent w hp ha ax az unit
  let parity := fun j r =>
    (CountDvd Q e o d j ∧ CongruentCount Q e o p r e) ∨
    (∃ k, CountDvd Q e o d k ∧ IntrinsicSum Q k e j ∧ CongruentCount Q e o p r x)
  have signs : parity m t := by
    refine rpow_induct xt parity ?_ ?_
    · intro j r jo re
      exact .inl ⟨cd_zero w hd jo,
        residue_symm (residue_of_row w hp.1 hp.2.1 (count_one w) (am_rev re))⟩
    intro j l r b xr ih je xb
    have rx := aq_comm w xb (rpow_axis w xr)
    rcases ih with ⟨dj,re⟩|⟨k,dk,ke,rs⟩
    · exact .inr ⟨j,dj,je,residue_mul_right w hp.1 hp.2.1 re hx rx am_one_left⟩
    exact .inl ⟨cd_add w dk (cd_self w hd) (az_rotate w ke two je),
      residue_trans w hp.1 (residue_mul_right w hp.1 hp.2.1 rs hx rx xx) se⟩
  rcases signs with ⟨dm,_⟩|⟨_,_,_,tx⟩
  · exact dm
  have same := residue_trans w hp.1 (residue_symm tx) te
  have yd := residue_add_right w hp.1 hp.2.1 same (count_one w) xe two
  exact (odd (residue_dvd_transport w hp.1 yd py)).elim

/-- If a^(2^i) is a negative unit modulo the odd prime p, every
    return exponent is divisible by 2^(i+1). At each step square the
    base and halve both exponents, preserving the two output rows. -/
theorem abc_negative_order (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p)
    (odd : ¬ CountDvd Q e o p d) (ha : rc_count Q e o a)
    (du : rpow_at Q e o d i u) (ax : rpow_at Q e o a u x)
    (xe : IntrinsicSum Q x e y) (py : CountDvd Q e o p y)
    (az : rpow_at Q e o a m z) (unit : CongruentCount Q e o p z e)
    (dv : am_mul Q e o d u v) : CountDvd Q e o v m := by
  have hd := rc_succ (count_one w) two
  refine rpow_induct du (fun _ j => ∀ b k l, rc_count Q e o b →
    rpow_at Q e o b j x → rpow_at Q e o b k z → am_mul Q e o d j l →
    CountDvd Q e o l k) ?_ ?_ a m v ha ax az dv
  · intro _ j _ je b k l hb bx bz dj
    have dl := am_congr w (am_one_right w (cd_axis w hd)) dj am_refl (am_rev je)
    exact cd_move w (abc_negative_even w two hp odd hb bx xe py bz unit) dl am_refl
  intro _ _ r j dr ih _ dj b k l hb bx bz dl
  obtain ⟨h,hh,dh⟩ := abc_negative_even w two hp odd hb bx xe py bz unit
  obtain ⟨B,hB,bb⟩ := cd_mul w hb hb
  have bB := rpow_succ (rpow_one w (cd_axis w hb)) two bb
  obtain ⟨S,_,bs,_⟩ := rpow_total w (cd_axis w hB) (abc_power_count w hd dr)
  obtain ⟨T,_,bt,_⟩ := rpow_total w (cd_axis w hB) hh
  have Bx := rpow_move w bs am_refl am_refl (rpow_unique w (abc_power_iterate w bB bs dj) bx)
  have Bz := rpow_move w bt am_refl am_refl (rpow_unique w (abc_power_iterate w bB bt dh) bz)
  obtain ⟨q,hq,jq⟩ := ih B h j hB Bx Bz dj
  exact ⟨q,hq,am_compose w dl jq dh⟩

#print axioms abc_unit_exponent
#print axioms abc_negative_square
#print axioms abc_negative_even
#print axioms abc_negative_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
