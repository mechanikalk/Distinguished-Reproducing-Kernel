import CountGaussian
import RHBounds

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

/-- Only counting quotients are admitted. Arithmetic uses comparison rows. -/
def CountDvd (Q : X → X → Prop) (e o d n : X) : Prop :=
  ∃ k, rc_count Q e o k ∧ am_mul Q e o d k n

def CountPrime (Q : X → X → Prop) (e o p : X) : Prop :=
  rc_count Q e o p ∧ (¬ SameRow Q p o) ∧ (¬ SameRow Q p e) ∧
  ∀ x y, rc_count Q e o x → rc_count Q e o y → am_mul Q e o x y p →
    SameRow Q x e ∨ SameRow Q y e

theorem cd_axis (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x) :
    Aligned Q e x := am_star_axis w (rc_self w hx)

theorem cd_mul (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) : ∃ z, rc_count Q e o z ∧ am_mul Q e o x y z := by
  obtain ⟨z,xy,_⟩ := am_total w (cd_axis w hx) y
  exact ⟨z,count_mul w hx hy xy,xy⟩

theorem cd_zero (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (xo : SameRow Q x o) : CountDvd Q e o d x :=
  ⟨o,rc_null am_refl,am_move w (am_zero_right w (cd_axis w hd)) am_refl am_refl (am_rev xo)⟩

theorem cd_self (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x) :
    CountDvd Q e o x x := ⟨e,count_one w,am_one_right w (cd_axis w hx)⟩

theorem cd_move (w : rw_marked Q e o f M D P) (dvd : CountDvd Q e o x y)
    (xa : SameRow Q x a) (yb : SameRow Q y b) : CountDvd Q e o a b := by
  obtain ⟨k,hk,xk⟩ := dvd
  exact ⟨k,hk,am_move w xk xa am_refl yb⟩

theorem cd_trans (w : rw_marked Q e o f M D P)
    (ab : CountDvd Q e o a b) (bc : CountDvd Q e o b c) : CountDvd Q e o a c := by
  obtain ⟨x,hx,ax⟩ := ab
  obtain ⟨y,hy,by'⟩ := bc
  obtain ⟨z,hz,xy⟩ := cd_mul w hx hy
  obtain ⟨t,az,_⟩ := am_total w (ad_axis w ax) z
  exact ⟨z,hz,am_move w az am_refl am_refl (am_rev (am_assoc w ax xy by' az))⟩

theorem cd_add (w : rw_marked Q e o f M D P) (dx : CountDvd Q e o d x)
    (dy : CountDvd Q e o d y) (xy : IntrinsicSum Q x y z) : CountDvd Q e o d z := by
  obtain ⟨a,ha,da⟩ := dx
  obtain ⟨b,hb,db⟩ := dy
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨t,dc,_⟩ := am_total w (ad_axis w da) c
  exact ⟨c,count_add w ha hb ab,
    am_move w dc am_refl am_refl ((an_group w).single (ag_distrib w ab da db dc) xy)⟩

/-- Subtract only a known summand. In the reverse quotient order the
    missing summand and the excess multiple must both be zero. -/
theorem cd_diff (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (hy : rc_count Q e o y) (dx : CountDvd Q e o d x)
    (dz : CountDvd Q e o d z) (xy : IntrinsicSum Q x y z) : CountDvd Q e o d y := by
  obtain ⟨a,ha,da⟩ := dx
  obtain ⟨b,hb,db⟩ := dz
  have group := an_group w
  rcases rc_distance w ha hb with ⟨c,hc,ac|bc⟩
  · obtain ⟨t,_,dc⟩ := cd_mul w hd hc
    exact ⟨c,hc,am_move w dc am_refl am_refl (group.cancel (ag_distrib w ac da dc db) xy am_refl)⟩
  obtain ⟨t,ht,dc⟩ := cd_mul w hd hc
  obtain ⟨u,yu⟩ := group.reversible.toProbeSum.total y t
  have uo := group.cancel (az_rotate w xy yu (ag_distrib w bc db dc da))
    (group.reversible.toProbeSum.zero (ra_origin w) x).2 am_refl
  exact cd_zero w hd (ro_proper w (roc_nonnegative w hy) (roc_nonnegative w ht)
    ((ag_rows w am_refl am_refl uo).mp yu)).1

/-- Every nontrivial cofactor forces a strict drop on removing it. -/
theorem cd_drop (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (nz : ¬ SameRow Q z o) (xy : am_mul Q e o x y z)
    (ue : ¬ SameRow Q y e) : Smaller Q e o x z := by
  have nx := fun r => nz ((am_zero w xy).mpr (.inl r))
  have ny := fun r => nz ((am_zero w xy).mpr (.inr r))
  obtain ⟨a,ha,ay⟩ := (rc_cases hy).resolve_left ny
  have na : ¬ SameRow Q a o := fun ao => ue (am_rev ((rc_add_zero w ao).mp (an_swap w ay)))
  obtain ⟨t,ht,xa⟩ := cd_mul w hx ha
  exact ⟨t,ht,fun to' => ((am_zero w xa).mp to').elim nx na,
    ag_distrib w (an_swap w ay) (am_one_right w (cd_axis w hx)) xa xy⟩

theorem cd_antisymm (w : rw_marked Q e o f M D P)
    (xy : CountDvd Q e o x y) (yx : CountDvd Q e o y x) : SameRow Q x y := by
  obtain ⟨a,ha,xa⟩ := xy
  obtain ⟨b,hb,yb⟩ := yx
  rcases hs_row_cases w x o with xo|nx
  · exact am_trans xo (am_rev ((am_zero w xa).mpr (.inl xo)))
  obtain ⟨c,_,ab⟩ := cd_mul w ha hb
  obtain ⟨t,xc,_⟩ := am_total w (ad_axis w xa) c
  have unit := am_one_right w (ad_axis w xa)
  have ce := (am_cancel w nx xc unit).mpr (am_rev (am_assoc w xa ab yb xc))
  have ae := (factor_one w ha hb (am_move w ab am_refl am_refl ce)).1
  exact am_congr w unit xa am_refl (am_rev ae)

#print axioms CountDvd
#print axioms CountPrime
#print axioms cd_axis
#print axioms cd_mul
#print axioms cd_zero
#print axioms cd_self
#print axioms cd_move
#print axioms cd_trans
#print axioms cd_add
#print axioms cd_diff
#print axioms cd_drop
#print axioms cd_antisymm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
