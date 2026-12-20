import OPSquareRead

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

/-- In an odd perfect reading, halving the even chain halves the whole
    product. The half and the complementary sum must both be odd. -/
theorem op_half (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hn : rc_count Q e o n) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hu : rc_count Q e o u)
    (bu : am_mul Q e o b u s) (db : CountDvd Q e o d b) :
    (¬ CountDvd Q e o d u) ∧
      ∃ r, rc_count Q e o r ∧ am_mul Q e o d r b ∧ am_mul Q e o r u n ∧
        ¬ CountDvd Q e o d r := by
  obtain ⟨r,hr,dr⟩ := db
  obtain ⟨v,_,ru⟩ := cd_mul w hr hu
  have hd := rc_succ (count_one w) two
  obtain ⟨l,_,dn⟩ := cd_mul w hd hn
  have ls := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dn) perfect
  obtain ⟨t,dt,_⟩ := am_total w (cd_axis w hd) v
  have tl := am_trans (am_rev (am_assoc w dr ru bu dt)) (am_rev ls)
  have vn := (am_cancel w (roc_live w (count_one w) two) dt dn).mpr tl
  have rn := am_move w ru am_refl am_refl vn
  exact ⟨fun du => odd (cd_trans w du ⟨r,hr,aq_comm w rn (cd_axis w hu)⟩),
    r,hr,dr,rn,fun dv => odd (cd_trans w dv ⟨u,hu,rn⟩)⟩

/-- With a=p^k, b=2r and u=av, the equations bu=2n and n=am
    are equivalent to the single complementary equation m=rv. -/
theorem op_balance (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (na : ¬ SameRow Q a o) (hn : rc_count Q e o n)
    (hr : rc_count Q e o r) (hv : rc_count Q e o v)
    (am : am_mul Q e o a m n) (dr : am_mul Q e o d r b) (av : am_mul Q e o a v u)
    (bu : am_mul Q e o b u s) :
    IntrinsicSum Q n n s ↔ am_mul Q e o r v m := by
  have hd := rc_succ (count_one w) two
  obtain ⟨l,_,dn⟩ := cd_mul w hd hn
  have nn := ad_right w (an_group w) two am_one_left am_one_left dn
  obtain ⟨t,_,rv⟩ := cd_mul w hr hv
  obtain ⟨j,da,_⟩ := am_total w (cd_axis w hd) a
  have jt := aq_quad w dr av da rv bu
  obtain ⟨g,at',_⟩ := am_total w (ad_axis w am) t
  obtain ⟨i,dg,_⟩ := am_total w (cd_axis w hd) g
  have si := am_assoc w da at' jt dg
  have cancel := am_cancel w (roc_live w (count_one w) two) dg dn
  constructor
  · intro perfect
    have il := am_trans (am_rev si) ((an_group w).single perfect nn)
    exact am_move w rv am_refl am_refl ((am_cancel w na at' am).mpr (cancel.mpr il))
  intro given
  have tm := am_congr w rv given am_refl am_refl
  have il := cancel.mp ((am_cancel w na at' am).mp tm)
  exact (ag_rows w am_refl am_refl (am_rev (am_trans si il))).mp nn

#print axioms op_half
#print axioms op_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
