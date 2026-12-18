import RHSixClass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- Two and three are the ranks. The period is their product. -/
def SixCounts (Q : X → X → Prop) (e a b c d s : X) :=
  IntrinsicSum Q e e a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q b e c ∧
  IntrinsicSum Q c e d ∧ IntrinsicSum Q d e s

theorem six_counts (w : rw_marked Q e o f M D P) :
    ∃ a b c d s, SixCounts Q e a b c d s := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,ea⟩ := add e e
  obtain ⟨b,ab⟩ := add a e
  obtain ⟨c,bc⟩ := add b e
  obtain ⟨d,cd⟩ := add c e
  obtain ⟨s,ds⟩ := add d e
  exact ⟨a,b,c,d,s,ea,ab,bc,cd,ds⟩

theorem six_ranks (w : rw_marked Q e o f M D P) (h : SixCounts Q e a b c d s) :
    rc_count Q e o a ∧ rc_count Q e o b ∧ rc_count Q e o s ∧ ¬ SameRow Q s o ∧
    am_mul Q e o a b s ∧ IntrinsicSum Q b b s := by
  obtain ⟨ea,ab,bc,cd,ds⟩ := h
  have ha := rc_succ (count_one w) ea
  have hb := rc_succ ha ab
  have hd := rc_succ (rc_succ hb bc) cd
  have three := az_rotate w (az_rotate w bc ea cd) ab ds
  exact ⟨ha,hb,rc_succ hd ds,roc_live w hd ds,(ri_double w ea).mpr three,three⟩

theorem six_power_iff (w : rw_marked Q e o f M D P) (h : SixCounts Q e a b c d s)
    (rz : Aligned Q e z) : MuSix Q e o z ↔ rpow_at Q e o z s e := by
  have one := rpow_one w rz
  have twice := h.1
  have thrice := h.2.1
  obtain ⟨_,_,_,_,_,bb⟩ := six_ranks w h
  constructor
  · rintro ⟨t,⟨k,zz,zk⟩,tt⟩
    have cube := rpow_succ (rpow_succ one twice zz) thrice zk
    exact rpow_add w cube cube bb tt
  intro fixed
  obtain ⟨k,zz,_⟩ := am_total w rz z
  obtain ⟨t,zk,_⟩ := am_total w rz k
  have cube := rpow_succ (rpow_succ one twice zz) thrice zk
  exact ⟨t,⟨k,zz,zk⟩,(rpow_add_iff w cube cube bb).mp fixed⟩

theorem sixth_not_unit (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v) :
    ¬ SameRow Q u e ∧ ¬ IntrinsicSum Q e u o := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  have ru := ad_axis w pair.2.2
  constructor
  · intro ue
    have vo := g.cancel pair.2.1 (zero u).2 (am_rev ue)
    exact am_one_live w ((am_zero w pair.2.2).mpr (.inr vo))
  intro eu
  have vu := (am_cancel w (fun hu => am_one_live w ((am_zero w pair.2.2).mpr (.inl hu)))
    pair.2.2 (sign_unit w eu)).mpr am_refl
  have eq := (ag_rows w am_refl vu am_refl).mp pair.2.1
  obtain ⟨d,ee⟩ := g.reversible.toProbeSum.total e e
  have dd := raq_neg_add w eu eu ee eq
  exact roc_live w (rc_succ (count_one w) ee) dd am_refl

/-- The powers in order are 1, u, -v, -1, -u, v, 1. -/
theorem sixth_cycle (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v)
    (h : SixCounts Q e a b c d s) (neg : IntrinsicSum Q e n o)
    (ux : IntrinsicSum Q u x o) (vy : IntrinsicSum Q v y o) :
    rpow_at Q e o u e u ∧ rpow_at Q e o u a y ∧ rpow_at Q e o u b n ∧
    rpow_at Q e o u c x ∧ rpow_at Q e o u d v ∧ rpow_at Q e o u s e ∧
    ¬ SameRow Q u e ∧ ¬ SameRow Q y e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q x e ∧ ¬ SameRow Q v e := by
  have ru := ad_axis w pair.2.2
  have one := rpow_one w ru
  have uu := sixth_square w pair vy
  have two := rpow_succ one h.1 uu
  have root := sixth_cube w pair neg
  have mu : MuSix Q e o u := ⟨n,root,sign_unit w neg⟩
  obtain ⟨p,pp,up⟩ := root
  have un := am_move w up am_refl (am_congr w pp uu am_refl am_refl) am_refl
  have three := rpow_succ two h.2.1 un
  have four := rpow_succ three h.2.2.1 (aq_comm w (sign_mul w neg ux) ru)
  obtain ⟨l,ul,_⟩ := am_total w ru x
  have lv := an_unique w (ag_distrib w ux uu ul (am_zero_right w ru)) (an_swap w vy)
  have five := rpow_succ four h.2.2.2.1 (am_move w ul am_refl am_refl lv)
  have left := sixth_not_unit w pair
  have right := sixth_not_unit w (sixth_reverse w pair)
  exact ⟨one,two,three,four,five,(six_power_iff w h ru).mp mu,left.1,
    fun h => right.2 (an_swap w ((ag_rows w am_refl h am_refl).mp vy)),
    fun h => an_distinct w neg (am_rev h),
    fun h => left.2 (an_swap w ((ag_rows w am_refl h am_refl).mp ux)),right.1⟩

#print axioms SixCounts
#print axioms six_counts
#print axioms six_ranks
#print axioms six_power_iff
#print axioms sixth_not_unit
#print axioms sixth_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
