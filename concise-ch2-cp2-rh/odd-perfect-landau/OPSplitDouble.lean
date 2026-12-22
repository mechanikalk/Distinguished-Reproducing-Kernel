import OPSplitScale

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

/-- At least one side of a split of 2m lies below m.
    The old cover and the central quotient then work together. -/
theorem op_split_double (w : rw_marked Q e o f M D P)
    (whole : OPFact Q e o m g) (hc : rc_count Q e o c) (cover : OPSplitCover Q e o m g c)
    (mm : IntrinsicSum Q m m n) (gg : am_mul Q e o g g l) (hp : rc_count Q e o p)
    (lp : am_mul Q e o l p z) (pc : am_mul Q e o p c q) : OPSplitCover Q e o n z q := by
  intro a b i x y t v left right ai ib xy qt
  have hm := (op_row_counts w whole).1
  rcases op_bound w (rc_succ (op_row_counts w left).1 ai) hm with im|mi
  · exact op_split_side w whole hc cover mm gg hp lp pc left right ai ib xy qt im
  obtain ⟨j,be⟩ := (an_group w).reversible.toProbeSum.total b e
  have ja := bezout_translate w (an_swap w ai) be (an_swap w ib)
  obtain ⟨k,hk,_,mk⟩ := id mi
  have ma := (odd_upper w ai (show Within Q e o m i from ⟨k,hk,mk⟩)).resolve_right
    (fun eq => read_no_back w mi ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
  obtain ⟨s,mj⟩ := (an_group w).reversible.toProbeSum.total m j
  have jm := (op_shift w mj mm).mp ((op_shift w (an_swap w mj) ja).mpr ma)
  exact op_split_side w whole hc cover mm gg hp lp pc right left be ja (aq_comm w xy (cd_axis w (op_row_counts w right).2)) qt jm

theorem op_split_grow (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (whole : OPFact Q e o m g) (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (cover : OPSplitCover Q e o m g c) (mm : IntrinsicSum Q m m n)
    (dh : rpow_at Q e o d n h) (ch : Within Q e o c h)
    (hh : am_mul Q e o h h s) :
    ∃ z q, OPFact Q e o n z ∧ rc_count Q e o q ∧ (¬ SameRow Q q o) ∧
      OPSplitCover Q e o n z q ∧ Within Q e o q s := by
  obtain ⟨hm,hg⟩ := op_row_counts w whole
  obtain ⟨z,total⟩ := op_fact_exists w (count_add w hm hm mm)
  obtain ⟨l,hl,gg⟩ := cd_mul w hg hg
  obtain ⟨p,hp,lp⟩ := op_fact_dvd w whole whole mm total gg
  have np : ¬ SameRow Q p o := fun po => (op_band_all w total).1 ((am_zero w lp).mpr (.inr po))
  obtain ⟨q,hq,pc⟩ := cd_mul w hp hc
  have h' := op_period_power_count w (rc_succ (count_one w) two) dh
  obtain ⟨r,_,lh⟩ := cd_mul w hl h'
  have ng := (op_band_all w whole).1
  have ph := op_limit_cancel w hl (aq_live w gg ng ng) hp h' lp lh
    (op_pascal_size w two whole whole mm total gg dh lh)
  exact ⟨z,q,total,hq,aq_live w pc np nc,op_split_double w whole hc cover mm gg hp lp pc,
    op_mul_limits w h' hc ph ch pc hh⟩

#print axioms op_split_double
#print axioms op_split_grow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
