import RRSplitCut

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {K L W : X → X → X → Prop} {g l k' j' h' : X}

/-- A second reading of exactly the same compact observation: shift
    the first count by one. This has initial row u³ in place of u². -/
def RRShifted (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (c k j y : X) : Prop :=
  ∃ i, IntrinsicSum Q k e i ∧ CutWeight Q e o K i j c y

theorem rr_shift_split (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (px : ro_positive Q e o x) (read : K x x c) (xu : am_mul Q e o x u e)
    (uv : IntrinsicSum Q u v e) (uu : am_mul Q e o u u h) (uh : am_mul Q e o u h h') :
    RRSplit Q e o u v h' (RRShifted Q e o K c) := by
  have ru := ad_axis w uu
  have rv := az_diff_axis w ru am_unit uv
  have rh := am_closed w uu ru
  have split := rr_split_read w kval px read xu uv uu
  apply (rr_split_iff w ru rv).mpr
  intro k j y ck cj
  obtain ⟨t,wt⟩ := cut_term w ck cj px read
  have step := (split.2 k j t ck cj wt).1
  have next : RRSplitPower Q e o u v h' k j y ↔ am_mul Q e o u t y := by
    refine rr_power_step w ru ?_ y
    intro z uz
    obtain ⟨a,b,g,uk,vj,ab,gh⟩ := (rr_cut_power w kval px read xu uv uu).mp wt
    exact ⟨a,b,g,uk,vj,ab,aq_comm w (am_compose w uh (aq_comm w gh rh) uz) (ad_axis w gh)⟩
  constructor
  · rintro ⟨i,ki,wi⟩
    exact next.mpr ((step i y ki).mp wi)
  · intro term
    obtain ⟨i,ki⟩ := (an_group w).reversible.toProbeSum.total k e
    exact ⟨i,ki,(step i y ki).mpr (next.mp term)⟩

/-- The two initial rows agree precisely at the unit input. -/
theorem rr_shift_agrees (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (xu : am_mul Q e o x u e)
    (uu : am_mul Q e o u u h) (uh : am_mul Q e o u h h') :
    SameRow Q h h' ↔ SameRow Q x e := by
  have nu := (cut_inverse w px xu).2
  have rh := am_closed w uu (ad_axis w uu)
  have test := am_cancel w (aq_live w uu nu nu) (am_one_right w rh) (aq_comm w uh rh)
  exact test.symm.trans (am_cancel w px.2 (am_one_right w (ad_axis w xu)) xu)

/-- Both readings exist simultaneously and have the *same* successor
    factors. The factors and both initial rows are produced internally. -/
theorem rr_shift_pair (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (px : ro_positive Q e o x) (read : K x x c) :
    ∃ u v h h', am_mul Q e o x u e ∧ IntrinsicSum Q u v e ∧
      am_mul Q e o u u h ∧ am_mul Q e o u h h' ∧
      RRSplit Q e o u v h (fun k j => CutWeight Q e o K k j c) ∧
      RRSplit Q e o u v h' (RRShifted Q e o K c) ∧ (SameRow Q h h' ↔ SameRow Q x e) := by
  obtain ⟨u,ru,_,_,xu,_⟩ := am_inverse w (am_star_axis w (ro_self w px.1)) px.2
  obtain ⟨v,uv⟩ := (an_group w).reversible.onto u e
  obtain ⟨h,uu,_⟩ := am_total w ru u
  obtain ⟨p,uh,_⟩ := am_total w ru h
  exact ⟨u,v,h,p,xu,uv,uu,uh,rr_split_read w kval px read xu uv uu,
    rr_shift_split w kval px read xu uv uu uh,rr_shift_agrees w px xu uu uh⟩

theorem rr_shift_unit (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (read : K e e c) :
    CutWeight Q e o K o o c e ∧ RRShifted Q e o K c o o e ∧
    ∀ k j t, rc_count Q e o k → rc_count Q e o j →
      (RRShifted Q e o K c k j t ↔ CutWeight Q e o K k j c t) := by
  have uv := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  have square := rr_split_read w kval (ro_unit w) read am_one_left uv am_one_left
  have cube := rr_shift_split w kval (ro_unit w) read am_one_left uv am_one_left am_one_left
  exact ⟨(square.1 o o e am_refl am_refl).mpr am_refl,
    (cube.1 o o e am_refl am_refl).mpr am_refl,
    (rr_split_exact w kval (ro_unit w) read am_one_left uv cube).mpr am_one_left⟩

/-- A disagreement witnessed at the count one plus one, without any
    assumption that a second input or a compact reading has been supplied. -/
theorem rr_shift_two (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) :
    ∃ x c h, rc_count Q e o x ∧ IntrinsicSum Q e e x ∧ ro_positive Q e o x ∧ K x x c ∧
      CutWeight Q e o K o o c h ∧ ¬ RRShifted Q e o K c o o h := by
  obtain ⟨x,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have px := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨c,cc,_⟩ := (ac_total w x x).1
  have read := (kval _ _ _).mpr cc
  obtain ⟨u,v,h,p,_,_,_,_,square,cube,test⟩ := rr_shift_pair w kval px read
  refine ⟨x,c,h,rc_succ (count_one w) two,two,px,read,
    (square.1 o o h am_refl am_refl).mpr am_refl,?_⟩
  intro alt
  have xe := test.mp ((cube.1 o o h am_refl am_refl).mp alt)
  exact am_one_live w ((an_group w).cancel two
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2 xe)

#print axioms RRShifted
#print axioms rr_shift_split
#print axioms rr_shift_agrees
#print axioms rr_shift_pair
#print axioms rr_shift_unit
#print axioms rr_shift_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
