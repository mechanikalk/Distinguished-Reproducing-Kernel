import BPMeet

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
variable {K L : X → X → X → Prop}


variable {g h A B R S U V W Y Z : X}

/-- Among rational abscissas the only vertical with a blank ordinate
    is the one through the anchor. -/
theorem bp_blank (w : rw_marked Q e o f M D P)
    (curve : BSDCubic Q e o K L i p n c)
    (rx : ZRational Q e o x) (pt : FibrePoint Q e o c x y) (xr : IntrinsicSum Q x n r) :
    SameRow Q y o ↔ SameRow Q r o := by
  have grp := an_group w
  obtain ⟨a,ea⟩ := grp.reversible.onto e x
  have ra := az_diff_axis w am_unit (zr_axis w rx) ea
  obtain ⟨_,_,_,_,_,_,_,_,zero,rat,_⟩ := curve.2 a e a x r (ap_scalar w ra) ea xr
  refine ⟨fun yo => (rat ((bsd_vertical w pt).mpr (.inl yo))).mp
    ((field_rational w).mpr rx),?_⟩
  intro ro
  rcases (bsd_vertical w pt).mp (zero.mpr (.inl ro)) with yo|yo
  · exact yo
  exact (rc_add_zero w am_refl).mp yo

/-- The affine first change has no finite slope at a blank ordinate
    of a nonsingular member. -/
theorem bp_contact_live (w : rw_marked Q e o f M D P)
    (smooth : ¬ FibreSingular Q e o c) (pt : FibrePoint Q e o c x y)
    (contact : BPContact Q e o m x y) : ¬ SameRow Q y o := by
  intro yo
  obtain ⟨X',Y',Z',t,xx,xy,yz,my,tt⟩ := contact
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have blank := (am_zero w my).mpr (.inr yo)
  have zo := (an_group w).single ((ag_rows w blank blank am_refl).mp tt) oo
  exact smooth ⟨x,y,pt,⟨X',Y',xx,xy,(ag_rows w am_refl am_refl zo).mp yz⟩,
    (ag_rows w (am_rev yo) (am_rev yo) am_refl).mp oo⟩

theorem bp_slope_contact (w : rw_marked Q e o f M D P)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y) (ny : ¬ SameRow Q y o) :
    ∃ m, ZRational Q e o m ∧ BPContact Q e o m x y ∧
      ∀ p, BPContact Q e o p x y → SameRow Q m p := by
  have grp := an_group w
  obtain ⟨X',xx,_⟩ := am_total w (zr_axis w rx) x
  obtain ⟨Y',xy⟩ := grp.reversible.toProbeSum.total X' X'
  obtain ⟨Z',yz⟩ := grp.reversible.toProbeSum.total Y' X'
  obtain ⟨d,yy⟩ := grp.reversible.toProbeSum.total y y
  have rd := zr_add w ry ry yy
  have rX := zr_mul w rx rx xx
  have rZ := zr_add w (zr_add w rX rX xy) rX yz
  have nd : ¬ SameRow Q d o := fun blank => ny
    (ri_half_unique w yy (grp.reversible.toProbeSum.zero (ra_origin w) o).1 blank)
  obtain ⟨m,md⟩ := ap_divide w (zr_axis w rd) (zr_axis w rZ) nd
  obtain ⟨t,my,_⟩ := am_total w (ad_axis w md) y
  have tt := ag_distrib w yy my my md
  refine ⟨m,bp_div w rd rZ nd (aq_comm w md (zr_axis w rd)),⟨X',Y',Z',t,xx,xy,yz,my,tt⟩,?_⟩
  rintro p ⟨_,_,_,_,xx',xy',yz',py,uu⟩
  have eq := am_congr w xx xx' am_refl am_refl
  have eq' := grp.single ((ag_rows w eq eq am_refl).mp xy) xy'
  have eq'' := grp.single ((ag_rows w eq' eq am_refl).mp yz) yz'
  exact ho_cancel w ny my (am_move w py am_refl am_refl
    (am_rev (ri_half_unique w tt uu eq'')))

/-- At a repeated input the third distance is a rational square.
    Its witness comes from the actual intercept and the original distance. -/
theorem bp_square_distance (w : rw_marked Q e o f M D P)
    (rr : ZRational Q e o r) (rd : ZRational Q e o d) (nr : ¬ SameRow Q r o)
    (rr' : am_mul Q e o r r s) (st : am_mul Q e o s t k) (dd : am_mul Q e o d d k) :
    ∃ v, ZRational Q e o v ∧ am_mul Q e o v v t := by
  obtain ⟨v,vr⟩ := ap_divide w (zr_axis w rr) (zr_axis w rd) nr
  have rv := aq_comm w vr (zr_axis w rr)
  obtain ⟨V,vv,_⟩ := am_total w (ad_axis w vr) v
  obtain ⟨_,sv,_⟩ := am_total w (ad_axis w st) V
  have prod := rr_square_product w rr' vv rv sv
  have eq := (am_cancel w (aq_live w rr' nr nr) sv st).mpr (am_congr w prod dd am_refl am_refl)
  exact ⟨v,bp_div w rr rd nr rv,am_move w vv am_refl am_refl eq⟩

#print axioms bp_blank
#print axioms bp_contact_live
#print axioms bp_slope_contact
#print axioms bp_square_distance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
