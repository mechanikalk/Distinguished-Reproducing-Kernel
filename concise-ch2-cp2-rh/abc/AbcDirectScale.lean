import AbcFoldLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n r x y z m s d q B U V W R D' : X}

/-- The gap quotient q satisfies z ≤ cq ≤ dz. Reading the same
    product as r(cq) and s(cU) transfers both comparisons at once. -/
theorem abc_direct_scale (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (out : AbcPoint Q e o x y z m s)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ax : rpow_at Q e o a d x) (cz : rpow_at Q e o c d z)
    (hq : rc_count Q e o q) (bq : am_mul Q e o b q y)
    (rq : am_mul Q e o r q B)
    (sU : am_mul Q e o s U B)
    (cU : am_mul Q e o c U V) (sV : am_mul Q e o s V W)
    (rz : am_mul Q e o r z R) (dR : am_mul Q e o d R D') :
    Within Q e o R W ∧ Within Q e o W D' := by
  obtain ⟨hc,_,_,_,hr,_⟩ := abc_positive w base
  have hz := (abc_positive w out).1
  obtain ⟨ha,hb,na,nb,_,ab,_⟩ := base
  obtain ⟨hx,hy,_,_,_,xy,_⟩ := out
  obtain ⟨l,hl,ld⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨T,hT,cq⟩ := cd_mul w hc hq
  have cB := raq_cross w sU cU sV
  have rT := raq_cross w cq rq cB
  constructor
  · obtain ⟨G,_,bz⟩ := cd_mul w hb hz
    obtain ⟨Y,_,cy⟩ := cd_mul w hc hy
    have GY := abc_span_gap w hy hx (an_swap w xy) ha hc hb ab hl ld ax cz
      (abc_within_self w x) (abc_within_self w z) cy bz
    have zT := (abc_order w hz hT).resolve_right fun Tz =>
      read_no_back w ((abc_dilate w hT hz hb nb (raq_cross w cq bq cy) bz).mp Tz) GY
    exact abc_mul_mono w hr hT (abc_within_self w r) zT rz rT
  obtain ⟨k,_,cl,_⟩ := rpow_total w (cd_axis w hc) hl
  obtain ⟨L,hL,dk⟩ := cd_mul w hd (abc_power_count w hc cl)
  obtain ⟨Y,Q',_,_,xY,_,_,bQ,g,hg,Qg⟩ := abc_fold_difference w ha na hb nb ab hl ld ax cz cl dk
  have qQ := (am_cancel w nb bq bQ).mpr ((an_group w).cancel xy xY am_refl)
  have qL : Within Q e o q L := ⟨g,hg,(ag_rows w (am_rev qQ) am_refl am_refl).mp Qg⟩
  obtain ⟨Z,hZ,dz⟩ := cd_mul w hd hz
  have cL := raq_cross w dk ((rpow_step w cl ld).mp cz) dz
  have TZ := abc_mul_mono w hc hL (abc_within_self w c) qL cq cL
  exact abc_mul_mono w hr hZ (abc_within_self w r) TZ rT (raq_cross w dz rz dR)

#print axioms abc_direct_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
