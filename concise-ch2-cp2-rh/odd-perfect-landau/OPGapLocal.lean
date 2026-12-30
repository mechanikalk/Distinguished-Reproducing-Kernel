import OPGapSquarePart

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

/-- If h² divides a²+h, write a²=hq. Cancelling h shows that
    h divides q+1, so h and q are coprime factors of the square. -/
theorem op_gap_local (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (ha : rc_count Q e o a)
    (aa : am_mul Q e o a a b) (bh : IntrinsicSum Q b h c)
    (hh' : am_mul Q e o h h j) (jc : CountDvd Q e o j c) :
    ∃ g, rc_count Q e o g ∧ am_mul Q e o g g h := by
  have law := an_group w
  have hc := cd_trans w (show CountDvd Q e o h j from ⟨h,hh,hh'⟩) jc
  obtain ⟨q,hq,prod⟩ := cd_diff w hh (count_mul w ha ha aa) (cd_self w hh) hc (an_swap w bh)
  obtain ⟨r,qe⟩ := law.reversible.toProbeSum.total q e
  obtain ⟨s,_,hr⟩ := cd_mul w hh (rc_succ hq qe)
  have sc := law.single (ag_distrib w qe prod (am_one_right w (cd_axis w hh)) hr) bh
  have div := op_unscale w nh hh hh' (am_move w hr am_refl am_refl sc) jc
  apply op_gap_square_part w hh nh hq ha aa prod
  intro d hd dh dq
  obtain ⟨k,hk,dk⟩ := cd_diff w hd (count_one w) dq (cd_trans w dh div) qe
  exact (factor_one w hd hk dk).1

/-- Two consecutive squares cannot end above the unit. If g<u,
    their difference contains the positive multiple u(u−g). -/
theorem op_gap_nonsquare (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (eu : Smaller Q e o e u)
    (uu : am_mul Q e o u u x) (hh : rc_count Q e o h) (he : IntrinsicSum Q h e x) :
    ¬ ∃ g, rc_count Q e o g ∧ am_mul Q e o g g h := by
  rintro ⟨g,hg,gg⟩
  obtain ⟨p,_,up⟩ := cd_mul w hu hg
  have gp := aq_comm w up (cd_axis w hg)
  rcases op_bound w hu hg with ug|⟨d,hd,nd,gd⟩
  · exact read_no_back w ⟨e,count_one w,am_one_live w,he⟩
      (within_trans w (op_within_mul w hu ug uu up) (op_within_mul w hg ug gp gg))
  obtain ⟨s,hs,hs'⟩ := op_within_mul w hg (show Within Q e o g u from ⟨d,hd,gd⟩) gg gp
  obtain ⟨r,_,ur⟩ := cd_mul w hu hd
  obtain ⟨t,sr⟩ := (an_group w).reversible.toProbeSum.total s r
  have te := (an_group w).cancel (az_rotate w hs' sr (ag_distrib w gd up ur uu)) he am_refl
  have nu : ¬ SameRow Q u o := fun uo => roc_live w hh he ((am_zero w uu).mpr (.inl uo))
  exact read_no_back w eu (within_trans w (divisor_within w hu (aq_live w ur nu nd) ⟨d,hd,ur⟩)
    ⟨s,hs,(ag_rows w am_refl am_refl te).mp (an_swap w sr)⟩)

#print axioms op_gap_local
#print axioms op_gap_nonsquare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
