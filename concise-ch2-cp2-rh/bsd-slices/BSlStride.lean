import BDsReturn
import BSlCancel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F : X → X → Prop}
variable {e o f d n r a N u v c l : X}

/-- At the last endpoint before the next multiple, the entire
    interpolation weight d belongs to the total through n. -/
theorem bsl_endpoint (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hn : rc_count Q e o n) (hr : rc_count Q e o r) (re : IntrinsicSum Q r e d)
    (dn : am_mul Q e o d n a) (ar : IntrinsicSum Q a r N)
    (orig : BOTotal Q e o F n u) (hit : BKAt Q e o F N d v) : am_mul Q e o d u v := by
  have hN := count_add w (count_mul w hd hn dn) hr ar
  have last : CountDivision Q e o d N n r :=
    ⟨hn,hr,⟨e,count_one w,am_one_live w,re⟩,a,dn,ar⟩
  obtain ⟨_,q,z,s,t,_,B,_,_,_,_,_,div,ze,_,st,_,cur,_,_,_,sx,tb,xy⟩ :=
    bk_interpolate w data hd nd hN hit
  obtain ⟨qn,zr⟩ := residue_unique w hd div last
  have td := (an_group w).single ((ag_rows w zr am_refl am_refl).mp ze) re
  have so := (an_group w).cancel (an_swap w st)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2 (am_rev td)
  have xo := (am_zero w sx).mpr (.inl so)
  have bu := bo_prefix w am_refl
    (fun i j x y hi ni _ => (bo_sum_data w data).2.2 i j x y hi ni) cur orig qn
  exact am_move w tb td bu ((rc_add_zero w xo).mp (an_swap w xy))

/-- For each positive n a return with full weight occurs between n and 2dn. -/
theorem bsl_at (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (dd : IntrinsicSum Q d d c) (cn : am_mul Q e o c n l)
    (orig : BOTotal Q e o F n u) :
    ∃ N v, rc_count Q e o N ∧ ¬ SameRow Q N o ∧ Within Q e o n N ∧
      Within Q e o N l ∧ BKAt Q e o F N d v ∧ am_mul Q e o d u v := by
  obtain ⟨r,hr,re⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨a,ha,dn⟩ := cd_mul w hd hn
  obtain ⟨N,ar⟩ := (an_group w).reversible.toProbeSum.total a r
  have hN := count_add w ha hr ar
  have nN : ¬ SameRow Q N o := fun no => aq_live w dn nd nn
    (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl no).mp ar)).1
  have na := be_mono w hn (be_pos w hd nd) (am_one_right w (cd_axis w hn))
    (aq_comm w dn (cd_axis w hn))
  have da := be_mono w hd (be_pos w hn nn) (am_one_right w (cd_axis w hd)) dn
  have ra := within_trans w ⟨e,count_one w,re⟩ da
  have Nl := bds_harmonic_add w (bo_inside w) ra ar (ad_right w (an_group w) dd dn dn cn)
  obtain ⟨v,hit⟩ := (bk_at_data w data hN).1 d hd nd
  exact ⟨N,v,hN,nN,within_trans w na ⟨r,hr,ar⟩,Nl,hit,bsl_endpoint w data hd nd hn hr re dn ar orig hit⟩

theorem bsl_stride (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (thin : BOThin Q e o (BKStride Q e o F d)) : BOThin Q e o F := by
  intro m hm nm
  obtain ⟨c,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  have hc := count_add w hd hd dd
  have nc : ¬ SameRow Q c o := fun co => nd (ro_proper w (roc_nonnegative w hd)
    (roc_nonnegative w hd) ((ag_rows w am_refl am_refl co).mp dd)).1
  obtain ⟨p,hp,cc⟩ := cd_mul w hc hc
  have np := aq_live w cc nc nc
  obtain ⟨k,hk,pm⟩ := cd_mul w hp hm
  obtain ⟨b,hb,late⟩ := thin k hk (aq_live w pm np nm)
  refine ⟨b,hb,?_⟩
  intro n u x s hn nn bn orig mu sq
  obtain ⟨l,hl,cn⟩ := cd_mul w hc hn
  obtain ⟨N,v,hN,nN,low,high,hit,du⟩ := bsl_at w data hd nd hn nn dd cn orig
  obtain ⟨y,kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨z,mv,_⟩ := am_total w (cd_axis w hm) v
  obtain ⟨g,_,NN⟩ := cd_mul w hN hN
  obtain ⟨q,_,ll⟩ := cd_mul w hl hl
  have bound := be_extent w (be_both w hN hl high NN ll)
    (late N v y g hN nN (within_trans w bn low) hit kv NN)
  have hs := count_mul w hn hn sq
  have hz := whole_mul w (.inl hm) (bo_signed w (bo_sum_data w (bk_stride w data hd nd)) hit) mv
  have small := be_drop w hp np hs hz (bhc_assoc w pm mv kv) (aq_quad w cn cn cc sq ll) bound
  exact bsl_cancel w (.inl hd) nd (whole_mul w (.inl hm) (bo_signed w (bo_sum_data w data) orig) mu)
    hs (packet_commute w mu du mv) small

#print axioms bsl_endpoint
#print axioms bsl_at
#print axioms bsl_stride
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
