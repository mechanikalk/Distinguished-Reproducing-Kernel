import OPPeakRule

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

/-- Before k, the power in the prefix through i together with
    (k−i−1)! divides the corresponding power in (k+i)!. -/
theorem op_peak_before (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hp : CountPrime Q e o p)
    (hu : rc_count Q e o u) (uk : IntrinsicSum Q u e k)
    (rule : OPPeakRule Q e o d p m k a) (prod : OPBatch Q e o d o i v)
    (im : Within Q e o i m) (ir : IntrinsicSum Q i r u) (ki : IntrinsicSum Q k i s)
    (fr : OPFact Q e o r b) (fs : OPFact Q e o s c)
    (bv : am_mul Q e o b v t) : OPPrimePart Q e o p t c := by
  have hk := rc_succ hu uk
  have plus := (an_group w).reversible.toProbeSum.total
  refine op_batch_induct prod (fun i v => Within Q e o i m →
    ∀ r s b c t, IntrinsicSum Q i r u → IntrinsicSum Q k i s →
      OPFact Q e o r b → OPFact Q e o s c → am_mul Q e o b v t → OPPrimePart Q e o p t c)
    ?_ ?_ im r s b c t ir ki fr fs bv
  · intro i v io ve _ r s b c t ir ki fr fs bv
    have ru := (rc_add_zero w io).mp (an_swap w ir)
    have ks := (rc_add_zero w io).mp ki
    have rs := (ag_rows w (am_rev ru) am_refl ks).mp uk
    obtain ⟨z,old,sz⟩ := op_fact_strip w (op_row_counts w fr).1 rs fs
    have hb := (op_row_counts w fr).2
    have tb := am_congr w bv (am_one_right w (cd_axis w hb)) am_refl ve
    have tz := am_trans tb (op_fact_unique w fr old am_refl)
    exact op_part_dvd w (show CountDvd Q e o t c from ⟨s,(op_row_counts w fs).1,
      am_move w (aq_comm w sz (cd_axis w (op_row_counts w old).2)) (am_rev tz) am_refl am_refl⟩)
  intro i j l y g n v z old ih ij dj oy yy ge nv jm r s b c t jr kj fr fs bz
  obtain ⟨hi,hv,live⟩ := op_batch_live w hd (rc_null am_refl) old
  obtain ⟨hr,hb⟩ := op_row_counts w fr
  obtain ⟨h,re⟩ := plus r e
  obtain ⟨q,ki⟩ := plus k i
  have ih' := az_rotate w ij (an_swap w re) jr
  have jh := az_rotate w jr re uk
  have qs := (rc_add_step w ij ki).mp kj
  obtain ⟨C,before,sc⟩ := op_fact_strip w (count_add w hk hi ki) qs fs
  have hs := (op_row_counts w fs).1
  have hh := rc_succ hr re
  obtain ⟨B,hB,hb'⟩ := cd_mul w hh hb
  obtain ⟨T,hT,bv⟩ := cd_mul w hB hv
  have prev := ih (within_trans w ⟨e,count_one w,ij⟩ jm) h q B C T ih' ki
    (op_fact_step w fr re hb') before bv
  obtain ⟨D',_,hs'⟩ := cd_mul w hh hs
  have dy := am_move w dj am_refl am_refl ((rc_add_zero w am_refl).mp (an_swap w oy))
  have hy := count_mul w hd (rc_succ hi ij) dy
  have hg := count_mul w hy hy yy
  have step := (rule j y g n (rc_succ hi ij) (roc_live w hi ij) jm dy yy ge).2
    h s D' hh (.inr jh) kj hs'
  obtain ⟨L,hL,bl⟩ := cd_mul w hb hv
  obtain ⟨U,_,st⟩ := cd_mul w hs hT
  have hl := op_reassociate w hb' bl bv
  have dl := am_compose w (aq_comm w hs' (cd_axis w hs)) hl st
  have nl' := aq_comm w (am_compose w bl (aq_comm w nv (cd_axis w hv)) bz) (cd_axis w (rc_succ hg ge))
  have pass := op_part_keep w hp (rc_succ hg ge) (roc_live w hg ge) hL
    (aq_live w bl (op_band_all w fr).1 live) step nl' dl
  have nt := aq_live w bv (op_band_all w (op_fact_step w fr re hb')).1 live
  exact op_part_trans pass (op_part_keep w hp hT nt hs (roc_live w (count_add w hk hi ki) qs) prev
    (aq_comm w st (cd_axis w hT)) (aq_comm w sc (cd_axis w (op_row_counts w before).2)))

#print axioms op_peak_before
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
