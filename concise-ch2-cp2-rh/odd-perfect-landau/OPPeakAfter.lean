import OPPeakBefore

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

/-- Starting at the maximal position, retain one copy of A.
    Each later term supplies at most the two new factorial
    factors, one on either side of k. -/
theorem op_peak_after (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hp : CountPrime Q e o p)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (ha : rc_count Q e o a)
    (rule : OPPeakRule Q e o d p m k a) (prod : OPBatch Q e o d o i v)
    (im : Within Q e o i m) (kr : IntrinsicSum Q k r i) (ki : IntrinsicSum Q k i s)
    (fr : OPFact Q e o r b) (fs : OPFact Q e o s c)
    (bc : am_mul Q e o b c l) (la : am_mul Q e o l a t) : OPPrimePart Q e o p v t := by
  have plus := (an_group w).reversible.toProbeSum.total

  refine op_batch_induct prod (fun i v => Within Q e o i m →
    ∀ r s b c l t, IntrinsicSum Q k r i → IntrinsicSum Q k i s →
      OPFact Q e o r b → OPFact Q e o s c → am_mul Q e o b c l →
      am_mul Q e o l a t → OPPrimePart Q e o p v t) ?_ ?_ im r s b c l t kr ki fr fs bc la
  · intro i v io _ _ r s b c l t kr _ fr _ _ _
    exact (nk (ro_proper w (roc_nonnegative w hk) (roc_nonnegative w (op_row_counts w fr).1)
      ((ag_rows w am_refl am_refl io).mp kr)).1).elim
  intro i j L y g n v z old ih ij dj oy yy ge nv jm r s b c l t kr kj fr fs bc la
  obtain ⟨hi,hv,live⟩ := op_batch_live w hd (rc_null am_refl) old
  obtain ⟨hr,hb⟩ := op_row_counts w fr
  obtain ⟨hs,hc⟩ := op_row_counts w fs
  obtain ⟨q,ki⟩ := plus k i
  have hq := count_add w hk hi ki
  obtain ⟨C,before,sc⟩ := op_fact_strip w hq ((rc_add_step w ij ki).mp kj) fs

  have dy := am_move w dj am_refl am_refl ((rc_add_zero w am_refl).mp (an_swap w oy))
  have hy := count_mul w hd (rc_succ hi ij) dy
  have hg := count_mul w hy hy yy
  have hn := rc_succ hg ge
  have nn := roc_live w hg ge
  have entry := rule j y g n (rc_succ hi ij) (roc_live w hi ij) jm dy yy ge
  have im := within_trans w (show Within Q e o i j from ⟨e,count_one w,ij⟩) jm
  rcases rc_cases hr with ro|⟨h,hh,he⟩
  · have jk := am_rev ((rc_add_zero w ro).mp kr)
    have ik := (ag_rows w am_refl am_refl jk).mp ij
    have ir := (rc_add_zero w ro).mpr (show SameRow Q i i from am_refl)
    have be := op_fact_zero w fr ro
    have bv := am_move w (show am_mul Q e o e v v from am_one_left) (am_rev be) am_refl am_refl
    have prev := op_peak_before w hd hp hi ik rule old im ir ki fr before bv
    have lc := am_congr w bc am_one_left be am_refl
    have cl : CountDvd Q e o C l := ⟨s,hs,am_move w
      (aq_comm w sc (cd_axis w (op_row_counts w before).2)) am_refl am_refl (am_rev lc)⟩
    exact op_part_mul w hp hv live hn nn ha (op_part_trans prev (op_part_dvd w cl))
      entry.1 (aq_comm w nv (cd_axis w hv)) la
  obtain ⟨B,short,rb⟩ := op_fact_strip w hh he fr
  obtain ⟨R,hR,BC⟩ := cd_mul w (op_row_counts w short).2 (op_row_counts w before).2
  obtain ⟨T,hT,ra⟩ := cd_mul w hR ha
  obtain ⟨P,_,rs⟩ := cd_mul w hr hs
  obtain ⟨x,kh⟩ := plus k h
  have xi := rc_injective w ((rc_add_step w he kh).mp kr) ij am_refl
  have prev := ih im h q B C R T ((ag_rows w am_refl am_refl xi).mp kh) ki short before BC ra
  have pr := aq_quad w rb sc rs BC bc
  exact op_part_mul w hp hn nn hv live hT (entry.2 r s P hr (.inl kr) kj rs)
    prev nv (op_reassociate w pr ra la)

#print axioms op_peak_after
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
