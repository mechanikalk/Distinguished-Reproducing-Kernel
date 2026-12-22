import OPShiftNext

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


/-- Two centers on a shifted scan, fixed before the index j is
    read. Each multiplier accounts for a distance or a single cover. -/
def OPShiftRule (Q : X → X → Prop) (e o F a m p k h Y : X) : Prop :=
  ∀ j v x b n r s z, rc_count Q e o j → Within Q e o j m →
    am_mul Q e o F j v → IntrinsicSum Q a v x → am_mul Q e o x x b → IntrinsicSum Q b e n →
    rc_count Q e o r → OPShiftWeight Q o k Y j r →
    rc_count Q e o s → OPShiftWeight Q o h Y j s →
    am_mul Q e o r s z → OPPrimePart Q e o p n z

theorem op_shift_bill {F Y K H : X} (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (ha : rc_count Q e o a) (hp : CountPrime Q e o p)
    (fk : OPFact Q e o k K) (fh : OPFact Q e o h H) (hY : rc_count Q e o Y)
    (rule : OPShiftRule Q e o F a m p k h Y)
    (prod : OPBatch Q e o F a i u) (im : Within Q e o i m) :
    ∃ b c t, OPShiftCost Q e o k K Y i b ∧ OPShiftCost Q e o h H Y i c ∧
      am_mul Q e o b c t ∧ OPPrimePart Q e o p u t := by
  refine op_batch_induct prod (fun i u => Within Q e o i m →
    ∃ b c t, OPShiftCost Q e o k K Y i b ∧ OPShiftCost Q e o h H Y i c ∧
      am_mul Q e o b c t ∧ OPPrimePart Q e o p u t) ?_ ?_ im
  · intro i u io ue _
    obtain ⟨b,left⟩ := op_shift_start w fk hY io
    obtain ⟨c,right⟩ := op_shift_start w fh hY io
    obtain ⟨t,ht,bc⟩ := cd_mul w left.1 right.1
    exact ⟨b,c,t,left,right,bc,op_part_dvd w ⟨t,ht,am_move w am_one_left (am_rev ue) am_refl am_refl⟩⟩
  intro i j v x l n u y old ih ij fj av xx le nu jm
  obtain ⟨hi,hu,live⟩ := op_batch_live w hF ha old
  have hj := rc_succ hi ij
  have hx := count_add w ha (count_mul w hF hj fj) av
  have hl := count_mul w hx hx xx
  obtain ⟨b,c,t,left,right,bc,part⟩ := ih (within_trans w ⟨e,count_one w,ij⟩ jm)
  obtain ⟨r,B,hr,wr,rb,lb⟩ := op_shift_next w fk hY left ij
  obtain ⟨s,C,hs,ws,sc,rc⟩ := op_shift_next w fh hY right ij
  obtain ⟨z,_,rs⟩ := cd_mul w hr hs
  obtain ⟨T,_,bc'⟩ := cd_mul w lb.1 rc.1
  have step := rule j v x l n r s z hj jm fj av xx le hr wr hs ws rs
  exact ⟨B,C,T,lb,rc,bc',op_part_mul w hp (rc_succ hl le) (roc_live w hl le) hu live
    (count_mul w left.1 right.1 bc) step part nu (aq_quad w rb sc rs bc bc')⟩

/-- The two distance products divide two copies of m!, hence (2m)!.
    The cover occurs twice, even if both centers coincide. -/
theorem op_shift_total {F Y V B : X} (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (ha : rc_count Q e o a) (hp : CountPrime Q e o p)
    (hk : rc_count Q e o k) (km : Within Q e o k m)
    (hh : rc_count Q e o h) (hm : Within Q e o h m)
    (hY : rc_count Q e o Y) (yy : am_mul Q e o Y Y V)
    (rule : OPShiftRule Q e o F a m p k h Y)
    (prod : OPBatch Q e o F a m u) (mm : IntrinsicSum Q m m v)
    (full : OPFact Q e o v B) (bv : am_mul Q e o B V y) : OPPrimePart Q e o p u y := by
  obtain ⟨K,fk⟩ := op_fact_exists w hk
  obtain ⟨H,fh⟩ := op_fact_exists w hh
  obtain ⟨z,fm⟩ := op_fact_exists w (op_batch_live w hF ha prod).1
  obtain ⟨b,c,t,left,right,bc,part⟩ := op_shift_bill w hF ha hp fk fh hY rule prod
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have hz := (op_row_counts w fm).2
  obtain ⟨a',ha',zy⟩ := cd_mul w hz hY
  obtain ⟨l,_,zz⟩ := cd_mul w hz hz
  obtain ⟨g,_,sq⟩ := cd_mul w ha' ha'
  have hV := count_mul w hY hY yy
  have tg := op_pair_dvd w right.1 ha' (op_shift_end w fk hY km left fm zy)
    (op_shift_end w fh hY hm right fm zy) bc sq
  have gy := op_pair_dvd w hV hV (op_fact_dvd w fm fm mm full zz)
    (cd_self w hV) (aq_quad w zy zy zz yy sq) bv
  exact op_part_trans part (op_part_dvd w (cd_trans w tg gy))

#print axioms OPShiftRule
#print axioms op_shift_bill
#print axioms op_shift_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
