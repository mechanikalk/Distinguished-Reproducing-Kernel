import OPShiftCost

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


/-- Read one more index. The incoming multiplier is the distance
    to k on both sides, and precisely Y on the center. -/
theorem op_shift_next {Y : X} (w : rw_marked Q e o f M D P)
    (fact : OPFact Q e o k z) (hY : rc_count Q e o Y)
    (cost : OPShiftCost Q e o k z Y i c) (ij : IntrinsicSum Q i e j) :
    ∃ a b, rc_count Q e o a ∧ OPShiftWeight Q o k Y j a ∧
      am_mul Q e o a c b ∧ OPShiftCost Q e o k z Y j b := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hc := cost.1
  rcases cost.2 with ⟨r,t,R,ir,te,fr,cr⟩|⟨r,T,W,kr,fr,zy,wt⟩
  · have jr := an_swap w ((rc_add_step w ij (an_swap w ir)).mpr te)
    obtain ⟨hr,hR⟩ := op_row_counts w fr
    rcases rc_cases hr with ro|⟨h,hh,he⟩
    · have jk := (rc_add_zero w ro).mp jr
      have re := op_fact_zero w fr ro
      have zc := am_congr w cr (am_one_right w (cd_axis w hc)) am_refl re
      obtain ⟨b,hb,yc⟩ := cd_mul w hY hc
      exact ⟨Y,b,hY,.inl ⟨am_rev jk,am_refl⟩,yc,hb,.inr
        ⟨r,R,b,(rc_add_zero w ro).mpr (am_rev jk),fr,
          am_move w (aq_comm w yc (cd_axis w hc)) (am_rev zc) am_refl am_refl,
          am_move w (am_one_right w (cd_axis w hb)) am_refl (am_rev re) am_refl⟩⟩
    obtain ⟨H,fh,rh⟩ := op_fact_strip w hh he fr
    obtain ⟨b,hb,rc⟩ := cd_mul w hr hc
    obtain ⟨u,jh⟩ := plus j h
    exact ⟨r,b,hr,.inr ⟨roc_live w hh he,.inr jr⟩,rc,hb,.inl
      ⟨h,u,H,jh,(rc_add_step w he jh).mp jr,fh,
        am_compose w (aq_comm w rc (cd_axis w hc)) rh cr⟩⟩
  obtain ⟨s,re⟩ := plus r e
  obtain ⟨hr,hT⟩ := op_row_counts w fr
  have hs := rc_succ hr re
  have hW := count_mul w (op_row_counts w fact).2 hY zy
  obtain ⟨S,_,st⟩ := cd_mul w hs hT
  obtain ⟨b,hb,sc⟩ := cd_mul w hs hc
  have ks := (rc_add_step w re kr).mpr ij
  exact ⟨s,b,hs,.inr ⟨roc_live w hr re,.inl ks⟩,sc,hb,.inr
    ⟨s,S,W,ks,op_fact_step w fr re st,zy,aq_comm w
      (am_compose w st (aq_comm w wt (cd_axis w hT)) sc) (cd_axis w hW)⟩⟩

#print axioms op_shift_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
