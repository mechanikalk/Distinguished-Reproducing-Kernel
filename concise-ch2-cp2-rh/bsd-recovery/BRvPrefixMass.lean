import BRvCut

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G H : X → X → Prop}
variable {e o f r d l v : X}

/-- Up to the cutoff we can keep every quotient and every partial
    sum of the weighted double totals, changing only the input row. -/
theorem brv_prefix_initial (w : rw_marked Q e o f M D P)
    (out : BOData Q e o H) (cut : BRvCut Q e o G r H)
    (mass : BOScan Q e o (BCnPart Q e o G l) o r v) :
    BOScan Q e o (BCnPart Q e o H l) o r v := by
  refine mass (fun i s => Within Q e o i r → BOScan Q e o (BCnPart Q e o H l) o i s)
    (fun _ _ io so _ => bo_start io so) ?_ (bo_inside w)
  intro i j s t hi ih ij step jr
  have hj := rc_succ hi ij
  obtain ⟨hit,z,⟨b,c,u,p,q,x,jb,bc,jc,bu,hq,pq,old,qx⟩,sz⟩ :=
    step.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  obtain ⟨y,now⟩ := bo_exists w (bo_sum_data w out) (rc_null am_refl) hj
  have yx := (cut j x y hj old now).1 jr
  exact bo_next hi (ih (within_trans w ⟨e,count_one w,ij⟩ jr)) ij
    (.inl ⟨hit,z,⟨b,c,u,p,q,y,jb,bc,jc,bu,hq,pq,now,
      am_move w qx am_refl (am_rev yx) am_refl⟩,sz⟩)

/-- After the cutoff every double total is zero. -/
theorem brv_prefix_zero (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (cut : BRvCut Q e o G r H)
    (hd : rc_count Q e o d) (rd : Smaller Q e o r d)
    (total : BOTotal Q e o H d v) : SameRow Q v o := by
  obtain ⟨x,old⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hd
  exact (cut d x v hd old total).2 rd

/-- Extend the mass scan to any covered endpoint past the cutoff.
    Its new summands multiply zero, leaving exactly the same value. -/
theorem brv_prefix_mass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H)
    (hr : rc_count Q e o r) (cut : BRvCut Q e o G r H)
    (hd : rc_count Q e o d) (rd : Smaller Q e o r d)
    (cover : BCnCovers Q e o d l) (mass : BOScan Q e o (BCnPart Q e o G l) o r v) :
    BOScan Q e o (BCnPart Q e o H l) o d v := by
  have plus := (an_group w).reversible.toProbeSum.total
  refine rc_induct hd (fun j => Smaller Q e o r j → Within Q e o j d →
    BOScan Q e o (BCnPart Q e o H l) o j v) ?_ ?_ rd (bo_inside w)
  · intro j jo rj _
    exact (read_no_back w rj ⟨r,hr,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩).elim
  intro i j hi ih ij rj jd
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨a,ha,aj,prev⟩ : ∃ a, rc_count Q e o a ∧ IntrinsicSum Q a e j ∧
      BOScan Q e o (BCnPart Q e o H l) o a v := by
    rcases bds_bound w (.inl hi) hr with ri|ir
    · exact ⟨i,hi,ij,ih ri (within_trans w ⟨e,count_one w,ij⟩ jd)⟩
    obtain ⟨q,hq,_,rq⟩ := id rj
    have ri := bqh_back w ij ⟨q,hq,rq⟩ (fun eq =>
      read_no_back w rj ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
    exact ⟨r,hr,(ag_rows w (count_bound_antisymm w ir ri) am_refl am_refl).mp ij,
      brv_prefix_initial w out cut mass⟩
  obtain ⟨b,jb⟩ := plus j e
  obtain ⟨c,bc⟩ := plus b e
  have hb := rc_succ hj jb
  obtain ⟨u,hu,jc⟩ := cd_mul w hj (rc_succ hb bc)
  obtain ⟨p,_,bu⟩ := cd_mul w hb hu
  obtain ⟨q,hq,pq⟩ := cover j b c u p hj nj jd jb bc jc bu
  obtain ⟨y,now⟩ := bo_exists w (bo_sum_data w out) (rc_null am_refl) hj
  have yo := brv_prefix_zero w data cut hj rj now
  exact bo_next ha prev aj (.inl ⟨cd_zero w hj am_refl,o,
    ⟨b,c,u,p,q,y,jb,bc,jc,bu,hq,pq,now,am_move w (am_zero_right w (cd_axis w hq))
      am_refl (am_rev yo) am_refl⟩,(rc_add_zero w am_refl).mpr am_refl⟩)

#print axioms brv_prefix_initial
#print axioms brv_prefix_zero
#print axioms brv_prefix_mass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
