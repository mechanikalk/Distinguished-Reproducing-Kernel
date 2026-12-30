import BRvPrefixMass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G H : X → X → Prop}
variable {e o f r d l u v : X}

/-- The prefixes of a given scan already supply the second scan.
    No availability of terms beyond this endpoint is required. -/
theorem brv_prefix_total (w : rw_marked Q e o f M D P)
    (scan : BOScan Q e o F o d u) : ∃ a, BOTotal Q e o F d a := by
  refine (scan (fun i s => BOScan Q e o F o i s ∧ ∃ a, BOTotal Q e o F i a)
    (fun _ _ io so => ⟨bo_start io so,o,bo_start io am_refl⟩) ?_).2
  rintro i j s t hi ⟨first,a,prev⟩ ij step
  have last := bo_next hi first ij step
  obtain ⟨b,at'⟩ := (an_group w).reversible.toProbeSum.total a t
  exact ⟨last,b,bo_next hi prev ij (.inl ⟨cd_zero w (rc_succ hi ij) am_refl,t,last,at'⟩)⟩

/-- For d at least two steps beyond r, the cleared reciprocal prefix
    of the cut row equals twice the original mass through r. Two blank
    double totals also make the ordinary first scan blank at d. -/
theorem brv_prefix (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H)
    (hr : rc_count Q e o r) (cut : BRvCut Q e o G r H)
    (hd : rc_count Q e o d) (hr2 : ∃ a, IntrinsicSum Q r e a ∧ Smaller Q e o a d)
    (hl : rc_count Q e o l) (cover : BCnCovers Q e o d l)
    (mass : BOScan Q e o (BCnPart Q e o G l) o r v)
    (scan : BOScan Q e o (BSpSlice Q e o H l) o d u) : IntrinsicSum Q v v u := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,ra,q,hq,nq,aq⟩ := hr2
  obtain ⟨i,rq⟩ := plus r q
  have hi := count_add w hr hq rq
  have id' := bp_swap w ra aq rq
  have ri : Smaller Q e o r i := ⟨q,hq,nq,rq⟩
  have rd := bh_up w ri ⟨e,count_one w,id'⟩
  have nd := roc_live w hi id'
  have sums := bo_sum_data w out
  obtain ⟨x,prev⟩ := bo_exists w sums (rc_null am_refl) hi
  obtain ⟨y,total⟩ := bo_exists w sums (rc_null am_refl) hd
  have xo := brv_prefix_zero w data cut hi ri prev
  have yo := brv_prefix_zero w data cut hd rd total
  obtain ⟨A,mean⟩ := brv_prefix_total w scan
  obtain ⟨b,db⟩ := plus d e
  obtain ⟨c,bc⟩ := plus b e
  obtain ⟨p,s,L,B,first,last,lp,bs,AL⟩ := bcn_mean_first w out hl mean db
  have po := am_trans ((rc_add_zero w xo).mp (an_swap w (bk_next w sums hi id' prev first total))) yo
  have AB := (rc_add_zero w ((am_zero w lp).mpr (.inr po))).mp AL
  have hb := rc_succ hd db
  have hc := rc_succ hb bc
  obtain ⟨t,vv⟩ := plus v v
  obtain ⟨z,bt,_⟩ := am_total w (cd_axis w hb) t
  obtain ⟨V,cA,_⟩ := am_total w (cd_axis w hc) A
  obtain ⟨Y,cz,_⟩ := am_total w (cd_axis w hc) z
  have ly := am_move w (am_zero_right w (cd_axis w hl)) am_refl (am_rev yo) am_refl
  have parts := brv_prefix_mass w data out hr cut hd rd cover mass
  have YV := (rc_add_zero w am_refl).mp
    (bcn_mean w out hd nd hl parts mean total db bc vv bt cA cz ly)
  have zA := (am_cancel w (roc_live w hb bc) cz cA).mpr YV
  have ts := (am_cancel w (roc_live w hd db) bt bs).mpr (am_trans zA AB)
  have su := bcn_mean_equal w out am_refl last scan
  exact (ag_rows w am_refl am_refl (am_trans ts su)).mp vv

#print axioms brv_prefix_total
#print axioms brv_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
