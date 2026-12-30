import BCnAbelFold
import BCnShiftPast

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f n t : X}

/-- The double total through d times the second spacing difference at d. -/
def BCnTerms (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n d x : X) : Prop :=
  ∃ b c u v, IntrinsicSum Q d e b ∧ IntrinsicSum Q b e c ∧ BOTotal Q e o G d u ∧
    BCnJ Q e o d b c n v ∧ am_mul Q e o u v x

/-- Summing the next divisor layer's double totals through n gives
    the weighted scan of the previous layer's double totals. Both
    boundary terms vanish because no multiple occurs past n. -/
theorem bcn_abel (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n)
    (total : BOScan Q e o (BOTotal Q e o (BODiv Q e o G)) o n t) :
    BOScan Q e o (BCnTerms Q e o G n) o n t := by
  have grp := an_group w
  have weights := bcn_abel_data w hn
  obtain ⟨b,nb⟩ := grp.reversible.toProbeSum.total n e
  obtain ⟨c,bc⟩ := grp.reversible.toProbeSum.total b e
  have hb := rc_succ hn nb
  have live := roc_live w hn nb
  obtain ⟨x,bx⟩ := weights.1 b hb live
  obtain ⟨y,cy⟩ := weights.1 c (rc_succ hb bc) (roc_live w hb bc)
  have lt : Smaller Q e o n b := ⟨e,count_one w,am_one_live w,nb⟩
  have xo := bcn_l_past w hb live hn lt bx
  have yo := bcn_l_past w (rc_succ hb bc) (roc_live w hb bc) hn
    (bh_up w lt ⟨e,count_one w,bc⟩) cy
  have blank : BCnAbelDiff Q e (BCnL Q e o n) b o :=
    ⟨c,x,y,bc,bx,cy,(rc_add_zero w am_refl).mpr (am_trans yo (am_rev xo))⟩
  have first := bcn_abel_once w data nb bx xo (bcn_abel_fold w data hn total)
  have second := bcn_abel_once w (bo_sum_data w data) nb blank am_refl first
  refine second (fun i s => BOScan Q e o (BCnTerms Q e o G n) o i s)
    (fun _ _ => bo_start) ?_
  intro i d s r hi prev id' step
  have hd := rc_succ hi id'
  obtain ⟨hit,z,⟨u,v,du,diff,uv⟩,sz⟩ := step.resolve_right
    (fun no => no.1 (cd_zero w hd am_refl))
  obtain ⟨l,a,g,dl,⟨k,X',Y,dk,dx,ky,ya⟩,⟨m,q,h,lm,lq,mh,hg⟩,gv⟩ := diff
  have yq := weights.2.2 k l Y q (rc_succ hd dk) (roc_live w hd dk)
    (grp.single dk dl) ky lq
  have j : BCnJ Q e o d l m n v :=
    ⟨X',q,h,a,g,dx,lq,mh,(ag_rows w yq am_refl am_refl).mp ya,hg,gv⟩
  exact bo_next hi prev id' (.inl ⟨hit,z,⟨l,m,u,v,dl,lm,du,j,uv⟩,sz⟩)

#print axioms BCnTerms
#print axioms bcn_abel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
