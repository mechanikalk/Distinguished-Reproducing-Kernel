import BFsBase
import BAFold
import BPContact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b c n s : X}

/-- Each hit at t contributes t to the position sum and n+1−t to the
    double running total of hits. Use the original two readings at n. -/
theorem byj_area (w : rw_marked Q e o f M D P) {T : X → Prop}
    (read : CountRead Q e o T n c s) (nb : IntrinsicSum Q n e b) :
    BOScan Q e o (BFsKeep Q o T (BAOnes Q e)) o n c ∧
      ∃ u z, BOTotal Q e o (BFsKeep Q o T (BAOnes Q e)) n u ∧
        am_mul Q e o b c z ∧ IntrinsicSum Q u s z := by
  refine read (fun i j v => ∀ r, IntrinsicSum Q i e r →
    BOScan Q e o (BFsKeep Q o T (BAOnes Q e)) o i j ∧
      ∃ u z, BOTotal Q e o (BFsKeep Q o T (BAOnes Q e)) i u ∧
        am_mul Q e o r j z ∧ IntrinsicSum Q u v z) ?_ ?_ b nb
  · intro i j v io jo vo r ir
    have hr := rc_succ (rc_null io) ir
    exact ⟨bo_start io jo,o,o,bo_start io am_refl,
      am_move w (am_zero_right w (cd_axis w hr)) am_refl (am_rev jo) am_refl,
      (rc_add_zero w vo).mpr am_refl⟩
  intro i x j v k y hi ih ix step r xr
  obtain ⟨prior,a,d,old,xj,av⟩ := ih x ix
  have hx := rc_succ hi ix
  have zero : CountDvd Q e o x o := cd_zero w hx am_refl
  have move : ∃ t l, BFsKeep Q o T (BAOnes Q e) x t ∧
      IntrinsicSum Q j t k ∧ am_mul Q e o x t l ∧ IntrinsicSum Q v l y := by
    rcases step with ⟨hit,jk,vy⟩|⟨miss,jk,vy⟩
    · exact ⟨e,x,.inl ⟨hit,am_refl⟩,jk,am_one_right w (cd_axis w hx),vy⟩
    exact ⟨o,o,.inr ⟨miss,am_refl⟩,(rc_add_zero w am_refl).mpr jk,
      am_zero_right w (cd_axis w hx),(rc_add_zero w am_refl).mpr vy⟩
  obtain ⟨t,l,term,jt,xt,vl⟩ := move
  have next := bo_next hi prior ix (.inl ⟨zero,t,term,jt⟩)
  have grp := an_group w
  obtain ⟨u,ak⟩ := grp.reversible.toProbeSum.total a k
  obtain ⟨g,xk,_⟩ := am_total w (cd_axis w hx) k
  obtain ⟨z,rk,_⟩ := am_total w (cd_axis w (rc_succ hx xr)) k
  have ay := az_rotate w av vl (ag_distrib w jt xj xt xk)
  exact ⟨next,u,z,bo_next hi old ix (.inl ⟨zero,k,next,ak⟩),rk,
    bp_swap w ay (ad_right w grp xr xk am_one_left rk) ak⟩

#print axioms byj_area
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
