import BCnBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d b c n v z : X}

/-- Before the first multiple every summand of L is blank. -/
theorem bcn_l_past (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hn : rc_count Q e o n) (lt : Smaller Q e o n d)
    (read : BCnL Q e o n d v) : SameRow Q v o := by
  refine read (fun i y => rc_count Q e o i → Smaller Q e o i d → SameRow Q y o)
    (fun _ _ _ yo _ _ => yo) ?_ hn lt
  intro i j x y hi ih ij step hj jd
  obtain ⟨_,u,hit,xu⟩ := step.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  have uo := bsp_past w hd nd hj jd hit
  exact am_trans (am_rev ((rc_add_zero w uo).mp xu)) (ih hi (read_smaller_back w ij jd))

theorem bcn_shift_data (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    BOData Q e o (BOTotal Q e o (BKStride Q e o (BAOnes Q e) d)) :=
  bo_sum_data w (bo_sum_data w (bk_stride w (ba_ones w) hd nd))

/-- The first multiple contributes one to each of the successive scans. -/
theorem bcn_l_first (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dn : SameRow Q d n) (read : BCnL Q e o n d v) : SameRow Q v e := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have data := bcn_shift_data w hd nd
  obtain ⟨a,ha,ad⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨x,prev⟩ := bo_exists w data (rc_null am_refl) ha
  have xo := bcn_l_past w hd nd ha ⟨e,count_one w,am_one_live w,ad⟩ prev
  have an' := (ag_rows w am_refl am_refl dn).mp ad
  obtain ⟨y,hit⟩ := data.1 n (rc_succ ha an') (roc_live w ha an')
  have oy := bk_single w (ba_ones w) am_refl hd nd (rc_null am_refl)
    ⟨d,hd,nd,(zero d).1⟩ ((rc_add_zero w am_refl).mpr dn) hit
  have xy := bk_next w data ha an' prev hit read
  exact am_rev (am_trans ((rc_add_zero w am_refl).mp (an_swap w oy))
    ((rc_add_zero w xo).mp (an_swap w xy)))

/-- Until spacing b is reached the second difference is just L at d. -/
theorem bcn_shift_side (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (bc : IntrinsicSum Q b e c)
    (hn : rc_count Q e o n) (lt : Smaller Q e o n b)
    (read : BCnJ Q e o d b c n z) : ∃ x, BCnL Q e o n d x ∧ SameRow Q z x := by
  obtain ⟨x,y,u,a,r,dx,by',cu,ya,ur,rz⟩ := read
  have yo := bcn_l_past w hb nb hn lt by'
  have uo := bcn_l_past w (rc_succ hb bc) (roc_live w hb bc) hn
    (bh_up w lt ⟨e,count_one w,bc⟩) cu
  have ro := am_trans ((rc_add_zero w uo).mp (an_swap w ur)) yo
  exact ⟨x,dx,am_trans ((rc_add_zero w ro).mp (an_swap w rz))
    ((rc_add_zero w yo).mp (an_swap w ya))⟩

theorem bcn_shift_early (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (db : IntrinsicSum Q d e b) (bc : IntrinsicSum Q b e c)
    (hn : rc_count Q e o n) (lt : Smaller Q e o n d)
    (read : BCnJ Q e o d b c n z) : SameRow Q z o := by
  obtain ⟨_,dx,zx⟩ := bcn_shift_side w (rc_succ hd db) (roc_live w hd db)
    bc hn (bh_up w lt ⟨e,count_one w,db⟩) read
  exact am_trans zx (bcn_l_past w hd nd hn lt dx)

theorem bcn_shift_first (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (db : IntrinsicSum Q d e b) (bc : IntrinsicSum Q b e c)
    (dn : SameRow Q d n) (read : BCnJ Q e o d b c n z) : SameRow Q z e := by
  obtain ⟨_,dx,zx⟩ := bcn_shift_side w (rc_succ hd db) (roc_live w hd db)
    bc (count_move w hd dn) ⟨e,count_one w,am_one_live w,(ag_rows w dn am_refl am_refl).mp db⟩ read
  exact am_trans zx (bcn_l_first w hd nd dn dx)

#print axioms bcn_l_past
#print axioms bcn_shift_data
#print axioms bcn_l_first
#print axioms bcn_shift_side
#print axioms bcn_shift_early
#print axioms bcn_shift_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
