import BEReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F : X → X → Prop}
variable {e o f n x u v : X}

def BAOnes (Q : X → X → Prop) (e : X) (_ v : X) : Prop := SameRow Q v e

theorem ba_ones (w : rw_marked Q e o f M D P) : BOData Q e o (BAOnes Q e) :=
  ⟨fun _ _ _ => ⟨e,am_refl⟩,fun _ _ _ _ ve => .inl (count_move w (count_one w) (am_rev ve)),
    fun _ _ _ _ _ _ _ ue ve => am_trans ue (am_rev ve)⟩

/-- Changing the name of the last sum preserves the scan. -/
theorem ba_fold_move (w : rw_marked Q e o f M D P)
    (read : BOScan Q e o F o n u) (uv : SameRow Q u v) : BOScan Q e o F o n v := by
  rcases bo_cases read with ⟨no,uo⟩|⟨i,j,hi,prev,step,hit⟩
  · exact bo_start no (am_trans (am_rev uv) uo)
  obtain ⟨yes,t,nt,jt⟩ := hit.resolve_right (fun miss => miss.1 (cd_zero w (rc_succ hi step) am_refl))
  exact bo_next hi prev step (.inl ⟨yes,t,nt,(ag_rows w am_refl am_refl uv).mp jt⟩)

/-- At input x, each spacing contributes its own coefficient exactly
    when it divides x. Past x every step leaves the sum unchanged. -/
theorem ba_fold_column (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xn : Within Q e o x n)
    (scan : BOScan Q e o (fun m t => BLTerm Q e o (BAOnes Q e) F m x t) o n u)
    (div : BODiv Q e o F x v) : SameRow Q u v := by
  refine (scan (fun i t => BOScan Q e o F x i t ∧
    (Within Q e o x i → SameRow Q t v)) ?_ ?_).2 xn
  · intro i t io to'
    refine ⟨bo_start io to',?_⟩
    rintro ⟨d,hd,xd⟩
    exact (nx (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl io).mp xd)).1).elim
  intro i m j t hi prev im step
  have hm := rc_succ hi im
  obtain ⟨_,z,⟨a,b,ma,mb,ab⟩,jz⟩ := step.resolve_right (fun no => no.1 (cd_zero w hm am_refl))
  have term : (CountDvd Q e o m x ∧ ∃ s, F m s ∧ IntrinsicSum Q j s t) ∨
      (¬ CountDvd Q e o m x ∧ SameRow Q j t) := by
    rcases mb with ⟨d,hd,md,be⟩|⟨miss,bo⟩
    · have za := am_congr w ab (am_one_right w (ad_axis w ab)) am_refl be
      exact .inl ⟨⟨d,hd,md⟩,a,ma,(ag_rows w am_refl za am_refl).mp jz⟩
    exact .inr ⟨miss,(rc_add_zero w ((am_zero w ab).mpr (.inr bo))).mp jz⟩
  have now := bo_next hi prev.1 im term
  refine ⟨now,?_⟩
  intro xm
  rcases hs_row_cases w x m with eq|ne
  · exact bo_prefix w am_refl (fun a b s r ha na _ => data.2.2 a b s r ha na)
      now div (am_rev eq)
  rcases term with ⟨hit,_⟩|⟨_,jt⟩
  · exact (ne (count_bound_antisymm w xm (divisor_within w hm nx hit))).elim
  exact am_trans (am_rev jt) (prev.2 (bqh_back w im xm ne))

/-- Sum the unit readings at each spacing first, or pass to the
    divisors of each input first. Both scans give the same endpoint. -/
theorem ba_fold (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (total : BOTotal Q e o (BODiv Q e o F) n v) :
    BOScan Q e o (BLAt Q e o (BAOnes Q e) F n) o n v := by
  have ones := ba_ones w
  have sums := bk_scan_data (R':=fun x m t => BLTerm Q e o (BAOnes Q e) F m x t) w
    (fun _ => bl_cols w ones data) (fun _ => bl_rows w ones data) hn
  obtain ⟨u,read⟩ := bo_exists w (bl_at_data w ones data hn) (rc_null am_refl) hn
  obtain ⟨z,mid⟩ := bo_exists w (bo_sum_data w sums) (rc_null am_refl) hn
  refine ba_fold_move w read (am_trans (bl_fold w ones data hn read mid)
    (bk_total_prefix w (bo_repeat_data w data) ?_ mid total))
  exact fun _ _ _ => ba_fold_column w data

/-- Spacing one retains every positive input. -/
theorem ba_unit_at (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (atN : BKAt Q e o (BAOnes Q e) n e v) : BOTotal Q e o (BAOnes Q e) n v := by
  have ones := ba_ones w
  have stride := bk_stride w ones (count_one w) (am_one_live w)
  obtain ⟨u,read⟩ := bo_exists w (bo_sum_data w ones) (rc_null am_refl) hn
  refine ba_fold_move w read (bk_total_prefix w stride ?_ read atN)
  intro x i j hx nx _ xi xj
  exact stride.2.2 x x i j hx nx am_refl (.inl ⟨x,hx,am_one_left,xi⟩) xj

#print axioms BAOnes
#print axioms ba_ones
#print axioms ba_fold_move
#print axioms ba_fold_column
#print axioms ba_fold
#print axioms ba_unit_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
