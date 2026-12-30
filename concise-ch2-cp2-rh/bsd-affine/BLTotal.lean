import BLFold

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F G : X → X → Prop}
variable {e o f n u v x : X}

theorem bl_index (w : rw_marked Q e o f M D P) : BOData Q e o (BLIndex Q) :=
  ⟨fun x _ _ => ⟨x,am_refl⟩,fun _ _ hx _ xu => .inl (count_move w hx xu),
    fun _ _ _ _ _ _ xy xu yv => am_trans (am_rev xu) (am_trans xy yv)⟩

/-- A positive input has no divisors beyond itself. Extend the
    spacing scan to the common endpoint without changing its answer. -/
theorem bl_total_pad (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (ret : BLReturn Q e o F G)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xn : Within Q e o x n)
    (scan : BOScan Q e o (fun m v => BLTerm Q e o F G m x v) o n u) :
    SameRow Q u x := by
  have col := bl_cols w data coeff hx nx
  obtain ⟨s,base⟩ := bo_exists w col (rc_null am_refl) hx
  refine (scan (fun i t => BOScan Q e o (fun m v => BLTerm Q e o F G m x v) o i t ∧
    (Within Q e o x i → SameRow Q t x)) ?_ ?_).2 xn
  · intro i t io to'
    refine ⟨bo_start io to',?_⟩
    rintro ⟨d,hd,xd⟩
    exact (nx (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl io).mp xd)).1).elim
  intro i m j t hi prev im step
  have now := bo_next hi prev.1 im step
  refine ⟨now,?_⟩
  intro xm
  rcases hs_row_cases w x m with eq|ne
  · have st := bo_prefix w am_refl (fun a b c d ha na _ => col.2.2 a b c d ha na)
      base now eq
    exact am_trans (am_rev st) (ret x s hx nx base)
  have hm := rc_succ hi im
  obtain ⟨_,z,⟨a,b,_,mb,ab⟩,jz⟩ := step.resolve_right (fun no => no.1 (cd_zero w hm am_refl))
  rcases mb with ⟨d,hd,md,_⟩|⟨_,bo⟩
  · exact (ne (count_bound_antisymm w xm (divisor_within w hm nx ⟨d,hd,md⟩))).elim
  have jt := (rc_add_zero w ((am_zero w ab).mpr (.inr bo))).mp jz
  exact am_trans (am_rev jt) (prev.2 (bqh_back w im xm ne))

/-- Return at every input through the endpoint identifies the
    weighted sum of double totals with the double total of the indices. -/
theorem bl_total (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (ret : BLReturn Q e o F G) (hn : rc_count Q e o n)
    (l : BOScan Q e o (BLAt Q e o F G n) o n u) (r : BOTotal Q e o (BLIndex Q) n v) :
    SameRow Q u v := by
  have sums := bk_scan_data (R':=fun x m t => BLTerm Q e o F G m x t) w
    (fun _ => bl_cols w data coeff) (fun _ => bl_rows w data coeff) hn
  obtain ⟨z,mid⟩ := bo_exists w (bo_sum_data w sums) (rc_null am_refl) hn
  refine am_trans (bl_fold w data coeff hn l mid) (bk_total_prefix w (bl_index w) ?_ mid r)
  intro x a b hx nx xn scan xb
  exact am_trans (bl_total_pad w data coeff ret hx nx xn scan) xb

#print axioms bl_index
#print axioms bl_total_pad
#print axioms bl_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
