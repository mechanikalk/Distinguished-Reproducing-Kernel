import BSrReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {G : X → X → Prop}

/-- The same cleared scan has only one row at a fixed endpoint. -/
theorem bpz_unique (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (_hl : rc_count Q e o l) (_hn : rc_count Q e o n)
    (left : BOScan Q e o (BSpSlice Q e o G l) o n a)
    (right : BOScan Q e o (BSpSlice Q e o G l) o n b) : SameRow Q a b :=
  bcn_mean_equal w data am_refl left right

/-- Comparing the actual prefixes also fixes the row of their sum. -/
theorem bpz_total (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (_hl : rc_count Q e o l) (_hn : rc_count Q e o n)
    (left : BOTotal Q e o (BSpSlice Q e o G l) n a)
    (right : BOTotal Q e o (BSpSlice Q e o G l) n b) : SameRow Q a b :=
  bo_prefix (F := BOScan Q e o (BSpSlice Q e o G l) o)
    (G := BOScan Q e o (BSpSlice Q e o G l) o) w am_refl
    (fun _ _ _ _ _ _ _ ij => bcn_mean_equal w data ij) left right am_refl

/-- Each summand is a signed prefix already present in the total.
    Take its magnitude only after that prefix has been summed. -/
theorem bpz_prefix (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (_hl : rc_count Q e o l) (_hn : rc_count Q e o n)
    (_cover : BACovers Q e o n l) (read : BOTotal Q e o (BSpSlice Q e o G l) n a) :
    ∃ u, BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o n u ∧
      Box Q e o a u := by
  refine read (fun j y => ∃ b,
    BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o j b ∧
      Box Q e o y b) ?_ ?_
  · intro i y io yo
    exact ⟨o,bo_start io am_refl,o,rc_null am_refl,bo_inside w,.inl yo⟩
  rintro i j y z hi ⟨b,old,box⟩ ij step
  obtain ⟨hit,u,scan,yu⟩ := step.resolve_right (fun no => no.1 (cd_zero w (rc_succ hi ij) am_refl))
  have hu : Whole Q e o u := by
    refine scan (fun _ v => Whole Q e o v) (fun _ _ _ vo => .inl (rc_null vo)) ?_
    intro k d x v hk ih kd next
    have hd := rc_succ hk kd
    obtain ⟨_,t,⟨q,g,hq,_,dg,qg⟩,xt⟩ := next.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
    exact whole_add w ih (whole_mul w (.inl hq) (data.2.1 d g hd (roc_live w hk kd) dg) qg) xt
  obtain ⟨c,hc,sign⟩ : ∃ c, rc_count Q e o c ∧ (SameRow Q u c ∨ IntrinsicSum Q c u o) := by
    rcases hu with pos|⟨c,hc,cu⟩
    · exact ⟨u,pos,.inl am_refl⟩
    exact ⟨c,hc,.inr cu⟩
  obtain ⟨d,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  exact ⟨d,bo_next hi old ij (.inl ⟨hit,c,⟨hc,u,scan,sign⟩,bc⟩),
    be_plus w box ⟨c,hc,bo_inside w,sign⟩ yu bc⟩

#print axioms bpz_unique
#print axioms bpz_total
#print axioms bpz_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
