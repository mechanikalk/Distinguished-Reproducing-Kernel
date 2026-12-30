import BRootReturn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The scan past r through r+z is the unshifted triangle at z.
    Its first sum counts the excess at every intermediate endpoint. -/
theorem bob_weight_triangle (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hz : rc_count Q e o z) (rz : IntrinsicSum Q r z q)
    (read : BOTotal Q e o (BLongAfter Q e o r) q B) : BCnT Q e o z B := by
  have data := blong_after w hr
  have out := bo_sum_data w data
  refine rc_induct hz (fun i => ∀ j y, IntrinsicSum Q r i j →
    BOTotal Q e o (BLongAfter Q e o r) j y → BCnT Q e o i y) ?_ ?_ q B rz read
  · intro i io j y ri sum
    have jr : Within Q e o j r :=
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ((rc_add_zero w io).mp ri))⟩
    refine bo_start io (blong_empty_prefix w sum jr ?_)
    intro a u _ _ ar first
    exact blong_empty_prefix w first ar (fun b x hb nb br hit =>
      data.2.2 b b x o hb nb am_refl hit (.inl ⟨br,am_refl⟩))
  intro i k hi ih ik j y rk sum
  obtain ⟨a,ri⟩ := (an_group w).reversible.toProbeSum.total r i
  have ha := count_add w hr hi ri
  have aj := defect_assoc w ri ik rk
  have hk := rc_succ hi ik
  obtain ⟨x,old⟩ := bo_exists w out (rc_null am_refl) ha
  obtain ⟨u,first⟩ := bo_exists w data (rc_null am_refl) (rc_succ ha aj)
  obtain ⟨t,unit⟩ := bo_exists w (ba_ones w) (rc_null am_refl) hk
  have uk := (an_group w).cancel (blong_excess w hr hk rk first) rk am_refl
  have ut := am_trans uk (am_rev (ba_triangle_scan w unit))
  exact bo_next hi (ih a x ri old) ik (.inl ⟨cd_zero w hk am_refl,t,unit,
    (ag_rows w am_refl ut am_refl).mp (bk_next w out ha aj old first sum)⟩)

/-- The two adjacent totals A and B straddle half the square.
    Adding the last entry to twice A gives the square exactly. -/
theorem bob_weight_lower (w : rw_marked Q e o f M D P)
    (Az : IntrinsicSum Q A z B) (AA : IntrinsicSum Q A A x)
    (BB : IntrinsicSum Q B B y) (sz : IntrinsicSum Q s z y) : IntrinsicSum Q x z s := by
  have grp := an_group w
  obtain ⟨l,zz⟩ := grp.reversible.toProbeSum.total z z
  obtain ⟨m,xz⟩ := grp.reversible.toProbeSum.total x z
  have mz := defect_assoc w xz zz (bp_grid w Az Az BB AA zz)
  have ms := grp.cancel (an_swap w mz) (an_swap w sz) am_refl
  exact (ag_rows w am_refl am_refl ms).mp xz

#print axioms bob_weight_triangle
#print axioms bob_weight_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
