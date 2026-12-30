import OPDelete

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

variable {S : X → Prop}

theorem op_delete_pad (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (rn : rpow_at Q e o r n a)
    (nh : Within Q e o n h) (rh : rpow_at Q e o r h v) : Within Q e o a v := by
  obtain ⟨i,hi,ni⟩ := nh
  obtain ⟨b,_,ri,_⟩ := rpow_total w (cd_axis w hr) hi
  have ha := op_period_power_count w hr rn
  have hb := op_period_power_count w hr ri
  obtain ⟨c,_,ab⟩ := cd_mul w ha hb
  have cv := rpow_congr w (rpow_add w rn ri ni ab) rh am_refl am_refl
  exact divisor_within w ha (op_pow_live w nr rh) ⟨b,hb,am_move w ab am_refl am_refl cv⟩

/-- Unused places in the deletion list do not cost extra factors. -/
theorem op_delete_limit (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (prod : OPRowProduct Q e o S n u) (small : ∀ a, S a → Within Q e o a r)
    (nh : Within Q e o n h) (rh : rpow_at Q e o r h v) : Within Q e o u v := by
  obtain ⟨a,_,rn,_⟩ := rpow_total w (cd_axis w hr) (op_row_counts w prod).1
  exact within_trans w (op_delete_bound w hr prod small rn) (op_delete_pad w hr nr rn nh rh)

#print axioms op_delete_pad

#print axioms op_delete_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
