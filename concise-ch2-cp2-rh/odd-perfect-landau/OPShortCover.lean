import OPSplitExtend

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

/-- The multiplier covers every positive row through n at a cost
    of at most four doublings per row. No factors have to be chosen. -/
theorem op_short_cover (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (ln : am_mul Q e o l n j) (dj : rpow_at Q e o d j u) :
    ∃ c, rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ Within Q e o c u ∧
      ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a n → CountDvd Q e o a c := by
  have hd := rc_succ (count_one w) two
  obtain ⟨m,g,c,i,h,whole,hc,nc,cover,nm,low,mm,dh,ch⟩ := op_split_stage w two hn nn
  obtain ⟨b,_,dn⟩ := cd_mul w hd hn
  have db := op_reassociate w (op_four w two three four) dn ln
  have mb := low b ((ri_double w two).mp dn)
  obtain ⟨x,hx,ix⟩ := op_limit_add w mb mb mm ((ri_double w two).mp db)
  obtain ⟨y,_,dy,_⟩ := rpow_total w (cd_axis w hd) hx
  have hu := divisor_within w (op_period_power_count w hd dh)
    (op_pow_live w (roc_live w (count_one w) two) dj)
    ⟨y,op_period_power_count w hd dy,(rpow_add_iff w dh dy ix).mp dj⟩
  exact ⟨c,hc,nc,within_trans w ch hu,
    fun _ ha na an => op_split_cover w whole hc cover ha na (within_trans w an nm)⟩

#print axioms op_short_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
