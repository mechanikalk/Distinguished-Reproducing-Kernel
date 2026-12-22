import OPCoverSelect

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

/-- A multiplier containing two gives room for the unit after
    the square. All three comparisons use the same input. -/
theorem op_wide_size (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (dr : CountDvd Q e o d r)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (rx : am_mul Q e o r x y) (yy : am_mul Q e o y y s) :
    Within Q e o x y ∧ (∀ v, IntrinsicSum Q x x v → Within Q e o v y) ∧ Within Q e o n s := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have dr' := divisor_within w hd nr dr
  have twice : ∀ v, IntrinsicSum Q x x v → Within Q e o v y :=
    fun _ xv => op_within_mul w hx dr' (aq_comm w ((ri_double w two).mpr xv) (cd_axis w hx)) (aq_comm w rx (cd_axis w hx))
  obtain ⟨v,xv⟩ := plus x x
  have xy := within_trans w ⟨x,hx,xv⟩ (twice v xv)
  obtain ⟨j,hj,je⟩ := (rc_cases hx).resolve_left nx
  have ex : Within Q e o e x := ⟨j,hj,an_swap w je⟩
  obtain ⟨l,xl⟩ := plus x e
  have ly := within_trans w ((op_shift w xl xv).mpr ex) (twice v xv)
  obtain ⟨m,_,xm⟩ := cd_mul w hx (rc_succ hx xl)
  have ax := ag_distrib w xl xx (am_one_right w (cd_axis w hx)) xm
  exact ⟨xy,twice,within_trans w ((op_shift w ae ax).mpr ex)
    (op_mul_limits w (count_mul w hr hx rx) (rc_succ hx xl) xy ly xm yy)⟩

#print axioms op_wide_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
