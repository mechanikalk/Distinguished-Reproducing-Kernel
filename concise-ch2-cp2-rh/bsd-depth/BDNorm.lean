import BIEuler

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c i m n p t u x y z : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- A diagonal pair with the same sum and area gives the same
    shifted area. A real shift preserves conjugacy of the pair. -/
theorem bd_norm_area (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i p C) (pn : NormAt Q e o p n)
    (val : HVAt Q C z z c t) (read : BIShift Q e o C z u m)
    (real : am_star Q e o u u) (star : am_star Q e o x y)
    (add : IntrinsicSum Q x y c) (mul : am_mul Q e o x y n)
    (ua : IntrinsicSum Q u a x) : NormAt Q e o a m := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have ru := am_star_axis w real
  have ra := az_diff_axis w ru (am_star_axis w star) ua
  obtain ⟨b,_,ab,_⟩ := am_star_total w ra
  obtain ⟨_,sum⟩ := grp.reversible.toProbeSum.total u b
  have ub := (ag_rows w am_refl am_refl
    (am_star_congr w (ap_star_add w real ab ua sum) star am_refl)).mp sum
  obtain ⟨r,prod,_⟩ := am_total w ra b
  obtain ⟨d,uu,_⟩ := am_total w ru u
  obtain ⟨_,uc,_⟩ := am_total w ru c
  obtain ⟨_,nd⟩ := grp.reversible.toProbeSum.total n d
  have old : Area Q e o x o o y n := ⟨n,o,mul,am_zero_left,(zero n).1⟩
  have new : Area Q e o a o o b r := ⟨r,o,prod,am_zero_left,(zero r).1⟩
  have diag := bi_polynomial w ru add (an_swap w ua) (an_swap w ub) old new uu uc nd
  have measured := bi_shift w hi seq pn ru val uu uc nd read
  have eq := grp.cancel (an_swap w diag) (an_swap w measured) am_refl
  exact ⟨b,ab,am_move w prod am_refl am_refl eq⟩

/-- Every real shift of such a pair has nonnegative area. -/
theorem bd_norm (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i p C) (pn : NormAt Q e o p n)
    (val : HVAt Q C z z c t) (read : BIShift Q e o C z u m)
    (real : am_star Q e o u u) (star : am_star Q e o x y)
    (add : IntrinsicSum Q x y c) (mul : am_mul Q e o x y n) :
    ro_real_square Q e o m := by
  obtain ⟨_,ua⟩ := (an_group w).reversible.onto u x
  exact ro_diag w (norm_pair_axis w (bd_norm_area w hi seq pn val read real star add mul ua))

#print axioms bd_norm_area
#print axioms bd_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
