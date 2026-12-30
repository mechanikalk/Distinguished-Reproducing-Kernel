import OPCoverMotions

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

variable {l' : X}

/-- At v = 5a the complement of the full power is a multiple
    of five. Its reading forces r into the unit class modulo five
    and the fourth-power contribution excludes r = 3. -/
theorem op_five_exception (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q t d l')
    (hr : CountPrime Q e o r) (or' : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a)
    (second : DivisorRead Q e o x j u) (uv : SameRow Q u v)
    (ov : ¬ CountDvd Q e o d v) (odd : ¬ CountDvd Q e o d m)
    (ax : am_mul Q e o a x m) (yv : am_mul Q e o y v m)
    (hy : rc_count Q e o y) (free : ¬ CountDvd Q e o r x)
    (fa : am_mul Q e o l' a v) : CongruentCount Q e o l' r e ∧ ¬ SameRow Q r t := by
  have le := bezout_translate w two four five
  have hf := op_five_prime w two three four le
  obtain ⟨hx,_,hu⟩ := count_read_counts w second.2
  have hv := count_move w hu uv
  have ha := op_period_power_count w hr.1 pow
  obtain ⟨n,_,fy⟩ := cd_mul w hf.1 hy
  have an := op_reassociate w (aq_comm w fa (cd_axis w ha)) fy (aq_comm w yv (cd_axis w hv))
  have na : ¬ SameRow Q a o := fun ao => ov (cd_zero w (rc_succ (count_one w) two)
    ((am_zero w fa).mpr (.inr ao)))
  have fx := am_move w fy am_refl am_refl ((am_cancel w na an ax).mpr am_refl)
  have ne : ¬ SameRow Q r l' := fun rf =>
    free ⟨y,hy,am_move w fx (am_rev rf) am_refl am_refl⟩
  have ox : ¬ CountDvd Q e o d x := fun dx =>
    odd (cd_trans w dx ⟨a,ha,aq_comm w ax (cd_axis w hx)⟩)
  have ou : ¬ CountDvd Q e o d u := fun du => ov (cd_move w du am_refl uv)
  obtain ⟨q,b,c,i,z,h,g,y',c',s,hq,_,_,full,_,scan,_,_,rz,_⟩ :=
    op_five_split w two three four le hr or' ne pow
      (am_move w fa am_refl am_refl (am_rev uv)) second ox ou
  exact ⟨op_period_five_class w two three four le hr hq full scan rz ne,
    fun rt => op_missing_three w two three four hq full scan (cd_move w rz rt am_refl)⟩

#print axioms op_five_exception
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
