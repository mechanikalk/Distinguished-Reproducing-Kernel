import AbcOutputLaws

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

variable {B J L N U V W Y : X}

/-- Taking L=2^m gives W+1 ≤ 2W. The same positive power J on
    both sides then gives a strict comparison with z^k. -/
theorem abc_slice_take (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dm : rpow_at Q e o d m L)
    (hl : rc_count Q e o l) (hk : rc_count Q e o k)
    (hJ : rc_count Q e o J) (lJ : am_mul Q e o l J m) (kJ : am_mul Q e o k J B)
    (VB : Within Q e o V B) (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (Wm : rpow_at Q e o W m U) (LU : am_mul Q e o L U N)
    (zV : rpow_at Q e o z V Y) (NY : Smaller Q e o N Y) :
    ∃ u x y, IntrinsicSum Q W e u ∧ rpow_at Q e o u l x ∧ rpow_at Q e o z k y ∧
      Smaller Q e o x y := by
  obtain ⟨u,wu⟩ := (an_group w).reversible.toProbeSum.total W e
  have hu := rc_succ hW wu
  obtain ⟨t,ht,dW⟩ := cd_mul w (rc_succ (count_one w) two) hW
  have ww := ad_right w (an_group w) two am_one_left am_one_left dW
  have eW := divisor_within w (count_one w) nW ⟨W,hW,am_one_left⟩
  have ut := abc_slope_add w (abc_within_self w W) eW wu ww
  obtain ⟨x,_,ul,_⟩ := rpow_total w (cd_axis w hu) hl
  obtain ⟨y,zk,hy,_⟩ := abc_power w hz nz hk
  have hx := abc_power_count w hu ul
  obtain ⟨a,_,xJ,_⟩ := rpow_total w (cd_axis w hx) hJ
  obtain ⟨b,_,yJ,_⟩ := rpow_total w (cd_axis w hy) hJ
  have aN := abc_power_mono w hu ht ut (abc_power_iterate w ul xJ lJ)
    ((rpow_product w dW dm Wm).mpr LU)
  have Yb := abc_index_power w hz nz VB zV (abc_power_iterate w zk yJ kJ)
  refine ⟨u,x,y,wu,ul,zk,(abc_order w hy hx).resolve_left ?_⟩
  intro yx
  exact read_no_back w NY (within_trans w Yb (within_trans w (abc_power_mono w hy hx yx yJ xJ) aN))

#print axioms abc_slice_take
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
