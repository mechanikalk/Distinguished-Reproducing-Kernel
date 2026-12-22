import OPMixedSmall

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

/-- The common divisor of Y and Z retains enough of Y to recover
    the whole bound after multiplication by u. This uses the scaled
    greatest-divisor property with its two inputs multiplied by u. -/
theorem op_mixed_part {Y Z : X} (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o) (hZ : rc_count Q e o Z)
    (uz : am_mul Q e o u Z z) (hit : CountDvd Q e o Y z) :
    ∃ m n, rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ CountDvd Q e o m Y ∧
      CountDvd Q e o m Z ∧ am_mul Q e o u m n ∧ Within Q e o Y n := by
  obtain ⟨m,hm,my,mz,scale⟩ := count_gcd w hY hZ
  have nm : ¬ SameRow Q m o := by
    obtain ⟨t,_,mt⟩ := my
    exact fun mo => nY ((am_zero w mt).mpr (.inl mo))
  obtain ⟨n,_,um⟩ := cd_mul w hu hm
  obtain ⟨a,_,uy⟩ := cd_mul w hu hY
  have yn := scale Y u a z n hY hu uy uz um ⟨u,hu,aq_comm w uy (cd_axis w hY)⟩ hit
  exact ⟨m,n,hm,nm,my,mz,um,divisor_within w hY (aq_live w um nu nm) yn⟩

#print axioms op_mixed_part
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
