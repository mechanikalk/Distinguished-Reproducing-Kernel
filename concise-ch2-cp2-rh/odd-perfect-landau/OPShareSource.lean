import OPShareDonor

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

/-- A full prime power in m whose reading contains p^b
    alongside a nonunit divisor of the multiplier v. -/
def OPShareSource (Q : X → X → Prop) (e o p m v b : X) : Prop :=
  ∃ q j Y h W g B, CountPrime Q e o q ∧ CountMultiplicity Q e o q m j ∧
    (¬ SameRow Q j o) ∧ rpow_at Q e o q j Y ∧ DivisorRead Q e o Y h W ∧
    rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ (¬ SameRow Q g e) ∧
    CountDvd Q e o g v ∧ rpow_at Q e o p b B ∧ am_mul Q e o g B W

/-- A source in the remainder has positive multiplicity there,
    so its prime differs from q. Restoring the power of q adds
    zero to that multiplicity and preserves the same reading. -/
theorem op_share_lift {Y R : X} (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (qi : rpow_at Q e o q i Y) (hr : rc_count Q e o R)
    (yr : am_mul Q e o Y R m) (free : ¬ CountDvd Q e o q R)
    (uv : CountDvd Q e o u v) (src : OPShareSource Q e o p R u b) :
    OPShareSource Q e o p m v b := by
  obtain ⟨r,j,x,h,W,g,B,prime,tj,nj,pow,read,hg,ng,ge,gu,pb,gB⟩ := src
  have hit := (multiplicity_support w prime tj).mpr nj
  have qr : ¬ SameRow Q q r := fun eq => free (cd_move w hit (am_rev eq) am_refl)
  have zero := (multiplicity_power w hq qi r).2 qr
  have full := tally_product w tj zero (aq_comm w yr (cd_axis w hr))
    ((rc_add_zero w am_refl).mpr am_refl)
  exact ⟨r,j,x,h,W,g,B,prime,full,nj,pow,read,hg,ng,ge,cd_trans w gu uv,pb,gB⟩

#print axioms OPShareSource
#print axioms op_share_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
