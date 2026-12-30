import OPMixedWeight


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


/-- Every divisor of the remaining sum has its r-free part in u.
    The result concerns the same product, including shared factors
    between the divisor and its complementary divisor. -/
theorem op_mixed_factor (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (hu : rc_count Q e o u) (au : am_mul Q e o a u s)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (bs : CountDvd Q e o b s) :
    ∃ x B g, CountMultiplicity Q e o r b x ∧ rpow_at Q e o r x B ∧
      rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ (¬ CountDvd Q e o r g) ∧
      am_mul Q e o g B b ∧ CountDvd Q e o g u := by
  obtain ⟨x,B,g,tx,rx,hg,ng,bg,miss⟩ := op_strip w hr hb nb
  have gb := aq_comm w bg (cd_axis w hg)
  have gs := cd_trans w ⟨B,op_period_power_count w hr.1 rx,gb⟩ bs
  obtain ⟨m,hm,gm⟩ := gs
  obtain ⟨t,ht,at'⟩ := op_power_cancel w hr pow hg hm miss gm ⟨u,hu,au⟩
  obtain ⟨z,_,gt⟩ := cd_mul w hg ht
  have za := am_compose w gt (aq_comm w at' (cd_axis w ht)) gm
  have zu := (am_cancel w (op_pow_live w hr.2.1 pow)
    (aq_comm w za (cd_axis w (op_period_power_count w hr.1 pow))) au).mpr am_refl
  exact ⟨x,B,g,tx,rx,hg,ng,miss,gb,t,ht,am_move w gt am_refl am_refl zu⟩

#print axioms op_mixed_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
