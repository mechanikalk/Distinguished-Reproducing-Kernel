import OPSingleBase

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

/-- A prime that divides the power and misses the cofactor can
    enter the doubled cofactor only by being two. Excluding that
    hit and requiring the cofactor to be odd detects oddness of n. -/
theorem op_missing_double (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (hm : rc_count Q e o m) (mm : IntrinsicSum Q m m z) (am : am_mul Q e o a m n)
    (pa : CountDvd Q e o p a) (free : ¬ CountDvd Q e o p m) :
    (¬ CountDvd Q e o d n) ↔ (¬ CountDvd Q e o d m) ∧ ¬ CountDvd Q e o p z := by
  have hd := rc_succ (count_one w) two
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  have dm := (ri_double w two).mpr mm
  constructor
  · intro odd
    refine ⟨fun even => odd (cd_trans w even ⟨a,ha,aq_comm w am (cd_axis w hm)⟩),?_⟩
    intro pz
    obtain ⟨x,hx,px⟩ := (count_euclid w hp hd hm dm pz).resolve_right free
    have xe := (factor_two w hp.1 hx two px).resolve_left hp.2.2.1
    have dp := am_congr w px (am_one_right w (cd_axis w hp.1)) am_refl xe
    exact odd (cd_trans w (cd_move w pa (am_rev dp) am_refl) ⟨m,hm,am⟩)
  rintro ⟨odd,miss⟩ dn
  have ne : ¬ SameRow Q p d := fun eq => miss (cd_move w ⟨m,hm,dm⟩ (am_rev eq) am_refl)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two (zero e).1 de),
      fun _ _ hr hs => factor_two w hr hs two⟩
  have da := (count_euclid w pd ha hm am dn).resolve_right odd
  exact (multiplicity_support w pd ((multiplicity_power w hp pow d).2 ne)).mp da am_refl

#print axioms op_missing_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
