import OPOrbitUnit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- The factor g=r−2 is strictly between one and r. No multiple
    of g can equal a power of r, including its zeroth power. -/
theorem op_orbit_unequal {C H T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (hg : rc_count Q e o g) (eg : Smaller Q e o e g) (dg : IntrinsicSum Q d g r)
    (pc : rpow_at Q e o r c C) (hH : rc_count Q e o H)
    (gh : am_mul Q e o g H T) : ¬ SameRow Q C T := by
  intro eq
  have gr : Smaller Q e o g r :=
    ⟨d,rc_succ (count_one w) two,roc_live w (count_one w) two,an_swap w dg⟩
  have miss : ¬ CountDvd Q e o r g := fun hit =>
    read_no_back w gr (divisor_within w hr.1 (op_pow_positive w eg) hit)
  have gc : CountDvd Q e o g C := ⟨H,hH,am_move w gh am_refl am_refl (am_rev eq)⟩
  have ge := op_pure_unit w hr pc hg gc miss
  exact read_no_back w eg ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ge⟩

#print axioms op_orbit_unequal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
