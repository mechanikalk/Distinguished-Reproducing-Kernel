import OPWeightLengths

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The successor square exceeds the prime-square reading by the base. -/
theorem op_square_pred (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hq : CountPrime Q e o q)
    (full : rpow_at Q e o q d y) (power : DivisorRead Q e o y h b)
    (qe : IntrinsicSum Q q e s) (ss : am_mul Q e o s s t) :
    Smaller Q e o b t ∧ ∃ l, am_mul Q e o q s l ∧ IntrinsicSum Q l e b := by
  obtain ⟨z,l,qz,prod,le⟩ := op_square_terms w two hq full power am_refl
  have qs := am_move w prod am_refl ((an_group w).single qz qe) am_refl
  have ls := ad_right w (an_group w) qe qs am_one_left ss
  exact ⟨⟨q,hq.1,hq.2.1,bezout_translate w (an_swap w qe) le ls⟩,l,qs,le⟩

#print axioms op_square_pred
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
