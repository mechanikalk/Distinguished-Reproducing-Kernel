import Selection

run_cmd ProofLoader.load "Signs"

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Positive and negative signs are read as row equality and additive inversion. -/
def hs_sign (Q : X → X → Prop) (o : X) (sign : Bool) (a b : X) : Prop :=
  match sign with
  | true => SameRow Q a b
  | false => IntrinsicSum Q a b o

theorem hs_sign_star (w : rw_marked Q e o f M D P) (st : am_star Q e o a c)
    (h : hs_sign Q o sign a b) (g : hs_sign Q o sign c d) : am_star Q e o b d := by
  cases sign with
  | true => exact am_star_move w st h g
  | false =>
    obtain ⟨j,_,bj,_⟩ := am_star_total w (az_diff_axis w (am_star_axis w st) (am_null w) h)
    obtain ⟨k,sum⟩ := (an_group w).reversible.toProbeSum.total c j
    have ko := am_star_congr w (ap_star_add w st bj h sum) am_star_zero am_refl
    exact am_star_move w bj am_refl (an_unique w ((ag_rows w am_refl am_refl ko).mp sum) g)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
