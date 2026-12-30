import Signs

run_cmd ProofLoader.load "Opposites"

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
variable {H J R N : X → X → Prop}

theorem hs_negate_pair (w : rw_marked Q e o f M D P)
    (xv : IntrinsicSum Q x v o) (ab : IntrinsicSum Q a b o)
    (xy : ap_value Q e o x y a) : ap_value Q e o v y b := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  exact ap_linear w xy ((an_left w en).mpr xv) ((an_left w en).mpr ab)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}

/-- The opposite of the unit is self-adjoint, so negating both
    points preserves the pairing even for a nonreal output. -/
theorem hs_two_negatives (w : rw_marked Q e o f M D P)
    (xu : IntrinsicSum Q x u o) (yv : IntrinsicSum Q y v o)
    (xy : ap_value Q e o x y a) : ap_value Q e o u v a := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨b,ab,_⟩ := (an_group w).inverse a
  have uy := hs_negate_pair w xu ab xy
  exact ah_right w uy (an_self w en) ((an_left w en).mpr yv)
    ((an_right w en uy.1).mpr (an_swap w ab))

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
