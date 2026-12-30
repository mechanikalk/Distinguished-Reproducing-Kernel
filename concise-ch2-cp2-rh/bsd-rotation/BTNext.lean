import BTCube

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- Multiplication and the range of a remainder determine the
    returned abscissa up to row agreement. -/
theorem bt_next (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p)
    (left : BTNext Q e o p h x y) (right : BTNext Q e o p h u v)
    (xu : SameRow Q x u) (yp : Smaller Q e o y p) (vp : Smaller Q e o v p) :
    SameRow Q y v := by
  obtain ⟨b,hx,by'⟩ := left
  obtain ⟨d,hu,dv⟩ := right
  obtain ⟨hb,hy⟩ := residue_counts w hp.1 by'
  have bd := residue_of_row w hp.1 hp.2.1 hb (am_congr w hx hu am_refl xu)
  exact residue_small_eq w hp.1 hy (residue_counts w hp.1 dv).2 yp vp
    (residue_trans w hp.1 (residue_symm by') (residue_trans w hp.1 bd dv))

#print axioms bt_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
