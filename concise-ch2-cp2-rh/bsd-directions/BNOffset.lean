import BRReturn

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

/-- The offset in a presentation of a line is immaterial. Two
    distinct points fix its slope, and contact needs no offset. -/
theorem bn_offset (w : rw_marked Q e o f M D P)
    (hd : ZRational Q e o d) (pt : BJPoint Q e o c x U) (other : BJPoint Q e o c y V)
    (line : BJThird Q e o a x U y V z) : BJThird Q e o d x U y V z := by
  obtain ⟨m,l,u,xy,lz,mm,branch⟩ := line
  rcases branch with ⟨ne,b,first,second⟩|hit
  · have grp := an_group w
    obtain ⟨r,xr⟩ := grp.reversible.onto x y
    obtain ⟨t,ut⟩ := grp.reversible.onto U V
    have nr := fun ro => ne ((rc_add_zero w ro).mp xr)
    obtain ⟨p,g,_,_,left,right,_⟩ := bp_slope w hd pt.1 pt.2.1 other.1 other.2.1 ne
    have mp := ho_cancel w nr (bp_line_gap w first second xr ut) (bp_line_gap w left right xr ut)
    exact ⟨p,l,u,xy,lz,am_move w mm mp mp am_refl,.inl ⟨ne,g,left,right⟩⟩
  exact ⟨m,l,u,xy,lz,mm,.inr hit⟩

#print axioms bn_offset
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
