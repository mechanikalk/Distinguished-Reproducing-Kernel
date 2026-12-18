import RHRepeatUnordered
import RHRepeatNext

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Allow the two reports to be read in independently chosen orders.
    This produces exactly the same labels as an ordered step. -/
theorem repeat_free (s : rax_solution Q e K L) (n : Nat) :
    Contact.Stage K L (Nat.succ n) u ↔
      ∃ x y v, Contact.Stage K L n x ∧ Contact.Stage K L n y ∧
        Contact.Opposite K L u v ∧ Contact.Echo K x y u v ∧ Contact.Echo L x y u v := by
  constructor
  · rintro ⟨x,y,v,hx,hy,h,⟨a,xa,ua⟩,⟨b,xb,ub⟩⟩
    exact ⟨x,y,v,hx,hy,h,⟨a,xa,.inl ua⟩,b,xb,.inl ub⟩
  rintro ⟨x,y,v,hx,hy,h,k,l⟩
  obtain ⟨_,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨_,xy,_⟩ := ap_total w x y
  rcases repeat_unordered w k' l' xy k l with uv|vu
  · exact ⟨x,y,v,hx,hy,h,pair_outputs w k' l' xy uv⟩
  obtain ⟨_,_,star,_⟩ := am_star_total w xy.1
  exact ⟨y,x,v,hy,hx,h,pair_outputs w k' l' (ap_swap w xy star) (ap_swap w vu star)⟩

#print axioms repeat_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
