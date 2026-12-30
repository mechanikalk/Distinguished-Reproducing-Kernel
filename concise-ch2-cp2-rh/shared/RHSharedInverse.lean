import RHSharedPartner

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The shared tests for two comparisons give two pairs of forward
    relations. If their composite returns the mark, propagate this
    equality. One preimage of the mark allows the opposite order.
    This proves coverage, direction reflection and contact reflection. -/
theorem shared_inverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (p : KeepsShared Q e a) (q : KeepsShared Q e c)
    (ue : ContactPath Q e a u e) (ei : ContactPath Q e a e i)
    (ij : ContactPath Q e c i j) (je : ContactPath Q e c j e) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  let P := ContactPath Q e c
  let R := SharedColumn Q e c
  let A (x z : X) := ∃ y, P x y ∧ P y z
  let B (x z : X) := ∃ y, R x y ∧ R y z
  have m := shared_send sym p
  have n : Transmits Q A B := inward_chain (shared_send sym q) (shared_send sym q)
  have back := inward_both sym loop (b:=a) m.1 (inward_chain m n) ⟨i,ei,j,ij,je⟩
  obtain ⟨v,r,er,rv⟩ := n.1 e
  have uv := back.1 ⟨e,ue,r,er,rv⟩
  have eu : A e u := ⟨r,er,inward_name rv (fun t => (uv t).symm)⟩
  have forth := inward_both sym loop (b:=a) m.1 (inward_chain n m) ⟨u,eu,ue⟩
  refine ⟨⟨m.1,?_,fun h => h.1⟩,⟨m.2.1,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨r,xr⟩ := n.1 x
    obtain ⟨s,rs⟩ := m.1 r
    exact ⟨r,inward_name rs (fun t => (forth.1 ⟨r,xr,rs⟩ t).symm)⟩
  · intro x
    obtain ⟨r,xr⟩ := n.2.1 x
    obtain ⟨s,rs⟩ := m.2.1 r
    exact ⟨r,shared_name sym rs (fun t => (forth.2 ⟨r,xr,rs⟩ t).symm)⟩
  · intro x y xy k
    refine ⟨xy.1 k,?_⟩
    intro ky
    obtain ⟨z,yz⟩ := n.2.1 y
    have kz := (n.2.2.2.1 yz).1 k ky
    exact frame_direction.mpr (am_along (frame_direction.mp kz)
      (am_rev (back.2 ⟨y,xy,yz⟩)))
  intro x y r s xr ys
  refine ⟨m.2.2.2.2 xr ys,?_⟩
  intro rs
  obtain ⟨i,ri⟩ := n.1 r
  obtain ⟨j,sj⟩ := n.2.1 s
  have xj := (back.1 ⟨r,xr,ri⟩ j).mpr (n.2.2.2.2 ri sj rs)
  exact sym _ _ ((back.2 ⟨s,ys,sj⟩ x).mpr (sym _ _ xj))

/-- Every comparison used to witness the single-sided unit test
    thus has a genuine partner, constructed from the first slot. -/
theorem shared_pair (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → SharedReturn Q e x)
    (p : KeepsShared Q e a) (ue : ContactPath Q e a u e) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  obtain ⟨i,ei⟩ := p.1 e
  rcases axis i ((ei.1 e).mp (.inl (fun _ => Iff.rfl))) with z|⟨_,_,q,ij,je⟩
  · obtain ⟨v,_,iv,_⟩ := p.2 e e e i i loop loop ei ei
    exact (z v iv).elim
  exact shared_inverse sym loop p q ue ei ij je

#print axioms shared_inverse
#print axioms shared_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
