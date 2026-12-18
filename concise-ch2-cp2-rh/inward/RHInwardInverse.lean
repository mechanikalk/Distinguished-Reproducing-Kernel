import RHInwardFix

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

/-- To reverse a candidate comparison at every point, it suffices
    to reach the unit from a single image of the unit. The candidate
    already carries one point to the unit. -/
theorem inward_inverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (p : SendsContacts Q e a b) (q : SendsContacts Q e c d)
    (ue : ContactPath Q e a u e) (ei : ContactPath Q e a e i)
    (ij : ContactPath Q e c i j) (je : ContactPath Q e c j e) :
    PathReturn Q e a b := by
  let H := ContactPath Q e a
  let G := ContactPath Q e b
  let P := ContactPath Q e c
  let R := ContactPath Q e d
  let A (x z : X) := ∃ y, P x y ∧ P y z
  let B (x z : X) := ∃ y, R x y ∧ R y z
  have m : Transmits Q H G := inward_send p
  have n : Transmits Q A B := inward_chain (inward_send q) (inward_send q)
  have back := inward_both sym loop (b:=a) m.1 (inward_chain m n) ⟨i,ei,j,ij,je⟩
  obtain ⟨v,r,er,rv⟩ := n.1 e
  have uv := back.1 ⟨e,ue,r,er,rv⟩
  have eu : A e u := ⟨r,er,inward_name rv (fun t => (uv t).symm)⟩
  have forth := inward_both sym loop (b:=a) m.1 (inward_chain n m) ⟨u,eu,ue⟩
  refine ⟨p.1,?_,?_⟩
  · intro x
    obtain ⟨r,xr⟩ := n.1 x
    obtain ⟨s,xs⟩ := n.2.1 x
    obtain ⟨i,ri⟩ := m.1 r
    obtain ⟨j,sj⟩ := m.2.1 s
    exact ⟨r,s,inward_name ri (fun t => (forth.1 ⟨r,xr,ri⟩ t).symm),
      inward_name sj (fun t => (forth.2 ⟨s,xs,sj⟩ t).symm)⟩
  intro x y r s xr ys
  refine ⟨p.2 _ _ _ _ xr ys,?_⟩
  intro rs
  obtain ⟨i,ri⟩ := n.1 r
  obtain ⟨j,sj⟩ := n.2.1 s
  have xj := (back.1 ⟨r,xr,ri⟩ j).mpr (n.2.2.2.2 ri sj rs)
  exact sym _ _ ((back.2 ⟨s,ys,sj⟩ x).mpr (sym _ _ xj))

/-- Every candidate actually used by the inward rule is onto in
    both slots and reflects every contact. -/
theorem inward_return (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → ReachesUnit Q e x)
    (p : SendsContacts Q e a b) (ue : ContactPath Q e a u e) :
    PathReturn Q e a b := by
  obtain ⟨i,v,ei,ev⟩ := p.1 e
  rcases axis i ((ei.1 e).mp (.inl (fun _ => Iff.rfl))) with z|⟨_,_,_,q,ij,je⟩
  · exact (z v (p.2 _ _ _ _ ei ev loop)).elim
  exact inward_inverse sym loop p q ue ei ij je

#print axioms inward_inverse
#print axioms inward_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
