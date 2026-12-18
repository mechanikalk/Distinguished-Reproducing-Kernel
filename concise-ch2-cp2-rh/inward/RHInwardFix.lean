import RHInwardPaths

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

/-- One shared comparison propagates a fixed row. Only the forward
    implication for contacts is used, first at the shared test and
    then at the new point. -/
theorem inward_across (sym : ∀ x y, Q x y → Q y x) (p : Transmits Q H G)
    (ea : H e a) (same : Contact.Row Q e a) (xu : H x u)
    (et' : Q e t) (xt : Q x t) : Contact.Row Q x u := by
  obtain ⟨_,right,keep,other,edge⟩ := p
  obtain ⟨v,tv⟩ := right t
  have av := edge ea tv et'
  have sv := ge_touch (frame_direction.mp ((other tv).1 t
    (.inl (fun _ => Iff.rfl)))) (sym _ _ et') (sym _ _ ((same v).mpr av))
  exact ge_touch (frame_direction.mp ((keep xu).1 x (.inl (fun _ => Iff.rfl))))
    xt (sym _ _ ((sv u).mpr (sym _ _ (edge xu tv xt))))

/-- Two shared tests reach every live point. Any forward comparison
    fixing the reference row fixes every row in its first slot. -/
theorem inward_fixed (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ∃ u, ContactPath Q e b x u)
    (p : Transmits Q H G) (ea : H e a) (same : Contact.Row Q e a)
    (xu : H x u) : Contact.Row Q x u := by
  obtain ⟨_,_,h⟩ := cover x
  rcases h with ⟨zx,_⟩|⟨z,_,⟨_,t,_,et',zt,_⟩,_,s,_,zs,xs,_⟩
  · have zu := (p.2.2.1 xu).2 zx
    exact fun i => ⟨fun h => (zx i h).elim,fun h => (zu i h).elim⟩
  obtain ⟨i,zi⟩ := p.1 z
  have eq := inward_across sym p ea same zi et' zt
  exact inward_across sym p zi eq xu zs xs

/-- Fixing the first mark forces both slots to fix all rows. -/
theorem inward_both (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (cover : ∀ x, ∃ u, ContactPath Q e b x u)
    (p : Transmits Q H G) (ee : H e e) :
    (∀ {x u}, H x u → Contact.Row Q x u) ∧ (∀ {x u}, G x u → Contact.Row Q x u) := by
  refine ⟨fun h => inward_fixed sym cover p ee (fun _ => Iff.rfl) h,?_⟩
  obtain ⟨left,right,keep,other,edge⟩ := p
  obtain ⟨a,ea⟩ := right e
  have same := ge_touch (frame_direction.mp ((other ea).1 e
    (.inl (fun _ => Iff.rfl)))) loop (sym _ _ (edge ee ea loop))
  have q : Transmits Q G H :=
    ⟨right,left,other,keep,fun h k r => sym _ _ (edge k h (sym _ _ r))⟩
  intro x u xu
  exact inward_fixed sym cover q ea same xu

#print axioms inward_across
#print axioms inward_fixed
#print axioms inward_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
