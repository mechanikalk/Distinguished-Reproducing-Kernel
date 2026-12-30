import RHIncidenceLevel
import RHIncidenceSum
import RHShearDatum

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

theorem incidence_opposite (w : rw_marked Q e o f M D P) :
    Equivalent (po_flip Q o) (PathOpposite Q e) := by
  intro x y
  constructor
  · rintro ⟨n,yn,xn⟩
    exact ⟨n,o,ra_origin w,(incidence_sum w).mpr yn,xn⟩
  rintro ⟨n,b,z,yn,xn⟩
  exact ⟨n,(ag_rows w am_refl am_refl ((am_is_zero w).mp z)).mp
    ((incidence_sum w).mp yn),xn⟩

/-- The single diagonal bit at the mark suffices for normalization.
    In the second case the opposite column returns the original
    relation everywhere. -/
theorem incidence_level (w : rw_marked Q e o f M D P) :
    let T := PathLevel Q e
    T e e ∧ (Equivalent Q T ∨ Equivalent (po_flip Q o) T) ∧
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) := by
  intro T
  rcases rt_decide w with loop|off
  · exact ⟨.inl ⟨loop,loop⟩,.inl (fun _ _ => ⟨fun p => .inl ⟨loop,p⟩,
      fun p => (p.resolve_right (fun a => a.1 loop)).2⟩),.inl loop⟩
  have d : Equivalent (po_flip Q o) T := fun x y => (incidence_opposite w x y).trans
    ⟨fun h => .inr ⟨off,h⟩,fun h => (h.resolve_left (fun a => off a.1)).2⟩
  have v := au_marked d (hs_flip_marked w)
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  refine ⟨(d e e).mp ⟨n,en,w.1 _ _ ((an_contact w en).resolve_left off)⟩,.inr d,.inr ?_⟩
  intro x y
  apply ((an_flip w).2.1 x y).symm.trans
  apply Iff.trans _ (incidence_opposite v x y)
  apply Iff.trans (bare_opposite (hs_flip_marked w) d x y)
  constructor
  · rintro ⟨b,n,zero,sum,edge⟩
    exact ⟨n,(ag_rows v am_refl am_refl ((am_is_zero v).mp zero)).mp sum,edge⟩
  rintro ⟨n,sum,edge⟩
  exact ⟨o,n,ra_origin v,sum,edge⟩

theorem incidence_names :
    DistinctAxis Q e ↔ ∀ x y, Contact.A Q e x → Contact.Row Q y x → y=x := by
  constructor
  · exact fun pin _ _ ax h => pin (rw_exact pin (frame_direction.mp ax)) h
  exact fun unique {_ _} r h => unique _ _ (frame_direction.mpr (rw_align r)) h

#print axioms incidence_opposite
#print axioms incidence_level
#print axioms incidence_names
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
