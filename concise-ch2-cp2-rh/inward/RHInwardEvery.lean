import RHInwardInverse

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

/-- No initial return of the particular comparison is needed.
    Use inward reachability at its image i of the reference.
    The return used there is already reversible by inward_return. -/
theorem inward_every (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → ReachesUnit Q e x) :
    SendsContacts Q e a b ↔ PathReturn Q e a b := by
  refine ⟨?_,fun r => ⟨r.1,fun x y u v h k => (r.2.2 x y u v h k).mp⟩⟩
  intro p
  obtain ⟨i,v,ei,ev⟩ := p.1 e
  rcases axis i ((ei.1 e).mp (.inl (fun _ => Iff.rfl))) with z|⟨c,d,j,q,ij,je⟩
  · exact (z v (p.2 _ _ _ _ ei ev loop)).elim
  have m := inward_send p
  have n := inward_chain (inward_send q) (inward_send q)
  have fixed := inward_both sym loop (b:=a) m.1 (inward_chain m n) ⟨i,ei,j,ij,je⟩
  have r := repeat_paired.mp (incidence_return.mp (inward_return sym loop axis q je))
  have rev := rb_shift_back (sc_join r r)
  obtain ⟨u,eu⟩ := n.1 e
  obtain ⟨x,ux⟩ := m.1 u
  obtain ⟨y,xy⟩ := n.1 x
  have xe := rw_pair_congr rev xy eu (am_rev (fixed.1 ⟨x,ux,xy⟩))
  exact inward_return sym loop axis p (inward_name ux xe)

/-- Turn two applications around. The direction test is not
    needed once the forward comparison has been made reversible. -/
theorem inward_reverse (sym : ∀ x y, Q x y → Q y x)
    (r : PathReturn Q e a b) (xu : ContactPath Q e a x u)
    (uy : ContactPath Q e a u y) :
    ∃ c d, PathReturn Q e c d ∧ ContactPath Q e c y u ∧ ContactPath Q e c u x := by
  have p := repeat_paired.mpr (rb_shift_back (repeat_paired.mp (incidence_return.mp r)))
  obtain ⟨c,ec⟩ := p.1.1 e
  obtain ⟨d,ed⟩ := p.2.1.1 e
  have routes (t : X) : ContactPath Q e e t t := by
    obtain ⟨_,_,h,_⟩ := r.1 t
    exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl h
  exact ⟨c,d,incidence_return.mpr (incidence_pair sym routes p ec ed),
    incidence_lift p ec uy (routes y),incidence_lift p ec xu (routes u)⟩

/-- An entire direction can be checked by asking for a return
    to one point, with only forward preservation of contacts. -/
theorem inward_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) :
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) ↔
    (∀ x, Contact.A Q e x → PathAxis Q e x) := by
  constructor
  · intro axis x ex
    rcases axis x ex with z|⟨a,b,u,p,xu,ue⟩
    · exact .inl z
    have r := (inward_every sym loop axis).mp p
    have h := repeat_paired.mpr (rb_shift_back (repeat_paired.mp (incidence_return.mp r)))
    obtain ⟨v,ev⟩ := h.2.1.1 e
    have routes (t : X) : ContactPath Q e e t t := by
      obtain ⟨_,_,g,_⟩ := r.1 t
      exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl g
    exact .inr ⟨u,v,incidence_return.mpr (incidence_pair sym routes h ue ev),
      incidence_lift h ue ue (routes e),incidence_lift h ue xu (routes u)⟩
  intro axis x ex
  rcases axis x ex with z|⟨a,b,p,eu,ux⟩
  · exact .inl z
  obtain ⟨_,_,r,xu,ue⟩ := inward_reverse sym p eu ux
  exact .inr ⟨_,_,a,⟨r.1,fun i j k l h t => (r.2.2 i j k l h t).mp⟩,xu,ue⟩

#print axioms inward_every
#print axioms inward_reverse
#print axioms inward_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
