import RHInwardTests
import RHIncidenceMatch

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

/-- A change of name at the output does not change a path. -/
theorem inward_name (xu : ContactPath Q e a x u) (uv : Contact.Row Q u v) :
    ContactPath Q e a x v := by
  have keep (k : X) : Contact.A Q k u ↔ Contact.A Q k v := by
    constructor
    · rintro (same|away)
      · exact .inl (fun t => (uv t).symm.trans (same t))
      exact .inr (fun ⟨t,kt,vt⟩ => away ⟨t,kt,(uv t).mpr vt⟩)
    rintro (same|away)
    · exact .inl (fun t => (uv t).trans (same t))
    exact .inr (fun ⟨t,kt,ut⟩ => away ⟨t,kt,(uv t).mp ut⟩)
  refine ⟨fun k => (xu.1 k).trans (keep k),?_⟩
  rcases xu.2 with ⟨zx,zu⟩|⟨z,b,l,h,t,s,zt,xt,ts,bs,us⟩
  · exact .inl ⟨zx,fun t vt => zu t ((uv t).mpr vt)⟩
  exact .inr ⟨z,b,l,(keep x).mp h,t,s,zt,xt,ts,bs,(uv s).mp us⟩

theorem inward_blank (xu : ContactPath Q e a x u) (zx : Origin Q x) : Origin Q u := by
  rcases xu.2 with ⟨_,zu⟩|⟨_,_,_,_,t,_,_,xt,_⟩
  · exact zu
  exact (zx t xt).elim

/-- For the proof only. The two relations may be compositions of
    paths. No reverse property of either slot is required. -/
def Transmits (Q H G : X → X → Prop) :=
  (∀ x, ∃ u, H x u) ∧ (∀ x, ∃ u, G x u) ∧
  (∀ {x u}, H x u → (∀ k, Contact.A Q k x → Contact.A Q k u) ∧ (Origin Q x → Origin Q u)) ∧
  (∀ {x u}, G x u → (∀ k, Contact.A Q k x → Contact.A Q k u) ∧ (Origin Q x → Origin Q u)) ∧
  ∀ {x y u v}, H x u → G y v → Q x y → Q u v

theorem inward_send (h : SendsContacts Q e a b) :
    Transmits Q (ContactPath Q e a) (ContactPath Q e b) := by
  refine ⟨?_,?_,fun p => ⟨fun k => (p.1 k).mp,inward_blank p⟩,
    fun p => ⟨fun k => (p.1 k).mp,inward_blank p⟩,
    fun p q => h.2 _ _ _ _ p q⟩
  · intro x
    obtain ⟨u,_,h,_⟩ := h.1 x
    exact ⟨u,h⟩
  intro x
  obtain ⟨_,v,_,h⟩ := h.1 x
  exact ⟨v,h⟩

theorem inward_chain (p : Transmits Q H G) (q : Transmits Q A B) :
    Transmits Q (fun x y => ∃ u, H x u ∧ A u y) (fun x y => ∃ u, G x u ∧ B u y) := by
  obtain ⟨left,right,keep,other,hit⟩ := p
  obtain ⟨first,second,test,aux,edge⟩ := q
  constructor
  · intro x
    obtain ⟨u,xu⟩ := left x
    obtain ⟨y,uy⟩ := first u
    exact ⟨y,u,xu,uy⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    obtain ⟨u,xu⟩ := right x
    obtain ⟨y,uy⟩ := second u
    exact ⟨y,u,xu,uy⟩
  · rintro x y ⟨u,h,k⟩
    exact ⟨fun t a => (test k).1 t ((keep h).1 t a),fun z => (test k).2 ((keep h).2 z)⟩
  · rintro x y ⟨u,h,k⟩
    exact ⟨fun t a => (aux k).1 t ((other h).1 t a),fun z => (aux k).2 ((other h).2 z)⟩
  rintro x y u v ⟨_,h,k⟩ ⟨_,a,b⟩ r
  exact edge k b (hit h a r)

#print axioms inward_name
#print axioms inward_blank
#print axioms Transmits
#print axioms inward_send
#print axioms inward_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
