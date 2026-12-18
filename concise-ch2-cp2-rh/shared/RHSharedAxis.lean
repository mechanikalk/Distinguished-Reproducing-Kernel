import RHSharedInverse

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

/-- A paired forward comparison always passes the two-row test.
    This implication needs neither symmetry nor a unit contact. -/
theorem shared_forget (p : SendsContacts Q e a b) : KeepsShared Q e a := by
  constructor
  · intro x
    obtain ⟨u,_,xu,_⟩ := p.1 x
    exact ⟨u,xu⟩
  intro x y t u v xt yt xu yv
  obtain ⟨_,s,_,ts⟩ := p.1 t
  exact ⟨s,fun k => (ts.1 k).mp,p.2 _ _ _ _ xu ts xt,p.2 _ _ _ _ yv ts yt⟩

/-- The comparison parameter need not have been named canonically.
    Use the actual images of e in the two recovered slots. -/
theorem shared_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) :
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ↔
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) := by
  constructor
  · intro axis x ex
    rcases axis x ex with z|⟨a,u,p,xu,ue⟩
    · exact .inl z
    have pair := shared_pair sym loop axis p ue
    obtain ⟨i,ei⟩ := pair.1.1 e
    obtain ⟨j,ej⟩ := pair.2.1.1 e
    have cover (t : X) : ContactPath Q e e t t := by
      obtain ⟨_,h⟩ := p.1 t
      exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl h
    have r := incidence_return.mpr (incidence_pair sym cover pair ei ej)
    exact .inr ⟨i,j,u,⟨r.1,fun l m n k h g => (r.2.2 l m n k h g).mp⟩,
      incidence_lift pair ei xu (cover x),incidence_lift pair ei ue (cover u)⟩
  intro axis x ex
  rcases axis x ex with z|⟨a,_,u,p,xu,ue⟩
  · exact .inl z
  exact .inr ⟨a,u,shared_forget p,xu,ue⟩

/-- All one-sided comparisons now have a full partner, even those
    never used in the unit test. The column is exactly the pullback
    of a contact test. The proof does not use a frame or turn. -/
theorem shared_every (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → SharedReturn Q e x)
    (p : KeepsShared Q e a) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) ∧
    (∀ t s, SharedColumn Q e a t s ↔
      ∀ x u, ContactPath Q e a x u → (Q x t ↔ Q u s)) := by
  have m := shared_send sym p
  obtain ⟨i,ei⟩ := m.1 e
  obtain ⟨j,ej⟩ := m.2.1 e
  obtain ⟨r,h,g,edge⟩ := inward_complete sym loop ((shared_axis sym loop).mp axis) m ei ej
  have left (x u : X) : ContactPath Q e i x u ↔ ContactPath Q e a x u := by
    exact (h x u).trans ⟨fun ⟨_,xu,row⟩ => inward_name xu row,
      fun xu => ⟨u,xu,fun _ => Iff.rfl⟩⟩
  have right (y v : X) : ContactPath Q e j y v ↔ SharedColumn Q e a y v := by
    exact (g y v).trans ⟨fun ⟨_,yv,row⟩ => shared_name sym yv row,
      fun yv => ⟨v,yv,fun _ => Iff.rfl⟩⟩
  have pair := incidence_return.mp r
  have onto (u : X) : ∃ x, ContactPath Q e a x u := by
    obtain ⟨x,xu⟩ := pair.1.2.1 u
    exact ⟨x,(left x u).mp xu⟩
  refine ⟨⟨⟨m.1,onto,fun p => p.1⟩,⟨m.2.1,?_,?_⟩,fun p q => edge _ _ _ _ p q⟩,?_⟩
  · intro v
    obtain ⟨y,yv⟩ := pair.2.1.2.1 v
    exact ⟨y,(right y v).mp yv⟩
  · exact fun p => ((right _ _).mpr p).1
  intro t s
  refine ⟨fun ts x u xu => edge _ _ _ _ xu ts,?_⟩
  intro col
  obtain ⟨r,tr⟩ := m.2.1 t
  apply shared_name sym tr
  intro u
  obtain ⟨x,xu⟩ := onto u
  exact ⟨fun ru => sym _ _ ((col x u xu).mp ((edge x t u r xu tr).mpr (sym _ _ ru))),
    fun su => sym _ _ ((edge x t u r xu tr).mp ((col x u xu).mpr (sym _ _ su)))⟩

#print axioms shared_forget
#print axioms shared_axis
#print axioms shared_every
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
