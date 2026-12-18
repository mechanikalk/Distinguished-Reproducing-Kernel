import RHSampleGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- A path in each direction closes a four-step circuit at a.
    The last step reaches every row, giving routes from k even
    though no comparison at equal rows was requested. -/
theorem sample_cycle (sym : ∀ x y, Q x y → Q y x)
    (h : KeepsShared Q a k) (ya : ContactPath Q a k y a) (ak : ContactPath Q a k a k)
    (g : KeepsShared Q b y) (kb : ContactPath Q b y k b) (by' : ContactPath Q b y b y)
    (x : X) : ContactPath Q k k x x := by
  have l := shared_send sym h
  have r := shared_send sym g
  have m := inward_chain (inward_chain l (inward_chain r r)) l
  obtain ⟨u,xu⟩ := h.1 x
  obtain ⟨i,ui⟩ := g.1 u
  obtain ⟨j,ij⟩ := g.1 i
  obtain ⟨v,jv⟩ := h.1 j
  have same := inward_fixed sym h.1 m (a:=a) ⟨y,⟨k,ak,b,kb,by'⟩,ya⟩ am_refl
    (x:=x) (u:=v) ⟨j,⟨u,xu,i,ui,ij⟩,jv⟩
  exact normalize_route (inward_name jv (am_rev same)) am_refl

/-- Construct coverage at each live reference from disjoint pairs. -/
theorem sample_cover (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x)
    (kt : Q k t) : ∀ z, ContactPath Q k k z z := by
  have sym := sample_symmetric read
  obtain ⟨y,s,ys,off⟩ := sample_partner read gap xi miss kt
  obtain ⟨a,ya,ak,h⟩ := sample_twice sym gap kt ys off
  obtain ⟨b,kb,by',g⟩ := sample_twice sym gap ys kt
    (fun ⟨j,yj,kj⟩ => off ⟨j,kj,yj⟩)
  exact sample_cycle sym h ya ak g kb by'

/-- A path based at an unchanged reference is the identity on rows. -/
theorem sample_identity (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ z, ContactPath Q k k z z) : KeepsShared Q k k := by
  refine ⟨fun z => ⟨z,cover z⟩,?_⟩
  intro x y t u v xt yt xu yv
  have id := repeat_paired.mpr (sc_refl Q)
  exact ⟨t,fun _ kt => kt,(incidence_unique sym id rfl rfl xu t).mp xt,
    (incidence_unique sym id rfl rfl yv t).mp yt⟩

/-- Complete the comparison on all live aligned pairs, including
    repeated names. The endpoint belongs to its initial direction. -/
theorem sample_complete (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x)
    (kt : Q k t) (ys : Q y s) (ky : Contact.A Q k y) :
    ∃ a, ContactPath Q a k y a ∧ ContactPath Q a k a k ∧ KeepsShared Q a k := by
  have sym := sample_symmetric read
  rcases ky with same|off
  · have cover := sample_cover read gap xi miss kt
    exact ⟨k,inward_name (cover y) same,cover k,sample_identity sym cover⟩
  exact sample_twice sym gap kt ys off

/-- Transfer a live pair to the internal contact and normalize. -/
theorem sample_normal (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x) : Normalizes Q := by
  rintro k y ky ⟨t,kt⟩ ⟨s,ys⟩
  obtain ⟨v,kv,hit⟩ := sample_target read kt
  have vk := sample_symmetric read _ _ hit
  obtain ⟨a,va,ak,_⟩ := sample_complete read gap xi miss kt vk kv
  have vy := local_incidence ((va.1 y).mpr ((ak.1 y).mpr (local_incidence ky)))
  obtain ⟨b,yb,bv,g⟩ := sample_complete read gap xi miss vk ys vy
  exact ⟨b,v,(bv.1 b).mp (.inl am_refl),hit,g,yb⟩

#print axioms sample_cycle
#print axioms sample_cover
#print axioms sample_identity
#print axioms sample_complete
#print axioms sample_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
