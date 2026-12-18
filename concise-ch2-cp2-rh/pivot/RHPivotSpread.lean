import RHPivotUnit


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



/-- Move a two-step return across a single shared contact. The
    same comparison can be used at the new point. -/
theorem pivot_edge (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (atR : ∀ y s, Contact.A Q r y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v r)
    (ri : Q r i) (ki : Q k i) :
    ∀ y s, Contact.A Q k y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v k := by
  intro y s ky ys
  obtain ⟨p,d,⟨rp,t,j,kt,rt,tj,yj,pj⟩,pd⟩ := reach_extend sym reg ky ys ki ri
  obtain ⟨a,u,v,h,pu,uv,vr⟩ := atR p d rp pd
  obtain ⟨b,yb⟩ := h.1 y
  obtain ⟨w,bw⟩ := h.1 b
  have m := shared_send sym h
  have edge : SharedContact Q p r y k :=
    ⟨local_incidence ky,j,t,pj,yj,local_incidence tj,rt,kt⟩
  exact ⟨a,b,w,h,yb,bw,normalize_pin sym (inward_chain m m) ⟨u,pu,uv⟩ vr ⟨b,yb,bw⟩ edge⟩

/-- The return at e now works at every live reference. -/
theorem pivot_spread (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (span : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l)
    (unit : ∀ y s, Contact.A Q e y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v e)
    (ee : Q e e) (kt : Q k t) :
    ∀ y s, Contact.A Q k y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v k := by
  obtain ⟨z,i,j,ei,zi,zj,kj⟩ := span _ _ _ _ ee kt
  exact pivot_edge sym reg (pivot_edge sym reg unit ei zi) zj kj

/-- Use the middle point as the starting reference. The old test
    for two inputs is obtained at every ordered disjoint pair. -/
theorem pivot_gap (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (step : ∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v)
    (span : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e) :
    ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j := by
  intro k y t s kt ys off
  have unit := pivot_unit sym resolve carry step cover ee
  obtain ⟨a,u,v,h,yu,uv,vk⟩ := pivot_spread sym (pivot_transfer carry) span unit ee kt y s (.inr off) ys
  obtain ⟨i,ui⟩ := single_live yu ys
  have id (x : X) : ContactPath Q u u x x := by
    obtain ⟨_,path⟩ := cover _ _ _ _ ui ui (.inl am_refl) x
    exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl path
  have change := normalize_rebase sym id h uv
  refine ⟨u,echo_name vk ((change y u).mpr yu),?_⟩
  intro x z j b c xj zj xb zc
  exact h.2 x z j b c xj zj ((change x b).mp (echo_name (am_rev vk) xb))
    ((change z c).mp (echo_name (am_rev vk) zc))

#print axioms pivot_edge
#print axioms pivot_spread
#print axioms pivot_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
