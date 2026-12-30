import RHSampleMove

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


/-- Read each contact backwards through its reported value. -/
theorem sample_symmetric (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) :
    ∀ x y, Q x y → Q y x := by
  intro x y xy
  obtain ⟨v,_,same,back⟩ := read x y y xy
  exact (same x (.inl am_refl)).mpr (back xy)

/-- The report at a contact supplies an internal contact. -/
theorem sample_target (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) (kt : Q k t) :
    ∃ v, Contact.A Q k v ∧ Q k v := by
  obtain ⟨v,kv,_,back⟩ := read k t t kt
  exact ⟨v,kv,sample_symmetric read _ _ (back kt)⟩

/-- Only ask for the first step, on two live rows with no common
    contact. The very same comparison takes the next step. -/
theorem sample_twice (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k)
    (kt : Q k t) (ys : Q y s) (off : ¬ ∃ i, Q k i ∧ Q y i) :
    ∃ a, ContactPath Q a k y a ∧ ContactPath Q a k a k ∧ KeepsShared Q a k := by
  obtain ⟨a,ya,h⟩ := gap k y t s kt ys off
  have ak := local_incidence ((ya.1 k).mp (.inr off))
  exact ⟨a,ya,normalize_second sym h ya ak ys,h⟩

/-- One missing diagonal gives a comparison moving every live
    row. Hence every live reference has a disjoint live partner. -/
theorem sample_partner (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x)
    (kt : Q k t) : ∃ y s, Q y s ∧ ¬ ∃ j, Q k j ∧ Q y j := by
  have sym := sample_symmetric read
  obtain ⟨v,xv,hit⟩ := sample_target read xi
  rcases xv with same|off
  · exact (miss ((same x).mp (sym _ _ hit))).elim
  obtain ⟨a,va,ax,h⟩ := sample_twice sym gap xi (sym _ _ hit) off
  have neq : ¬ Contact.Row Q a x := by
    intro same
    have fixed := inward_fixed sym h.1 (shared_send sym h) ax same va
    exact miss ((same x).mp ((fixed x).mp (sym _ _ hit)))
  obtain ⟨y,s,ky,ys,no⟩ := sample_move sym h ax neq kt
  refine ⟨y,s,ys,?_⟩
  rintro ⟨j,kj,yj⟩
  exact no ((ge_touch (frame_direction.mp ky) kj yj t).mp kt)

#print axioms sample_symmetric
#print axioms sample_target
#print axioms sample_twice
#print axioms sample_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
