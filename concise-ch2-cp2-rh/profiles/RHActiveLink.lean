import RHOpposed
import RHViews

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q H G A B P R : X → X → Prop}
variable {e f i j k t u v w x y z a b c d : X}

theorem active_rev (h : ActiveLink Q x y u v) : ActiveLink Q u v x y :=
  fun B good => (h B good).symm

theorem active_join (h : ActiveLink Q x y u v) (g : ActiveLink Q u v i j) :
    ActiveLink Q x y i j :=
  fun B good => (h B good).trans (g B good)

theorem active_of_link (h : PairLink Q x y u v) : ActiveLink Q x y u v :=
  fun B good => h B (fun e ee f i fi miss k r s a b ke =>
    good e ee f i fi miss k r s a b (fun quiet => quiet e (.inl am_refl) ke))

/-- Return through either kind of link produces an actual contact in the
    reading direction, even when all we know is the negation of silence. -/
theorem active_normal (L : X → X → X → X → Prop)
    (back : ∀ {r s a b}, L r s a b → L a b r s)
    (join : ∀ {r s a b p q}, L r s a b → L a b p q → L r s p q)
    (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      L x k d o ∧ L d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    ∀ e k, Q e e → ¬ (∀ t, Contact.A Q e t → ¬ Q k t) →
      ∃ w, Q w e ∧ ∀ a, Contact.A Q w a ↔ Contact.A Q k a := by
  have go {r s b t : X} (l : L r s r b) (st : Q s t) : Q b t := by
    obtain ⟨o,d,z,zero,left,rest⟩ := (h r s t).mp st
    exact (h r b t).mpr ⟨o,d,z,zero,join (back l) left,rest⟩
  have same {r s b : X} (l : L r s r b) : Contact.Row Q s b :=
    fun _ => ⟨go l,go (back l)⟩
  have sym (a b : X) (ab : Q a b) : Q b a := by
    obtain ⟨_,_,c,_,l,r,bc,_⟩ := (h a a b).mp ab
    obtain ⟨o,d,u,zero,left,right,cu,test⟩ := (h b b c).mp bc
    exact (h b b a).mpr ⟨o,d,u,zero,left,right,(same (join l r) u).mpr cu,test⟩
  intro e k ee active
  obtain ⟨o,d,z,zero,left,right,_,test⟩ := (h k e e).mp ee
  have ez := same (join left right)
  rcases test with quiet|⟨H,G,p,hit⟩
  · apply False.elim
    apply active
    intro t et kt
    have zt := local_incidence (frame_direction.mpr
      (am_along (frame_direction.mp (local_incidence et)) ez))
    exact zero t ((quiet t zt).mp kt)
  obtain ⟨u,zu⟩ := p.1.1 z
  obtain ⟨v,vk⟩ := p.2.1.2.1 k
  obtain ⟨w,wv⟩ := p.2.1.2.1 v
  have uv := hit Eq Eq (repeat_paired.mpr (sc_refl Q)) z k u v rfl rfl zu vk
  have zw := (p.2.2 zu wv).mpr uv
  refine ⟨w,sym e w ((ez w).mpr zw),?_⟩
  intro a
  have dir := (p.2.1.2.2 wv a).trans (p.2.1.2.2 vk a)
  exact ⟨fun wa => local_incidence (dir.mp (local_incidence wa)),
    fun ka => local_incidence (dir.mpr (local_incidence ka))⟩

/-- Changing the reference within its direction leaves both projected
    readings untouched. The resulting links agree on every pair. -/
theorem active_links (normal : ∀ e k, Q e e → ¬ (∀ t, Contact.A Q e t → ¬ Q k t) →
      ∃ w, Q w e ∧ ∀ a, Contact.A Q w a ↔ Contact.A Q k a) :
    ∀ x y u v, ActiveLink Q x y u v ↔ PairLink Q x y u v := by
  intro x y u v
  refine ⟨?_,active_of_link⟩
  intro link B good
  apply link
  intro e ee f i fi miss k r s a b active rs ea eb ra sb
  obtain ⟨w,we,dir⟩ := normal e k ee active
  exact good e ee f i fi miss w r s a b we rs ea eb
    (fun t wt => ra t ((dir t).mp wt)) (fun t wt => sb t ((dir t).mp wt))

theorem active_forward (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v) := by
  have links := active_links (active_normal (ActiveLink Q) active_rev active_join h)
  intro x k t
  apply (h x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,rest⟩
    exact ⟨o,d,z,zero,(links _ _ _ _).mp l,(links _ _ _ _).mp r,rest⟩
  rintro ⟨o,d,z,zero,l,r,rest⟩
  exact ⟨o,d,z,zero,active_of_link l,active_of_link r,rest⟩

theorem active_equivalent :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) ↔
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) := by
  refine ⟨active_forward,?_⟩
  intro h
  have links := active_links (active_normal (PairLink Q) recenter_rev recenter_join h)
  intro x k t
  apply (h x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,rest⟩
    exact ⟨o,d,z,zero,active_of_link l,active_of_link r,rest⟩
  rintro ⟨o,d,z,zero,l,r,rest⟩
  exact ⟨o,d,z,zero,(links _ _ _ _).mp l,(links _ _ _ _).mp r,rest⟩

#print axioms active_rev
#print axioms active_join
#print axioms active_of_link
#print axioms active_normal
#print axioms active_links
#print axioms active_forward
#print axioms active_equivalent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
