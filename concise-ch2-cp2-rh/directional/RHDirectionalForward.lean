import RHDirectionalCross
import RHBareProjection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}


/-- Only the bare contact equation is used to cover a live row by
    a unit. Its own test on that direction cannot be silent. -/
theorem directional_reach (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j) (kt : Q k t) :
    ∃ e, Q e e ∧ ∃ H G, Contact.Paired Q H G ∧ H e k := by
  obtain ⟨e,f,i,ee,ek,fi,off⟩ := bare_cover bare kt
  have active : ¬ (∀ a, Contact.A Q e a → ¬ Q k a) :=
    bare_active bare ee fi off (k:=e) (fun quiet => quiet e (.inl am_refl) ee) ek kt
  obtain ⟨H,G,m,hit⟩ := (read e k ee).resolve_left active
  obtain ⟨u,eu⟩ := m.1.1 e
  obtain ⟨v,uv⟩ := m.1.1 u
  have vk := hit Eq Eq (repeat_paired.mpr (sc_refl Q)) e k u v rfl rfl eu uv
  have sq := repeat_paired.mpr (sc_join (repeat_paired.mp m) (repeat_paired.mp m))
  have raw : RawRead Q e e k k := ⟨ek,raw_self,.inr ⟨_,_,v,sq,⟨u,eu,uv⟩,vk⟩⟩
  exact ⟨e,ee,(axisread_image (bare_symmetric bare) ee raw).resolve_left (fun z => z t kt)⟩

/-- Transport a directional reading to every live row. Neither the
    local test nor a square equation on the family is supplied. -/
theorem directional_forward (h : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v) := by
  have sym := bare_symmetric h.1
  have read := directional_units sym h.2
  apply active_forward
  intro x k t
  constructor
  · intro kt
    obtain ⟨o,d,_,zero,l,_⟩ := (h.1 x k t).mp kt
    refine ⟨o,d,k,zero,l,active_rev l,sym _ _ kt,?_⟩
    obtain ⟨e,ee,_,_,p,ek'⟩ := directional_reach h.1 read kt
    obtain ⟨y,yx⟩ := p.2.1.2.1 x
    rcases read e y ee with miss|⟨H,G,m,hit⟩
    · left
      intro a ka
      obtain ⟨b,ba⟩ := p.1.2.1 a
      have ea := local_incidence ((p.1.2.2 ek' a).mpr (local_incidence ka))
      have eb := (p.1.2.2 ba e).mpr ea
      exact ⟨fun xa => (miss b eb (sym _ _ ((p.2.2 ba yx).mpr (sym _ _ xa)))).elim,
        fun oa => (zero a oa).elim⟩
    refine .inr ⟨H,G,m,?_⟩
    intro A B q i j u v ki xj iu vj
    have r := repeat_paired.mpr (sc_join (repeat_paired.mp p) (repeat_paired.mp q))
    exact (opposed_twice m).mpr
      (fun a b ia ab => hit _ _ r i j a b ⟨k,ek',ki⟩ ⟨x,yx,xj⟩ ia ab) u v iu vj
  rintro ⟨o,d,z,zero,l,r,tz,_⟩
  exact (h.1 x k t).mpr ⟨o,d,z,zero,l,r,tz⟩

#print axioms directional_reach
#print axioms directional_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
