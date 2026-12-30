import RHWeaveJoint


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



/-- An image can be renamed by any identical row. -/
theorem reread_names (p : Contact.Paired Q H G) :
    Contact.Paired Q (fun x v => ∃ u, H x u ∧ Contact.Row Q u v) G := by
  refine ⟨⟨?_,?_,?_⟩,p.2.1,?_⟩
  · intro x
    obtain ⟨u,xu⟩ := p.1.1 x
    exact ⟨u,u,xu,am_refl⟩
  · intro u
    obtain ⟨x,xu⟩ := p.1.2.1 u
    exact ⟨x,u,xu,am_refl⟩
  · rintro x v ⟨u,xu,uv⟩ k
    refine (p.1.2.2 xu k).trans ⟨?_,?_⟩
    · exact fun a => frame_direction.mpr (am_along (frame_direction.mp a) uv)
    exact fun a => frame_direction.mpr (am_along (frame_direction.mp a) (am_rev uv))
  rintro x y w v ⟨u,xu,uw⟩ yv
  exact (p.2.2 xu yv).trans (uw v)

/-- Total readings determine the action on every row from the
    image of the reference alone. -/
theorem reread_pin (total : ∀ x y, ∃ a, RawRead Q e x y a)
    (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (ea : H e a) (eb : A e b) (ab : Contact.Row Q a b)
    (xu : H x u) (xv : A x v) : Contact.Row Q u v := by
  intro t
  obtain ⟨c,read⟩ := total x t
  exact (read.2.1 H G p u a xu ea).trans
    ((ab c).trans (read.2.1 A B q v b xv eb).symm)

/-- Comparing two cells amounts to equality of every returned value. -/
theorem reread_equal (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    Contact.Match Q x y u v ↔ ∀ a, RawRead Q e x y a ↔ RawRead Q e u v a := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  constructor
  · intro h a
    exact ⟨fun r => raw_of_match sym ee run r.1 (raw_chain (raw_flip h) r.2.1),
      fun r => raw_of_match sym ee run r.1 (raw_chain h r.2.1)⟩
  intro h
  obtain ⟨a,r⟩ := total x y
  exact raw_chain r.2.1 (raw_flip ((h a).mp r).2.1)

/-- Equality with the reference name decides a contact constructively. -/
theorem reread_contact (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) (x y : X) : Q x y ∨ ¬ Q x y := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  obtain ⟨a,r⟩ := total x y
  have h := r.2.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) x e rfl rfl
  rcases r.1 with ae|off
  · exact .inl (h.mpr (sym _ _ ((ae e).mpr ee)))
  exact .inr (fun xy => off ⟨e,ee,sym _ _ (h.mp xy)⟩)

#print axioms reread_names
#print axioms reread_pin
#print axioms reread_equal
#print axioms reread_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
