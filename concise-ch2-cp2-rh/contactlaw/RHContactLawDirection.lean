import RHContactLawReference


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

/-- Testing the original direction with the identity gives (5). -/
theorem contactlaw_agree (sym : ∀ x y, Q x y → Q y x)
    (all : ∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q k y →
      H y i → G x j → Contact.Match Q i j y a) :
    Contact.Agree Q k x a := by
  intro y ky
  have idp := repeat_paired.mpr (sc_refl Q)
  have test := all Eq Eq idp y y x ky rfl rfl
  have cmp := test Eq Eq idp y y rfl rfl
  exact ⟨fun xy => sym _ _ (cmp.mp (sym _ _ xy)),fun ay => sym _ _ (cmp.mpr (sym _ _ ay))⟩

/-- A positive entry supplies a contact in every direction already
    containing its row. Test that very column. -/
theorem contactlaw_internal (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a)
    (xt : Q x t) (kx : Contact.A Q k x) :
    ∃ i, Contact.A Q k i ∧ Q x i := by
  obtain ⟨a,_,hit,all,_⟩ := contactlaw_project h xt t
  have idp := repeat_paired.mpr (sc_refl Q)
  have m := all Eq Eq idp x x t (.inl am_refl) rfl rfl
  have xa := (m Eq Eq idp x x rfl rfl).mp xt
  obtain ⟨_,_,p,ha⟩ := hit.resolve_left (fun z => z x (contactlaw_symmetry h _ _ xa))
  exact ⟨a,(p.1.2.2 ha k).mp kx,xa⟩

/-- A projection on its own direction gives the original row.
    In particular it cannot return a blank in place of a live
    but undetected row. -/
theorem contactlaw_fixed (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a)
    (kt : Q k t) (kx : Contact.A Q k x) :
    Origin Q x ∨ ∃ H G, Contact.Paired Q H G ∧ H k x := by
  obtain ⟨a,_,hit,all,_⟩ := contactlaw_project h kt x
  have same := contactlaw_agree (contactlaw_symmetry h) all
  rcases hit with za|⟨H,G,p,ka⟩
  · left
    intro s xs
    obtain ⟨i,ki,xi⟩ := contactlaw_internal h xs kx
    exact za i ((same i ki).mp xi)
  obtain ⟨j,tj⟩ := p.2.1.1 t
  obtain ⟨i,ki,ai⟩ := contactlaw_internal h ((p.2.2 ka tj).mp kt)
    ((p.1.2.2 ka k).mp (.inl am_refl))
  have xa := (p.1.2.2 ka x).mp (local_incidence kx)
  have row := ge_touch (frame_direction.mp xa) ((same i ki).mpr ai) ai
  exact .inr ⟨_,_,reread_names p,a,ka,am_rev row⟩

#print axioms contactlaw_agree
#print axioms contactlaw_internal
#print axioms contactlaw_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
