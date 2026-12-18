import RHContactLawDirection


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

/-- Take two instances of the same projection, one with each
    paired change. Their common value is eliminated. -/
theorem contactlaw_invariant (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a)
    (kt : Q k t) (ky : Contact.A Q k y) (p : Contact.Paired Q H G)
    (yi : H y i) (xj : G x j) : Contact.Match Q y x i j := by
  obtain ⟨_,_,_,all,_⟩ := contactlaw_project h kt x
  have m := all Eq Eq (repeat_paired.mpr (sc_refl Q)) y y x ky rfl rfl
  exact raw_chain m (raw_flip (all H G p y i j ky yi xj))

/-- A live unit sees every aligned name in its own row. -/
theorem contactlaw_named (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) (ee : Q e e)
    (ex : Contact.A Q e x) : RawRead Q e e x x := by
  refine ⟨ex,raw_self,?_⟩
  rcases contactlaw_fixed h ee ex with zero|⟨H,G,p,ex'⟩
  · exact .inl zero
  obtain ⟨j,ej⟩ := p.2.1.1 e
  have sym := contactlaw_symmetry h
  exact .inr ⟨G,H,j,repeat_paired.mpr (sc_swap sym (repeat_paired.mp p)),ej,
    sym _ _ ((p.2.2 ex' ej).mp ee)⟩

/-- The implication about opposite readings cannot be vacuous.
    Apply the same projection to its input u. The second name is
    recovered by pulling the unit back along the partner. -/
theorem contactlaw_opposite (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) (ee : Q e e) (u : X) :
    ∃ c v, Contact.A Q e c ∧ Contact.A Q e v ∧ Contact.Match Q e u e c ∧
      Contact.Match Q c e e v ∧ Contact.Match Q u e e v := by
  have sym := contactlaw_symmetry h
  obtain ⟨c,_,hit,all,_⟩ := contactlaw_project h ee u
  have m := all Eq Eq (repeat_paired.mpr (sc_refl Q)) e e u (.inl am_refl) rfl rfl
  have pair : Contact.A Q e c ∧ ∃ v, Contact.A Q e v ∧ Contact.Match Q c e e v := by
    rcases hit with zero|⟨H,G,p,ec⟩
    · have along : Contact.A Q e c := .inr (fun ⟨j,_,cj⟩ => zero j cj)
      exact ⟨along,c,along,raw_chain
        (raw_transpose sym (reread_null (e:=c) (a:=e) sym zero zero).2.1)
        (reread_null (e:=e) (a:=c) sym zero zero).2.1⟩
    obtain ⟨v,ve⟩ := p.2.1.2.1 e
    exact ⟨(p.1.2.2 ec e).mp (.inl am_refl),v,(p.2.1.2.2 ve e).mpr (.inl am_refl),
      raw_flip (contactlaw_invariant h ee (.inl am_refl) p ec ve)⟩
  obtain ⟨ec,v,ev,cv⟩ := pair
  exact ⟨c,v,ec,ev,m,cv,raw_chain (raw_transpose sym m) cv⟩

#print axioms contactlaw_invariant
#print axioms contactlaw_named
#print axioms contactlaw_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
