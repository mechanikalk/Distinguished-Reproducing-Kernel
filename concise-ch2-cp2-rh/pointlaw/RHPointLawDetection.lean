import RHPointLawRead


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
/-- Apply the equation at the live row x, using its own positive
    column. This obtains a contact inside any direction containing x. -/
theorem pointlaw_internal (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a)
    (xt : Q x t) (kx : Contact.A Q k x) :
    ∃ i, Contact.A Q k i ∧ Q x i := by
  obtain ⟨a,_,along,_,all,_⟩ := pointlaw_read h xt t
  have idp := repeat_paired.mpr (sc_refl Q)
  have m := all Eq Eq idp x x t (.inl am_refl) rfl rfl
  exact ⟨a,along k kx,(m Eq Eq idp x x rfl rfl).mp xt⟩

/-- An aligned input is blank or a returning comparison detects it.
    A blank report forces an aligned input itself to be blank. -/
theorem pointlaw_detect (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a)
    (kt : Q k t) (kx : Contact.A Q k x) :
    Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H k i ∧ Q i x := by
  obtain ⟨a,_,_,hit,all,_⟩ := pointlaw_read h kt x
  rcases hit with zero|live
  · left
    intro s xs
    obtain ⟨i,ki,xi⟩ := pointlaw_internal h xs kx
    exact zero i ((contactlaw_agree (pointlaw_symmetry h) all i ki).mp xi)
  exact .inr live

/-- Detect x at i, and then detect i at j. Both x and j contact i,
    and j is the image of k. Directional incidence identifies their rows. -/
theorem pointlaw_reach (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a)
    (kt : Q k t) (kx : Contact.A Q k x) :
    Origin Q x ∨ ∃ H G, Contact.Paired Q H G ∧ H k x := by
  rcases pointlaw_detect h kt kx with zero|⟨_,_,i,p,ki,ix⟩
  · exact .inl zero
  have along := (p.1.2.2 ki k).mp (.inl am_refl)
  obtain ⟨_,_,j,q,kj,ji⟩ := (pointlaw_detect h kt along).resolve_left (fun z => z x ix)
  have xj := (q.1.2.2 kj x).mp (local_incidence kx)
  have row := ge_touch (frame_direction.mp xj) (pointlaw_symmetry h _ _ ix) ji
  exact .inr ⟨_,_,reread_names q,j,kj,am_rev row⟩

#print axioms pointlaw_internal
#print axioms pointlaw_detect
#print axioms pointlaw_reach
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
