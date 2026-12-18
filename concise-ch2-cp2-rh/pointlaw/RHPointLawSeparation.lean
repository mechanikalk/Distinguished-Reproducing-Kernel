import RHPointLawConverse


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
/-- Two readings separate the rows. The transverse live direction f
    can be arbitrary. No solution is used. -/
theorem pointlaw_separate (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a)
    (ee : Q e e) (fi : Q f i) (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (same : Contact.Agree Q e x y) (cross : Contact.Agree Q f x y) :
    Contact.Row Q x y := by
  obtain ⟨a,_,along,_,all,_⟩ := pointlaw_read h ee x
  have ea := along e (.inl am_refl)
  have xa := contactlaw_agree (pointlaw_symmetry h) all
  have ya : Contact.Agree Q e y a := fun i ki => (same i ki).symm.trans (xa i ki)
  have first : JointProjection Q x x a a :=
    ⟨e,f,i,e,ee,fi,off,ee,fun _ _ => Iff.rfl,ea,ea,xa,xa⟩
  have second : JointProjection Q x y a a := ⟨e,f,i,e,ee,fi,off,ee,cross,ea,ea,xa,ya⟩
  exact pointlaw_row h (recenter_join (pointlaw_edge first) (recenter_rev (pointlaw_edge second)))

/-- The boxed point law needs no preselected mark. -/
theorem pointlaw_point (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k :=
  contactlaw_point (pointlaw_extract h)

#print axioms pointlaw_separate
#print axioms pointlaw_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
