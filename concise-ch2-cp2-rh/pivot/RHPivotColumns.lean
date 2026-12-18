import RHSingleJoint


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



/-- Retain the directions of just one occupied column. No path or
    motion occurs in this test. Equal rows already have the same hits. -/
theorem pivot_column (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (xt : Q x t) (ys : Q y s) (xy : Contact.A Q x y) :
    ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r := by
  rcases xy with row|off
  · exact ⟨t,(row t).mpr xt,fun _ h => h⟩
  exact carry x y t s xt ys off

theorem pivot_transfer (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i := by
  intro x y t s xt ys xy
  obtain ⟨r,yr,send⟩ := pivot_column carry xt ys xy
  exact ⟨r,send t (.inl am_refl),yr⟩

/-- The first transfer gives a column at y. Apply the test to the
    two columns in reverse incidence. The new hit must have y's row. -/
theorem pivot_direction (sym : ∀ x y, Q x y → Q y x)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (xt : Q x t) (ys : Q y s) (xy : Contact.A Q x y)
    (lx : Contact.A Q l x) : Contact.A Q l y := by
  obtain ⟨r,tr,yr⟩ := pivot_transfer carry x y t s xt ys xy
  obtain ⟨v,rv,send⟩ := pivot_column carry (sym _ _ xt) (sym _ _ yr) tr
  have yv := send y (local_incidence xy)
  have row := ge_touch (frame_direction.mp yv) yr (sym _ _ rv)
  exact frame_direction.mpr (am_along (frame_direction.mp (send l lx)) (am_rev row))

theorem pivot_flat (sym : ∀ x y, Q x y → Q y x)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j := by
  intro x y t s xt ys xy j
  exact ⟨fun h => local_incidence (pivot_direction sym carry xt ys xy (local_incidence h)),
    fun h => local_incidence (pivot_direction sym carry ys xt (local_incidence xy) (local_incidence h))⟩

/-- The previous condition already implies the static test. -/
theorem pivot_carry (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) :
    ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r := by
  intro x y t s xt ys off
  obtain ⟨r,tr,yr⟩ := single_transfer sym resolve gap _ _ _ _ xt ys (.inr off)
  have d := single_path_dir (single_flat sym resolve gap) (sym _ _ xt) (sym _ _ yr) tr
  exact ⟨r,yr,fun l => (d l).mp⟩

#print axioms pivot_column
#print axioms pivot_transfer
#print axioms pivot_direction
#print axioms pivot_flat
#print axioms pivot_carry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
