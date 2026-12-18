import RHWeaveAlgebra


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



/-- Recover the earlier unit step, including the forgotten output law. -/
theorem weave_supply (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨split,sym,point,resolve,carry,step,via,eq,law⟩ := h
  obtain ⟨ee,_,all,_⟩ := weave_recover (Q:=Q) (e:=e)
    ⟨split,sym,point,resolve,carry,via,eq,law⟩
  refine ⟨split,sym,point,resolve,carry,?_,weave_old via,eq,law⟩
  intro y s ys off
  obtain ⟨a,ya⟩ := step y s ys off
  have ea := (ya.1 e).mp (.inr off)
  obtain ⟨i,ai⟩ := single_live ya ys
  exact ⟨a,ya,all a e i e ai ee (local_incidence ea)⟩

/-- Conversely the full earlier conjunction supplies the exchange
    through an intermediate pair. This direction uses the unit step. -/
theorem weave_back (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨_,ee,p,_⟩ := pivot_inputs h
  obtain ⟨split,sym,point,resolve,carry,step,check,eq,law⟩ := h
  have old := And.intro split (And.intro sym (And.intro point (And.intro resolve
    (And.intro carry (And.intro check (And.intro eq law))))))
  obtain ⟨_,_,_,_,_,cover⟩ := pivot_recover old
  refine ⟨split,sym,point,resolve,carry,?_,(weave_difference old).mpr ?_,eq,law⟩
  · intro y s ys off
    obtain ⟨a,ya,_⟩ := step y s ys off
    exact ⟨a,ya⟩
  intro a i ea ai x u v xu xv
  rcases incidence_reach (normalize_axis sym p ee) ea with z|⟨_,_,pair,hit⟩
  · exact (z i ai).elim
  obtain ⟨b,eb⟩ := pair.2.1.1 e
  have path := incidence_pair sym (weave_id cover ee) pair hit eb
  exact incidence_unique sym path (weave_mark (pivot_flat sym carry) (pivot_transfer carry)
    ee ai ea) xu xv

/-- Motion follows from point tests, before selection. -/
theorem weave_inputs (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  pivot_inputs (weave_supply h)

theorem weave_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) :=
  weave_back (pivot_necessary s)

#print axioms weave_supply
#print axioms weave_back
#print axioms weave_inputs
#print axioms weave_necessary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
