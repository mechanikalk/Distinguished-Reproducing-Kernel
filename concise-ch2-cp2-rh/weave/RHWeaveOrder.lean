import RHWeavePair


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



/-- A single hit on the exchanged route pins the two composite
    actions at every input. No normalizing or root law enters. -/
theorem weave_commute (sym : ∀ x y, Q x y → Q y x)
    (total : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e)
    (check : ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) : hs_pair_order Q := by
  intro H G A B y i j l m pair other yi ij yl lm
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨b,eb⟩ := other.1.1 e
  obtain ⟨u,ue⟩ := other.1.2.1 e
  obtain ⟨x,xu⟩ := pair.1.2.1 u
  obtain ⟨w,xw⟩ := other.1.1 x
  obtain ⟨z,wz⟩ := pair.1.1 w
  have cover := weave_id total ee
  have left := repeat_paired.mpr pair
  have right := repeat_paired.mpr other
  have ze := check a b x u w z (incidence_lift left ea ea (cover e))
    (incidence_lift right eb eb (cover e)) (incidence_lift left ea xu (cover x))
    (incidence_lift right eb ue (cover u)) (incidence_lift right eb xw (cover x))
    (incidence_lift left ea wz (cover w))
  have fwd := repeat_paired.mpr (sc_join pair other)
  have rev := repeat_paired.mpr (sc_join other pair)
  have xe : (∃ v, H x v ∧ A v e) := ⟨u,xu,ue⟩
  have xz : (∃ v, A x v ∧ H v z) := ⟨w,xw,wz⟩
  have ez := (rev.1.2.2 xz e).mp ((fwd.1.2.2 xe e).mpr (.inl am_refl))
  have row := ge_touch (frame_direction.mp ez) ee ze
  obtain ⟨t,te⟩ := fwd.2.1.2.1 e
  have xt := (fwd.2.2 xe te).mpr ee
  have route := incidence_lift rev xz ⟨l,yl,lm⟩ (weave_id total xt y)
  exact incidence_unique sym fwd xe ⟨i,yi,ij⟩ (echo_name (am_rev row) route)

/-- What old exchange alone already supplies. The first statement
    applies only to actual paired comparisons. The second statement
    concerns point paths on the unit direction. -/
theorem weave_prior (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    hs_pair_order Q ∧ (∀ a i x t u v, Contact.A Q e a → Q a i → Contact.A Q e x → Q x t →
      ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v) := by
  obtain ⟨ee,_,_,_,_,cover⟩ := pivot_recover h
  obtain ⟨_,sym,point,resolve,carry,check,_⟩ := h
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have short := weave_shorten flat reg (reach_cases point resolve) ee check
  exact ⟨weave_commute sym cover ee check,weave_axis sym flat reg cover ee short⟩

/-- The strengthened exchange has an exact cost. In the other
    tests it is equivalent to old exchange plus row uniqueness for
    unit-based paths. Neither side asks for a square root. -/
theorem weave_difference (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ↔ (∀ a i, Contact.A Q e a → Q a i → ∀ x u v, ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v) := by
  obtain ⟨ee,_,_,_,_,cover⟩ := pivot_recover h
  obtain ⟨_,sym,point,resolve,carry,check,_⟩ := h
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have cases := reach_cases point resolve
  exact ⟨weave_unique sym flat reg cases cover ee,
    fun unique => weave_insert sym cases cover ee (weave_keep sym resolve carry cover ee unique)
      (weave_shorten flat reg cases ee check)⟩

/-- Recover global pairs and commutation before any middle point,
    selected table, shift or perpendicular output is used. -/
theorem weave_recover (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    Q e e ∧ hs_pair_order Q ∧ (∀ k a t i, Q k t → Q a i → Contact.A Q k a →
    ∀ x u v, ContactPath Q k a x u → ContactPath Q k a x v → Contact.Row Q u v) ∧
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b) := by
  obtain ⟨split,sym,point,resolve,carry,via,eq,law⟩ := h
  have old := And.intro split (And.intro sym (And.intro point (And.intro resolve
    (And.intro carry (And.intro (weave_old via) (And.intro eq law))))))
  obtain ⟨ee,_,_,_,_,cover⟩ := pivot_recover old
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have unique := (weave_difference old).mp via
  have short := weave_shorten flat reg (reach_cases point resolve) ee (weave_old via)
  exact ⟨ee,(weave_prior old).1,weave_all sym resolve carry cover ee unique,
    weave_pairs sym flat reg cover ee short (weave_keep sym resolve carry cover ee unique)⟩

#print axioms weave_commute
#print axioms weave_prior
#print axioms weave_difference
#print axioms weave_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
