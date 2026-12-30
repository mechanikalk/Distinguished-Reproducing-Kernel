import RHDirectionalSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q : X → X → Prop}

/-- A single positive entry and the two return equalities recover the
    December 17 tests at every unit, before choosing either graph. -/
theorem recover_december_tests (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) := by
  have ret := directional_forward given.2
  exact ⟨(before_selection_point ret).1.mp given.1, fun _ ee => before_selection_tests ret ee⟩

/-- Same unmarked tables. The historical test needs to succeed at
    just one reference. The reverse direction supplies all references. -/
theorem december_same_tables :
    (∃ e,
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) ↔
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) := by
  constructor
  · rintro ⟨e,old⟩
    obtain ⟨ee,ret⟩ := before_selection_iff.mp old
    exact ⟨⟨e,e,ee⟩,directional_iff.mpr ret⟩
  intro given
  obtain ⟨⟨e,ee⟩,tests⟩ := recover_december_tests given
  exact ⟨e,tests e ee⟩

/-- Exact iteration of point recognition is strictly weaker. This
    table has a positive entry, but the two return equalities cannot
    hold together, even if the reference may be chosen freely. -/
theorem recognition_without_evaluation :
    ∃ (Q : Bool × Bool → Bool × Bool → Prop) (e o : Bool × Bool),
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Origin Q o ∧ Normalizes Q ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    ¬ ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) := by
  obtain ⟨Q,e,o,sym,ee,zero,norm,point,fixed,no⟩ := checkpoint_point_limit
  refine ⟨Q,e,o,sym,ee,zero,norm,point,fixed,?_⟩
  intro eqs
  obtain ⟨_,all⟩ := directional_motion (Q:=Q) ⟨⟨e,e,ee⟩,eqs⟩
  obtain ⟨f,ff,both,agree,_⟩ := all e ee
  exact no ⟨e,f,ee,ff,both,fun k x a u v _ _ h xu av => (agree k x a u v xu av).mp h⟩

#print axioms recover_december_tests
#print axioms december_same_tables
#print axioms recognition_without_evaluation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
