import RHOverlapRead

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

/-- A positive overlap for two units is only used at the original table. -/
theorem overlap_unit_test (test : ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e f, Q e e → Q f f →
      (∀ a, Contact.A Q e a → ¬ Q f a) ∨ ∃ a, Contact.A Q e a ∧ Q f a := by
  intro e f ee ff
  rcases test e f ee (.inr ff) with quiet|⟨_,_,all⟩
  · exact .inl quiet
  obtain ⟨a,ea,fa,_⟩ := all Q (views_self Q)
  exact .inr ⟨a,ea,fa⟩

/-- On an axis the silent alternative means that the point is blank.
    We prove this before recovering the directional evaluation. -/
theorem overlap_axis_test (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (test : ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x ee ex
  rcases test e x ee (.inl ex) with quiet|⟨T,t,all⟩
  · left
    intro a xa
    obtain ⟨E,f,i,EE,Ee,fi,off⟩ := bare_cover bare ee
    have live := (test E e EE (.inl Ee)).resolve_left (fun no => no e Ee ee)
    obtain ⟨U,u,each⟩ := live
    obtain ⟨b,_,eb,hit⟩ := each Q (views_self Q)
    obtain ⟨_,_,p,move⟩ := overlap_move (bare_symmetric bare) Ee u ⟨b,eb,hit⟩
    have Ex := local_incidence ((p.1.2.2 move x).mpr (local_incidence ex))
    exact bare_active bare EE fi off (k:=e) (fun h => h e Ee ee) Ex xa quiet
  refine .inr ⟨T,t,?_⟩
  intro S s
  obtain ⟨a,_,xa,hit⟩ := all S s
  exact ⟨a,xa,hit⟩

/-- Agreement everywhere follows from one shared contact for each
    test on the direction or between units. No selected graph is used. -/
theorem overlap_expand (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (test : ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a) :=
  overlap_read bare (overlap_axis_test bare test) (overlap_unit_test test)

theorem overlap_restrict (sym : ∀ x y, Q x y → Q y x)
    (read : ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :
    ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x ee _
  obtain ⟨T,t|zero,all⟩ := read e x ee
  · refine .inr ⟨T,t,?_⟩
    intro S s
    obtain ⟨a,ea,hit⟩ := overlap_hit sym ee (views_product sym t (views_product sym s t))
    exact ⟨a,ea,(all S s a ea).mpr hit,hit⟩
  left
  intro a ea xa
  obtain ⟨_,_,j,_,ja⟩ := (all Q (views_self Q) a ea).mp xa
  exact zero j a ja

theorem overlap_forward (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :=
  ⟨given.1,given.2.1,overlap_expand given.2.1 given.2.2⟩

theorem overlap_reverse (prior : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :=
  ⟨prior.1,prior.2.1,overlap_restrict (bare_symmetric prior.2.1) prior.2.2⟩

theorem overlap_same_tables :
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) ↔
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :=
  ⟨overlap_forward,overlap_reverse⟩

#print axioms overlap_unit_test
#print axioms overlap_axis_test
#print axioms overlap_expand
#print axioms overlap_restrict
#print axioms overlap_forward
#print axioms overlap_reverse
#print axioms overlap_same_tables
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
