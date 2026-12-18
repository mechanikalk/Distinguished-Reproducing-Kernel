import RHOverlapEntry
import RHOverlapLocal
import RHOverlapPolar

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

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- Two intermediate tables matching a single initial contact
    each give identical results throughout the observed direction. -/
theorem overlap_unique (ee : Q e e) (r : SameViews Q R) (t : SameViews Q T)
    (eb : Contact.A Q e b) (xb : Q x b) (rb : ReadThrough Q R R e b)
    (ec : Contact.A Q e c) (xc : Q x c) (tc : ReadThrough Q T T e c)
    (s : SameViews Q S) (ea : Contact.A Q e a) :
    ReadThrough Q R (ReadThrough Q S R) e a ↔ ReadThrough Q T (ReadThrough Q S T) e a := by
  have live := overlap_uniform_of_entry (bare_symmetric bare) ret
  exact (overlap_seed bare live ee r xb rb s (.inr ⟨eb,ea⟩)).symm.trans
    (overlap_seed bare live ee t xc tc s (.inr ⟨ec,ea⟩))

/-- At a given point the old single-table witness exists exactly
    when the presence of a directional contact can be resolved. -/
theorem overlap_decision (ee : Q e e) (x : X) :
    (∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) ↔
    (∃ a, Contact.A Q e a ∧ Q x a) ∨ ¬ ∃ a, Contact.A Q e a ∧ Q x a := by
  have sym := bare_symmetric bare
  constructor
  · rintro ⟨T,t|empty,all⟩
    · obtain ⟨a,ea,answer⟩ := overlap_hit sym ee (views_product sym t (views_product sym (views_self Q) t))
      exact .inl ⟨a,ea,(all Q (views_self Q) a ea).mpr answer⟩
    refine .inr ?_
    rintro ⟨a,ea,xa⟩
    obtain ⟨_,_,i,_,ia⟩ := (all Q (views_self Q) a ea).mp xa
    exact empty i a ia
  rintro (⟨a,ea,xa⟩|silent)
  · obtain ⟨T,b,t,eb,xb,hit,_⟩ := (overlap_propagate bare ret ee (views_self Q) ea).mp xa
    have live := overlap_uniform_of_entry sym ret
    exact ⟨T,.inl t,fun _ s _ ed => overlap_seed bare live ee t xb hit s (.inr ⟨eb,ed⟩)⟩
  refine ⟨fun _ _ => False,.inr (fun _ _ h => h),?_⟩
  intro S s b eb
  have q := views_paired sym s
  obtain ⟨j,jb⟩ := q.2.1.2.1 b
  exact ⟨fun xb => (silent ⟨j,(q.2.1.2.2 jb e).mpr eb,(jb x).mpr xb⟩).elim,
    fun ⟨_,_,_,_,bad⟩ => bad.elim⟩

/-- This is pointwise double negation only. Moving the two
    negations across the universal quantifiers would need a proof. -/
theorem overlap_not_impossible (ee : Q e e) (x : X) :
    ¬ ¬ ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a) := by
  intro no
  have n := fun decision => no ((overlap_decision bare ret ee x).mpr decision)
  exact n (.inr (fun hit => n (.inl hit)))

/-- The exact remaining informational requirement only concerns
    comparisons on an axis and comparisons between units. -/
theorem overlap_upgrade (resolve : ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∃ a, Contact.A Q e a ∧ Q x a) ∨ ¬ ∃ a, Contact.A Q e a ∧ Q x a) :
    ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  have sym := bare_symmetric bare
  intro e x ee eligible
  obtain ⟨T,t|zero,all⟩ := (overlap_decision bare ret ee x).mpr (resolve e x ee eligible)
  · refine .inr ⟨T,t,?_⟩
    intro S s
    obtain ⟨a,ea,answer⟩ := overlap_hit sym ee (views_product sym t (views_product sym s t))
    exact ⟨a,ea,(all S s a ea).mpr answer,answer⟩
  left
  intro a ea xa
  obtain ⟨_,_,j,_,ja⟩ := (all Q (views_self Q) a ea).mp xa
  exact zero j a ja

omit ret in
/-- No selection or solution is used on either side. -/
theorem overlap_boundary :
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) ↔
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∃ a, Contact.A Q e a ∧ Q x a) ∨ ¬ ∃ a, Contact.A Q e a ∧ Q x a) := by
  constructor
  · intro read
    have point := overlap_entry bare (overlap_populated (overlap_back bare read))
    exact ⟨point,fun e x ee _ => (overlap_decision bare point ee x).mp (read e x ee)⟩
  rintro ⟨h,d⟩
  exact overlap_expand bare (overlap_upgrade bare h d)

#print axioms overlap_unique
#print axioms overlap_decision
#print axioms overlap_not_impossible
#print axioms overlap_upgrade
#print axioms overlap_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
