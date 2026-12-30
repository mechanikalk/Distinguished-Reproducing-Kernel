import ChangeTransport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q R : X → X → Prop} {e E : X} {S : X → X → X → Prop}

/-- The relation between scalar rows may be chosen after the blank names
    have been specified. The criterion is independent of those names. -/
def cc_match (Q : X → X → Prop) (e : X) (R : X → X → Prop) (E : X) : Prop :=
  ∀ o O, Origin Q o → Origin R O → ∃ T, cc_scalar Q e o R E O T

/-- An equivalence of presentations is exactly an equivalence of the
    derived scalar operations including the adjoint. -/
theorem cc_criterion (q : cr_presents S e Q) (r : cr_presents S E R) :
    cc_change S Q e R E ↔ cc_match Q e R E := by
  obtain ⟨s,_⟩ := (polar_select q.1).2 e q.2.1
  obtain ⟨t,_⟩ := (polar_select r.1).2 E r.2.1
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨O,_,_,_,_,v,_⟩ := au_criterion.mp (rax_solution_iff.mp t)
  constructor
  · rintro ⟨_,d,de,_⟩ a A za zA
    obtain ⟨_,g,ge,gz⟩ := cc_blanks d de za zA v.1
    have axis : Contact.A Q e a := by
      apply Or.inr
      rintro ⟨x,_,h⟩
      exact za x h
    exact cc_restrict g ge gz (frame_direction.mp axis)
  intro same
  obtain ⟨_,h⟩ := same o O (ra_origin w) (ra_origin v)
  obtain ⟨H,d,_⟩ := cc_plane w v q.2.1 r.2.1 h
  exact (cc_unmarked q r).mp ⟨H,d⟩

/-- Uniqueness up to an internal change of coordinates is a statement
    about the whole fibre of a graph. No mark is an input to this definition. -/
def cc_unique (S : X → X → X → Prop) : Prop :=
  ∀ Q e R E, cr_presents S e Q → cr_presents S E R → cc_change S Q e R E

theorem cc_exact (S : X → X → X → Prop) :
    cc_unique S ↔ ∀ Q e R E, cr_presents S e Q → cr_presents S E R → cc_match Q e R E :=
  ⟨fun all Q e R E q r => (cc_criterion q r).mp (all Q e R E q r),
   fun all Q e R E q r => (cc_criterion q r).mpr (all Q e R E q r)⟩

/-- This obstruction excludes even correspondences with no restriction on
    the marks. A common cubic cannot remove a discrepancy in boundedness. -/
theorem cc_obstruction (q : cr_presents S e Q) (r : cr_presents S E R)
    (small : cc_bounded Q e) (large : ¬ cc_bounded R E) :
    (¬ ∃ H, Bridge Q R H) ∧ ¬ cc_match Q e R E ∧ ¬ cc_unique S := by
  have fail : ¬ cc_change S Q e R E := by
    rintro ⟨_,d,de,_⟩
    exact large ((cc_bound_iff d de).mp small)
  exact ⟨fun h => fail ((cc_unmarked q r).mp h),
    fun h => fail ((cc_criterion q r).mpr h),fun h => fail (h Q e R E q r)⟩

/-- The concrete consequence for the graph of a valid marked presentation.
    It includes the old shear as a positive example, separate from the
    criterion and the obstruction concerning every candidate. -/
def cc_result (Q : X → X → Prop) (e : X) : Prop :=
  let S := cr_graph Q e
  (∀ z r, S z e r → ∀ b a, S z b a ↔ cr_mul Q e r b a) ∧
  (∃ R f, cr_presents S e R ∧ ¬ Q f e ∧ R f e ∧ cc_change S Q e R e ∧ cc_match Q e R e) ∧
  (cc_unique S ↔ ∀ P p R E, cr_presents S p P → cr_presents S E R → cc_match P p R E) ∧
  ∀ R E, cr_presents S E R →
    ((∃ H, Bridge Q R H) ↔ cc_change S Q e R E) ∧
    (cc_change S Q e R E ↔ cc_match Q e R E) ∧
    (cc_change S Q e R E → (cc_bounded Q e ↔ cc_bounded R E)) ∧
    (cc_bounded Q e → ¬ cc_bounded R E →
      (¬ ∃ H, Bridge Q R H) ∧ ¬ cc_match Q e R E ∧ ¬ cc_unique S)

theorem cubic_change (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → cc_result Q e := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  have q : cr_presents (cr_graph Q e) e Q := ⟨given,ee,fun _ _ _ => Iff.rfl⟩
  refine ⟨fun _ _ hit => cc_read_mul sol ee hit,?_,cc_exact _,?_⟩
  · obtain ⟨R,H,f,datum,rr,agree,_,d,_,no,yes⟩ := cr_compare sol ee
    have r : cr_presents (cr_graph Q e) e R := ⟨datum,rr,agree.2.2⟩
    have change := (cc_unmarked q r).mp ⟨_,d.flip⟩
    exact ⟨R,f,r,no,yes,change,(cc_criterion q r).mp change⟩
  intro R E r
  refine ⟨cc_unmarked q r,cc_criterion q r,?_,cc_obstruction q r⟩
  rintro ⟨_,d,de,_⟩
  exact cc_bound_iff d de

theorem cubic_change_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X), cr_presents (cr_graph Q e) e Q ∧ cc_result Q e := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  have d := polar_recover sol ee
  exact ⟨X,Q,e,⟨d,ee,fun _ _ _ => Iff.rfl⟩,(cubic_change d).2 e ee⟩

#print axioms cc_match
#print axioms cc_criterion
#print axioms cc_unique
#print axioms cc_exact
#print axioms cc_obstruction
#print axioms cc_result
#print axioms cubic_change
#print axioms cubic_change_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
