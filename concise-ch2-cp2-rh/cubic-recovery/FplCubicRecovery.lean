import FplCubicComparison

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q R : X → X → Prop} {e : X} {S : X → X → X → Prop}

/-- Compatibility is the original input with this mark and exactly this graph. -/
def cr_presents (S : X → X → X → Prop) (e : X) (Q : X → X → Prop) : Prop :=
  cr_datum Q ∧ Q e e ∧ ∀ z b a, S z b a ↔ cr_graph Q e z b a

/-- Three obstructions, all phrased for arbitrary ternary input. -/
def cr_limits (S : X → X → X → Prop) (e : X) : Prop :=
  (¬ ((∀ z, cr_axis S z) ∧ ∃ Q, cr_presents S e Q)) ∧
  (¬ ∃ Q, cr_presents S e Q ∧ ∀ R, cr_presents S e R → ∀ x y, Q x y ↔ R x y) ∧
  (¬ ∃ Q, cr_presents S e Q ∧ ∀ H, cr_symmetry S e H →
    ∀ x y u v, H x u → H y v → (Q x y ↔ Q u v))

/-- No premise about S. If compatible, it misses a parameter and admits two
    incompatible answers at one cell. The witness also moves that cell. -/
theorem cr_obstruction (S : X → X → X → Prop) (e : X) : cr_limits S e := by
  have test : ∀ Q, cr_presents S e Q →
      ∃ R H f, cr_presents S e R ∧ cr_symmetry S e H ∧ Bridge R Q H ∧
        ¬ cr_axis S f ∧ ¬ Q f e ∧ R f e := by
    rintro Q ⟨given,ee,eq⟩
    obtain ⟨sol,_⟩ := (polar_select given).2 e ee
    obtain ⟨R,H,f,datum,loop,agree,sym,d,miss,diff⟩ := cr_compare sol ee
    refine ⟨R,H,f,⟨datum,loop,fun z b a => (eq z b a).trans (agree.2.2 z b a)⟩,
      ⟨sym.1,sym.2.1,sym.2.2.1,?_⟩,d,?_,diff⟩
    · intro z b a u v t hz hb ha
      exact (eq z b a).trans ((sym.2.2.2 hz hb ha).trans (eq u v t).symm)
    rintro ⟨b,a,h⟩
    exact miss ⟨b,a,(eq f b a).mp h⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨total,Q,q⟩
    obtain ⟨_,_,f,_,_,_,miss,_⟩ := test Q q
    exact miss (total f)
  · rintro ⟨Q,q,uniq⟩
    obtain ⟨R,_,f,r,_,_,_,no,yes⟩ := test Q q
    exact no ((uniq R r f e).mpr yes)
  rintro ⟨Q,q,stable⟩
  obtain ⟨_,H,f,_,sym,d,_,no,yes⟩ := test Q q
  obtain ⟨u,fu⟩ := d.left f
  have de := sym.2.2.1
  exact no ((stable H sym f e u e fu de).mpr ((d.edge fu de).mp yes))

/-- Every admissible mark exhibits the ambiguity, even when addition
    and scalar multiplication are retained alongside the cubic. -/
theorem cubic_recovery (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
      cr_readings Q e ∧ cr_ambiguity Q e ∧ cr_limits (cr_graph Q e) e := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  exact ⟨cr_read sol ee,cr_compare sol ee,cr_obstruction _ _⟩

/-- The closed presentation is used solely to realize the general result. -/
theorem cubic_recovery_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X), cr_presents (cr_graph Q e) e Q ∧
      cr_readings Q e ∧ cr_ambiguity Q e ∧ cr_limits (cr_graph Q e) e := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  have d := polar_recover sol ee
  exact ⟨X,Q,e,⟨d,ee,fun _ _ _ => Iff.rfl⟩,(cubic_recovery d).2 e ee⟩

#print axioms cr_presents
#print axioms cr_limits
#print axioms cr_obstruction
#print axioms cubic_recovery
#print axioms cubic_recovery_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
