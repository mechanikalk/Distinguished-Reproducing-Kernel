import RHPencilFamily
import RHPencilInterpolate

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

/-- A live row on the axis is detected in a view at the reference. -/
theorem pencil_scalar_hit (ee : Q e e) (ez : Contact.A Q e z) (zt : Q z t) :
    ∃ S, SameViews Q S ∧ S e z := by
  have live := overlap_uniform_of_entry (bare_symmetric bare) ret
  exact (pencil_visible bare ret ee z).mp (pencil_move_hit bare live ee ez zt (.inl am_refl) ee)

/-- Scalars with the same readings in all admissible tables have
    the same complete row. A single positive entry supplies a test. -/
theorem pencil_scalar_eq (ee : Q e e) (ez : Contact.A Q e z) (ew : Contact.A Q e w)
    (same : ∀ S, SameViews Q S → (S e z ↔ S e w)) : Contact.Row Q z w := by
  have sym := bare_symmetric bare
  have see {S} (s : SameViews Q S) (sz : S e z) (sw : S e w) : Contact.Row Q z w := by
    obtain ⟨i,ei⟩ := (views_paired sym s).1.1 e
    have zi := sym _ _ ((ei z).mp sz)
    obtain ⟨_,_,p,h⟩ := overlap_reach (overlap_uniform_of_entry sym ret) sym ee ez zi
    exact ge_touch (frame_direction.mp (local_incidence ((p.1.2.2 h w).mp (local_incidence ew))))
      zi (sym _ _ ((ei w).mp sw))
  intro a
  constructor
  · intro za
    obtain ⟨S,s,sz⟩ := pencil_scalar_hit bare ret ee ez za
    exact (see s sz ((same S s).mp sz) a).mp za
  intro wa
  obtain ⟨S,s,sw⟩ := pencil_scalar_hit bare ret ee ew wa
  exact (see s ((same S s).mpr sw) sw a).mpr wa

/-- At any positive cell of any admissible table, the corresponding
    scalar already exists and is unique up to equality of rows. -/
theorem pencil_positive_value (ee : Q e e) (r : SameViews Q R) (yx : R y x) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∃ z, value x y z ∧ R e z ∧ ∀ w, value x y w → Contact.Row Q z w := by
  intro value
  obtain ⟨z,ez,rz⟩ := overlap_hit (bare_symmetric bare) ee r
  have v : value x y z := ⟨ez,fun _ s =>
    ⟨fun sy => (pencil_cell_unique bare ret r s yx sy e z).mp rz,
     fun sz => (pencil_cell_unique bare ret r s rz sz y x).mp yx⟩⟩
  exact ⟨z,v,rz,fun _ w => pencil_scalar_eq bare ret ee ez w.1
    (fun S s => (v.2 S s).symm.trans (w.2 S s))⟩

/-- The original table is recovered exactly as the level one of
    the scalar graph, without a decision on any other cell. -/
theorem pencil_level_one (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    Q y x ↔ value x y e := by
  intro value
  refine ⟨fun yx => ⟨.inl am_refl,?_⟩,fun h => (h.2 Q (views_self Q)).mpr ee⟩
  intro R r
  exact ⟨fun h => (pencil_cell_unique bare ret (views_self Q) r yx h e e).mp ee,
    fun h => (pencil_cell_unique bare ret (views_self Q) r ee h y x).mp yx⟩

omit bare ret in
/-- The blank reading is characterized by absence from all tables. -/
theorem pencil_level_zero (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (e x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    (¬ ∃ R, SameViews Q R ∧ R y x) ↔ value x y o := by
  intro value
  have no {R} (r : SameViews Q R) : ¬ R e o := by
    obtain ⟨i,ei⟩ := views_row (views_reverse r) e
    exact fun h => zero i (sym _ _ ((ei o).mp h))
  exact ⟨fun h => ⟨.inr (fun ⟨a,_,oa⟩ => zero a oa),
    fun R r => ⟨fun rx => (h ⟨R,r,rx⟩).elim,fun ro => (no r ro).elim⟩⟩,
    fun h ⟨R,r,rx⟩ => no r ((h.2 R r).mp rx)⟩

/-- A value, when represented, has a unique row.
    The case split is needed exactly for representation by either a
    blank or a scalar with a positive row. -/
theorem pencil_value_iff (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ((∃ R, SameViews Q R ∧ R y x) ∨ ¬ ∃ R, SameViews Q R ∧ R y x) ↔
      ∃ z, value x y z ∧ (Origin Q z ∨ ∃ t, Q z t) := by
  intro value
  have sym := bare_symmetric bare
  constructor
  · rintro (⟨R,r,yx⟩|absent)
    · obtain ⟨z,h,rz,_⟩ := pencil_positive_value bare ret ee r yx
      obtain ⟨i,ei⟩ := views_row (views_reverse r) e
      exact ⟨z,h,.inr ⟨i,sym _ _ ((ei z).mp rz)⟩⟩
    obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
    exact ⟨o,(pencil_level_zero sym zero e x y).mp absent,.inl zero⟩
  rintro ⟨z,v,zero|⟨t,zt⟩⟩
  · exact .inr ((pencil_level_zero sym zero e x y).mpr v)
  obtain ⟨S,s,sz⟩ := pencil_scalar_hit bare ret ee v.1 zt
  exact .inl ⟨S,s,(v.2 S s).mpr sz⟩

theorem pencil_value_unique (ee : Q e e) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∀ x y z w, value x y z → value x y w → Contact.Row Q z w := by
  intro value x y z w v h
  exact pencil_scalar_eq bare ret ee v.1 h.1 (fun R r => (v.2 R r).symm.trans (h.2 R r))

#print axioms pencil_scalar_hit
#print axioms pencil_scalar_eq
#print axioms pencil_positive_value
#print axioms pencil_level_one
#print axioms pencil_level_zero
#print axioms pencil_value_iff
#print axioms pencil_value_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
