import RHAffineReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

omit ret in
/-- Transposition acts on the very same comparison family. -/
theorem polar_adj (r : SameViews Q R) : SameViews Q (fun a b => R b a) := by
  have sym := bare_symmetric bare
  exact views_reverse (views_congr (views_reverse (views_transpose r))
    (fun a b => ⟨sym b a,sym a b⟩))

omit ret in
theorem polar_quiet (zero : Origin Q x) (r : SameViews Q R) : ¬ R x y := by
  obtain ⟨t,ty⟩ := (views_paired (bare_symmetric bare) r).2.1.2.1 y
  exact fun h => zero t ((ty x).mpr h)

/-- The indicated row of every comparison reads precisely one direction. -/
theorem polar_read (ee : Q e i) (x y : X) :
    (∀ R, SameViews Q R → (R e x ↔ R e y)) ↔ Contact.Agree Q e x y := by
  have sym := bare_symmetric bare
  constructor
  · intro same
    have read {a b : X} (h : ∀ R, SameViews Q R → (R e a ↔ R e b))
        (t : X) (et : Contact.A Q e t) (at' : Q a t) : Q b t := by
      obtain ⟨R,r,name,_⟩ := pencil_transport bare ret ee et ⟨a,sym _ _ at'⟩
      exact sym _ _ ((name b).mp ((h R r).mp ((name a).mpr (sym _ _ at'))))
    exact fun t et => ⟨read same t et,read (fun R r => (same R r).symm) t et⟩
  intro equal R r
  have p := views_paired sym r
  obtain ⟨t,name⟩ := p.1.1 e
  have et := (p.1.2.2 name e).mp (.inl am_refl)
  exact ⟨fun h => (name y).mpr (sym _ _ ((equal t et).mp (sym _ _ ((name x).mp h)))),
         fun h => (name x).mpr (sym _ _ ((equal t et).mpr (sym _ _ ((name y).mp h))))⟩

/-- A row is detectable on the diagonal exactly when it has a contact. -/
theorem polar_diagonal_hit (x : X) :
    (∃ R, SameViews Q R ∧ R x x) ↔ ∃ t, Q x t := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  constructor
  · rintro ⟨R,r,rx⟩
    obtain ⟨t,tx⟩ := (views_paired sym r).2.1.2.1 x
    exact ⟨t,(tx x).mpr rx⟩
  rintro ⟨t,xt⟩
  obtain ⟨g,gg,dir⟩ := pencil_cover bare live xt
  exact (pencil_visible bare ret xt x).mp
    (pencil_move_hit bare live gg ((dir x).mpr (.inl am_refl)) xt ((dir g).mp (.inl am_refl)) gg)

/-- Arbitrary entries have values under double negation. This supplies
    intermediate witnesses only when proving a stable conclusion. -/
theorem polar_possible (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ¬ ¬ ∃ z, value x y z := by
  intro value no
  obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
  apply no
  refine ⟨o,(pencil_level_zero (bare_symmetric bare) zero e x y).mp ?_⟩
  rintro ⟨R,r,rx⟩
  obtain ⟨z,v,_⟩ := pencil_positive_value bare ret ee r rx
  exact no ⟨z,v⟩

variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- In contrast to general entries, diagonal values are obtained
    directly from the status of their input. -/
theorem polar_norm (ee : Q e e) (x : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∃ z, value x x z ∧ (Origin Q z ↔ Origin Q x) := by
  intro value
  have sym := bare_symmetric bare
  rcases total x with blank|present
  · exact ⟨x,(pencil_level_zero sym blank e x x).mp
      (fun ⟨_,r,h⟩ => polar_quiet bare blank r h),Iff.rfl⟩
  obtain ⟨R,r,rx⟩ := (polar_diagonal_hit bare ret x).mpr present
  obtain ⟨z,v,rz,_⟩ := pencil_positive_value bare ret ee r rx
  exact ⟨z,v,fun zero => (polar_quiet bare zero (polar_adj bare r) rz).elim,
    fun zero => (polar_quiet bare zero r rx).elim⟩

theorem polar_stable (hit : ∃ i j, Q i j) (r : SameViews Q R)
    (nn : ¬ ¬ R x y) : R x y := by
  have sym := bare_symmetric bare
  obtain ⟨a,xa⟩ := (views_paired sym r).1.1 x
  exact (xa y).mpr (affine_contact bare (overlap_uniform_of_entry sym ret) hit total
    (fun no => nn (fun h => no ((xa y).mp h))))

#print axioms polar_adj
#print axioms polar_quiet
#print axioms polar_read
#print axioms polar_diagonal_hit
#print axioms polar_possible
#print axioms polar_norm
#print axioms polar_stable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
