import RHOverlapSupport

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

/-- A live hit on this direction determines a row of the direction.
    All tests of the original point and that row agree there. -/
theorem overlap_represent (sym : ∀ x y, Q x y → Q y x)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (ea : Contact.A Q e a) (xa : Q x a) :
    ∃ y, Contact.A Q e y ∧ Q y a ∧
      ∀ S, SameViews Q S → ∀ b, Contact.A Q e b → (S x b ↔ S y b) := by
  obtain ⟨_,_,p,u⟩ := overlap_reach axis sym ee ea (sym _ _ xa)
  obtain ⟨y,ey⟩ := p.2.1.1 e
  have ya := sym _ _ ((p.2.2 u ey).mp ee)
  refine ⟨y,(p.2.1.2.2 ey e).mp (.inl am_refl),ya,?_⟩
  intro S s b eb
  have q := views_paired sym s
  obtain ⟨j,jb⟩ := q.2.1.2.1 b
  have ej := (q.2.1.2.2 jb e).mpr eb
  have aj := local_incidence ((p.1.2.2 u j).mp (local_incidence ej))
  have agree := (frame_directional sym).mpr (rb_shift_meet sym xa ya)
  exact (jb x).symm.trans ((agree j aj).trans (jb y))

/-- The column in the positive overlap may vary with the test.
    One table T works for the entire family. -/
theorem overlap_read (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (units : ∀ e f, Q e e → Q f f →
      (∀ a, Contact.A Q e a → ¬ Q f a) ∨ ∃ a, Contact.A Q e a ∧ Q f a) :
    ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a) := by
  have sym := bare_symmetric bare
  intro e x ee
  rcases overlap_support_all bare axis units ee x with quiet|⟨a,ea,xa⟩
  · refine ⟨fun _ _ => False,.inr (fun _ _ h => h),?_⟩
    intro S s b eb
    have q := views_paired sym s
    obtain ⟨j,jb⟩ := q.2.1.2.1 b
    exact ⟨fun xb => (quiet j ((q.2.1.2.2 jb e).mpr eb) ((jb x).mpr xb)).elim,
      fun ⟨_,_,_,_,bad⟩ => bad.elim⟩
  obtain ⟨y,ey,ya,all⟩ := overlap_represent sym (overlap_populated axis) ee ea xa
  obtain ⟨T,t,hit⟩ := (axis e y ee ey).resolve_left (fun z => z a ya)
  exact ⟨T,.inl t,fun S s b eb =>
    (all S s b eb).trans (overlap_full sym ey t hit s b)⟩

theorem overlap_units (sym : ∀ x y, Q x y → Q y x) (read : ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :
    ∀ e f, Q e e → Q f f →
      (∀ a, Contact.A Q e a → ¬ Q f a) ∨ ∃ a, Contact.A Q e a ∧ Q f a := by
  intro e f ee _
  obtain ⟨T,t|zero,all⟩ := read e f ee
  · obtain ⟨a,ea,hit⟩ := overlap_hit sym ee (views_product sym t (views_product sym (views_self Q) t))
    exact .inr ⟨a,ea,(all Q (views_self Q) a ea).mpr hit⟩
  left
  intro a ea fa
  obtain ⟨_,_,i,_,ia⟩ := (all Q (views_self Q) a ea).mp fa
  exact zero i a ia

/-- The exact directional equality, including its silent case,
    can be replaced by tests confined to axes and unit pairs. -/
theorem overlap_iff (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) :
    ((∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) ∧
    (∀ e f, Q e e → Q f f →
      (∀ a, Contact.A Q e a → ¬ Q f a) ∨ ∃ a, Contact.A Q e a ∧ Q f a)) ↔
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :=
  ⟨fun h => overlap_read bare h.1 h.2,
    fun read => ⟨overlap_back bare read,overlap_units (bare_symmetric bare) read⟩⟩

#print axioms overlap_represent
#print axioms overlap_read
#print axioms overlap_units
#print axioms overlap_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
