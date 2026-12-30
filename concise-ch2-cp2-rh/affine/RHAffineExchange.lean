import RHAffineLift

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
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live



/-- Under reference-free return of entries, every parallelogram
    permits exchange of its two sides under double negation. -/
theorem affine_exchange (hit : ∃ a b, Q a b) (edge : ActiveLink Q a b c d) :
    ¬ ¬ ActiveLink Q a c b d := by
  intro no
  have nac : ¬ Contact.Row Q a c := fun h =>
    affine_diagonals bare live hit h (stable_cancel bare edge h) no
  have nbd : ¬ Contact.Row Q b d := fun h =>
    nac (stable_cancel bare (projection_flip edge) h)
  have ncd : ¬ Contact.Row Q c d := fun h =>
    affine_rename bare live hit ((projection_diagonal bare edge).mpr h) h no
  have nbc : ¬ Contact.Row Q b c := by
    intro bc
    apply affine_rename bare live hit (a:=a) am_refl (am_rev bc)
    intro acab
    apply affine_rename bare live hit (b:=d) (am_rev bc) am_refl
    intro cdbd
    exact no (active_join acab (active_join edge cdbd))
  have nad : ¬ Contact.Row Q a d := by
    intro ad
    apply affine_rename bare live hit (b:=c) ad am_refl
    intro acdc
    apply affine_rename bare live hit (a:=b) am_refl ad
    intro babd
    exact no (active_join acdc (active_join (active_rev (projection_flip edge)) babd))
  apply affine_line bare live hit a b
  rintro ⟨k,kk,ab⟩
  apply pencil_weak bare live kk edge ab
  intro cd
  apply affine_line bare live hit a c
  rintro ⟨j,jj,ac⟩
  have other : ¬ Contact.Agree Q k a c :=
    fun same => affine_collinear bare live kk ab same (affine_chain same cd)
      nac nad nbc nbd ncd edge no
  exact affine_swap bare live kk jj (affine_flip (affine_gap bare live jj kk ac other)) ab ac edge no

/-- If both target pairs end at rows with contacts, exchange is exact. -/
theorem affine_exchange_live (ct : Q c t) (di : Q d i) (edge : ActiveLink Q a b c d) :
    ActiveLink Q a c b d :=
  stable_link bare ct di (affine_exchange bare live ⟨c,t,ct⟩ edge)

omit live in
/-- Finish a link into a blank by constructing the difference
    and identifying its entire output row. -/
theorem affine_end (zero : Origin Q o) (bt : Q b t) (nn : ¬ ¬ ActiveLink Q a b c o) :
    ActiveLink Q a b c o := by
  obtain ⟨d,l⟩ := projection_difference bare zero bt a
  have dc : Contact.Row Q d c := stable_row bare (fun no => nn (fun h =>
    no (projection_unique bare l h)))
  exact active_join l (projection_rename (active_rev l)
    (fun h => zero t ((h t).mpr bt)) dc am_refl)

/-- Subtracting x from z gives y if and only if subtracting y
    gives x, when the two subtrahends have contacts. -/
theorem affine_subtract (zero : Origin Q o) (xt : Q x t) (yi : Q y i) :
    ActiveLink Q z x y o ↔ ActiveLink Q z y x o :=
  ⟨fun h => affine_end bare zero yi (affine_exchange bare live ⟨x,t,xt⟩ h),
   fun h => affine_end bare zero xt (affine_exchange bare live ⟨x,t,xt⟩ h)⟩

/-- Two differences using the same subtrahend preserve the
    entire displacement, even at points of undecided support. -/
theorem affine_shift (kt : Q k t)
    (left : ActiveLink Q x k a o) (right : ActiveLink Q y k b o) :
    ¬ ¬ ActiveLink Q x y a b := by
  intro no
  have hit : ∃ a b, Q a b := ⟨k,t,kt⟩
  apply affine_exchange bare live hit left
  intro xa
  apply affine_exchange bare live hit right
  intro yb
  exact affine_exchange bare live hit (active_join xa (active_rev yb)) no

#print axioms affine_exchange
#print axioms affine_exchange_live
#print axioms affine_end
#print axioms affine_subtract
#print axioms affine_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
