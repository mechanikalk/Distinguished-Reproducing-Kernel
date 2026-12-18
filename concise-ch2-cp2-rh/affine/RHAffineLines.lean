import RHAffineCut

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



/-- Every pair has a direction of agreement under double negation.
    With a contact at either end this direction exists outright. -/
theorem affine_line (hit : ∃ a b, Q a b) (x y : X) :
    ¬ ¬ ∃ k, Q k k ∧ Contact.Agree Q k x y := by
  intro no
  have left : Origin Q x := by
    intro t xt
    obtain ⟨k,kk,yx⟩ := pencil_common bare live y x t xt
    exact no ⟨k,kk,affine_sym yx⟩
  have right : Origin Q y := by
    intro t yt
    exact no (pencil_common bare live x y t yt)
  obtain ⟨e,_,ee,_⟩ := bare_unit bare hit
  exact no ⟨e,ee,fun t _ => ⟨fun xt => (left t xt).elim,fun yt => (right t yt).elim⟩⟩

theorem affine_other (kk : Q k k) : ∃ j, Q j j ∧ ¬ Contact.A Q k j := by
  obtain ⟨j,jj,off,_⟩ := overlap_perpendicular bare live kk
  exact ⟨j,jj,fun kj => off j kj jj⟩

/-- Separate the names of two rows from the displacement they name. -/
theorem affine_rename (hit : ∃ a b, Q a b) (ac : Contact.Row Q a c) (bd : Contact.Row Q b d) :
    ¬ ¬ ActiveLink Q a b c d := by
  intro no
  apply affine_line bare live hit a b
  rintro ⟨k,kk,ab⟩
  obtain ⟨_,jj,gap⟩ := affine_other bare live kk
  exact affine_box bare live kk jj gap ab
    (fun i ki => (ac i).symm.trans ((ab i ki).trans (bd i)))
    (fun i _ => ac i) (fun i _ => bd i) no

theorem affine_diagonals (hit : ∃ a b, Q a b) (ab : Contact.Row Q a b) (cd : Contact.Row Q c d) :
    ¬ ¬ ActiveLink Q a b c d := by
  intro no
  apply affine_line bare live hit a c
  rintro ⟨k,kk,ac⟩
  obtain ⟨_,jj,gap⟩ := affine_other bare live kk
  exact affine_box bare live jj kk (affine_flip gap)
    (fun i _ => ab i) (fun i _ => cd i) ac
    (fun i ki => (ab i).symm.trans ((ac i ki).trans (cd i))) no

omit live in
/-- Either the unit or a blank is outside the prescribed line. -/
theorem affine_outside (kk : Q k k) (x : X) :
    ¬ ¬ ∃ z, ¬ Contact.Agree Q k x z := by
  intro no
  obtain ⟨o,_,_,zero,_⟩ := (bare k k k).mp kk
  exact no ⟨k,fun xk => no ⟨o,fun xo =>
    zero k ((xo k (.inl am_refl)).mp ((xk k (.inl am_refl)).mpr kk))⟩⟩

/-- Joining a point outside a line to two distinct points on it
    produces two distinct directions. -/
theorem affine_fan (kk : Q k k) (ii : Q i i) (jj : Q j j)
    (xy : Contact.Agree Q k x y) (out : ¬ Contact.Agree Q k x z)
    (xz : Contact.Agree Q i x z) (yz : Contact.Agree Q j y z) (ne : ¬ Contact.Row Q x y) :
    ¬ Contact.A Q i j := by
  apply affine_gap bare live ii jj xz
  intro same
  have jk := affine_gap bare live jj kk same out
  exact ne (affine_separate bare live jj kk jk (affine_chain same (affine_sym yz)) xy)

#print axioms affine_line
#print axioms affine_other
#print axioms affine_rename
#print axioms affine_diagonals
#print axioms affine_outside
#print axioms affine_fan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
