import RHPolarSelection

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


/-- Two units which meet at one of them must have the same row.
    Otherwise agreement at those two directions separates them. -/
theorem support_unit_meet (ee : Q e e) (gg : Q g g) (ge : Q g e) :
    Contact.Row Q e g := by
  have eg := bare_symmetric bare g e ge
  apply stable_row bare
  intro no
  have diff : ¬ Contact.A Q e g := fun eg' =>
    no (ge_touch (frame_direction.mp eg') ee ge)
  exact no (affine_separate bare live ee gg diff
    (bare_meeting_reading bare ee ge) (bare_meeting_reading bare eg gg))

/-- Subtract perpendicular units. The difference can be neither
    blank nor itself a unit, even before contact witnesses are known. -/
theorem support_oblique (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (l : ActiveLink Q e f d o) :
    ¬ Origin Q d ∧ ¬ Q d d := by
  refine ⟨fun h => off e (.inl am_refl) (((projection_zero bare zero l).mp h e).mp ee),?_⟩
  intro dd
  have quiet : Contact.Agree Q e f o := fun i ei =>
    ⟨fun h => (off i ei h).elim,fun h => (zero i h).elim⟩
  apply (stable_sides bare live e l).mpr (fun no => no quiet)
  intro same
  have ed := support_unit_meet bare live ee dd ((same e (.inl am_refl)).mp ee)
  exact zero f ((stable_cancel bare l ed f).mp ff)

omit live in
/-- The diagonal of a transported unit is read by one product,
    independently of which unit was used. -/
theorem support_diagonal (r : SameViews Q R) (eu : ∀ t, R e t ↔ Q u t) :
    ReadThrough Q R (fun a b => R b a) e e ↔ Q u u :=
  (polar_column (S:=R) bare r eu e).trans (eu u)


omit live in
/-- If a comparison takes one unit to a nonunit, it does so for
    every unit. Otherwise its product with its transpose is the
    identity by agreement at one cell. -/
theorem support_transfer (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (di : Q d i) (small : ¬ Q d d) :
    ∃ a t, Contact.A Q e a ∧ Q a t ∧ ¬ Q a a := by
  have sym := bare_symmetric bare
  obtain ⟨g,_,_,gg,gd,_⟩ := bare_cover bare di
  obtain ⟨R,r,rd,_⟩ := pencil_transport bare ret gg gd ⟨i,di⟩
  have p := views_paired sym r
  obtain ⟨a,ea⟩ := p.1.1 e
  obtain ⟨t,et⟩ := p.2.1.1 e
  refine ⟨a,t,(p.1.2.2 ea e).mp (.inl am_refl),(p.2.2 ea et).mp ee,?_⟩
  intro aa
  have sq := views_product sym r (polar_adj bare r)
  have same := pencil_cell_unique bare ret (views_self Q) sq ee
    ((support_diagonal bare r ea).mpr aa)
  exact small ((support_diagonal bare r rd).mp ((same g g).mp gg))

#print axioms support_unit_meet
#print axioms support_oblique
#print axioms support_diagonal
#print axioms support_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
