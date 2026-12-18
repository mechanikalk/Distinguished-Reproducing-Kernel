import RHSilenceZero

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- At the first unit, equality of the second readings propagates
    to every direction meeting that unit. -/
theorem silence_column (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fs : Q f s)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (unique : ∀ a u v, CrossReading Q e f d e a u → CrossReading Q e f d e a v → Contact.Row Q u v)
    (xe : Q x e) (ye : Q y e) (xy : Contact.Agree Q f x y) (ke : Q k e) :
    Contact.Agree Q k x y := by
  obtain ⟨t,ft,xt⟩ := echo_self sym norm zero fs (probe f x)
  obtain ⟨a,ea,ta⟩ := echo_project sym norm zero ke (probe k t)
  obtain ⟨u,eu,xu⟩ := echo_project sym norm zero ke (probe k x)
  obtain ⟨v,ev,yv⟩ := echo_project sym norm zero ke (probe k y)
  have first : CrossReading Q e f k e a u :=
    ⟨.inl am_refl,ea,eu,t,x,ft,ta,(frame_directional sym).mpr (rb_shift_meet sym xe ee),xt,xu⟩
  have second : CrossReading Q e f k e a v :=
    ⟨.inl am_refl,ea,ev,t,y,ft,ta,(frame_directional sym).mpr (rb_shift_meet sym ye ee),
      fun i fi => (xy i fi).symm.trans (xt i fi),yv⟩
  have uv := unique a u v (unit k a u ke first) (unit k a v ke second)
  exact fun i ki => (xu i ki).trans ((uv i).trans (yv i ki).symm)

/-- Every test lies either in the second direction or in a
    direction with a representative contacting e. -/
theorem silence_cover (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) (x : X) :
    Contact.A Q f x ∨ ∃ k, Q k e ∧ Contact.A Q k x := by
  rcases probe e x with ⟨t,et,xt⟩|miss
  · obtain ⟨_,_,pair,h⟩ := echo_move sym norm ee et (sym _ _ xt)
    obtain ⟨k,kx⟩ := pair.2.1.2.1 x
    exact .inr ⟨k,sym _ _ ((pair.2.2 h kx).mpr (sym _ _ xt)),
      frame_direction.mpr (pair.2.1.aligned kx)⟩
  exact .inl ((orth x).mpr miss)

/-- A single contact with e reduces separation to one reading.
    This argument uses no displacement or turn. -/
theorem silence_unit (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fs : Q f s)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (unique : ∀ a u v, CrossReading Q e f d e a u → CrossReading Q e f d e a v → Contact.Row Q u v)
    (xe : Q x e) (ye : Q y e) (xy : Contact.Agree Q f x y) : Contact.Row Q x y := by
  intro t
  rcases silence_cover sym norm ee probe orth t with ft|⟨k,ke,kt⟩
  · exact xy t ft
  exact silence_column sym norm zero ee fs probe unit unique xe ye xy ke t kt

#print axioms silence_column
#print axioms silence_cover
#print axioms silence_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
