import RHSilenceRows
import RHCornerCollapse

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

/-- Compute a diagonal value with an unnormalized second mark.
    Its contact with d suffices. -/
theorem silence_total (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (a b : X) (ea : Contact.A Q e a) (eb : Contact.A Q e b) :
    ∃ c, CrossReading Q e f d a b c := by
  obtain ⟨t,ft,bt⟩ := echo_project sym norm zero df (probe d b)
  have cross : ∃ x, Contact.Agree Q e a x ∧ Contact.Agree Q f t x :=
    echo_cross sym norm zero ee (sym _ _ df) fe (fun k i go => go (probe k i))
      (fun i j off go => go (join i j off)) a t (fun h => h)
  obtain ⟨x,ax,tx⟩ := cross
  obtain ⟨c,ec,xc⟩ := echo_project sym norm zero de (probe d x)
  exact ⟨c,ea,eb,ec,t,x,ft,fun i di => (bt i di).symm,fun i ei => (ax i ei).symm,
    fun i fi => (tx i fi).symm,xc⟩

/-- Reach the first unit from any live first value. -/
theorem silence_right (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (a s : X) (ea : Contact.A Q e a) (as' : Q a s) : ∃ b, CrossReading Q e f d a b e := by
  have off : ¬ Contact.A Q e d := fun h => echo_quiet sym norm ee fe h (.inl am_refl) df
  obtain ⟨x,xa,xe⟩ := corner_join sym norm join ee de off
    (corner_hit sym norm ee ea as') ⟨d,.inl am_refl,sym _ _ de⟩
  obtain ⟨t,ft,xt⟩ := echo_self sym norm zero (sym _ _ df) (probe f x)
  obtain ⟨b,eb,tb⟩ := echo_project sym norm zero de (probe d t)
  exact ⟨b,ea,eb,.inl am_refl,t,x,ft,tb,xa,xt,xe⟩

/-- Use the normalizing test of f, without assuming it is f. -/
theorem silence_left (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (ez : Contact.A Q e z) (zl : Q z l) : ∃ a, CrossReading Q e f d a e z := by
  have off : ¬ Contact.A Q f d := fun h => fe d h (sym _ _ de)
  have fd := sym _ _ df
  obtain ⟨t,ft,dir,_⟩ := normalize_target sym norm fd
  obtain ⟨x,xf,xz⟩ := corner_join sym norm join fd de off
    ⟨t,(dir f).mp (.inl am_refl),ft⟩ (corner_hit sym norm de ez zl)
  obtain ⟨a,ea,xa⟩ := echo_self sym norm zero ee (probe e x)
  exact ⟨a,ea,.inl am_refl,ez,f,x,.inl am_refl,
    (frame_directional sym).mpr (rb_shift_meet sym fd (sym _ _ de)),xa,xf,xz⟩

#print axioms silence_total
#print axioms silence_right
#print axioms silence_left
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
