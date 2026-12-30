import RHDiagLaws
import RHDiagSlide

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

/-- The operation read from intersections is addition by translation.
    Both directions precede the selection theorem and need no turn. -/
theorem diag_sum (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (de : Q d e) (df : Q d f)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (ec : Contact.A Q e c) :
    CrossReading Q e f d a b c ↔ AxisSum Q f o a b c := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have run := echo_run sym norm ee fe
  have oe := step_unit ee zero sym slide.toParallel.total ((spin_quiet sym).mpr fe)
  have realize {v} (h : CrossReading Q e f d a b v) : AxisSum Q f o a b v := by
    obtain ⟨_,_,ev,t,x,ft,tb,xa,xt,xv⟩ := h
    obtain ⟨u,T,m,oa,bu⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp ea) b
    obtain ⟨y,ty⟩ := m.toParallel.total t
    have to' : Contact.Agree Q e t o := fun i ei =>
      ⟨fun h => (echo_quiet sym norm ee fe ei ft (sym _ _ h)).elim,fun h => (zero i h).elim⟩
    have ya := (frame_directional sym).mpr
      ((m.toParallel.compare (fun z => z e ee) ty oa).mp ((frame_directional sym).mp to'))
    have xy := lift_two_axes eq x y (fun i ei => (xa i ei).trans (ya i ei).symm)
      (fun i fi => (xt i fi).trans ((frame_directional sym).mpr (m.along ty) i fi))
    have yu := (frame_directional sym).mpr
      ((m.toParallel.compare (fun z => z e de) ty bu).mp ((frame_directional sym).mp tb))
    have eu := (spin_axis sym ee run eq ((spin_quiet sym).mpr fe)).mp
      (fun i fi hit => echo_quiet sym norm ee fe eb (frame_direction.mpr (rw_align fi))
        ((m.along bu i fi).mpr hit))
    have uv := echo_separate sym norm (sym _ _ de) eu ev
      (fun i di => (yu i di).symm.trans ((xy i).symm.trans (xv i di)))
    exact axis_sum_move sym ⟨T,m,oa,bu⟩ am_refl am_refl uv
  refine ⟨realize,?_⟩
  intro sum
  obtain ⟨v,h⟩ := diag_total r zero ee ff fe probe join de df ea eb
  have vc := diag_single r zero ee fe eq (realize h) sum
  obtain ⟨_,_,_,t,x,ft,tb,xa,xt,xv⟩ := h
  exact ⟨ea,eb,ec,t,x,ft,tb,xa,xt,fun i di => (xv i di).trans (vc i)⟩

#print axioms diag_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
