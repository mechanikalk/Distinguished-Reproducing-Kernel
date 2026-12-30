import RHDiagTransfer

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

/-- On the diagonal d use every input. At any other test through
    the unit, only inputs on the second axis are needed. -/
theorem diag_agreement (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (test : ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have total := echo_step r zero ee ff fe probe join
  have axis := fun k x a u v (ke : Q k e) (fx : Contact.A Q f x) =>
    test k x a u v ke (.inr fx)
  have one := fun i j (ie : Q i e) (je : Q j e) =>
    both i j ((frame_directional sym).mpr (rb_shift_meet sym ie je))
  intro k x a u v ke ea same xu av
  obtain ⟨b,fb,xb⟩ := echo_self sym p zero ff (probe f x)
  obtain ⟨z,ez,bz⟩ := echo_project sym p zero ke (probe k b)
  obtain ⟨c,fc,zc⟩ := echo_project sym p zero df (probe d z)
  have cz : Contact.Agree Q d c z := fun t dt => (zc t dt).symm
  have cross : ∃ y, Contact.Agree Q e x y ∧ Contact.Agree Q f c y :=
    echo_cross sym p zero ee ff fe (fun k i go => go (probe k i))
      (fun i j off go => go (join i j off)) x c (fun h => h)
  obtain ⟨y,xy,cy⟩ := cross
  have yc : Contact.Agree Q f y c := fun t ft => (cy t ft).symm
  have ya := (diag_transfer r zero ee fe probe both total axis ke de fb fc ez ea
    xy xb yc bz cz).mp same
  obtain ⟨w,yw⟩ := total y
  have wv := test d y a w v de (.inl rfl) ea ya yw av
  have uw := (echo_agree r one xu yw).1 xy
  have ub : Contact.Agree Q f u b := fun t ft =>
    (xu.elim fun _ h => (h.2.2.1 t ft).symm.trans (xb t ft))
  have wc : Contact.Agree Q f w c := fun t ft =>
    (yw.elim fun _ h => (h.2.2.1 t ft).symm.trans (yc t ft))
  exact (diag_transfer r zero ee fe probe both total axis ke de fb fc ez
    (diag_axis r ee fe both ea av) uw ub wc bz cz).mpr wv

#print axioms diag_agreement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
