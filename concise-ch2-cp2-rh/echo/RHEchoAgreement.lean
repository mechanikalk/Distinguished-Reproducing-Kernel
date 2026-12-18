import RHEchoSeparate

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

/-- Every step preserves the second reading in both directions.
    On the first direction only separation at the unit is needed. -/
theorem echo_agree (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (one : ∀ i j, Q i e → Q j e → Contact.Agree Q f i j → Contact.Row Q i j)
    (xu : LocalStep Q e f x u) (yv : LocalStep Q e f y v) :
    (Contact.Agree Q e x y → Contact.Agree Q e u v) ∧
    (Contact.Agree Q f x y ↔ Contact.Agree Q f u v) := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨d,de,df,l⟩ := xu
  obtain ⟨c,ce,cf,h⟩ := yv
  have cd := one c d ce de ((frame_directional sym).mpr (rb_shift_meet sym cf df))
  exact ⟨fun same => echo_anchor sym p one de df same l (local_rename cd h),
    ⟨fun eq t ft => (l.1 t ft).symm.trans ((eq t ft).trans (h.1 t ft)),
      fun eq t ft => (l.1 t ft).trans ((eq t ft).trans (h.1 t ft).symm)⟩⟩

/-- Input pairs repeating the same two readings have the same
    two output readings, independently of all intermediate names. -/
theorem echo_unique (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (xu : LocalStep Q e f x u) (xv : LocalStep Q e f x v) : Contact.Row Q u v := by
  have sym := (echo_contact.mpr r).1
  have one := fun i j (ie : Q i e) (je : Q j e) =>
    both i j ((frame_directional sym).mpr (rb_shift_meet sym ie je))
  have h := echo_agree r one xu xv
  exact both u v (h.1 (fun _ _ => Iff.rfl)) (h.2.mp (fun _ _ => Iff.rfl))

#print axioms echo_agree
#print axioms echo_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
