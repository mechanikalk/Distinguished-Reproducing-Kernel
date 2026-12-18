import RHDiagReading
import RHDiagPencil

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

/-- The unit step adds one to the first argument of a comparison
    at any s contacting e. The shared direction d transfers the
    argument to the other slot without assuming conjugate additivity. -/
theorem diag_left (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (de : Q d e) (df : Q d f)
    (whole : WholeReading Q e) (se : Q s e)
    (xy : LocalStep Q e f x y) (wz : LocalStep Q e f w z)
    (m : RawRead Q e x s w) : Contact.Match Q y s e z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have run := echo_run sym norm ee fe
  have h := (spin_quiet sym).mpr fe
  have reach := diag_reach sym norm ff
  obtain ⟨a,ea,xa⟩ := echo_project sym norm zero se (probe s x)
  obtain ⟨b,fb,ab⟩ := echo_project sym norm zero df (probe d a)
  obtain ⟨i,ai⟩ := (lift_equality.mp eq).1 a
  obtain ⟨k,bk⟩ := (lift_equality.mp eq).1 b
  have ei := diag_axis r ee fe (lift_two_axes eq) ea ai
  have ez := diag_axis r ee fe (lift_two_axes eq) m.1 wz
  obtain ⟨ke,keep⟩ := spin_step_axis sym ee run h eq reach fb bk
  have fd := diag_unit r zero ee fe de df (.inl (fun _ => Iff.rfl)) de
    ((frame_directional sym).mpr (rb_shift_meet sym df ff))
  have same {u v l : X} (el : Contact.A Q e l)
      (su : Contact.Agree Q s u l) (dv : Contact.Agree Q d l v) :
      Contact.Match Q u s v d :=
    raw_transpose sym (raw_chain ((diag_read sym norm ee whole se el).mpr su)
      (raw_flip ((diag_read sym norm ee whole de el).mpr (fun t dt => (dv t dt).symm))))
  have bd : Contact.Match Q b d k f := by
    have df' := (frame_directional sym).mpr (rb_shift_meet sym df ff)
    have bf := (spin_agree sym reach).mpr keep
    refine raw_chain ?_ (raw_transpose sym bf)
    intro A B pair u v bu bv
    have fu := (pair.1.2.2 bu f).mp fb
    exact (show Q u d ↔ Q u f from ⟨fun t => sym _ _ ((df' u fu).mp (sym _ _ t)),
      fun t => sym _ _ ((df' u fu).mpr (sym _ _ t))⟩).trans
      (sc_row (repeat_paired.mp pair) bu bv f)
  have kf := raw_chain (raw_flip (raw_chain (same ea xa ab) bd)) m.2.1
  have read := (diag_read sym norm ee whole ke m.1).mp kf
  have up := (lift_equality.mp eq).2
  have kd := (diag_read sym norm ee whole ke ez).mpr ((up k f w d z fd wz).mp read)
  exact raw_chain (same ei ((up s x a y i xy ai).mp xa) ((up d a b i k ai bk).mp ab)) kd

#print axioms diag_left
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
