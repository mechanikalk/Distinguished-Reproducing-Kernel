import RHDiagReverse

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

/-- At the contact column of e, agreement at d alone separates.
    Pull both inputs back to the second axis. -/
theorem diag_column (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (de : Q d e) (df : Q d f)
    (ce : Q c e) (we : Q w e) (same : Contact.Agree Q d c w) : Contact.Row Q c w := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨a,fa,ca⟩ := echo_self sym p zero ff (probe f c)
  obtain ⟨b,fb,wb⟩ := echo_self sym p zero ff (probe f w)
  have ac := diag_unit r zero ee fe de df fa ce ca
  have bw := diag_unit r zero ee fe de df fb we wb
  have ab := echo_separate sym p (sym _ _ df) fa fb
    (((lift_equality.mp eq).2 d a b c w ac bw).mpr same)
  exact lift_two_axes eq c w ((frame_directional sym).mpr (rb_shift_meet sym ce we))
    (fun i fi => (ca i fi).trans ((ab i).trans (wb i fi).symm))

/-- At every paired image of the diagonal, its perpendicular answer
    pulls back to the same row. No commutation has yet been used. -/
theorem diag_pull (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (de : Q d e) (df : Q d f)
    (dc : PathTurn Q f e d c) (pair : sc_pair Q G H) (dx : G d x)
    (xv : PathTurn Q f e x v) (vw : H v w) : Contact.Row Q c w := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have ce := ((incidence_match sym ee (normalize_axis sym p ee)).mpr (dc.2 f e ff ee fe) Eq Eq (repeat_paired.mpr (sc_refl Q))
    c f rfl rfl).mpr (sym _ _ df)
  obtain ⟨b,fb⟩ := pair.2.1.1 f
  have we := ((incidence_match sym ee (normalize_axis sym p ee)).mpr
    (xv.2 f e ff ee fe) _ _ (repeat_paired.mpr (sc_swap sym pair)) w b vw fb).mpr
    (sym _ _ ((pair.2.2 dx fb).mp df))
  have dw := (spin_quiet sym).mp
    (spin_silent sym (rb_shift_back pair) dx vw ((spin_quiet sym).mpr xv.1))
  exact diag_column r zero ee ff fe probe eq de df ce we (fun t dt =>
    ⟨fun h => (dc.1 t dt h).elim,fun h => (dw t dt h).elim⟩)

/-- Agreement on one positive cell forces two paired changes
    to agree everywhere on rows. -/
theorem diag_pin (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (left : sc_pair Q H G) (right : sc_pair Q A B)
    (xi : H x i) (xj : A x j) (it : Q i t) (jt : Q j t)
    (ya : H y a) (yb : A y b) : Contact.Row Q a b :=
  echo_pin sym p (repeat_paired.mpr (sc_join (rb_shift_back left) right))
    ⟨x,xi,xj⟩ ⟨y,ya,yb⟩ it jt

#print axioms diag_column
#print axioms diag_pull
#print axioms diag_pin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
