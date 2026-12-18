import RHLiveOpposite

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


/-- The local blank test at e is now a theorem. Project both
    measurements to e and use the blank first-input calculation. -/
theorem live_test (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) :
    ∀ f i j r, (∀ b, Contact.A Q e b → ¬ Q f b) →
        (∀ b, Contact.A Q e b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r e → Contact.Agree Q r i j := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  intro f i j k quiet miss h ke
  rcases echo_cases sym p ee f with empty|⟨s,fs⟩
  · exact fun b _ => h.1 b (.inr (fun ⟨t,ft,_⟩ => empty t ft))
  obtain ⟨b,eb,jb⟩ := echo_project sym p zero ke (probe k j)
  obtain ⟨z,ez,iz⟩ := echo_project sym p zero ke (probe k i)
  have read : CrossReading Q e f k o b z :=
    ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),eb,ez,j,i,exact_axis sym fs h,jb,
      fun a ea => ⟨fun ia => (miss a ea ia).elim,fun oa => (zero a oa).elim⟩,h.1,iz⟩
  have bz : Contact.Row Q b z := by
    apply probe_stable sym p ee eb ez
    intro no
    apply echo_off sym p fs quiet (.inl am_refl) (.inl am_refl) fs ee
    right
    rintro ⟨d,fd,ed⟩
    exact no (live_zero r zero ee probe change law eq quiet (sym _ _ ed) (sym _ _ fd) ke read)
  exact fun a ka => (iz a ka).trans ((bz a).symm.trans (jb a ka).symm)

/-- The common reading of e and a live silent f must be positive.
    This constructs the joint point needed to separate rows. -/
theorem live_joint (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ee : Q e e) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) (fs : Q f s)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) :
    ∃ d, Q d e ∧ Q d f := by
  obtain ⟨k,t,kt,same⟩ := eq e f
  rcases probe k e with ⟨d,kd,ed⟩|none
  · exact ⟨d,sym _ _ ed,sym _ _ ((same d kd).mp ed)⟩
  have fk := (orth k).mpr (fun b eb kb => echo_quiet sym p ee none eb (.inl am_refl) (sym _ _ kb))
  obtain ⟨a,fa,dir,_⟩ := normalize_target sym p fs
  have ka := (echo_line sym p fs fk kt a).mp ((dir f).mp (.inl am_refl))
  exact (none a ka ((same a ka).mpr fa)).elim

#print axioms live_test
#print axioms live_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
