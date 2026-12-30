import RHSilenceColumn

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

/-- Normalize a positive first reading at the unit. When it is
    silent, both points lie in the second direction already. -/
theorem silence_separate (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)
    (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (unique : ∀ a u v, CrossReading Q e f d e a u → CrossReading Q e f d e a v → Contact.Row Q u v) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  intro x y first second
  rcases probe e x with ⟨t,et,xt⟩|silent
  · obtain ⟨_,_,pair,h⟩ := echo_move sym norm ee et (sym _ _ xt)
    obtain ⟨i,ix⟩ := pair.2.1.2.1 x
    obtain ⟨j,jy⟩ := pair.2.1.2.1 y
    have ie := sym _ _ ((pair.2.2 h ix).mpr (sym _ _ xt))
    have je := sym _ _ ((pair.2.2 h jy).mpr (sym _ _ ((first t et).mp xt)))
    have q := sc_swap sym pair
    exact rw_pair_congr q ix jy (silence_unit sym norm zero ee (sym _ _ df)
      probe orth unit unique ie je ((diag_pair sym q ix jy).mp second))
  have fx := (orth x).mpr silent
  have fy := (orth y).mpr (fun i ei yi => silent i ei ((first i ei).mpr yi))
  obtain ⟨u,fu,dir,_⟩ := normalize_target sym norm (sym _ _ df)
  exact echo_separate sym norm fu fx fy (fun i ui =>
    second i (local_incidence ((dir i).mpr (local_incidence ui))))

/-- The perpendicular mark is live. A blank reference would put
    the first unit on its own silent direction. -/
theorem silence_joint (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) :
    ∃ d, Q d e ∧ Q d f := by
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    (orth b).mp fb e (.inl am_refl) (sym _ _ eb)
  rcases echo_cases sym norm ee f with blank|⟨s,fs⟩
  · exact (fe e (.inr (fun h => Exists.elim h (fun i g => blank i g.1))) ee).elim
  obtain ⟨d,ed,fd⟩ := join e f (echo_off sym norm ee fe (.inl am_refl) (.inl am_refl) ee fs)
  exact ⟨d,sym _ _ ed,sym _ _ fd⟩


/-- Mutual perpendicularity and the original two reading laws
    give full row separation. -/
theorem silence_rows (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  exact silence_separate r zero ee probe (fun x => (perp x).2) df unit
    (silence_unique sym norm zero ee perp de df assoc)

#print axioms silence_separate
#print axioms silence_joint
#print axioms silence_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
