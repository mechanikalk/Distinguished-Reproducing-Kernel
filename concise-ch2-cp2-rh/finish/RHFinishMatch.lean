import RHFinishOutput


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



/-- Every first-axis value reports itself at a reference meeting e. -/
theorem finish_name (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a)
    (ke : Q k e) (ea : Contact.A Q e a) : RawRead Q e k a a := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have run := ((raw_whole sym ee).mp whole).1
  rcases contact_reach sym ee run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
  · exact reread_null sym z z
  exact reread_value sym ee run ((raw_contact sym ee whole k e).mp ke) (repeat_paired.mpr p) h h

/-- Geometric and cell descriptions of the very same report. -/
theorem finish_tag (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a)
    (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) :
    ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have run := ((raw_whole sym ee).mp whole).1
  intro k x a ke
  have same := reread_agree sym (reread_orbit cells quiet) k e x a ke
  exact ⟨fun h => ⟨h.1,same.mp (raw_chain h.2.1 (raw_flip (finish_name cells ke h.1).2.1))⟩,
    fun h => raw_of_match sym ee run h.1 (raw_chain (same.mpr h.2) (finish_name cells ke h.1).2.1)⟩

/-- Put the same first-axis input on both sides. Only the
    identity comparison on the outputs is needed for visibility. -/
theorem finish_weak (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a)
    (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u) := by
  obtain ⟨_,ee,whole⟩ := self_return_iff.mp cells
  rintro f d quiet de df k a u y ke ⟨_,ea,eu,t,p,ft,ta,pe,pt,pu⟩ yu silent
  have af : Contact.Agree Q f a y := fun i fi =>
    ⟨fun ai => (reach_quiet sym flat reg (sym _ _ df) quiet fi ea (sym _ _ ai)).elim,
      fun yi => (silent i fi yi).elim⟩
  have hit := (pe e (.inl am_refl)).mpr ee
  have dt := ((tag d t a de).mpr ⟨ea,ta⟩).2.1
  have dp := (tag d p u de).mpr ⟨eu,pu⟩
  have dy := raw_chain dp.2.1 (raw_flip ((tag e y u ee).mpr ⟨eu,yu⟩).2.1)
  have ds := raw_chain dt (raw_flip (finish_name cells ke ea).2.1)
  have out := law f d quiet de df k a y p p t t ke hit hit ft ft af pt pt dt dy ds
  exact raw_chain out dp.2.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) k e rfl rfl

#print axioms finish_name
#print axioms finish_tag
#print axioms finish_weak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
