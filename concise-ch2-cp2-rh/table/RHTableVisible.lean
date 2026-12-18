import RHTableReturn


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



theorem table_common (eq : ∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) :
    ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y := by
  intro x y
  obtain ⟨k,i,_,ki,_,same⟩ := eq x y
  exact ⟨k,i,ki,same⟩

/-- One negative entry yields a blank. A live nonunit report
    first gives disjoint rows, whose common reading is blank. -/
theorem table_blank (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t))
    (eq : ∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) : ∃ o, Origin Q o := by
  obtain ⟨_,ee,point,resolve,_⟩ := reread_recover h
  obtain ⟨k,_,j,_,miss,_⟩ := eq e e
  obtain ⟨sym,_,whole⟩ := self_return_iff.mp h.1
  obtain ⟨a,r⟩ := ((raw_whole sym ee).mp whole).2 k j
  rcases reach_cases point resolve a with z|⟨i,ai⟩
  · exact ⟨a,z⟩
  rcases r.1 with ae|off
  · exact (miss ((raw_contact sym ee whole k j).mpr
      (reread_rename sym ee ((raw_whole sym ee).mp whole).1 r ae))).elim
  exact single_blank ⟨e,a,e,i,ee,ai,off⟩ resolve (table_common eq)

/-- Equalities on a degenerate rectangle rule out a live point
    invisible to both axes. No disjoint pair is assumed. -/
theorem table_visible (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (ee : Q e e) (zero : Origin Q o) (rect : ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y))
    (fs : Q f s) (quiet : ∀ t, Contact.A Q e t → ¬ Q f t) :
    ∀ x t, Q x t → (∀ b, Contact.A Q f b → ¬ Q x b) →
      (∀ b, Contact.A Q e b → ¬ Q x b) → False := by
  intro x t xt no miss
  apply reach_off sym flat reg target xt miss (.inl am_refl) (.inl am_refl) xt ee
  right
  rintro ⟨k,xk,ek⟩
  have xf : Contact.Agree Q f o x := fun b fb =>
    ⟨fun ob => (zero b ob).elim,fun xb => (no b fb xb).elim⟩
  have xe : Contact.Match Q e o e x := by
    intro H G p u v eu ev
    exact ⟨fun uo => (zero u (sym _ _ uo)).elim,fun vx =>
      (miss v ((p.1.2.2 ev e).mp (.inl am_refl)) (sym _ _ vx)).elim⟩
  have m : Contact.Match Q e o k o := (reread_null sym zero zero (a:=e) (e:=k)).2.1
  have same := (rect f s fs quiet e k o o o o o x ee (sym _ _ ek)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) xf (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) raw_self m).mp xe
  exact zero e (sym _ _ ((same Eq Eq (repeat_paired.mpr (sc_refl Q)) e k rfl rfl).mpr
    (sym _ _ xk)))

/-- A self-contact at the joint point would identify a positive
    reading with the blank on the opposite edge of the rectangle. -/
theorem table_diagonal (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (rect : ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y))
    (quiet : ∀ t, Contact.A Q e t → ¬ Q f t)
    (fe : ∀ t, Contact.A Q f t → ¬ Q e t)
    (ff : Q f f) (de : Q d e) (df : Q d f) : ¬ Q d d := by
  intro dd
  have eo : Contact.Agree Q f e o := fun b fb =>
    ⟨fun eb => (fe b fb eb).elim,fun ob => (zero b ob).elim⟩
  have of' : Contact.Agree Q e o f := fun b eb =>
    ⟨fun ob => (zero b ob).elim,fun fb => (quiet b eb fb).elim⟩
  have ed := (frame_directional sym).mpr (rb_shift_meet sym ee de)
  have fd := (frame_directional sym).mpr (rb_shift_meet sym df ff)
  have one := ((raw_contact sym ee whole d e).mp de).2.1
  have two := raw_chain ((raw_contact sym ee whole d d).mp dd).2.1 (raw_flip one)
  have blank : Contact.Match Q d o e o := (reread_null sym zero zero).2.1
  have impossible := (rect f f ff quiet d d e o d f e o de de eo fd eo ed of' one two).mp blank
  exact zero d (sym _ _ ((impossible Eq Eq (repeat_paired.mpr (sc_refl Q)) d d rfl rfl).mp df))

#print axioms table_common
#print axioms table_blank
#print axioms table_visible
#print axioms table_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
