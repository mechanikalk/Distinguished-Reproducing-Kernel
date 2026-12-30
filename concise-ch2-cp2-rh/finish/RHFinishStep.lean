import RHFinishBack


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



/-- A single contact at the final evaluation, restricted to a
    blank second reading, already supplies all the displacements.
    The second direction can be any live perpendicular direction. -/
theorem finish_small (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u)) :
    (∃ o, Origin Q o) ∧
    (∃ f s, (∀ t, Contact.A Q e t → ¬ Q f t) ∧ Q f s) ∧
    ∀ f s, (∀ t, Contact.A Q e t → ¬ Q f t) → Q f s →
      (∃ d, Q d e ∧ Q d f) ∧
      (∀ a b, Contact.A Q e a → Contact.A Q f b →
        ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b) ∧
      (∀ d, Q d e → Q d f → ∀ x, ∃ y, LocalAnchor Q e f d x y) ∧
      ∀ x, ∃ y, LocalStep Q e f x y := by
  obtain ⟨cells,fixed,quiet,split,eq,law⟩ := h
  obtain ⟨sym,ee,point,resolve,carry,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  obtain ⟨o,zero⟩ := single_blank split resolve eq
  have target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v :=
    fun _ _ => report_internal fixed resolve
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  obtain ⟨i,j,ij,same⟩ := eq e o
  have perp (t : X) (et : Contact.A Q e t) (it : Q i t) :=
    reach_quiet sym flat reg ee (fun b ib eb => zero b ((same b ib).mp eb))
      et (.inl am_refl) (sym _ _ it)
  refine ⟨⟨o,zero⟩,⟨i,j,perp,ij⟩,?_⟩
  intro f s silent fs
  have vis := fun x t (xt : Q x t) =>
    finish_double sym flat reg target split resolve zero ee law eq silent fs xt
  have cross := fun a b (ea : Contact.A Q e a) (fb : Contact.A Q f b) =>
    finish_cross sym flat reg target resolve (reach_cases point resolve) eq silent ee fs vis ea fb
  obtain ⟨d,ed,fd⟩ := finish_joint sym flat reg resolve eq ee fs vis
    (.inl am_refl) (.inl am_refl) ee fs
  have de := sym _ _ ed
  have df := sym _ _ fd
  have anchor := fun d (de : Q d e) (df : Q d f) =>
    finish_anchor sym flat reg target resolve cross ee de df
  refine ⟨⟨d,de,df⟩,cross,anchor,?_⟩
  intro x
  obtain ⟨y,hy⟩ := anchor d de df x
  exact ⟨y,d,de,df,hy⟩

/-- The step uses neither the order of the two unit readings
    nor the full two-way composition condition. -/
theorem finish_step (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) :
    (∃ o, Origin Q o) ∧
    (∃ f s, (∀ t, Contact.A Q e t → ¬ Q f t) ∧ Q f s) ∧
    ∀ f s, (∀ t, Contact.A Q e t → ¬ Q f t) → Q f s →
      (∃ d, Q d e ∧ Q d f) ∧
      (∀ a b, Contact.A Q e a → Contact.A Q f b →
        ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b) ∧
      (∀ d, Q d e → Q d f → ∀ x, ∃ y, LocalAnchor Q e f d x y) ∧
      ∀ x, ∃ y, LocalStep Q e f x y := by
  obtain ⟨cells,fixed,quiet,split,eq,test⟩ := h
  obtain ⟨sym,_,_,_,carry,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  exact finish_small (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq,
    finish_weak cells (finish_tag cells quiet) sym (pivot_flat sym carry) (pivot_transfer carry) test⟩

/-- The comparison test and equality of sets of outputs are
    equivalent before invoking the order at the unit. -/
theorem finish_translation (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)) :
    (∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) ↔
    (∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) := by
  obtain ⟨cells,fixed,quiet,split,eq⟩ := h
  obtain ⟨sym,ee,_,resolve,carry,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  obtain ⟨o,zero⟩ := single_blank split resolve eq
  have target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v :=
    fun _ _ => report_internal fixed resolve
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have whole := (self_return_iff.mp cells).2.2
  have tag := finish_tag cells quiet
  refine ⟨?_,finish_back sym flat reg resolve target zero ee whole tag⟩
  intro test
  have weak := finish_weak cells tag sym flat reg test
  have compare := finish_compare sym flat reg target split resolve zero ee tag weak test
    ((raw_whole sym ee).mp whole).1
  have all := (finish_step (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq,test⟩).2.2
  intro f d perp de df
  have cross := (all f d perp (sym _ _ df)).2.1
  exact finish_complete sym flat reg resolve cross de df (compare f d perp de df)

#print axioms finish_small
#print axioms finish_step
#print axioms finish_translation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
