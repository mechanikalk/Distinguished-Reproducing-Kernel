import RHCancelSelection
import RHStepBoundary
import RHSelfFour

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel.Euclid (Complex)
open Double

/-- Failure of every pair of live directions excludes every
    solution at every mark, in either placement of the tables. -/
theorem cancel_four_none {F : Type} [Fld F] :
    ¬ ∃ e K L, rax_solution (Double.rel (F:=F)) e K L := by
  rintro ⟨e,_,_,s⟩
  obtain ⟨_,f,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have ne : ¬ Origin Double.rel e := fun z => am_one_live w ((am_is_zero w).mp z)
  exact no_pair_separates e f ne (rsl_nf w)
    (fun _ _ a b => av_separate w ((frame_directional w.1).mp a) ((frame_directional w.1).mp b))

/-- The boxed law, a blank, a unit and the four-cycle can all hold
    even when the full solution fails for every possible mark. -/
theorem cancel_four :
    let Q := Double.rel (F:=Complex)
    let e := e4 (F:=Complex)
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Origin Q zero4 ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧ (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧ ¬ Contact.Row Q e n) ∧
    (¬ ∃ i K L, rax_solution Q i K L) ∧
    ¬ ∃ e, (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x := by
  obtain ⟨_,_,_,_,point,_,cycle,_⟩ := self_four_boundary
  refine ⟨Double.symmetric,Double.loop,Double.origin.mpr rfl,point,cancel_fixed point,
    cycle,cancel_four_none,?_⟩
  rintro ⟨i,geo⟩
  obtain ⟨_,_,_,s⟩ := cancel_criterion.mpr ⟨point,geo⟩
  exact cancel_four_none ⟨i,_,_,s⟩

/-- A single test of the output at the blank distinguishes the two
    proposed images in the four-coordinate model. -/
theorem cancel_conflict :
    let Q := Double.rel (F:=Complex)
    let e := e4 (F:=Complex)
    let f := f4 (F:=Complex)
    let z : Vec Complex := (pe,pe)
    LocalStep Q e f zero4 e ∧ LocalStep Q e f zero4 z ∧
    Q z e ∧ ¬ Contact.Agree Q z e z ∧
    ¬ (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨a,b,ze,no⟩ := self_four_conflict
  have zero : Origin (Double.rel (F:=Complex)) zero4 := Double.origin.mpr rfl
  exact ⟨a,b,ze,no,fun ax => no (ax _ _ _ _ _ ze (.inr (fun ⟨i,_,oi⟩ => zero i oi))
    (fun _ _ => Iff.rfl) a b)⟩

/-- The reverse separation also holds. A live point in the split
    plane has a blank reading in its own direction. -/
theorem cancel_split :
    let Q := Split.bilinear (F:=Complex)
    let e := pe (F:=Complex)
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) ∧
    ¬ (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) := by
  obtain ⟨geo,zero,k,_,ok,no⟩ := step_split_boundary
  exact ⟨cancel_restrict geo,fun point => no (((blank_switch zero).mp point k).mp ok)⟩

#print axioms cancel_four_none
#print axioms cancel_four
#print axioms cancel_conflict
#print axioms cancel_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
