import RHStepFixed
import RHStepExample
import RHBlankBoundary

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

theorem step_split_boundary :
    let Q := Split.bilinear (F := Complex)
    let e := pe (F := Complex)
    let o := po (F := Complex)
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) ∧
    Origin Q o ∧
    ∃ k, Q k e ∧ Contact.Agree Q k o k ∧ ¬ Contact.Agree Q o k o := by
  obtain ⟨geo,z,h⟩ := blank_split_boundary
  exact ⟨step_equivalence.mp geo,z,h⟩

/-- Even for arbitrary unit diagrams the point test fails on the split plane. -/
theorem step_split_obstruction :
    let Q := Split.bilinear (F := Complex)
    ¬ ∃ S : Pt Complex → Pt Complex → Prop, ∀ x y,
      (Contact.A Q y x ∧ Contact.Agree Q y x y) ↔ ∃ u, S x u ∧ S y u := by
  obtain ⟨_,z,k,_,ok,no⟩ := step_split_boundary
  intro Q
  rintro ⟨S,h⟩
  obtain ⟨u,ou,ku⟩ := (h _ k).mp ⟨.inr (fun ⟨t,_,ot⟩ => z t ot),ok⟩
  exact no ((h k _).mpr ⟨u,ku,ou⟩).2

open Double

theorem step_four_boundary :
    let Q := Double.rel (F := Complex)
    let e := e4 (F := Complex)
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ o, Origin Q o → ∀ k, Contact.Agree Q k o k ↔ Contact.Agree Q o k o) ∧
    ¬ ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) := by
  obtain ⟨point,swap,miss⟩ := blank_four_boundary
  exact ⟨point,swap,fun h => miss (step_equivalence.mpr h)⟩

/-- A nontrivial fixed table of readings which fails the remaining
    geometric tests. A fixed reading alone cannot select the plane. -/
theorem step_four_fixed :
    let Q := Double.rel (F := Complex)
    let e := e4 (F := Complex)
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧ ¬ (Q e e ∧ ∃ K L, rax_solution Q e K L) := by
  obtain ⟨point,_,miss⟩ := step_four_boundary
  exact ⟨step_rows_fixed (R:=Double.rel (F:=Complex)) (fun x k => (point k x).symm),
    fun sol => miss (step_fixed_criterion.mp sol).1⟩

#print axioms step_split_boundary
#print axioms step_split_obstruction
#print axioms step_four_boundary
#print axioms step_four_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
