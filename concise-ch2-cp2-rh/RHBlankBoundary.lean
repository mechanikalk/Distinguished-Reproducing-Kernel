import RHBlankCriterion
import RHSpinBoundary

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

/-- In the bilinear plane the geometric tests pass. A live point in
    the unit column agrees with the blank on its own direction, but
    the blank direction detects a difference. -/
theorem blank_split_boundary :
    let Q := Split.bilinear (F := Complex)
    let e := pe (F := Complex)
    let o := po (F := Complex)
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) ∧
    Origin Q o ∧
    ∃ k, Q k e ∧ Contact.Agree Q k o k ∧ ¬ Contact.Agree Q o k o := by
  obtain ⟨⟨sym,loop,roots,f,ff,fe,eq,one⟩,⟨k,ke,miss⟩,_⟩ := spin_split_boundary
  have off : ¬ ∀ t, Contact.A (Split.bilinear (F:=Complex)) pe t := fun all =>
    (spin_quiet sym).mp fe pe (local_incidence (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  have pre := blank_before sym loop run ff fe eq one
  have z := Split.blank (F:=Complex)
  exact ⟨blank_geometry.mp ⟨sym,loop,roots,f,ff,eq,pre⟩,z,k,ke,
    fun t kt => ⟨fun h => (z t h).elim,fun h => (miss t kt h).elim⟩,
    fun h => (blank_read z).mp h _ ke⟩

/-- No relation whatsoever can represent both orders in this table. -/
theorem blank_split_obstruction :
    let Q := Split.bilinear (F := Complex)
    ¬ ∃ R : Pt Complex → Pt Complex → Prop, ∀ k x, Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, R x u ∧ R k u) := by
  obtain ⟨_,z,k,_,yes,no⟩ := blank_split_boundary
  intro Q
  rintro ⟨R,h⟩
  obtain ⟨u,ou,ku⟩ := (h k _ (.inr z)).mp yes
  exact no ((h _ k (.inl z)).mpr ⟨u,ku,ou⟩)

open Double

/-- The four-coordinate relation gives the reverse separation.
    Point recovery holds, and the geometric tests fail together. -/
theorem blank_four_boundary :
    let Q := Double.rel (F := Complex)
    let e := e4 (F := Complex)
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ o, Origin Q o → ∀ k, Contact.Agree Q k o k ↔ Contact.Agree Q o k o) ∧
    ¬ ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) := by
  have point := self_four_boundary.2.2.2.2.1
  refine ⟨point,fun o zero => (blank_switch zero).mp point,?_⟩
  intro geometry
  obtain ⟨sym,loop,roots,f,ff,eq,share⟩ := blank_geometry.mpr geometry
  obtain ⟨fe,test⟩ := blank_restore sym loop ff roots eq share
  apply spin_four_boundary.2.2.2.2
  exact ⟨f,ff,fe,eq,fun x => (blank_total share x).imp (fun u h => (test x u).mp h)⟩

#print axioms blank_split_boundary
#print axioms blank_split_obstruction
#print axioms blank_four_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
