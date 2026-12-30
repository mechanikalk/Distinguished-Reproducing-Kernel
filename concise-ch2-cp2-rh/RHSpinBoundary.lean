import RHSpinPoint
import RHLiftBoundary

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel.Euclid (Complex)

/-- A plane in which the local turn and exact evaluation work, while
    the unit column contains a point silent on its own direction. -/
theorem spin_split_boundary :
    let Q := Split.bilinear (F := Complex)
    let e := pe (F := Complex)
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, ∃ u, TurnAt Q f e x u) ∧
    (∃ k, Q k e ∧ ∀ t, Contact.A Q k t → ¬ Q k t) ∧
    ¬ (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) := by
  obtain ⟨rest,fail⟩ := lift_split_boundary
  exact ⟨spin_required rest,fail⟩

/-- Even on a table admitting the turn, the blank and a live row
    can pass (4) and (5) together without a common image. -/
theorem spin_split_clash :
    let Q := Split.bilinear (F := Complex)
    let e := pe (F := Complex)
    ∃ f k x, Q f f ∧ sx_quiet Q f e ∧
      (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧ (∀ x, ∃ u, TurnAt Q f e x u) ∧
      Q k e ∧ Origin Q x ∧ Contact.A Q k x ∧ Contact.Agree Q k x k ∧
      ¬ (∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) := by
  obtain ⟨⟨sym,loop,roots,f,ff,fe,eq,one⟩,⟨k,ke,miss⟩,_⟩ := spin_split_boundary
  have off : ¬ ∀ t, Contact.A (Split.bilinear (F := Complex)) pe t := fun all =>
    (spin_quiet sym).mp fe pe (local_incidence (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  obtain ⟨x,z,_⟩ := spin_blank sym loop run eq fe
  refine ⟨f,k,x,ff,fe,eq,one,ke,z,.inr (fun ⟨t,_,xt⟩ => z t xt),
    fun t kt => ⟨fun q => (z t q).elim,fun q => (miss t kt q).elim⟩,?_⟩
  intro hit
  exact z _ (((spin_same sym loop run ff fe eq one x k).mpr hit _).mpr ke)

open Double

/-- In four coordinates the column and the two-step test on (4)
    hold. No marks pass exact evaluation and the pointwise turn test together. -/
theorem spin_four_boundary :
    let Q := Double.rel (F := Complex)
    let e := e4 (F := Complex)
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ¬ (∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, ∃ u, TurnAt Q f e x u) := by
  obtain ⟨⟨sym,loop,roots,_⟩,col,bad⟩ := lift_four_boundary
  refine ⟨sym,loop,col,roots,?_⟩
  rintro ⟨f,ff,fe,eq,one⟩
  have off : ¬ ∀ t, Contact.A (Double.rel (F := Complex)) e4 t := fun all =>
    (spin_quiet sym).mp fe e4 (local_incidence (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  obtain ⟨R,rot,across⟩ := spin_construct sym loop run ff fe eq one
  exact bad ⟨R,f,rot,across,eq⟩

#print axioms spin_split_boundary
#print axioms spin_split_clash
#print axioms spin_four_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
