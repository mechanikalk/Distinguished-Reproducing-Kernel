import RHLiftCriterion
import RHSelfClosure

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

/-- Even with exact evaluation of every direction, the bilinear plane
    has a point in the unit column silent in its own direction. -/
theorem lift_split_boundary :
    let Q := Split.bilinear (F := Complex)
    let e := pe (F := Complex)
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∃ k, Q k e ∧ ∀ t, Contact.A Q k t → ¬ Q k t) ∧
    ¬ (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) := by
  have off : ¬ ∀ t, Contact.A (Split.bilinear (F := Complex)) pe t := fun all =>
    Split.rotation.2 pf pe Split.across pe (frame_direction.mp (all pf)) Split.loop
  have roots := (lift_square Split.symmetric Split.loop off).mp
    (((raw_whole Split.symmetric Split.loop).mp split_whole).1)
  obtain ⟨i,sq⟩ := Split.squares (-𝟙)
  obtain ⟨x,xe,miss⟩ := Split.isotropic i sq
  refine ⟨⟨Split.symmetric,Split.loop,roots,Split.quarter,pf,Split.rotation,Split.across,
      lift_from_motion Split.symmetric Split.loop split_whole Split.rotation Split.across
        self_split_witness.1 Split.separate Split.forward⟩,
    ⟨x,xe,fun t xt => miss t (frame_direction.mp xt)⟩,?_⟩
  intro col
  obtain ⟨t,xt,hit⟩ := col x xe
  exact miss t (frame_direction.mp xt) hit

open Double

/-- The four-coordinate model passes the column test and the two-step
    test on (4). Every perpendicular choice fails exact evaluation of (5). -/
theorem lift_four_boundary :
    let Q := Double.rel (F := Complex)
    let e := e4 (F := Complex)
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e) ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    ¬ (∃ R f, hs_perp_motion Q R ∧ R f e ∧
      ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) := by
  obtain ⟨read,_,_,eq,_,⟨R,f,rot,fe⟩,_,bad⟩ := self_four_boundary
  obtain ⟨sym,loop,whole⟩ := self_return_iff.mp read
  have off : ¬ ∀ t, Contact.A (Double.rel (F:=Complex)) e4 t := fun all =>
    rot.2 f e4 fe e4 (frame_direction.mp (all f)) loop
  have roots := (lift_square sym loop off).mp (((raw_whole sym loop).mp whole).1)
  exact ⟨⟨sym,loop,roots,R,f,rot,fe⟩,lift_unit_contact sym eq,
    fun ⟨_,_,r',h,ret⟩ => bad ⟨_,_,r',h,lift_test ret⟩⟩

/-- At the displayed marks, reflexivity at the blank already suffices
    to refute the equality. No proof about the whole solution is needed. -/
theorem lift_four_blank :
    let Q := Double.rel (F := Complex)
    let e := e4 (F := Complex)
    let z : Vec Complex := (pe,pe)
    Contact.Agree Q z zero4 zero4 ∧
    ¬ (∃ u, LocalStep Q e f4 zero4 u ∧
        ∀ v, LocalStep Q e f4 zero4 v → Contact.Agree Q z u v) := by
  obtain ⟨left,right,_,diff⟩ := self_four_conflict
  refine ⟨(fun _ _ => Iff.rfl),?_⟩
  rintro ⟨_,_,all⟩
  exact diff (fun t zt => (all _ left t zt).symm.trans (all _ right t zt))

#print axioms lift_split_boundary
#print axioms lift_four_boundary
#print axioms lift_four_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
