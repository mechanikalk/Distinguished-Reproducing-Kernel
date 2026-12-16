import RangeModel
import ContactTable
import RepeatEntry
import OrderEntry
import GapRecovery

/- The geometric targets are exactly the original three implications. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Concise.FieldModel.SymmetryReview
open ClaudeModel ClaudeModel.Fld
open NativeIncidenceDiagram
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Probes (Entries)
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
open Projective (Mark)
open EdgeTest

/-- Transport the three requirements back to the starting incidence. -/
theorem from_contact {X : Type} {R : X → X → Prop} {e f : X}
    (h : Contact.Test R e f) (proper : ¬ ∀ x y, R x y)
    (stable : StableEquality X) (description : Repeat.Describe X) :
    ∃ i, Pressure R e f i := by
  obtain ⟨o,K,same,law⟩ := (Contact.criterion R).mp ⟨h,proper⟩
  have returns := ((Repeat.criterion K).mp law).1
  have rows := (Repeat.read_iff returns).mpr ⟨stable,description⟩
  obtain ⟨i,b⟩ := Common.full (Repeat.full_of_rows law rows)
  exact ⟨i,pressure_iff.mpr (transfer_three b.intrinsic.inputs same.reverse)⟩

open Euclid

/-- The countable model retains the compact cubic and its signed partner.
At the natural phase all parts of the geometric test except PointTests hold. -/
theorem countable_geometry :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    let P := Links K
    WholeComparison K ∧ Partners K (Dual Q pe false) pe pf po ∧
    (∀ i, ¬ Pressure P pe pf i) ∧
    ∃ i, LeanPencils P pe pf ∧ ¬ Box P ∧
      PencilMoves P pe pf ∧ Reflection P pe pf i ∧ Projection P pe pf ∧ ¬ PointTests P pe pf i := by
  intro K P
  obtain ⟨_,_,dual,whole,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,no,_⟩ := copies_without_centres
  obtain ⟨r,eq⟩ := ReflectionExamples.model_frame Euclid.Complex
  have loss (i : Pt Euclid.Complex) (h : Pressure P pe pf i) : False :=
    no ⟨P,pe,pf,i,(realization_iff_three r).mpr h.three⟩
  have d := model_tests Euclid.Complex
  have dp := move_tests d eq
  have twin := gap_twin d eq (model_twin Euclid.Complex)
  have mobile := twin_mobile dp twin
  have gen := Mesh.ray_generator eq (Cplx.i Line) (Cplx.i_sq stable) (Cplx.i_conj stable)
  have t := (generator_iff mobile).mp gen
  exact ⟨whole,dual,loss,_,t.panel.moves.grid,t.no_box,t.panel.moves,t.panel.reflection,
    t.panel.projection,fun tests => loss _ ⟨fun _ => t.panel.moves.grid,fun _ => ⟨t.no_box,tests⟩,
      fun _ => ⟨t.panel.moves,t.panel.reflection,t.panel.projection⟩⟩⟩


#print axioms from_contact
#print axioms countable_geometry
end Concise.FieldModel.SymmetryReview
