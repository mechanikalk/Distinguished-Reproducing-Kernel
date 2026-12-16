import ReflectIso
import ReflectSelection

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Probes (Entries)
open ReflectionTest
open NativeIncidenceDiagram (StableEquality)
namespace ReflectionExamples

theorem model_frame (F : Type) [Fld F] :
    let K := Entries (compactPoint (F:=F))
    ReturnsAt K pe pf po ∧ Equivalent (Q : Pt F → Pt F → Prop) (Links K) := by
  intro K
  have d := model_tests F
  have g : Reconstructs (Q : Pt F → Pt F → Prop) pe pf po K :=
    direct_dual.mpr ⟨dual_tests_start.mp d,fun x y z => (compact_graph F x y z).symm⟩
  obtain ⟨eq,k,_⟩ := g.both
  have r : ReturnsAt K pe pf po := datum_returns_at
    (dual_tests_datum.mpr ⟨move_tests d eq,fun x y z => (k x y z).trans (eq.dual pe true x y z)⟩)
  exact ⟨r,fun x y => (eq x y).trans (datum_links r.datum x y).symm⟩

def modelStage (F : Type) [Fld F] : ReflectionTest.Stage :=
  ReflectionTest.start (compactPoint (F:=F)) ((ReflectionTest.local_iff _).mpr (model_frame F).1)

theorem stable_points (F : Type) [Fld F] : StableEquality (Pt F) := by
  intro x y h
  exact ClaudeModel.pair_eq
    ((Fld.dec x.1 y.1).resolve_right (fun ne => h (fun eq => ne (congrArg Prod.fst eq))))
    ((Fld.dec x.2 y.2).resolve_right (fun ne => h (fun eq => ne (congrArg Prod.snd eq))))

theorem concrete_iso (F : Type) [Fld F] (n : Nat) :
    let s := modelStage F
    let t := tower s n
    Rigid t.2.val.1 ∧ ∃ i j, Iso s t i j :=
  all_iso (modelStage F) (stable_points F)
    (gap_twin (model_tests F) (model_frame F).2 (model_twin F)) n

theorem no_ground : ¬ matched (modelStage Concise.FieldModel.Ground) := by
  intro h
  let G := Concise.FieldModel.Ground
  exact ground_fails_phase (move_phase_tests
    (matching_phase (model_frame G).1.source.diagonal.tests h) (model_frame G).2.reverse)

theorem no_extension : ¬ matched (modelStage Extension) := by
  intro h
  obtain ⟨_,_,_,_,_,_,⟨U,run,no⟩,_⟩ := Marks.mark_gap
  obtain ⟨y,s,_⟩ := h.1 U run
  exact no y s

#print axioms model_frame
#print axioms modelStage
#print axioms stable_points
#print axioms concrete_iso
#print axioms no_ground
#print axioms no_extension
end ReflectionExamples
end Concise.FieldModel
