import RankCell

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

open Concise.ClaudeModel Concise.ClaudeModel.Fld Concise.FieldModel

/- On the field planes the observable direction of a cell detects
   exactly whether the involution moves a scalar. -/
theorem model_asymmetry (F : Type) [Fld F] :
    (∃ x y, compactPoint (F:=F) x y ≠ compactPoint y x) ↔ ∃ a : F, a† ≠ a := by
  obtain ⟨r,eq⟩ := ReflectionExamples.model_frame F
  apply (cell_iff _ r).trans
  constructor
  · rintro ⟨x,y,h,ne⟩
    have a := (gap_adjoint (model_tests F) eq x y).mpr h
    obtain ⟨b,rfl⟩ := (model_axis_iff x).mp a.radial
    obtain rfl := (model_adjoint_iff b y).mp a
    exact ⟨b,fun same => ne (pair_eq same.symm rfl)⟩
  rintro ⟨a,ne⟩
  exact ⟨_,_,(gap_adjoint (model_tests F) eq _ _).mp (model_adjoint a),
    fun same => ne (congrArg Prod.fst same.symm)⟩

theorem model_centre (F : Type) [Fld F] :
    CentreRoots (Entries (compactPoint (F:=F))) ↔ ∃ c : F, c*c = -𝟙 ∧ c† = -c := by
  obtain ⟨r,eq⟩ := ReflectionExamples.model_frame F
  exact (centre_roots_iff r.source).trans (Iff.trans
    ⟨fun t => move_phase_tests t eq.reverse,fun t => move_phase_tests t eq⟩
    (phase_test_iff F))

theorem model_gap (field :
    ∃ (F : Type) (_ : ClaudeModel.Fld F), (∃ x : F, x† ≠ x) ∧ ∀ c : F, c*c ≠ -𝟙) :
    ∃ (X : Type) (F : X → X → X) (e f o : X), LocalReturn F e f o ∧
      (∃ x y, F x y ≠ F y x) ∧ ¬CentreRoots (Entries F) := by
  obtain ⟨F,inst,asymmetry,none⟩ := field
  refine ⟨Pt F,compactPoint,pe,pf,po,
    (ReflectionTest.local_iff _).mpr (ReflectionExamples.model_frame F).1,
    (model_asymmetry F).mpr asymmetry,?_⟩
  intro roots
  obtain ⟨c,sq,_⟩ := (model_centre F).mp roots
  exact none c sq

#print axioms model_asymmetry
#print axioms model_centre
#print axioms model_gap
end RankTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
