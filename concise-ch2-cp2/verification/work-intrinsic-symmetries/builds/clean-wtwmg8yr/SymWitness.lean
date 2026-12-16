import SymInput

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace SymmetryTest
open RankTest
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


/- Two actual locally returning tables separate parts of the test.
   The second assertion does not decide the row condition there. -/
theorem recorded_boundary :
    VerifiedBit Concise.FieldModel.constructedTable (
      (∃ (X : Type) (F : X → X → X) (e f o : X),
        LocalReturn F e f o ∧ (∃ x y, F x y ≠ F y x) ∧
        (∀ U, ¬ RankTest.Readout F e o U) ∧
        (∀ U, RankTest.Readout F e o U → ∃ c y, Window F e o U c y) ∧ ¬ PreservesRows F e o) ∧
      (∃ (X : Type) (F : X → X → X) (e f o : X),
        LocalReturn F e f o ∧ (∃ x, F (F x e) (F e x) = o) ∧ GermInvariant (Entries F) e o ∧
        ∃ U, RankTest.Readout F e o U ∧ ∀ c y, ¬ Window F e o U c y)) := by
  apply Concise.FieldModel.verify_proof
  constructor
  · obtain ⟨_,F,_,_,_,l,h,bad,_,_,_,none,_⟩ := twisted_table
    have r := (ReflectionTest.local_iff F).mp l
    exact ⟨_,_,_,_,_,l,h,none,fun U t => (none U t).elim,
      fun rows => bad (axis_roots F r ((axis_iff F r).mp rows)).1⟩
  obtain ⟨_,F,_,_,_,l,loop,germ,⟨U,t,miss⟩,_⟩ := unfilled_table
  refine ⟨_,_,_,_,_,l,loop,germ,U,t,?_⟩
  intro c y h
  obtain ⟨v,a,live⟩ := (window_survival F ((ReflectionTest.local_iff F).mp l)).mp ⟨c,y,h⟩
  exact miss v a live

#print axioms recorded_boundary
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
