import GrowthCells
import GrowthDirect
import GrowthModel

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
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
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
open SymReturn ActionFrame
open Driven EdgeTest Common
open Temperature Release
open ClaudeModel.CycleForms
variable {F : Type} [Fld F]
open ClaudeModel.SixPhase

theorem real_base :
    let K := compactPoint (F:=Euclid.Line)
    WholeComparison (Entries K) ∧ Range.Unique (Entries K) ∧
    SymmetricReturn K ∧ Boosts Euclid.Line ∧ ¬Reproducing Euclid.Line ∧
    (¬ ∃ x y, K x y ≠ K y x) ∧ ¬ComplexOverFixed Euclid.Line := by
  intro K
  obtain ⟨st,n⟩ := fixed_line Euclid.stable
  have fail : ¬ComplexOverFixed Euclid.Line := fun c => n ((complex_iff _).mp c).2
  have sym := (symmetric_iff _).mpr st
  exact ⟨real_unique.1,real_unique.2.1,sym,(boosts_iff _).mpr st,n,
    fun a => fail ((cell_selection _).mpr ⟨sym,a⟩),fail⟩

theorem selected_complex :
    let K := compactPoint (F:=Euclid.Complex)
    WholeComparison (Entries K) ∧ Range.Unique (Entries K) ∧
    SymmetricReturn K ∧ (∃ x y, K x y ≠ K y x) ∧
    Boosts Euclid.Complex ∧ Reproducing Euclid.Complex ∧
    ComplexOverFixed Euclid.Complex ∧ ¬ Flow.ClosedTable (Entries K) := by
  intro K
  have c : ComplexOverFixed Euclid.Complex := complexification _ Euclid.stable
  obtain ⟨sym,a⟩ := (cell_selection _).mp c
  obtain ⟨b,rep⟩ := (boost_selection _).mp c
  exact ⟨Euclid.radial_unique.1,Euclid.radial_unique.2.1,sym,a,b,rep,c,
    growing_incomplete.2.2.2.2.1⟩

/-- The same example meets signed reproduction, angular averaging,
    radial uniqueness, and direct symmetry transfer, yet fails the
    symmetric cell test. Its uniform batch statement is in bounded_six. -/
theorem twisted_case :
    ∃ (D : Type) (_ : Fld D) (z r s : D),
      let K := compactPoint (F:=D)
      Separation D ∧ z*z† = 𝟙 ∧ Angular (avg z r s) ∧ ¬FourRule D ∧
      Range.Unique (Entries K) ∧ (∀ x, Range.Generated (Entries K) x) ∧
      Reproducing D ∧ (∃ x y, K x y ≠ K y x) ∧ DirectLift K ∧
      ¬SymmetricReturn K ∧ ¬DiagonalLift K ∧ ¬Boosts D ∧ ¬ComplexOverFixed D := by
  obtain ⟨D,inst,z,r,s,sep,unit,angular,no4,unique,reach,_⟩ := bounded_six
  obtain ⟨A,pos,law,_⟩ := sep.2.2.2.2.1
  have rep : Reproducing D := ⟨A,pos,law⟩
  have n : ¬StableReturn (compactPoint (F:=D)) negPoint :=
    fun h => no4 (four_of_return h rep)
  exact ⟨D,inst,z,r,s,sep,unit,angular,no4,unique,reach,rep,
    (Design.forced_asymmetry pos law).1,direct_lift D,fun p => n ((symmetric_iff D).mp p),
    fun p => n ((lift_iff D).mp p),fun p => n ((boosts_iff D).mp p),
    fun p => n ((complex_iff D).mp p).1⟩

theorem recorded_selection :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    let claim := ∀ (D : Type) [Fld D], ComplexOverFixed D ↔
      SymmetricReturn (compactPoint (F:=D)) ∧
        ∃ x y : Pt D, compactPoint x y ≠ compactPoint y x
    VerifiedBit constructedTable claim ∧ VerifiedBit K claim ∧
      Range.Early constructedTable claim ∧ Range.Early K claim := by
  intro K claim
  have proof : claim := fun D _ => cell_selection D
  exact ⟨verify_proof _ proof,record_temperature _ proof,early_constructed _ proof,early_complex _ proof⟩

#print axioms real_base
#print axioms selected_complex
#print axioms twisted_case
#print axioms recorded_selection
end Concise.FieldModel.PhaseGrowth
