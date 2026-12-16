import SixAngular
import SixFour
import SixCounter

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
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
open SymReturn ActionFrame
open Driven EdgeTest Common
open Temperature Release
open ClaudeModel.CycleForms
variable {F : Type} [Fld F]

open ClaudeModel.SixPhase

theorem four_phase (F : Type) [Fld F] : FourRule F ↔ ∃ i : F, i*i = -𝟙 := by
  constructor
  · rintro ⟨a,b,c,d,p,q,r,s,ua,ub,uc,ud,pa,qb,rc,sd,h⟩
    obtain ⟨m,u,v,w⟩ := SixPhase.extract _ _ _ _ _ _ _ _ h
    exact four_root a b c d p q r s ua ub uc ud pa qb rc sd m u v w
  exact fun ⟨_,sq⟩ => four_of_phase sq

/-- The angular minimum and the dual operator test coincide. -/
theorem four_products_iff (F : Type) [Fld F] :
    FourRule F ↔ ∃ d : Pt F → Pt F, CycleForms.Compatible d := by
  refine (four_phase F).trans ?_
  constructor
  · rintro ⟨a,sq⟩
    exact ⟨sm a,(exact_iff _).mpr ⟨a,sq,forced_skew sq,fun _ => rfl⟩⟩
  rintro ⟨d,good⟩
  obtain ⟨a,sq,_⟩ := (exact_iff d).mp good
  exact ⟨a,sq⟩

theorem four_table (F : Type) [Fld F] :
    FourRule F ↔ ∃ u v, Cycle.OrthogonalOutputs (Entries (compactPoint (F:=F))) u v :=
  (four_products_iff F).trans (product_test F)

theorem four_datum (F : Type) [Fld F] :
    FourRule F ↔ PhaseDatum (Entries (compactPoint (F:=F))) pe pf po :=
  (four_products_iff F).trans (product_phase F)

theorem four_average (h : FourRule F) :
    ∃ A : (Pt F → F) → F, Design.Positive A ∧ Design.AverageLaw compactPoint A ∧
      ∀ x y, A (fun w => kk x (up w) * kk (up w) y) = kk x y := by
  obtain ⟨d,m⟩ := (four_products_iff F).mp h
  exact product_average d m

theorem four_examples : FourRule Euclid.Complex ∧ ¬FourRule Euclid.Line :=
  ⟨(four_products_iff _).mpr ⟨_,Euclid.complex_map⟩,
   fun h => (no_real_products Euclid.stable).1 ((four_products_iff _).mp h)⟩

/-- Exact positive reproduction and the two signed comparison tables
    can coexist with failure of the four-node angular rule. -/
theorem six_vs_four :
    ∃ (D : Type) (_ : Fld D) (z r s : D), Separation D ∧
      z*z† = 𝟙 ∧ Angular (avg z r s) ∧ ¬FourRule D := by
  obtain ⟨D,field,_,_,no,sq,fix,sk,jj⟩ := SixPhase.parameters
  obtain ⟨z,r,s,unit,mass,cancel⟩ := SixPhase.weights sq fix sk jj
  refine ⟨D,field,z,r,s,separated no unit mass cancel,unit,SixPhase.ph3 unit mass cancel,?_⟩
  intro h
  obtain ⟨a,v⟩ := (four_phase D).mp h
  exact no a v

theorem recorded_four :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    let claim := FourRule Euclid.Complex ∧ ¬FourRule Euclid.Line ∧
      ∃ (D : Type) (_ : Fld D) (z r s : D), Separation D ∧
        z*z† = 𝟙 ∧ Angular (avg z r s) ∧ ¬FourRule D
    VerifiedBit constructedTable claim ∧ VerifiedBit K claim ∧
      Range.Early constructedTable claim ∧ Range.Early K claim := by
  intro K claim
  have proof : claim := ⟨four_examples.1,four_examples.2,six_vs_four⟩
  exact ⟨verify_proof _ proof,record_temperature _ proof,early_constructed _ proof,early_complex _ proof⟩

#print axioms four_phase
#print axioms four_products_iff
#print axioms four_table
#print axioms four_datum
#print axioms four_average
#print axioms four_examples
#print axioms six_vs_four
#print axioms recorded_four
end Concise.FieldModel
