import TempReturn
import ReleaseConcrete
import ReleaseModel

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

/-- This countable example realizes the entire pointwise cold support
    and the temperature cutoff. No parameter for the field is needed. -/
theorem Euclid.thermal :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    let P := Links K
    ReturnsAt K pe pf po ∧ Expands K K ∧
    (∀ i j, Decays K pe pf i j ↔ j < i) ∧
    (∀ x, (¬ Vanishes K pe pf x) ↔ Origin P x) ∧
    K po po pe ∧ (¬ Vanishes K pe pf po) ∧ Vanishes K pe pf pe ∧
    ¬ ∃ S : Pt Euclid.Complex → Prop, (∃ x, S x) ∧ (∀ x, S x → ¬ Vanishes K pe pf x) ∧
      ∀ x y, S x → (∀ L, FullReply K L → L x x y) → S y := by
  intro K P
  obtain ⟨r,_,_,_,_,g,_⟩ := growing_pair Euclid.Complex
  exact ⟨r,g,fun _ _ => sharp r,fun _ => apex r Euclid.mark_bound,r.1.1 po,
    origin_retained r,emitted r (r.1.1 po),Temperature.incompatible r⟩

theorem real_threshold :
    let K := Entries (compactPoint (F:=Ground))
    ReturnsAt K pe pf po ∧ Expands K K ∧ (∀ i j, Decays K pe pf i j ↔ j < i) ∧
    (¬ Vanishes K pe pf po) ∧ Vanishes K pe pf pe ∧
    ¬ matched (ReflectionExamples.modelStage Ground) := by
  intro K
  obtain ⟨r,_,_,_,_,g,_⟩ := growing_pair Ground
  exact ⟨r,g,fun _ _ => sharp r,origin_retained r,emitted r (r.1.1 po),
    ReflectionExamples.no_ground⟩

theorem record_temperature (P : Prop) (p : P) :
    VerifiedBit (Entries (compactPoint (F:=Euclid.Complex))) P :=
  Release.record P p _ _ (datum_full Euclid.thermal.1.datum)

theorem checked_threshold :
    let result := ∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
      ReturnsAt K e f o → ∀ i j, Decays K e f i j ↔ j < i
    VerifiedBit constructedTable result ∧
      VerifiedBit (Entries (compactPoint (F:=Euclid.Complex))) result := by
  intro result
  have h : result := fun r _ _ => sharp r
  exact ⟨verify_proof _ h,record_temperature _ h⟩

#print axioms Euclid.thermal
#print axioms real_threshold
#print axioms record_temperature
#print axioms checked_threshold
end Concise.FieldModel
