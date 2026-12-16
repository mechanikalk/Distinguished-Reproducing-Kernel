import PositiveModelCells

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PositiveReal
open ClaudeModel ClaudeModel.Fld
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes (Entries)
open PositiveModel

/-- Every norm on the constructed ordered line has a root that is
    itself a norm. One of the two signs of the original coordinate
    is represented as a square. -/
theorem positive_real_roots :
    let K := Entries (compactPoint (F:=Euclid.Line))
    ∀ t, SquareValue (Links K) pe pf t →
      ∃ b, SquareValue (Links K) pe pf b ∧ NativeIncidencePlane.Times (Links K) pe pf b b t := by
  intro K t st
  obtain ⟨a,rfl⟩ := (positive_model_square t).mp st
  have fourth : ∃ y : Euclid.Line, (y*y)*(y*y)=a*a := by
    rcases Euclid.total a with ⟨y,eq⟩|⟨y,eq⟩
    · exact ⟨y,by rw [eq]⟩
    exact ⟨y,by rw [eq,neg_mul,mul_neg,neg_neg]⟩
  obtain ⟨y,yy⟩ := fourth
  exact ⟨(y*y,𝟘),(positive_model_square _).mpr ⟨y,rfl⟩,
    (positive_model_times (y*y) (y*y) _).mpr (congrArg (fun z : Euclid.Line => (z,𝟘)) yy)⟩

/-- Return, radial uniqueness and a response at every point
    coexist with exact symmetry of all raw comparison labels. -/
theorem positive_real_example :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Range.Unique K ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ¬ (∃ x y u v, K x y u ∧ K y x v ∧ u≠v) := by
  have r := (ReflectionExamples.model_frame Euclid.Line).1
  refine ⟨_,_,_,_,_,r,real_unique.2.1,Ordered.ordered_heat_all r positive_real_roots,?_⟩
  rintro ⟨x,y,_,_,rfl,rfl,ne⟩
  obtain ⟨a,moved⟩ := (RankTest.model_asymmetry Euclid.Line).mp ⟨x,y,ne⟩
  exact moved (Euclid.stable a)

#print axioms positive_real_roots
#print axioms positive_real_example
end Concise.FieldModel.PositiveReal
